module
public import Agafonov.Holzer.UniformRefRun
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-!
# Pigeonhole bound for the reference run

Holzer (2002), Theorem 8. A deterministic run that blocks at all blocks within
`q (n+2)^k` steps, so acceptance is decided by the numerical configuration at
that fixed time.
-/

namespace Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

theorem refRun_pos_le (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool) :
    ∀ t i, (refRun M n w t).2 i ≤ n + 1 := by
  intro t
  induction t with
  | zero => intro i; simp [refRun_zero, refInit]
  | succ t ih =>
      intro i
      rw [refRun_succ]
      cases h : act0 M (refRun M n w t).1 (refView n w (refRun M n w t).2) with
      | none =>
          simp only [refStep, h]
          exact ih i
      | some a =>
          simp only [refStep, h]
          have hl := legal_refView (act0_enabled M h).2 i
          have hi := ih i
          cases hd : a.2 i with
          | left => simp only [dirCode]; omega
          | stay => simp only [dirCode]; omega
          | right =>
              have hne : (refRun M n w t).2 i ≠ n + 1 := fun e => hl.2 e hd
              simp only [dirCode]
              omega

/-- All numerical configurations lie in a box of known size. -/
def refBox (q k n : ℕ) : Finset (Fin q × (Fin k → ℕ)) :=
  Finset.univ ×ˢ Fintype.piFinset (fun _ : Fin k => Finset.range (n + 2))

theorem refBox_card (q k n : ℕ) : (refBox q k n).card = q * (n + 2) ^ k := by
  simp [refBox, Finset.card_product, Fintype.card_piFinset]

theorem refRun_mem_box (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool) (t : ℕ) :
    refRun M n w t ∈ refBox q k n := by
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr (fun i => ?_)⟩
  have := refRun_pos_le M n w t i
  exact Finset.mem_range.mpr (by omega)

theorem refRun_periodic (M : HolzerMachine Bool k q) {n : ℕ} {w : List Bool} {a b : ℕ}
    (h : refRun M n w a = refRun M n w b) (m : ℕ) :
    refRun M n w (m + a) = refRun M n w (m + b) := by
  unfold refRun at h ⊢
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h]

theorem exists_repeat (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool) :
    ∃ a b, a < b ∧ b ≤ q * (n + 2) ^ k ∧ refRun M n w a = refRun M n w b := by
  have hc : (refBox q k n).card < (Finset.range (q * (n + 2) ^ k + 1)).card := by
    rw [refBox_card, Finset.card_range]
    omega
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun t => refRun M n w t) (fun t _ => refRun_mem_box M n w t)
  rw [Finset.mem_range] at hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, by omega, hf⟩
  · exact ⟨y, x, h, by omega, hf.symm⟩

/-- If the run blocks at all, it blocks before `q (n+2)^k`. -/
theorem blocked_small (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool)
    (h : ∃ s, RefBlocked M n w s) : ∃ s < q * (n + 2) ^ k, RefBlocked M n w s := by
  obtain ⟨a, b, hab, hb, hrun⟩ := exists_repeat M n w
  obtain ⟨s, hs⟩ := h
  have key : ∀ s, RefBlocked M n w s → ∃ s' < b, RefBlocked M n w s' := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
        intro hs
        by_cases hlt : s < b
        · exact ⟨s, hlt, hs⟩
        · obtain ⟨m, rfl⟩ : ∃ m, s = m + b := ⟨s - b, by omega⟩
          have e := refRun_periodic M hrun m
          have hs' : RefBlocked M n w (m + a) := by
            unfold RefBlocked at hs ⊢
            rw [e]
            exact hs
          exact ih (m + a) (by omega) hs'
  obtain ⟨s', hs', hbl⟩ := key s hs
  exact ⟨s', by omega, hbl⟩

/-- Acceptance is the blocked-final test of the numerical run at a fixed time. -/
theorem accepts_iff_ref (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (w : List Bool) :
    HolzerUniformAccepts M w ↔
      (∃ s < q * (w.length + 2) ^ k, RefBlocked M w.length w s) ∧
        (refRun M w.length w (q * (w.length + 2) ^ k)).1 ∈ M.final := by
  constructor
  · rintro ⟨t, c, ⟨hrun, hblk⟩, hfin⟩
    obtain ⟨hst, -, -⟩ := ref_of_run M hdet w t c hrun
    have hb := (blocked_iff_ref M hdet w hrun).mp hblk
    obtain ⟨s0, hs0lt, hs0⟩ := blocked_small M w.length w ⟨t, hb⟩
    refine ⟨⟨s0, hs0lt, hs0⟩, ?_⟩
    have hfr := (refRun_frozen M hs0 (q * (w.length + 2) ^ k - s0)).1
    rw [Nat.add_sub_cancel' hs0lt.le] at hfr
    rw [hfr, refRun_eq_of_blocked M hs0 hb, ← hst]
    exact hfin
  · rintro ⟨⟨s0, hs0lt, hs0⟩, hfin⟩
    classical
    have hex : ∃ s, RefBlocked M w.length w s := ⟨s0, hs0⟩
    have hs1 := Nat.find_spec hex
    have hle : Nat.find hex ≤ s0 := Nat.find_min' hex hs0
    obtain ⟨c, hc, h1, -⟩ := run_of_ref M w (Nat.find hex)
      (fun s hs hb => Nat.find_min hex hs hb)
    refine ⟨Nat.find hex, c, ⟨hc, (blocked_iff_ref M hdet w hc).mpr hs1⟩, ?_⟩
    have hfr := (refRun_frozen M hs1 (q * (w.length + 2) ^ k - Nat.find hex)).1
    rw [Nat.add_sub_cancel' (by omega)] at hfr
    rw [h1, ← hfr]
    exact hfin

end

end Agafonov.Holzer
