module
public import Agafonov.Holzer.UnaryDiagTbar
@[expose] public section

/-!
# Acceptance of a table is reachability of the drained root

`t` accepts the length `N` iff the run of `tbar t` from `(0, 1, ..., 1)` reaches
`(drain, 0, ..., 0)` (Holzer 2002, Theorem 17, totalization).
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

variable {k : ℕ}

theorem runS_one (N : ℕ) (t : Tab k) (c : Cfg k) : runS N t c 1 = stepS N t c := rfl

theorem runS_first (N : ℕ) (t : Tab k) (c : Cfg k) (n : ℕ) :
    runS N t c (n + 1) = (stepS N t c).bind (fun c' => runS N t c' n) := by
  rw [Nat.add_comm, runS_append, runS_one]

theorem runS_last (N : ℕ) (t : Tab k) (c : Cfg k) (n : ℕ) :
    runS N t c (n + 1) = (runS N t c n).bind (stepS N t) := rfl

theorem stepS_state_lt {N : ℕ} {t : Tab k} (ht : TabOk t) {c c' : Cfg k}
    (h : stepS N t c = some c') : c'.1 < t.q := by
  unfold stepS at h
  cases ha : t.act c.1 (fun i => vw N (c.2 i)) with
  | none => rw [ha] at h; cases h
  | some a =>
      obtain ⟨s', m⟩ := a
      rw [ha] at h
      dsimp only at h
      by_cases hL : Legal N m c.2
      · rw [ite_eq_left hL] at h
        have h1 : (s', fun i => mvp (m i) (c.2 i)) = c' := Option.some.inj h
        subst h1
        exact ht.2.1 _ _ _ _ ha
      · rw [ite_eq_right hL] at h
        cases h

/-- A run of `t` is a run of `tbar t`, staying below the draining state. -/
theorem run_follow {N : ℕ} (hN : 1 ≤ N) {t : Tab k} (ht : TabOk t) (n : ℕ) :
    ∀ c, runS N t (0, fun _ => 1) n = some c →
      runS N (tbar t) (0, fun _ => 1) n = some c ∧ c.1 < t.q := by
  induction n with
  | zero =>
      intro c h
      have h1 : (0, fun _ => 1) = c := Option.some.inj h
      subst h1
      exact ⟨rfl, ht.1⟩
  | succ n ih =>
      intro c h
      rw [runS_last] at h
      cases hr : runS N t (0, fun _ => 1) n with
      | none => rw [hr] at h; cases h
      | some c1 =>
          rw [hr] at h
          have h' : stepS N t c1 = some c := h
          obtain ⟨h1, h2⟩ := ih c1 hr
          refine ⟨?_, stepS_state_lt ht h'⟩
          rw [runS_last, h1]
          show stepS N (tbar t) c1 = some c
          rw [stepS_tbar_lt hN t c1 h2, h']
          rfl

/-- Conversely, a run of `tbar t` follows `t` until the drain is entered, and the drain is
entered only after `t` has accepted. -/
theorem run_lead {N : ℕ} (hN : 1 ≤ N) {t : Tab k} (ht : TabOk t) (n : ℕ) :
    ∀ c, runS N (tbar t) (0, fun _ => 1) n = some c →
      (c.1 < t.q ∧ runS N t (0, fun _ => 1) n = some c) ∨
        (c.1 = t.q ∧ AccTab N t) := by
  induction n with
  | zero =>
      intro c h
      have h1 : (0, fun _ => 1) = c := Option.some.inj h
      subst h1
      exact Or.inl ⟨ht.1, rfl⟩
  | succ n ih =>
      intro c h
      rw [runS_last] at h
      cases hr : runS N (tbar t) (0, fun _ => 1) n with
      | none => rw [hr] at h; cases h
      | some c1 =>
          rw [hr] at h
          have h' : stepS N (tbar t) c1 = some c := h
          rcases ih c1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [stepS_tbar_lt hN t c1 h1] at h'
            cases hs : stepS N t c1 with
            | some c' =>
                rw [hs, Option.some_or] at h'
                have h3 : c' = c := Option.some.inj h'
                subst h3
                refine Or.inl ⟨stepS_state_lt ht hs, ?_⟩
                rw [runS_last, h2]
                exact hs
            | none =>
                rw [hs, Option.none_or] at h'
                by_cases hf : t.fin c1.1 = true
                · rw [ite_eq_left hf] at h'
                  have h3 : (t.q, c1.2) = c := Option.some.inj h'
                  subst h3
                  exact Or.inr ⟨rfl, n, c1, h2, hs, hf⟩
                · rw [ite_eq_right hf] at h'
                  cases h'
          · have hc : c1 = (t.q, c1.2) := Prod.ext h1 rfl
            rw [hc, stepS_tbar_drain] at h'
            by_cases hz : ∀ i, c1.2 i = 0
            · rw [ite_eq_left hz] at h'
              cases h'
            · rw [ite_eq_right hz] at h'
              have h3 : (t.q, fun i => c1.2 i - 1) = c := Option.some.inj h'
              subst h3
              exact Or.inr ⟨rfl, h2⟩

/-- Sweeping the heads to the left marker. -/
theorem sweep_reach (N : ℕ) (t : Tab k) (j : ℕ) :
    ∀ x : Fin k → ℕ, (∀ i, x i ≤ j) →
      ∃ m, runS N (tbar t) (t.q, x) m = some (t.q, fun _ => 0) := by
  induction j with
  | zero =>
      intro x hx
      refine ⟨0, ?_⟩
      have : x = fun _ => 0 := funext fun i => Nat.le_zero.1 (hx i)
      subst this
      rfl
  | succ j ih =>
      intro x hx
      by_cases hz : ∀ i, x i = 0
      · refine ⟨0, ?_⟩
        have : x = fun _ => 0 := funext hz
        subst this
        rfl
      · obtain ⟨m, hm⟩ := ih (fun i => x i - 1) (fun i => by have := hx i; omega)
        refine ⟨m + 1, ?_⟩
        rw [runS_first, stepS_tbar_drain, ite_eq_right hz]
        exact hm

theorem exists_bound {n : ℕ} (x : Fin n → ℕ) : ∃ j, ∀ i, x i ≤ j :=
  ⟨∑ i, x i, fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩

/-- Acceptance of `t` is reachability of the drained root. -/
theorem accTab_iff_reach {N : ℕ} (hN : 1 ≤ N) {t : Tab k} (ht : TabOk t) :
    AccTab N t ↔ ∃ n, runS N (tbar t) (0, fun _ => 1) n = some (t.q, fun _ => 0) := by
  constructor
  · rintro ⟨n, c, hr, hs, hf⟩
    obtain ⟨h1, h2⟩ := run_follow hN ht n c hr
    have hstep : stepS N (tbar t) c = some (t.q, c.2) := by
      rw [stepS_tbar_lt hN t c h2, hs, Option.none_or, ite_eq_left hf]
    obtain ⟨j, hj⟩ := exists_bound c.2
    obtain ⟨m, hm⟩ := sweep_reach N t j c.2 hj
    refine ⟨n + 1 + m, ?_⟩
    rw [runS_append, runS_last, h1]
    show (stepS N (tbar t) c).bind _ = _
    rw [hstep]
    exact hm
  · rintro ⟨n, hn⟩
    rcases run_lead hN ht n _ hn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (lt_irrefl _)
    · exact h2

end Agafonov.Holzer.Diag
