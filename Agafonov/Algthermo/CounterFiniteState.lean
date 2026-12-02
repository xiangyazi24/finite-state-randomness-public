import Agafonov.Algthermo.CounterSaturation
import Agafonov.ADSDSupportedComparator
import Agafonov.NormalityDimension
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity

/-!
# Finite-state controllers as counter controllers

A finite-state rational betting table embeds in the counter interface
using no silent transitions and increments identically zero. The
initial counter vector and every transition are independent of the
counter signs.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical
noncomputable section

/-- A rational finite-state betting table compiled to the storage
counter interface; no counter is inspected or changed. -/
def finiteWagerCounter {q m : ℕ}
    (initial : Fin q) (next : Fin q → Bit → Fin q)
    (weights : Fin q → Bit → ℚ)
    (hweights : ∀ q b, 0 ≤ weights q b)
    (hsum : ∀ q, ∑ b, weights q b = 1) :
    CounterGambler m where
  states := q
  start := initial
  bound := 1
  bound_pos := by decide
  table := fun q _ e =>
    match e with
    | none => none
    | some b => some (next q b, fun _ => 0)
  exclusive := by
    intro q v h b
    simp at h
  increments := by
    intro q v e q' u h i
    cases e with
    | none =>
        simp at h
    | some b =>
        change some (next q b, fun _ : Fin m => (0 : ℤ)) =
          some (q', u) at h
        have hu : (fun _ : Fin m => (0 : ℤ)) = u :=
          congrArg Prod.snd (Option.some.inj h)
        rw [← hu]
        simp
  timing := .early
  start_late := by
    intro h
    cases h
  bet := fun q _ =>
    { weight := weights q
      nonneg := hweights q
      total := hsum q }

/-- The compiled controller has no silent transition at any state. -/
theorem finiteWagerCounter_noSilent {q m : ℕ}
    (initial : Fin q) (next : Fin q → Bit → Fin q)
    (weights : Fin q → Bit → ℚ)
    (hweights : ∀ q b, 0 ≤ weights q b)
    (hsum : ∀ q, ∑ b, weights q b = 1)
    (c : Fin q × (Fin m → ℕ)) :
    (finiteWagerCounter initial next weights hweights hsum).toCounterMachine.control.silent c =
      false := by
  rfl

/-- The read transition preserves the entire counter vector. -/
theorem finiteWagerCounter_advance {q m : ℕ}
    (initial : Fin q) (next : Fin q → Bit → Fin q)
    (weights : Fin q → Bit → ℚ)
    (hweights : ∀ q b, 0 ≤ weights q b)
    (hsum : ∀ q, ∑ b, weights q b = 1)
    (c : Fin q × (Fin m → ℕ)) (b : Bit) :
    (finiteWagerCounter initial next weights hweights hsum).toCounterMachine.control.advance c
      (some b) = some (next c.1 b, c.2) := by
  simp [finiteWagerCounter, CounterMachine.control]

/-- Without silent transitions, every successful trace of t machine
steps has consumed exactly t input letters. -/
private theorem noSilent_trace_rank {C : Type}
    (M : Control C) (hs : ∀ c, M.silent c = false)
    (w : Word) :
    ∀ t c r, M.trace w t = some (c, r) → r = t := by
  intro t
  induction t with
  | zero =>
      intro c r h
      change some (M.initial, 0) = some (c, r) at h
      exact (congrArg Prod.snd (Option.some.inj h)).symm
  | succ t ih =>
      intro c r h
      cases hprev : M.trace w t with
      | none =>
          simp [Control.trace, hprev] at h
      | some cr =>
          rcases cr with ⟨d, s⟩
          have hrank : s = t := ih d s hprev
          cases hb : w[s]? with
          | none =>
              simp [Control.trace, hprev, hs d, hb] at h
          | some bit =>
              cases hstep : M.advance d (some bit) with
              | none =>
                  simp [Control.trace, hprev, hs d, hb, hstep] at h
              | some d' =>
                  have hlast : some (d', s + 1) = some (c, r) := by
                    simpa [Control.trace, hprev, hs d, hb, hstep] using h
                  have hsr : s + 1 = r :=
                    congrArg Prod.snd (Option.some.inj hlast)
                  omega

/-- A controller without silent steps satisfies the zero silent bound. -/
theorem noSilent_bounded_zero {C : Type}
    (M : Control C) (hs : ∀ c, M.silent c = false) :
    M.Bounded 0 := by
  intro w t n c c' r hbefore hafter
  have hfirst := noSilent_trace_rank M hs w t c r hbefore
  have hlast := noSilent_trace_rank M hs w (t + n) c' r hafter
  omega

/-- Finite-state counter realizations satisfy the bounded-controller gate. -/
theorem finiteWagerCounter_bounded_zero {q m : ℕ}
    (initial : Fin q) (next : Fin q → Bit → Fin q)
    (weights : Fin q → Bit → ℚ)
    (hweights : ∀ q b, 0 ≤ weights q b)
    (hsum : ∀ q, ∑ b, weights q b = 1) :
    (finiteWagerCounter (m := m) initial next weights hweights hsum).toCounterMachine.control.Bounded 0 := by
  apply noSilent_bounded_zero
  intro c
  exact finiteWagerCounter_noSilent (m := m) initial next weights hweights hsum c

/-- The compiled finite-state mass belongs to the bounded counter class,
without yet identifying it with a weighted finite-state mass. -/
theorem finiteWagerCounter_mass_mem {q m : ℕ}
    (initial : Fin q) (next : Fin q → Bit → Fin q)
    (weights : Fin q → Bit → ℚ)
    (hweights : ∀ q b, 0 ≤ weights q b)
    (hsum : ∀ q, ∑ b, weights q b = 1) :
    (finiteWagerCounter (m := m) initial next weights hweights hsum).wordMass ∈
      counterMasses m true := by
  refine ⟨finiteWagerCounter (m := m) initial next weights hweights hsum, rfl, ?_⟩
  intro _
  exact ⟨0, finiteWagerCounter_bounded_zero (m := m) initial next weights hweights hsum⟩

/-- An arbitrary rational-wager finite-state predictor has a
counter-controller realization, even with zero counters. -/
noncomputable def weightedAsCounter {Q : Type}
    [Fintype Q] (F : WeightedGambler fairLaw Q)
    (hF : F.RationalWagers) (m : ℕ) : CounterGambler m := by
  classical
  have hfull : fairLaw.FullSupport := by
    intro a
    change (0 : ℝ) < (2 : ℝ)⁻¹
    positivity
  let hdist := hF.exists_betting_distribution hfull
  let β := Classical.choose hdist
  have hβ := Classical.choose_spec hdist
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  exact finiteWagerCounter (m := m)
    (e F.start)
    (fun q b => e (F.step (e.symm q) b))
    (fun q b => β (e.symm q) b)
    (fun q b => hβ.1 (e.symm q) b)
    (fun q => hβ.2.1 (e.symm q))

/-- There exists a binary normal tape with ordinary finite-state
dimension exactly one, so an optimality argument can use an actual
tape rather than an assumed normal input. -/
theorem exists_normal_fsDimension_one :
    ∃ x : Tape, IsNormal x ∧ fsDim false x = 1 := by
  obtain ⟨x, hx, _⟩ := ADSD_exists_supported_isWeightedNormal fairLaw
  have hnormal : IsNormal x := by
    exact (isWeightedNormal_uniform_iff (by decide : 0 < 2) x).mp hx
  have hfull : fairLaw.FullSupport := by
    intro a
    change (0 : ℝ) < (2 : ℝ)⁻¹
    positivity
  refine ⟨x, hnormal, ?_⟩
  exact finiteStateDimension_eq_one_of_normal (by decide : 2 ≤ 2)
    fairLaw hfull hx

end

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.finiteWagerCounter_noSilent
#print axioms Agafonov.Algthermo.Storage.finiteWagerCounter_advance
#print axioms Agafonov.Algthermo.Storage.noSilent_bounded_zero
#print axioms Agafonov.Algthermo.Storage.finiteWagerCounter_bounded_zero
#print axioms Agafonov.Algthermo.Storage.finiteWagerCounter_mass_mem
#print axioms Agafonov.Algthermo.Storage.exists_normal_fsDimension_one
