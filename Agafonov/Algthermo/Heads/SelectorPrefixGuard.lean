module
public import Agafonov.Algthermo.Heads.SelectionCriterion
public import Agafonov.Relabel
@[expose] public section

/-!
# A one-head selector with a prescribed entrance prefix

The bounded-motion cases of the adaptive selection witness
(*Selection-based multi-head Kamae–Weiss*, §3.14.3) retain the
actual entrance to the reached branch. A one-head continuation
can check the complete entrance prefix and reject every later
position after a mismatch or an illegal movement.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- The guard either leaves selection permanently, checks the next
entrance letter, or runs the finite continuation. -/
abbrev GuardState (M : ℕ) (Q : Type) := Option (Fin M ⊕ Q)

def guardEntrance {M : ℕ} {Q : Type} (start : Q) (i : ℕ) : GuardState M Q :=
  if hi : i<M then some (Sum.inl ⟨i,hi⟩) else some (Sum.inr start)

/-- Check the entrance prefix while using its original acceptance
flags. A transition with no live continuation enters the dead state. -/
def entranceGuard {M : ℕ} {Q : Type} (x : ℕ → Fin 2)
    (preKeep : ℕ → Bool) (start : Q) (step : Q → Fin 2 → Option Q) (keep : Q → Bool) :
    Selector (Fin 2) (GuardState M Q) where
  start := guardEntrance start 0
  step v a :=
    match v with
    | none => none
    | some (Sum.inl i) => if a = x i.val then guardEntrance start (i.val+1) else none
    | some (Sum.inr q) => (step q a).map Sum.inr
  keep v :=
    match v with
    | none => false
    | some (Sum.inl i) => preKeep i.val
    | some (Sum.inr q) => keep q

private theorem selector_run_prefix_succ {Q : Type*} (S : Selector (Fin 2) Q)
    (y : ℕ → Fin 2) (n : ℕ) :
    S.run S.start (prefixList y (n+1)) = S.step (S.run S.start (prefixList y n)) (y n) := by
  rw [AdaptiveMultiheadGambler.prefixList_snoc',Selector.run_append]
  rfl

private theorem entranceGuard_check_step {M : ℕ} {Q : Type}
    (x : ℕ → Fin 2) (preKeep : ℕ → Bool) (start : Q) (step : Q → Fin 2 → Option Q)
    (keep : Q → Bool) (i : ℕ) (hi : i < M) (a : Fin 2) :
    (entranceGuard (M:=M) x preKeep start step keep).step (guardEntrance start i) a =
      if a = x i then guardEntrance start (i+1) else none := by
  simp only [entranceGuard,guardEntrance,dite_eq_left hi]

/-- A continuation that starts with the required prefix reaches the
designated state after exactly that prefix. -/
theorem entranceGuard_correct_prefix {M : ℕ} {Q : Type}
    (x y : ℕ → Fin 2) (preKeep : ℕ → Bool) (start : Q) (step : Q → Fin 2 → Option Q)
    (keep : Q → Bool) (n : ℕ) (hn : n ≤ M) (h : ∀ i < n, y i = x i) :
    let S := entranceGuard (M:=M) x preKeep start step keep
    S.run S.start (prefixList y n) = guardEntrance start n := by
  intro S
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selector_run_prefix_succ,ih (by omega) (fun i hi => h i (by omega))]
    exact (entranceGuard_check_step x preKeep start step keep n (by omega) (y n)).trans
      (ite_eq_left (h n (by omega)))

/-- With the correct entrance letters, the first live continuation
state is reached at the entrance cutoff. -/
theorem entranceGuard_after_prefix {M : ℕ} {Q : Type}
    (x y : ℕ → Fin 2) (preKeep : ℕ → Bool) (start : Q) (step : Q → Fin 2 → Option Q)
    (keep : Q → Bool) (h : ∀ i < M, y i = x i) :
    let S := entranceGuard (M:=M) x preKeep start step keep
    S.run S.start (prefixList y M) = some (Sum.inr start) := by
  simpa only [guardEntrance,dite_eq_right (Nat.lt_irrefl M)] using
    entranceGuard_correct_prefix x y preKeep start step keep M le_rfl h

/-- The guard emits the recorded prefix flags on any matching input. -/
theorem entranceGuard_flag_before {M : ℕ} {Q : Type}
    (x y : ℕ → Fin 2) (preKeep : ℕ → Bool) (start : Q) (step : Q → Fin 2 → Option Q)
    (keep : Q → Bool) (n : ℕ) (hn : n < M) (h : ∀ i < n, y i = x i) :
    selectorPhysicalFlag (entranceGuard (M:=M) x preKeep start step keep) y n ↔ preKeep n = true := by
  unfold selectorPhysicalFlag
  rw [entranceGuard_correct_prefix x y preKeep start step keep n hn.le h]
  simp only [entranceGuard,guardEntrance,dite_eq_left hn]

/-- Positive selection density excludes the dead state at every time,
regardless of the chosen continuation. -/
theorem entranceGuard_proper_live {M : ℕ} {Q : Type} (x y : ℕ → Fin 2)
    (preKeep : ℕ → Bool) (start : Q) (step : Q → Fin 2 → Option Q) (keep : Q → Bool) :
    let S := entranceGuard (M:=M) x preKeep start step keep
    PositiveDensity (selectorPhysicalFlag S y) →
      ∀ n, S.run S.start (prefixList y n) ≠ none := by
  intro S hp n hd
  have hdead (m : ℕ) (hm : n ≤ m) : S.run S.start (prefixList y m)=none := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [prefix_add,Selector.run_append,hd]
    generalize prefixList (fun i => y (n+i)) d = u
    induction u with
    | nil => rfl
    | cons a w ih => exact ih
  obtain ⟨m,hm⟩ := positiveDensity_retained_unbounded (selectorPhysicalFlag S y) hp n
  refine not_lt_of_ge ?_ hm
  unfold retained
  rw [← Finset.card_range n]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,hflag⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_range.mpr
  by_contra! hle
  change S.keep (S.run S.start (prefixList y i)) = true at hflag
  rw [hdead i hle] at hflag
  cases hflag

/-- Every proper run of the entrance guard has the prescribed prefix. -/
theorem entranceGuard_proper_prefix {M : ℕ} {Q : Type} (x y : ℕ → Fin 2)
    (preKeep : ℕ → Bool) (start : Q) (step : Q → Fin 2 → Option Q) (keep : Q → Bool) :
    let S := entranceGuard (M:=M) x preKeep start step keep
    PositiveDensity (selectorPhysicalFlag S y) → ∀ i < M, y i = x i := by
  intro S hp
  have hnd := entranceGuard_proper_live (M:=M) x y preKeep start step keep hp
  have hnext (n : ℕ) (hn : n<M) (hpre : ∀ i<n, y i=x i) : y n=x n := by
    by_contra hne
    have hr := entranceGuard_correct_prefix (M:=M) x y preKeep start step keep n hn.le hpre
    apply hnd (n+1)
    rw [selector_run_prefix_succ,hr]
    exact (entranceGuard_check_step x preKeep start step keep n hn (y n)).trans (ite_eq_right hne)
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact hnext n hn (fun i hi => ih i hi (hi.trans hn))

private theorem selectorPhysicalFlag_relabel {Q P : Type*} (S : Selector (Fin 2) Q)
    (e : Q ≃ P) (x : ℕ → Fin 2) : selectorPhysicalFlag (S.relabel e) x = selectorPhysicalFlag S x := by
  have hrun (q : Q) (u : List (Fin 2)) : (S.relabel e).run (e q) u = e (S.run q u) := by
    induction u generalizing q with
    | nil => rfl
    | cons a u ih =>
      simpa only [Selector.run,Selector.relabel,Equiv.symm_apply_apply] using ih (S.step q a)
  funext n
  apply propext
  unfold selectorPhysicalFlag
  change (S.relabel e).keep ((S.relabel e).run (e S.start) (prefixList x n)) = true ↔
    S.keep (S.run S.start (prefixList x n)) = true
  rw [hrun]
  simp only [Selector.relabel,Equiv.symm_apply_apply]

/-- Under the one-head cycle criterion, a finite selector with a
normal proper run of unbounded discrepancy has a proper all-head
normal input whose selected output loses two-head dimension. -/
theorem finiteSelector_witness_of_cycle {Q : Type} [Fintype Q] (S : Selector (Fin 2) Q)
    (hcycle : SelectorCycleStatement) (x : ℕ → Fin 2) (hx : IsNormal x)
    (hp : PositiveDensity (selectorPhysicalFlag S x)) (hbad : ¬ BoundedDiscrepancy (selectorPhysicalFlag S x)) :
    ∃ y, AllHeadNormal y ∧ PositiveDensity (selectorPhysicalFlag S y) ∧
      ¬ DimensionNormal 2 (output y (selectorPhysicalFlag S y)) := by
  let T := S.relabel (Fintype.equivFin Q)
  have ht (y : ℕ → Fin 2) : selectorPhysicalFlag T y = selectorPhysicalFlag S y :=
    selectorPhysicalFlag_relabel _ _ _
  have hun : ¬ SelectorCycleBalance T := by
    intro h
    apply hbad
    rw [← ht x]
    exact (selectorCycleBalance_iff_normalDiscrepancy T).mp h x hx (by
      change PositiveDensity (selectorPhysicalFlag T x)
      rwa [ht])
  obtain ⟨y,hy,hprop,hyout⟩ := selectorCycle_iff_dimension_witness.mp hcycle _ T hun
  simpa only [ht] using (show ∃ y, AllHeadNormal y ∧ PositiveDensity (selectorPhysicalFlag T y) ∧
    ¬ DimensionNormal 2 (output y (selectorPhysicalFlag T y)) from ⟨y,hy,hprop,hyout⟩)

end
end Agafonov.Algthermo.Heads
