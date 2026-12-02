import Agafonov.Algthermo.QuotaReplayQueue
import Agafonov.Algthermo.QuotaFiniteControl
import Agafonov.Algthermo.SelectorCycleDiscrepancy
import Agafonov.Algthermo.ObservationRepresentation

namespace Agafonov.Algthermo

open Multihead
open scoped Classical

noncomputable section

/-- Equal-length physical intervals of a bounded-discrepancy run
have retained counts differing by a uniformly bounded integer. -/
theorem discrepancyEqualIntervalBound (P : ℕ → Prop)
    (hd : BoundedDiscrepancy P) :
    ∃ B : ℕ, ∀ a c d : ℕ,
      retained P (c + d) - retained P c ≤
        retained P (a + d) - retained P a + B := by
  obtain ⟨δ, C, _, hC⟩ := hd
  obtain ⟨B, hB⟩ := exists_nat_gt (4 * C)
  refine ⟨B, ?_⟩
  intro a c d
  have ha := abs_le.mp (discrepancy_interval δ C hC a d)
  have hc := abs_le.mp (discrepancy_interval δ C hC c d)
  have hlo : δ * (d : ℝ) ≤
      (retained P (a + d) : ℝ) - (retained P a : ℝ) + 2 * C := by
    have h := (le_sub_iff_add_le).mp ha.1
    calc
      δ * (d : ℝ) = -(2 * C) + δ * (d : ℝ) + 2 * C := by ring
      _ ≤ _ := add_le_add h (le_refl (2 * C))
  have hhi : (retained P (c + d) : ℝ) - (retained P c : ℝ) ≤
      2 * C + δ * (d : ℝ) :=
    (sub_le_iff_le_add).mp hc.2
  have hma := (retainedIntervalBound P a d).1
  have hmc := (retainedIntervalBound P c d).1
  have E : ((retained P (c + d) - retained P c : ℕ) : ℝ) ≤
      ((retained P (a + d) - retained P a : ℕ) : ℝ) + (B : ℝ) := by
    rw [Nat.cast_sub hma, Nat.cast_sub hmc]
    calc
      _ ≤ 2 * C + δ * (d : ℝ) := hhi
      _ = δ * (d : ℝ) + 2 * C := by ring
      _ ≤ ((retained P (a + d) : ℝ) - (retained P a : ℝ) + 2 * C) +
          2 * C := add_le_add hlo (le_refl (2 * C))
      _ = (retained P (a + d) : ℝ) - (retained P a : ℝ) + 4 * C := by ring
      _ ≤ _ := add_le_add le_rfl hB.le
  exact_mod_cast E

/-- A positive discrepancy slope guarantees a retained position in
every interval of some fixed positive length, including the initial one. -/
theorem discrepancySelectionIntervals (P : ℕ → Prop)
    (hd : BoundedDiscrepancy P) :
    ∃ L : ℕ, 0 < L ∧ ∀ a, ∃ t, a ≤ t ∧ t < a + L ∧ P t := by
  obtain ⟨δ, C, hδ, hC⟩ := hd
  obtain ⟨L, hL⟩ := exists_nat_gt (max 0 (2 * C / δ))
  have hLpos : 0 < L := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hL)
  have hlarge : 2 * C < δ * (L : ℝ) := by
    calc
      _ < (L : ℝ) * δ :=
        (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hL)
      _ = _ := mul_comm _ _
  refine ⟨L, hLpos, ?_⟩
  intro a
  have hlow := (abs_le.mp (discrepancy_interval δ C hC a L)).1
  have h := (le_sub_iff_add_le).mp hlow
  have hpos : 0 < -(2 * C) + δ * (L : ℝ) := by
    calc
      0 < δ * (L : ℝ) - 2 * C := sub_pos.mpr hlarge
      _ = _ := by ring
  have hinc : retained P a < retained P (a + L) := by
    have hreal : (retained P a : ℝ) < (retained P (a + L) : ℝ) :=
      sub_pos.mp (hpos.trans_le h)
    exact_mod_cast hreal
  exact retainedIncrease_hasSelection P a L hinc

/-- The same queue cursor as for exact quota works on every
bounded-discrepancy run. Its capacity is independent of the consumer. -/
theorem discrepancyReplayCursor_invariant (P : ℕ → Prop)
    (hd : BoundedDiscrepancy P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : ℕ → ℕ), ReplayConsumption P D →
      ∀ n, quotaReplayCursor P D C n ≤ n ∧
        D n ≤ retained P (quotaReplayCursor P D C n) ∧
        retained P (quotaReplayCursor P D C n) ≤ D n + C ∧
        (quotaReplayCursor P D C n < n →
          D n < retained P (quotaReplayCursor P D C n)) := by
  obtain ⟨B, hB⟩ := discrepancyEqualIntervalBound P hd
  refine ⟨B + 2, by omega, ?_⟩
  intro D hD n
  have h := quotaReplayCursor_ready P D hD B (B + 2) le_rfl hB n
  exact ⟨quotaReplayCursor_le P D _ n, h.1,
    quotaReplayCursor_capacity P D hD _ n, h.2⟩

/-- Folding the physical observations on an interval, from the
already reached state, gives the state at the right endpoint. -/
private theorem selectionRun_segment {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (a d : ℕ) :
    (prefixList (fun j => selectionObservation R x (a + j)) d).foldl
        (fun s v => (R.step s v).1) (R.run x a).1 =
      (R.run x (a + d)).1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc', List.foldl_append]
      exact congrArg (fun s => (R.step s (selectionObservation R x (a + d))).1) ih

/-- A bounded-discrepancy run of a rule with finitely many accepting
classes has only finitely many visited control states. A state is
reached from the initial state or a recent accepted state by a
word of bounded length. -/
theorem discrepancyRunStateBank {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (hF : R.finiteFlags)
    (x : ℕ → Fin b)
    (hd : BoundedDiscrepancy (fun n => R.accepts (R.run x n).1 = true)) :
    ∃ F : Finset Q, ∀ n, (R.run x n).1 ∈ F := by
  classical
  let P : ℕ → Prop := fun n => R.accepts (R.run x n).1 = true
  obtain ⟨L, _, hL⟩ := discrepancySelectionIntervals P hd
  let A : Finset Q := insert R.start hF.toFinset
  have hseed (n : ℕ) :
      ∃ t : ℕ, t ≤ n ∧ n - t ≤ L ∧ (R.run x t).1 ∈ A := by
    by_cases hn : n < L
    · refine ⟨0, Nat.zero_le _, by omega, ?_⟩
      change R.start ∈ insert R.start hF.toFinset
      exact Finset.mem_insert_self _ _
    · obtain ⟨t, htlo, hthi, ht⟩ := hL (n - L)
      have htA : (R.run x t).1 ∈ hF.toFinset :=
        (Set.Finite.mem_toFinset hF).2
          ⟨ht, ⟨prefixList (selectionObservation R x) t,
            selectionVirtual_run R x t⟩⟩
      refine ⟨t, by omega, by omega, ?_⟩
      exact Finset.mem_insert.mpr (Or.inr htA)
  let f : (↥A × ReplayRegister (View b k) L) → Q :=
    fun z => z.2.val.foldl (fun s v => (R.step s v).1) z.1.val
  let F : Finset Q := Finset.univ.image f
  refine ⟨F, ?_⟩
  intro n
  obtain ⟨t, htn, hdist, htA⟩ := hseed n
  let w : ReplayRegister (View b k) L :=
    ⟨prefixList (fun j => selectionObservation R x (t + j)) (n - t),
      by simpa only [prefix_length] using hdist⟩
  let z : ↥A × ReplayRegister (View b k) L :=
    (⟨(R.run x t).1, htA⟩, w)
  have hfold := selectionRun_segment R x t (n - t)
  rw [show t + (n - t) = n by omega] at hfold
  exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hfold⟩

/-- Restrict to a finite bank on the specified tape. The total
transition has a fallback outside the bank, which the tested run
never uses. No extra physical head is introduced. -/
theorem discrepancyFiniteSimulation {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (hF : R.finiteFlags)
    (x : ℕ → Fin b)
    (hd : BoundedDiscrepancy (fun n => R.accepts (R.run x n).1 = true)) :
    ∃ (A : Type) (_ : Fintype A) (S : SelectionRule b k A),
      ∀ n, S.accepts (S.run x n).1 = R.accepts (R.run x n).1 ∧
        (S.run x n).2 = (R.run x n).2 := by
  classical
  obtain ⟨F, hbank⟩ := discrepancyRunStateBank R hF x hd
  let init : ↥F := ⟨R.start, hbank 0⟩
  let S : SelectionRule b k ↥F :=
    { start := init
      accepts := fun s => R.accepts s.val
      step := fun s a =>
        let z := R.step s.val a
        (if h : z.1 ∈ F then ⟨z.1, h⟩ else init, z.2) }
  have hrun (n : ℕ) : S.run x n =
      (⟨(R.run x n).1, hbank n⟩, (R.run x n).2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change
          (let s := S.run x n
           let z := S.step s.1 (fun i => x (s.2 i), x n)
           (z.1, fun i => s.2 i + (z.2 i).toNat)) = _
        rw [ih]
        let z := R.step (R.run x n).1 (selectionObservation R x n)
        have hz : z.1 ∈ F := hbank (n + 1)
        change
          ((if h : z.1 ∈ F then (⟨z.1, h⟩ : ↥F) else init),
            fun i => (R.run x n).2 i + (z.2 i).toNat) =
          (⟨z.1, hz⟩, fun i => (R.run x n).2 i + (z.2 i).toNat)
        rw [dif_pos hz]
  refine ⟨↥F, inferInstance, S, ?_⟩
  intro n
  rw [hrun n]
  exact ⟨rfl, rfl⟩

/-- For bounded discrepancy the observation-language selector can
be replaced, on the actual input, by an ordinary finite-state
selection rule of the same head count. -/
theorem discrepancyFiniteLanguage {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) (hL : FiniteAccepting L)
    (x : ℕ → Fin b)
    (hd : BoundedDiscrepancy (fun n => history G x n ∈ L)) :
    ∃ (A : Type) (_ : Fintype A) (S : SelectionRule b k A),
      (fun n => S.accepts (S.run x n).1 = true) =
        (fun n => history G x n ∈ L) := by
  let P : (ℕ → Fin b) → ℕ → Prop := fun y n => history G y n ∈ L
  obtain ⟨Q, _, R, hF, hselect, _⟩ :=
    (observationRepresentation b k hb P).mp
      ⟨q, G, L, hL, fun _ _ => Iff.rfl⟩
  have E : (fun n => R.accepts (R.run x n).1 = true) = P x := by
    funext n
    exact propext (hselect x n).symm
  have hdR : BoundedDiscrepancy (fun n => R.accepts (R.run x n).1 = true) := by
    rw [E]
    exact hd
  obtain ⟨A, hA, S, hS⟩ := discrepancyFiniteSimulation R hF x hdR
  refine ⟨A, hA, S, ?_⟩
  calc
    (fun n => S.accepts (S.run x n).1 = true) =
        (fun n => R.accepts (R.run x n).1 = true) := by
      funext n
      rw [(hS n).1]
    _ = _ := E

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.discrepancyEqualIntervalBound
#print axioms Agafonov.Algthermo.discrepancySelectionIntervals
#print axioms Agafonov.Algthermo.discrepancyReplayCursor_invariant
#print axioms Agafonov.Algthermo.discrepancyRunStateBank
#print axioms Agafonov.Algthermo.discrepancyFiniteSimulation
#print axioms Agafonov.Algthermo.discrepancyFiniteLanguage
