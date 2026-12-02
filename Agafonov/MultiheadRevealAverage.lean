import Agafonov.MultiheadEventualAvoidance
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Finite reveal partitions for Theorem 5.1
Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*
(arXiv:2509.22912v2), Theorem 5.1. An injective finite pivot map
splits Boolean words into revealed coordinates and hidden pivot bits.
Finite fiber counting gives exact averaging and its conditional,
union, intersection, and infinite-prefix consequences.
-/
namespace Agafonov.MultiheadRevealAverage
open scoped BigOperators
variable {N M : ℕ}
/-- Coordinates outside the range of the pivot map. -/
abbrev Revealed (piv : Fin M → Fin N) := {k : Fin N // k ∉ Set.range piv}
/-- Insert pivot bits and retain the revealed values elsewhere. -/
noncomputable def combine (piv : Fin M → Fin N)
    (revealed : Revealed piv → Bool) (bits : Fin M → Bool) :
    Fin N → Bool :=
  fun k =>
    if h : ∃ i, piv i = k then bits (Classical.choose h)
    else revealed ⟨k, by
      intro hk
      exact h (Set.mem_range.mp hk)⟩
/-- The revealed coordinates of a word. -/
def revealPart (piv : Fin M → Fin N) (w : Fin N → Bool) :
    Revealed piv → Bool := fun k => w k.val
/-- The pivot coordinates of a word. -/
def pivotPart (piv : Fin M → Fin N) (w : Fin N → Bool) :
    Fin M → Bool := fun i => w (piv i)
/-- Splitting a word and gluing its two parts recovers it. -/
theorem combine_split (piv : Fin M → Fin N) (w : Fin N → Bool) :
    combine piv (revealPart piv w) (pivotPart piv w) = w := by
  funext k
  by_cases h : ∃ i, piv i = k
  · simp only [combine, dif_pos h, pivotPart]
    exact congrArg w (Classical.choose_spec h)
  · simp only [combine, dif_neg h, revealPart]
/-- Gluing leaves every revealed coordinate unchanged. -/
@[simp] theorem revealPart_combine (piv : Fin M → Fin N)
    (revealed : Revealed piv → Bool) (bits : Fin M → Bool) :
    revealPart piv (combine piv revealed bits) = revealed := by
  funext r
  have hnot : ¬ ∃ i, piv i = r.val := by
    intro h
    exact r.property (Set.mem_range.mpr h)
  simp only [revealPart, combine, dif_neg hnot]
/-- Gluing leaves every pivot bit unchanged when the pivot map is
injective. -/
@[simp] theorem pivotPart_combine (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv)
    (revealed : Revealed piv → Bool) (bits : Fin M → Bool) :
    pivotPart piv (combine piv revealed bits) = bits := by
  funext i
  let h : ∃ j, piv j = piv i := ⟨i, rfl⟩
  have hc : Classical.choose h = i := hpiv (Classical.choose_spec h)
  simp only [pivotPart, combine, dif_pos h]
  rw [hc]
/-- The bijection between words and pairs of revealed and pivot
assignments. -/
noncomputable def encodeEquiv (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) :
    (Fin N → Bool) ≃ (Revealed piv → Bool) × (Fin M → Bool) where
  toFun w := (revealPart piv w, pivotPart piv w)
  invFun p := combine piv p.1 p.2
  left_inv w := combine_split piv w
  right_inv p := by
    rcases p with ⟨revealed, bits⟩
    apply Prod.ext
    · exact revealPart_combine piv revealed bits
    · exact pivotPart_combine piv hpiv revealed bits
/-- The pivot range is equivalent to the finite set of pivot indices. -/
noncomputable def rangeEquiv (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) :
    Fin M ≃ {k : Fin N // k ∈ Set.range piv} where
  toFun i := ⟨piv i, Set.mem_range.mpr ⟨i, rfl⟩⟩
  invFun k := Classical.choose (Set.mem_range.mp k.property)
  left_inv i := by
    apply hpiv
    exact Classical.choose_spec
      (Set.mem_range.mp (Set.mem_range.mpr ⟨i, rfl⟩))
  right_inv k := by
    apply Subtype.ext
    exact Classical.choose_spec (Set.mem_range.mp k.property)
/-- The complement of the pivot range has N-M coordinates. -/
theorem revealed_card (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) :
    Fintype.card (Revealed piv) = N - M := by
  classical
  have hrange : Fintype.card {k : Fin N // k ∈ Set.range piv} = M := by
    calc
      _ = Fintype.card (Fin M) :=
        Fintype.card_congr (rangeEquiv piv hpiv).symm
      _ = M := by simp
  change Fintype.card (↥(Set.range piv)ᶜ) = N - M
  rw [Fintype.card_compl_set, hrange]
  simp
/-- There are exactly 2^(N-M) revealed Boolean assignments. -/
theorem revealedAssignments_card (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) :
    Fintype.card (Revealed piv → Bool) = 2 ^ (N - M) := by
  classical
  simp [revealed_card piv hpiv]
private theorem card_filter_eq_sum {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ x : α, if p x then 1 else 0 := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
/-- The hidden assignments whose glued word belongs to S. -/
noncomputable def fiber (piv : Fin M → Fin N)
    (S : Finset (Fin N → Bool)) (revealed : Revealed piv → Bool) :
    Finset (Fin M → Bool) :=
  Finset.univ.filter (fun bits => combine piv revealed bits ∈ S)
/-- Exact counting over all fibers of the reveal partition. -/
theorem card_eq_sum_fibers (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv)
    (S : Finset (Fin N → Bool)) :
    S.card = ∑ revealed : Revealed piv → Bool, (fiber piv S revealed).card := by
  classical
  have hS : Finset.univ.filter (fun w : Fin N → Bool => w ∈ S) = S := by
    ext w
    simp
  have hfiber (revealed : Revealed piv → Bool) :
      (fiber piv S revealed).card =
        ∑ bits : Fin M → Bool,
          if combine piv revealed bits ∈ S then (1 : ℕ) else 0 := by
    unfold fiber
    exact card_filter_eq_sum _
  calc
    S.card = (Finset.univ.filter (fun w : Fin N → Bool => w ∈ S)).card := by
      rw [hS]
    _ = ∑ w : Fin N → Bool, if w ∈ S then (1 : ℕ) else 0 :=
      card_filter_eq_sum _
    _ = ∑ w : Fin N → Bool,
          if combine piv (revealPart piv w) (pivotPart piv w) ∈ S
          then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro w _hw
      rw [combine_split piv w]
    _ = ∑ p : (Revealed piv → Bool) × (Fin M → Bool),
          if combine piv p.1 p.2 ∈ S then (1 : ℕ) else 0 := by
      change
        (∑ w : Fin N → Bool,
          (fun p : (Revealed piv → Bool) × (Fin M → Bool) =>
            if combine piv p.1 p.2 ∈ S then (1 : ℕ) else 0)
            ((encodeEquiv piv hpiv) w)) =
          (∑ p : (Revealed piv → Bool) × (Fin M → Bool),
            if combine piv p.1 p.2 ∈ S then (1 : ℕ) else 0)
      exact Equiv.sum_comp (encodeEquiv piv hpiv)
        (fun p : (Revealed piv → Bool) × (Fin M → Bool) =>
          if combine piv p.1 p.2 ∈ S then (1 : ℕ) else 0)
    _ = ∑ revealed : Revealed piv → Bool, (fiber piv S revealed).card := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro revealed _hrevealed
      exact (hfiber revealed).symm
/-- The exact fiber count after casting to the real numbers. -/
theorem card_eq_sum_fibers_real (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) (S : Finset (Fin N → Bool)) :
    (S.card : ℝ) =
      ∑ revealed : Revealed piv → Bool, ((fiber piv S revealed).card : ℝ) := by
  rw [card_eq_sum_fibers piv hpiv S, Nat.cast_sum]
/-- The conditional fraction among the 2^M hidden pivot assignments. -/
noncomputable def conditionalFraction (piv : Fin M → Fin N)
    (S : Finset (Fin N → Bool)) (revealed : Revealed piv → Bool) : ℝ :=
  ((fiber piv S revealed).card : ℝ) / (2 : ℝ) ^ M
/-- The average conditional fraction over all revealed assignments. -/
noncomputable def averageConditional (piv : Fin M → Fin N)
    (S : Finset (Fin N → Bool)) : ℝ :=
  (∑ revealed : Revealed piv → Bool, conditionalFraction piv S revealed) /
    (Fintype.card (Revealed piv → Bool) : ℝ)
private theorem sum_div_const {α : Type*} [Fintype α]
    (f : α → ℝ) (c : ℝ) :
    (∑ x, f x / c) = (∑ x, f x) / c := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
private theorem finset_sum_div_const {α : Type*}
    (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x / c) = (∑ x ∈ s, f x) / c := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
/-- The fraction of S equals the average of its conditional
fractions over the revealed assignments. -/
theorem fraction_eq_averageConditional (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) (S : Finset (Fin N → Bool)) :
    Agafonov.MultiheadEventualAvoidance.fraction N S =
      averageConditional piv S := by
  classical
  have hMN : M ≤ N := by
    simpa using Fintype.card_le_of_injective piv hpiv
  have hsum :
      (∑ revealed : Revealed piv → Bool, conditionalFraction piv S revealed) =
        (S.card : ℝ) / (2 : ℝ) ^ M := by
    unfold conditionalFraction
    rw [sum_div_const, card_eq_sum_fibers_real piv hpiv S]
  have hassign :
      (Fintype.card (Revealed piv → Bool) : ℝ) = (2 : ℝ) ^ (N - M) := by
    exact_mod_cast revealedAssignments_card piv hpiv
  have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ M * (2 : ℝ) ^ (N - M) := by
    calc
      (2 : ℝ) ^ N = (2 : ℝ) ^ (M + (N - M)) := by congr 1; omega
      _ = (2 : ℝ) ^ M * (2 : ℝ) ^ (N - M) := by rw [pow_add]
  change (S.card : ℝ) / (2 : ℝ) ^ N = averageConditional piv S
  unfold averageConditional
  calc
    (S.card : ℝ) / (2 : ℝ) ^ N =
        ((S.card : ℝ) / (2 : ℝ) ^ M) / (2 : ℝ) ^ (N - M) := by
      rw [hpow]
      have hM : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero _ (by norm_num)
      have hR : (2 : ℝ) ^ (N - M) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hM, hR]
    _ = (∑ revealed : Revealed piv → Bool,
          conditionalFraction piv S revealed) /
          (Fintype.card (Revealed piv → Bool) : ℝ) := by
      rw [hassign, ← hsum]
/-- A uniform conditional bound implies the same unconditional
fraction bound. -/
theorem fraction_le_of_conditional_le (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) (S : Finset (Fin N → Bool))
    (eps : ℝ)
    (hcond : ∀ revealed : Revealed piv → Bool,
      conditionalFraction piv S revealed ≤ eps) :
    Agafonov.MultiheadEventualAvoidance.fraction N S ≤ eps := by
  rw [fraction_eq_averageConditional piv hpiv S]
  unfold averageConditional
  have hsum :
      (∑ revealed : Revealed piv → Bool, conditionalFraction piv S revealed) ≤
        ∑ revealed : Revealed piv → Bool, eps := by
    apply Finset.sum_le_sum
    intro revealed _hrevealed
    exact hcond revealed
  calc
    (∑ revealed : Revealed piv → Bool, conditionalFraction piv S revealed) /
        (Fintype.card (Revealed piv → Bool) : ℝ) ≤
      (∑ revealed : Revealed piv → Bool, eps) /
        (Fintype.card (Revealed piv → Bool) : ℝ) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = eps := by
      have hcard : (Fintype.card (Revealed piv → Bool) : ℝ) ≠ 0 := by
        positivity
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ eps hcard
/-- The fraction of a finite union is at most the sum of its
individual fractions. -/
theorem fraction_biUnion_le {ι : Type*} (I : Finset ι)
    (S : ι → Finset (Fin N → Bool)) :
    Agafonov.MultiheadEventualAvoidance.fraction N (I.biUnion S) ≤
      ∑ i ∈ I, Agafonov.MultiheadEventualAvoidance.fraction N (S i) := by
  classical
  have hcard : (I.biUnion S).card ≤ ∑ i ∈ I, (S i).card :=
    Finset.card_biUnion_le
  have hcardR : ((I.biUnion S).card : ℝ) ≤
      ∑ i ∈ I, ((S i).card : ℝ) := by
    have hcast : ((I.biUnion S).card : ℝ) ≤
        (((∑ i ∈ I, (S i).card : ℕ) : ℝ)) := by
      exact_mod_cast hcard
    rw [Nat.cast_sum] at hcast
    exact hcast
  change ((I.biUnion S).card : ℝ) / (2 : ℝ) ^ N ≤ _
  calc
    _ ≤ (∑ i ∈ I, ((S i).card : ℝ)) / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_right hcardR (by positivity)
    _ = ∑ i ∈ I, Agafonov.MultiheadEventualAvoidance.fraction N (S i) := by
      symm
      simp only [Agafonov.MultiheadEventualAvoidance.fraction]
      exact finset_sum_div_const I (fun i => ((S i).card : ℝ))
        ((2 : ℝ) ^ N)
/-- Conditional bounds for a finite family give the sum bound for
its union. -/
theorem fraction_biUnion_le_of_conditional_le {ι : Type*}
    (piv : Fin M → Fin N) (hpiv : Function.Injective piv)
    (I : Finset ι) (S : ι → Finset (Fin N → Bool)) (eps : ι → ℝ)
    (hcond : ∀ i, i ∈ I →
      ∀ revealed : Revealed piv → Bool,
        conditionalFraction piv (S i) revealed ≤ eps i) :
    Agafonov.MultiheadEventualAvoidance.fraction N (I.biUnion S) ≤
      ∑ i ∈ I, eps i := by
  calc
    _ ≤ ∑ i ∈ I, Agafonov.MultiheadEventualAvoidance.fraction N (S i) :=
      fraction_biUnion_le I S
    _ ≤ ∑ i ∈ I, eps i := by
      apply Finset.sum_le_sum
      intro i hi
      exact fraction_le_of_conditional_le piv hpiv (S i) (eps i)
        (hcond i hi)
/-- Words whose revealed assignment belongs to A; this event does
not depend on the pivot bits. -/
noncomputable def revealEvent (piv : Fin M → Fin N)
    (A : Finset (Revealed piv → Bool)) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun w => revealPart piv w ∈ A)
/-- A revealed-only event either keeps an entire fiber or removes it. -/
theorem fiber_inter_revealEvent (piv : Fin M → Fin N)
    (S : Finset (Fin N → Bool)) (A : Finset (Revealed piv → Bool))
    (revealed : Revealed piv → Bool) :
    fiber piv (S ∩ revealEvent piv A) revealed =
      if revealed ∈ A then fiber piv S revealed else ∅ := by
  classical
  ext bits
  by_cases hA : revealed ∈ A
  · simp [fiber, revealEvent, hA]
  · simp [fiber, revealEvent, hA]
/-- Conditional fractions are unchanged on A and zero off A. -/
theorem conditionalFraction_inter_revealEvent (piv : Fin M → Fin N)
    (S : Finset (Fin N → Bool)) (A : Finset (Revealed piv → Bool))
    (revealed : Revealed piv → Bool) :
    conditionalFraction piv (S ∩ revealEvent piv A) revealed =
      if revealed ∈ A then conditionalFraction piv S revealed else 0 := by
  classical
  by_cases hA : revealed ∈ A
  · simp [conditionalFraction, fiber_inter_revealEvent, hA]
  · simp [conditionalFraction, fiber_inter_revealEvent, hA]
/-- A conditional bound on A and nonnegativity off A bound the
intersection with the revealed-only event. -/
theorem fraction_inter_revealEvent_le (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) (S : Finset (Fin N → Bool))
    (A : Finset (Revealed piv → Bool)) (eps : ℝ) (heps : 0 ≤ eps)
    (hcond : ∀ revealed, revealed ∈ A →
      conditionalFraction piv S revealed ≤ eps) :
    Agafonov.MultiheadEventualAvoidance.fraction N
      (S ∩ revealEvent piv A) ≤ eps := by
  apply fraction_le_of_conditional_le piv hpiv
  intro revealed
  rw [conditionalFraction_inter_revealEvent]
  by_cases h : revealed ∈ A
  · simpa [h] using hcond revealed h
  · simpa [h] using heps
/-- Extend a finite revealed assignment to an infinite stream;
values outside the finite prefix are arbitrary. -/
noncomputable def revealExtension (piv : Fin M → Fin N)
    (revealed : Revealed piv → Bool) : ℕ → Bool :=
  fun n =>
    if hn : n < N then
      if hp : (⟨n, hn⟩ : Fin N) ∈ Set.range piv then false
      else revealed ⟨⟨n, hn⟩, hp⟩
    else false
/-- Insert finite pivot bits into an infinite revealed stream. -/
noncomputable def spliceStream (piv : Fin M → Fin N)
    (u : ℕ → Bool) (bits : Fin M → Bool) : ℕ → Bool :=
  fun n =>
    if hn : n < N then
      combine piv (fun revealed => u revealed.val) bits ⟨n, hn⟩
    else u n
/-- The first N symbols of a glued stream are its finite glued word. -/
@[simp] theorem pfx_spliceStream (piv : Fin M → Fin N)
    (u : ℕ → Bool) (bits : Fin M → Bool) :
    Agafonov.MultiheadEventualAvoidance.pfx (spliceStream piv u bits) N =
      combine piv (fun revealed => u revealed.val) bits := by
  funext i
  simp [Agafonov.MultiheadEventualAvoidance.pfx, spliceStream]
/-- Extending a revealed assignment and gluing the pivot bits gives
the corresponding finite word. -/
theorem pfx_spliceStream_revealExtension (piv : Fin M → Fin N)
    (revealed : Revealed piv → Bool) (bits : Fin M → Bool) :
    Agafonov.MultiheadEventualAvoidance.pfx
      (spliceStream piv (revealExtension piv revealed) bits) N =
      combine piv revealed bits := by
  rw [pfx_spliceStream]
  have hext :
      (fun r : Revealed piv => revealExtension piv revealed r.val) =
        revealed := by
    funext r
    simp [revealExtension, r.property]
  rw [hext]
/-- A conditional bound for every infinite revealed stream implies
the unconditional fraction bound for the finite bad-prefix set. -/
theorem fraction_le_of_stream_conditional (piv : Fin M → Fin N)
    (hpiv : Function.Injective piv) (Bad : Finset (Fin N → Bool))
    (eps : ℝ)
    (hcond : ∀ u : ℕ → Bool,
      ((Finset.univ.filter (fun bits : Fin M → Bool =>
        Agafonov.MultiheadEventualAvoidance.pfx (spliceStream piv u bits) N
          ∈ Bad)).card : ℝ) / (2 : ℝ) ^ M ≤ eps) :
    Agafonov.MultiheadEventualAvoidance.fraction N Bad ≤ eps := by
  classical
  apply fraction_le_of_conditional_le piv hpiv Bad eps
  intro revealed
  have hu := hcond (revealExtension piv revealed)
  have hfiber :
      Finset.univ.filter (fun bits : Fin M → Bool =>
        Agafonov.MultiheadEventualAvoidance.pfx
          (spliceStream piv (revealExtension piv revealed) bits) N ∈ Bad) =
        fiber piv Bad revealed := by
    ext bits
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber]
    rw [pfx_spliceStream_revealExtension]
  rw [hfiber] at hu
  simpa [conditionalFraction] using hu
end Agafonov.MultiheadRevealAverage
#print axioms Agafonov.MultiheadRevealAverage.revealed_card
#print axioms Agafonov.MultiheadRevealAverage.revealedAssignments_card
#print axioms Agafonov.MultiheadRevealAverage.combine_split
#print axioms Agafonov.MultiheadRevealAverage.revealPart_combine
#print axioms Agafonov.MultiheadRevealAverage.pivotPart_combine
#print axioms Agafonov.MultiheadRevealAverage.card_eq_sum_fibers
#print axioms Agafonov.MultiheadRevealAverage.card_eq_sum_fibers_real
#print axioms Agafonov.MultiheadRevealAverage.fraction_eq_averageConditional
#print axioms Agafonov.MultiheadRevealAverage.fraction_le_of_conditional_le
#print axioms Agafonov.MultiheadRevealAverage.fraction_biUnion_le
#print axioms Agafonov.MultiheadRevealAverage.fraction_biUnion_le_of_conditional_le
#print axioms Agafonov.MultiheadRevealAverage.fiber_inter_revealEvent
#print axioms Agafonov.MultiheadRevealAverage.conditionalFraction_inter_revealEvent
#print axioms Agafonov.MultiheadRevealAverage.fraction_inter_revealEvent_le
#print axioms Agafonov.MultiheadRevealAverage.pfx_spliceStream
#print axioms Agafonov.MultiheadRevealAverage.pfx_spliceStream_revealExtension
#print axioms Agafonov.MultiheadRevealAverage.fraction_le_of_stream_conditional
