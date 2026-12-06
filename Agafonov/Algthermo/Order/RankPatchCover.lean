module
public import Agafonov.Algthermo.Order.RankChart
@[expose] public section

/-!
# Finite charts for affine rank tests

Item 7, Theorem S uses a finite affine patch cover. A fixed rank offset
has only finitely many physical displacements outside a small-density
exception, and the central rank equations can be cleared simultaneously.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A patch gives the residue of the physical anchor and the physical
addresses of all queries on that residue. -/
structure RankPatch (r : ℕ) where
  residue : ℕ
  queries : Fin r → AffineForm
  deriving DecidableEq

/-- The patch describes a rank if all of its physical coordinates agree
with the selector's original rank test. -/
def RankPatch.describes {r : ℕ} (p : RankPatch r) (D : ℕ)
    (e : ℕ → ℕ) (f : Fin r → AffineForm) (t : ℕ) : Prop :=
  ∃ n, e t = D * n + p.residue ∧ ∀ i, e ((f i).cell t) = (p.queries i).cell n

private theorem frequency_mono_event {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    frequency P N ≤ frequency Q N := by
  unfold frequency
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnN, hnP⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hnN, h n hnP⟩

/-- Frequency of a finite union is bounded by the sum of its frequencies. -/
theorem frequency_exists_le_sum {I : Type*} [Fintype I]
    (P : I → ℕ → Prop) (N : ℕ) :
    frequency (fun t => ∃ i, P i t) N ≤ ∑ i, frequency (P i) N := by
  unfold frequency
  rw [← Finset.sum_div, ← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  calc
    _ ≤ (Finset.univ.biUnion (fun i => (Finset.range N).filter (P i))).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hN, i, hi⟩ := (@Finset.mem_filter ℕ (fun t => ∃ i, P i t)
        (fun t => Classical.propDecidable (∃ i, P i t)) (Finset.range N) t).mp ht
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hN, hi⟩⟩
    _ ≤ _ := Finset.card_biUnion_le

/-- Frequency of a union is bounded by the sum of the two frequencies. -/
theorem frequency_or_le_sum (P Q : ℕ → Prop) (N : ℕ) :
    frequency (fun t => P t ∨ Q t) N ≤ frequency P N + frequency Q N := by
  unfold frequency
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  calc
    _ ≤ (((Finset.range N).filter P) ∪ ((Finset.range N).filter Q)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hN, hP | hQ⟩ := (@Finset.mem_filter ℕ (fun t => P t ∨ Q t)
        (fun t => Classical.propDecidable (P t ∨ Q t)) (Finset.range N) t).mp ht
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hN, hQ⟩)
    _ ≤ _ := Finset.card_union_le _ _

private def satisfiesRankEquation (e : ℕ → ℕ) (a : ℕ) (v : RankEquation) (t : ℕ) : Prop :=
  (v.denominator : ℤ) * e (a * t) - (v.numerator : ℤ) * e t = v.intercept

private theorem exists_rankEquation_list {e : ℕ → ℕ} (he : ComparableRanks e)
    {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset RankEquation, ∀ᶠ N : ℕ in atTop,
      frequency (fun t => ∀ v ∈ F, ¬ satisfiesRankEquation e a v t) N < ε := by
  by_cases ha' : 2 ≤ a
  · obtain ⟨F, hF, hlim⟩ := he a ha' ε hε
    let G := (F.attach.image (fun v =>
      RankEquation.mk v.val.1 v.val.2.1 v.val.2.2 (hF _ v.property).1 (hF _ v.property).2))
    let B (t : ℕ) := ∀ v ∈ F,
      (v.1 : ℤ) * e (a * t) - v.2.1 * (e t : ℤ) ≠ v.2.2
    refine ⟨G, ?_⟩
    have H : ∀ᶠ N : ℕ in atTop, frequency B N < ε :=
      eventually_lt_of_limsup_lt hlim
        (isBoundedUnder_of_eventually_le (Eventually.of_forall fun N =>
          (frequency_mem_unitInterval B N).2))
    filter_upwards [H] with N hN
    refine (frequency_mono_event (Q := B) ?_ N).trans_lt hN
    intro t h v hv
    exact h _ (Finset.mem_image_of_mem _ (F.mem_attach ⟨v, hv⟩))
  · have heq : a = 1 := by omega
    subst a
    let v : RankEquation := ⟨1, 1, 0, by decide, by decide⟩
    refine ⟨{v}, Eventually.of_forall (fun N => ?_)⟩
    have h : (fun t => ∀ u ∈ ({v} : Finset RankEquation), ¬ satisfiesRankEquation e 1 u t) =
        (fun _ : ℕ => False) := by
      funext t
      apply propext
      constructor
      · intro H
        apply H v (Finset.mem_singleton_self v)
        simp [satisfiesRankEquation, v]
      · exact False.elim
    rw [h]
    simpa [frequency] using hε

/-- Outside a set of arbitrarily small upper density, the same finite
set of charts describes all cells of a fixed affine rank test. Queries
on the same output slope use the same physical slope in each chart. -/
theorem finite_rank_patch_cover {e : ℕ → ℕ} (he : StrictMono e)
    (hg : HasLinearGrowth e) (hc : ComparableRanks e)
    {r : ℕ} (f : Fin r → AffineForm) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ℕ) (P : Finset (RankPatch r)), 0 < D ∧
      (∀ p ∈ P, p.residue < D ∧ ∀ i j,
        (f i).slope = (f j).slope → (p.queries i).slope = (p.queries j).slope) ∧
      ∀ᶠ N : ℕ in atTop,
        frequency (fun t => ¬ ∃ p ∈ P, p.describes D e f t) N < ε := by
  let η : ℝ := ε / (2 * ((r : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  let A := Finset.univ.image (fun i => (f i).slope)
  let slope (i : Fin r) : A := ⟨(f i).slope, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hA (a : A) : 0 < (a : ℕ) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
    exact hi ▸ (f i).positive
  choose F hF using (fun a : A => exists_rankEquation_list hc (hA a) hη)
  let B (a : A) (t : ℕ) := ∀ v ∈ F a, ¬ satisfiesRankEquation e a v t
  choose R hR using (fun i : Fin r => rank_offset_tight he hg (f i).positive (f i).offset hη)
  let G (i : Fin r) (t : ℕ) :=
    (R i : ℤ) ≤ |(e ((f i).cell t) : ℤ) - e ((f i).slope * t)|
  let V := Finset.univ.biUnion F
  obtain ⟨D, hD, hdiv⟩ := rankEquation_common_denominator V
  let Offset (i : Fin r) := (Finset.Icc (-(R i : ℤ)) (R i : ℤ) : Finset ℤ)
  let chart (s : Fin D) (v : (a : A) → F a) (w : (i : Fin r) → Offset i) : RankPatch r :=
    ⟨s.val, fun i => (v (slope i)).val.onResidue D s.val hD
      (hdiv _ (Finset.mem_biUnion.mpr ⟨slope i, Finset.mem_univ _, (v (slope i)).property⟩))
      (w i).val⟩
  let P := (Finset.univ : Finset (Fin D × ((a : A) → F a) × ((i : Fin r) → Offset i))).image
    (fun w => chart w.1 w.2.1 w.2.2)
  refine ⟨D, P, hD, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨s, v, w⟩, _, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨s.isLt, fun i j hij => ?_⟩
    have H : slope i = slope j := Subtype.ext hij
    change D / (v (slope i)).val.denominator * (v (slope i)).val.numerator =
        D / (v (slope j)).val.denominator * (v (slope j)).val.numerator
    rw [H]
  · have hgood (t : ℕ) (hfirst : ∀ a, ¬ B a t) (hnext : ∀ i, ¬ G i t) :
        ∃ p ∈ P, p.describes D e f t := by
      have hchoose (a : A) : ∃ v : F a, satisfiesRankEquation e a v.val t := by
        by_contra H
        apply hfirst a
        intro v hv h'
        exact H ⟨⟨v, hv⟩, h'⟩
      choose v hv using hchoose
      let w (i : Fin r) : Offset i :=
        ⟨(e ((f i).cell t) : ℤ) - e ((f i).slope * t), by
          apply Finset.mem_Icc.mpr
          exact (abs_le.mp (le_of_lt (lt_of_not_ge (hnext i))))⟩
      let s : Fin D := ⟨e t % D, Nat.mod_lt _ hD⟩
      let n := e t / D
      have hanchor : e t = D * n + s.val := (Nat.div_add_mod _ _).symm
      refine ⟨chart s v w, Finset.mem_image_of_mem _ (Finset.mem_univ (s, v, w)), n, hanchor, ?_⟩
      intro i
      apply Eq.symm
      have hdv : (v (slope i)).val.denominator ∣ D :=
        hdiv _ (Finset.mem_biUnion.mpr ⟨slope i, Finset.mem_univ _, (v (slope i)).property⟩)
      refine rankEquation_onResidue_value (v (slope i)).val hD hdv (c := (w i).val) hanchor ?_
      have hh := hv (slope i)
      change ((v (slope i)).val.denominator : ℤ) * e ((f i).slope * t) -
        (v (slope i)).val.numerator * (e t : ℤ) = (v (slope i)).val.intercept at hh
      dsimp [w]
      linear_combination hh
    have hB := eventually_all.mpr hF
    have hG : ∀ᶠ N : ℕ in atTop, ∀ i, frequency (G i) N < η :=
      eventually_all.mpr (fun i => (hR i).2)
    filter_upwards [hB, hG] with N hBN hGN
    have hle := frequency_mono_event (P := fun t => ¬ ∃ p ∈ P, p.describes D e f t)
      (Q := fun t => (∃ a, B a t) ∨ (∃ i, G i t)) (fun t ht => by
        by_contra! H
        exact ht (hgood t H.1 H.2)) N
    have hcardA : A.card ≤ r := by
      calc
        _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    have hsumB : (∑ a : A, frequency (B a) N) ≤ (r : ℝ) * η := by
      calc
        _ ≤ ∑ _a : A, η := Finset.sum_le_sum (fun a _ => (hBN a).le)
        _ = (A.card : ℝ) * η := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardA) hη.le
    have hsumG : (∑ i : Fin r, frequency (G i) N) ≤ (r : ℝ) * η := by
      calc
        _ ≤ ∑ _i : Fin r, η := Finset.sum_le_sum (fun i _ => (hGN i).le)
        _ = _ := by simp [nsmul_eq_mul]
    refine hle.trans_lt ((frequency_or_le_sum _ _ N).trans_lt ?_)
    have H := add_le_add ((frequency_exists_le_sum B N).trans hsumB)
      ((frequency_exists_le_sum G N).trans hsumG)
    refine H.trans_lt ?_
    dsimp [η]
    have hden : 0 < 2 * ((r : ℝ) + 1) := by positivity
    field_simp
    linarith

end

end Agafonov.Algthermo.Order
