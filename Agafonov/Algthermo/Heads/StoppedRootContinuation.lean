module
public import Agafonov.Algthermo.Heads.CausalRootCylinders
public import Agafonov.Algthermo.Heads.FairRootPredictable
@[expose] public section

/-!
# Fresh continuation at a causal stopping prefix

For the exit and lag estimates in *Selection-based multi-head
Kamae–Weiss* (§3.9.2–3), the number of discarded roots consumed
at the cut may be random. At each stopped physical word its offset
is fixed. Summing over disjoint stopped cylinders preserves the
fair continuation without a factor for the number of offsets.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead Function
open scoped BigOperators ENNReal Classical

private def paddedWord (w : List (Fin 2)) (i : ℕ) : Fin 2 :=
  if hi : i < w.length then w[i] else 0

private theorem paddedWord_prefix (w : List (Fin 2)) : prefixList (paddedWord w) w.length = w := by
  apply List.ext_getElem (prefix_length _ _)
  intro i _ hi
  simp [prefixList,paddedWord]

/-- A finite test on unread roots factors out of a fixed causal cylinder. -/
theorem causalRootCylinder_test_mass {I : Type*} [DecidableEq I] (read : List (Fin 2) → I)
    (w : List (Fin 2)) {d : ℕ} (a : Fin d → I) (ha : Function.Injective a)
    (hfresh : ∀ t < w.length, ∀ j, read (w.take t) ≠ a j)
    (accept : (Fin d → Fin 2) → Prop) :
    fairRootLaw I {z | freshQueryWord read z w.length = w ∧ accept (fun i => z (a i))} =
      fairRootLaw I {z | freshQueryWord read z w.length = w} *
        (((Finset.univ : Finset (Fin d → Fin 2)).filter accept).card * ((2 : ℝ≥0∞)⁻¹)^d) := by
  let x := paddedWord w
  let P : Set (I → Fin 2) := {z | freshQueryWord read z w.length = w}
  let B := (Finset.univ : Finset (Fin d → Fin 2)).filter accept
  let Q (u : Fin d → Fin 2) := {z : I → Fin 2 | freshQueryWord read z w.length = w ∧
    (∀ i, z (a i) = u i)}
  have ht (n : ℕ) (hn : n ≤ w.length) : prefixList x n = w.take n := by
    have hw := paddedWord_prefix w
    rw [← hw]
    have h := prefix_add x n (w.length-n)
    rw [Nat.add_sub_of_le hn] at h
    change prefixList x n = (prefixList x w.length).take n
    rw [h,List.take_left' (prefix_length _ _)]
  have hmass (u : Fin d → Fin 2) : fairRootLaw I (Q u) = fairRootLaw I P * ((2 : ℝ≥0∞)⁻¹)^d := by
    have h := causalRootCylinder_fresh_mass read x w.length a u ha
      (fun t ht' j => by rw [ht t ht'.le]; exact hfresh t ht' j)
    simpa only [Q,P,paddedWord_prefix,Fintype.card_fin,x] using h
  have hP : MeasurableSet P := by
    have he : P = ⋂ j : Fin w.length, {z | z (read (prefixList x j.val)) = x j.val} := by
      ext z
      change freshQueryWord read z w.length = w ↔ _
      simp only [Set.mem_iInter,Set.mem_ofPred_eq]
      have H := Iff.of_eq (congrArg (fun S : Set (I → Fin 2) => z ∈ S)
        (causalRootCylinder_eq read x w.length))
      simpa only [x,paddedWord_prefix,Set.mem_ofPred_eq] using H
    rw [he]
    exact MeasurableSet.iInter (fun i => by
      change MeasurableSet ((fun z : I → Fin 2 => z (read (prefixList x i.val))) ⁻¹' {x i.val})
      exact (measurable_pi_apply _ : Measurable (fun z : I → Fin 2 => z (read (prefixList x i.val))))
        (measurableSet_singleton _))
  have hQ (u : Fin d → Fin 2) : MeasurableSet (Q u) := by
    have he : {z : I → Fin 2 | ∀ i : Fin d, z (a i) = u i} = ⋂ i : Fin d, {z | z (a i) = u i} := by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    have hu : MeasurableSet {z : I → Fin 2 | ∀ i : Fin d, z (a i) = u i} := by
      rw [he]
      exact MeasurableSet.iInter (fun i => by
        change MeasurableSet ((fun z : I → Fin 2 => z (a i)) ⁻¹' {u i})
        exact (measurable_pi_apply _ : Measurable (fun z : I → Fin 2 => z (a i)))
          (measurableSet_singleton _))
    exact hP.inter hu
  have hdisj : (B : Set (Fin d → Fin 2)).PairwiseDisjoint Q := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr (fun z hu hv => huv (funext (fun i => (hu.2 i).symm.trans (hv.2 i))))
  have hE : {z : I → Fin 2 | freshQueryWord read z w.length = w ∧ accept (fun i => z (a i))} =
      ⋃ u ∈ B, Q u := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,Q,B,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨_,h₂,h₁,fun _ => rfl⟩
    · rintro ⟨u,hu,h₁,h₂⟩
      exact ⟨h₁,(funext h₂).symm ▸ hu⟩
  rw [hE,measure_biUnion_finset hdisj (fun u _ => hQ u)]
  simp only [hmass,Finset.sum_const,nsmul_eq_mul]
  ac_rfl

/-- The stopped continuation law sums over the disjoint stopped
physical words, with the ordinary uniform mass at each stopping row. -/
theorem causalStopped_test_mass {I : Type*} [DecidableEq I] (read : List (Fin 2) → I)
    (stop : List (Fin 2) → Prop)
    (hstop : ∀ u v r, stop u → stop v → v = u++r → u = v)
    (d : List (Fin 2) → ℕ) (a : (u : List (Fin 2)) → Fin (d u) → I)
    (ha : ∀ u, Function.Injective (a u))
    (hfresh : ∀ u, stop u → ∀ t < u.length, ∀ i, read (u.take t) ≠ a u i)
    (test : (u : List (Fin 2)) → (Fin (d u) → Fin 2) → Prop) :
    fairRootLaw I {z | ∃ u, stop u ∧ freshQueryWord read z u.length = u ∧
      test u (fun i => z (a u i))} =
      ∑' u : {u // stop u}, fairRootLaw I {z | freshQueryWord read z u.val.length = u.val} *
        (((Finset.univ : Finset (Fin (d u.val) → Fin 2)).filter (test u.val)).card *
          ((2 : ℝ≥0∞)⁻¹)^(d u.val)) := by
  let E (u : {u // stop u}) : Set (I → Fin 2) := {z | freshQueryWord read z u.val.length = u.val ∧
    test u.val (fun i => z (a u.val i))}
  have hdisj : Pairwise (Disjoint on E) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro z hu hv
    have hu' := (freshQueryTape_word read z u.val.length).trans hu.1
    have hv' := (freshQueryTape_word read z v.val.length).trans hv.1
    have hp (w' w : {u // stop u}) (hw' : prefixList (freshQueryTape read z) w'.val.length = w'.val)
        (hw : prefixList (freshQueryTape read z) w.val.length = w.val) (hle : w'.val.length ≤ w.val.length) : w' = w := by
      have H := prefix_add (freshQueryTape read z) w'.val.length (w.val.length-w'.val.length)
      rw [Nat.add_sub_of_le hle,hw,hw'] at H
      exact Subtype.ext (hstop _ _ _ w'.property w.property H)
    rcases le_total u.val.length v.val.length with h | h
    · exact huv (hp u v hu' hv' h)
    · exact huv (hp v u hv' hu' h).symm
  have hmeas (u : {u // stop u}) : MeasurableSet (E u) := by
    let x := paddedWord u.val
    have H := causalRootCylinder_eq read x u.val.length
    rw [paddedWord_prefix] at H
    let Q := (Finset.univ.image (fun i : Fin u.val.length => read (prefixList x i.val))) ∪
      (Finset.univ.image (a u.val))
    apply measurableSet_of_finite_root_read Q
    intro z z' hz
    have hz₁ (i : Fin u.val.length) : z (read (prefixList x i.val)) = z' (read (prefixList x i.val)) :=
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hz₂ : (fun i => z (a u.val i)) = (fun i => z' (a u.val i)) := funext (fun i =>
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    simp only [E,Set.mem_ofPred_eq]
    have he (z₀ : I → Fin 2) : freshQueryWord read z₀ u.val.length = u.val ↔
        ∀ j : Fin u.val.length, z₀ (read (prefixList x j.val)) = x j.val :=
      Iff.of_eq (congrArg (fun S : Set (I → Fin 2) => z₀ ∈ S) H)
    rw [he z,he z',hz₂]
    simp only [hz₁]
  have he : {z : I → Fin 2 | ∃ u, stop u ∧ freshQueryWord read z u.length = u ∧
      test u (fun i => z (a u i))} = ⋃ u, E u := by
    ext z
    simp only [E,Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
    constructor
    · rintro ⟨u,hu,h₁,h₂⟩
      exact ⟨u,hu,h₁,h₂⟩
    · rintro ⟨u,hu,h₁,h₂⟩
      exact ⟨u,hu,h₁,h₂⟩
  rw [he,measure_iUnion hdisj hmeas]
  congr 1
  funext u
  exact causalRootCylinder_test_mass read u.val (a u.val) (ha u.val)
    (hfresh u.val u.property) (test u.val)

end Agafonov.Algthermo.Heads
