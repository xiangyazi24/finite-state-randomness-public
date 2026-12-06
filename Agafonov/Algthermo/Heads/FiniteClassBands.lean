module
public import Agafonov.Algthermo.Heads.FiniteClassPhysicalAtoms
public import Agafonov.Algthermo.Heads.FairRootFiber
@[expose] public section

/-!
# Conditional occupation bands in a finite closed class

The erased blind-chain argument (§2.3) reuses the fixed-time
atom bound after arbitrary earlier leader prefixes. Shifting
both the state and cumulative weight leaves the bound uniform.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Function MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

/-- The additive weight read up to a physical cutoff. -/
def finiteClassPrefixWeight {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    {C : Finset Q} (hC : ClosedLetterClass step C) (s : C) (z : ℕ → Fin 2) (n : ℕ) : ℤ :=
  rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val) (fun _ => 0) s (prefixList z n)

/-- A physical prefix weight splits at the earlier physical
cutoff with the corresponding reached state. -/
theorem finiteClassPrefixWeight_add {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    {C : Finset Q} (hC : ClosedLetterClass step C) (s : C) (z : ℕ → Fin 2) (n m : ℕ) :
    let t := (prefixList z n).foldl (finiteClassStep step hC) s
    finiteClassPrefixWeight step wt hC s z (n+m) =
      finiteClassPrefixWeight step wt hC s z n+
        finiteClassPrefixWeight step wt hC t (fun i => z (n+i)) m := by
  intro t
  unfold finiteClassPrefixWeight
  rw [prefix_add,rejoiningPathWeight_append]

/-- The probability of an integer band is at most its width times
the uniform point bound. -/
theorem finiteClassPrefixBand_bound {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    (C : Finset Q) (hC : ClosedLetterClass step C)
    (hbad : ¬ ∃ d : ℝ, ∃ V : Q → ℝ, ∀ q ∈ C, ∀ a, (wt q a : ℝ) = d+V (step q a)-V q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : C) (m w : ℕ) (y : ℤ),
      fairRootLaw ℕ {z | y ≤ finiteClassPrefixWeight step wt hC s z m ∧
        finiteClassPrefixWeight step wt hC s z m < y+w} ≤
        (w : ℝ≥0∞)*ENNReal.ofReal (B/Real.sqrt ((m : ℝ)+1)) := by
  obtain ⟨B,hB,hA⟩ := finiteClassPhysical_atom_of_no_potential step wt C hC hbad
  refine ⟨B,hB,?_⟩
  intro s m w y
  let E (i : Fin w) := {z | finiteClassPrefixWeight step wt hC s z m = y+i.val}
  have hsub : {z | y ≤ finiteClassPrefixWeight step wt hC s z m ∧
      finiteClassPrefixWeight step wt hC s z m < y+w} ⊆ ⋃ i, E i := by
    rintro z ⟨h₁,h₂⟩
    let p := finiteClassPrefixWeight step wt hC s z m
    have hp : 0 ≤ p-y := sub_nonneg.mpr h₁
    have hi : Int.toNat (p-y) < w := by
      have hc := Int.toNat_of_nonneg hp
      change p < y+w at h₂
      omega
    exact Set.mem_iUnion.mpr ⟨⟨Int.toNat (p-y),hi⟩,by
      change p = y+(Int.toNat (p-y) : ℤ)
      rw [Int.toNat_of_nonneg hp]
      omega⟩
  calc
    _ ≤ ∑ i, fairRootLaw ℕ (E i) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin w, ENNReal.ofReal (B/Real.sqrt ((m : ℝ)+1)) :=
      Finset.sum_le_sum (fun i _ => hA s m (y+i.val))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- A prefix-dependent event may precede the finite band experiment.
The cutoff state and the accumulated weight are fixed on each
prefix cylinder, and the bound is uniform over those values. -/
theorem finiteClassPrefixBand_inter_le {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    {C : Finset Q} (hC : ClosedLetterClass step C) (s : C)
    (n m w : ℕ) (y : ℤ) (κ : ℝ≥0∞)
    (hband : ∀ (t : C) (b : ℤ), fairRootLaw ℕ {z |
      b ≤ finiteClassPrefixWeight step wt hC t z m ∧ finiteClassPrefixWeight step wt hC t z m < b+w} ≤ κ)
    (P : Set (ℕ → Fin 2))
    (hP : ∀ x z : ℕ → Fin 2, (∀ i : Fin n, x i.val = z i.val) → (x ∈ P ↔ z ∈ P)) :
    fairRootLaw ℕ (P ∩ {z | y ≤ finiteClassPrefixWeight step wt hC s z (n+m) ∧
      finiteClassPrefixWeight step wt hC s z (n+m) < y+w}) ≤ fairRootLaw ℕ P*κ := by
  let μ := fairRootLaw ℕ
  let E (v : Fin n → Fin 2) : Set (ℕ → Fin 2) := P ∩ {z | ∀ i : Fin n, z i.val = v i}
  let A := {z | y ≤ finiteClassPrefixWeight step wt hC s z (n+m) ∧
    finiteClassPrefixWeight step wt hC s z (n+m) < y+w}
  have hfinite (v : Fin n → Fin 2) (x z : ℕ → Fin 2)
      (h : ∀ i ∈ Finset.range n, x i = z i) : x ∈ E v ↔ z ∈ E v := by
    have he (i : Fin n) := h i.val (Finset.mem_range.mpr i.isLt)
    exact and_congr (hP x z he) (by simp only [he,Set.mem_ofPred_eq])
  have hinj (b : ℕ) (l : ℕ) : Function.Injective (fun j : Fin l => b+j.val) :=
    fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  have hrow (v : Fin n → Fin 2) : μ (E v ∩ A) ≤ μ (E v)*κ := by
    let t := (List.ofFn v).foldl (finiteClassStep step hC) s
    let b := y-rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val) (fun _ => 0)
      s (List.ofFn v)
    let test (u : Fin m → Fin 2) : Prop :=
      let W := rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val)
        (fun _ => 0) t (List.ofFn u)
      b ≤ W ∧ W < b+w
    have hview (z : ℕ → Fin 2) (hz : z ∈ E v) : prefixList z n = List.ofFn v :=
      congrArg List.ofFn (funext hz.2)
    have he : E v ∩ A = E v ∩ {z | test (fun i => z (n+i.val))} := by
      ext z
      simp only [Set.mem_inter_iff]
      apply and_congr_right
      intro hz
      have H := finiteClassPrefixWeight_add step wt hC s z n m
      simp only [hview z hz] at H
      have hU : finiteClassPrefixWeight step wt hC s z n =
          rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val) (fun _ => 0)
            s (List.ofFn v) := by rw [finiteClassPrefixWeight,hview z hz]
      change (y ≤ finiteClassPrefixWeight step wt hC s z (n+m) ∧
        finiteClassPrefixWeight step wt hC s z (n+m) < y+w) ↔ _
      rw [H,hU]
      unfold test finiteClassPrefixWeight
      dsimp only [b,t,prefixList,Set.mem_ofPred_eq]
      omega
    have htest : μ {z | test (fun i => z i.val)} ≤ κ := by
      change μ {z | b ≤ finiteClassPrefixWeight step wt hC t z m ∧
        finiteClassPrefixWeight step wt hC t z m < b+w} ≤ κ
      exact hband t b
    have htest' : μ {z | test (fun i => z i.val)} = rootTestFraction test := by
      have H := fairRoot_finiteEvent_test (∅ : Finset ℕ) Set.univ
        (fun _ _ _ => Iff.rfl) (fun i : Fin m => i.val)
        (fun _ _ h => Fin.ext h) (fun i => Finset.notMem_empty i.val) test
      simpa only [Set.univ_inter,measure_univ,one_mul,rootTestFraction] using H
    rw [he,show μ (E v ∩ {z | test (fun i => z (n+i.val))}) = μ (E v)*rootTestFraction test from
      fairRoot_finiteEvent_test (Finset.range n) (E v) (hfinite v) (fun i => n+i.val)
        (hinj n m) (fun i h => by have := Finset.mem_range.mp h; omega) test]
    rw [htest'] at htest
    exact mul_le_mul_right htest _
  have hcover : P ∩ A ⊆ ⋃ v, E v ∩ A := fun z hz =>
    Set.mem_iUnion.mpr ⟨fun i => z i.val,⟨hz.1,fun _ => rfl⟩,hz.2⟩
  have hd : ((Finset.univ : Finset (Fin n → Fin 2)) : Set (Fin n → Fin 2)).PairwiseDisjoint E := by
    intro u _ v _ h
    exact Set.disjoint_left.mpr (fun x hu hv => h (funext (fun i => (hu.2 i).symm.trans (hv.2 i))))
  have hsum : (∑ v, μ (E v)) ≤ μ P := by
    rw [← measure_biUnion_finset hd (fun v _ =>
      measurableSet_of_finite_root_read (Finset.range n) (E v) (hfinite v))]
    apply measure_mono
    intro x hx
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_,he⟩ := Set.mem_iUnion.mp hv
    exact he.1
  calc
    _ ≤ ∑ v, μ (E v ∩ A) := (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ v, μ (E v)*κ := Finset.sum_le_sum (fun v _ => hrow v)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_left hsum _

end
end Agafonov.Algthermo.Heads
