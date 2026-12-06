module
public import Agafonov.Algthermo.Heads.PredictableBits
public import Agafonov.Algthermo.Heads.IndependentRootTests
@[expose] public section

/-!
# Predictable retained letters on a finite source interval

The noncontact replay in *Selection-based multi-head Kamae–Weiss*
(§3.14.14) fixes the corridor and a finite source interval. It
samples only the marked pre-read letters in that interval, padding
with unused fair roots when the prescribed horizon is exhausted.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Filter
open scoped BigOperators ENNReal Classical

noncomputable section

/-- After the physical cutoff, every letter of the independent
padding stream is selected. Before the cutoff only the earlier
physical word determines the selection flag. -/
def paddedRetainedFlag (H : ℕ) (keep : List (Fin 2) → Prop) (z : ℕ → Fin 2) (i : ℕ) : Prop :=
  H ≤ i ∨ keep (prefixList z i)

/-- The sampled letters in their original physical order, including
padding after the cutoff if the physical supply is insufficient. -/
def paddedRetainedSample (H : ℕ) (keep : List (Fin 2) → Prop) (z : ℕ → Fin 2) (j : ℕ) : Fin 2 :=
  z (Nat.nth (paddedRetainedFlag H keep z) j)

private theorem paddedRetained_infinite (H : ℕ) (keep : List (Fin 2) → Prop) (z : ℕ → Fin 2) :
    Set.Infinite {i | paddedRetainedFlag H keep z i} := by
  apply (Set.infinite_range_of_injective (f := fun i : ℕ => H+i) (fun i j h => Nat.add_left_cancel h)).mono
  rintro i ⟨j,rfl⟩
  exact Or.inl (Nat.le_add_right _ _)

/-- Each fixed sampled word has the independent uniform mass even
when the pre-read marking rule depends on the whole earlier word. -/
theorem paddedRetainedSample_cylinder (H m : ℕ) (keep : List (Fin 2) → Prop) (v : ℕ → Fin 2) :
    fairRootLaw ℕ {z | ∀ j < m, paddedRetainedSample H keep z j = v j} =
      ((2 : ℝ≥0∞)⁻¹)^m := by
  let P := paddedRetainedFlag H keep
  apply predictableRoot_prefix_mass (fun n => Finset.range n) Finset.range_mono id
    (fun n => Finset.notMem_range_self) (fun t n ht => Finset.mem_range.mpr ht) P _
    (ae_of_all _ (paddedRetained_infinite H keep)) v m
  intro n x y h
  have he : prefixList x n = prefixList y n := by
    apply congrArg List.ofFn
    funext i
    exact h i.val (Finset.mem_range.mpr i.isLt)
  unfold P paddedRetainedFlag
  rw [he]

private theorem paddedRetained_count_ge (H m : ℕ) (keep : List (Fin 2) → Prop) (z : ℕ → Fin 2) :
    m ≤ retained (paddedRetainedFlag H keep z) (H+m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
      have hsel : paddedRetainedFlag H keep z (H+m) := Or.inl (Nat.le_add_right _ _)
      have hstep := retained_succ (paddedRetainedFlag H keep z) (H+m)
      rw [ite_eq_left hsel] at hstep
      change m+1 ≤ retained (paddedRetainedFlag H keep z) (H+m+1)
      rw [hstep]
      exact Nat.succ_le_succ ih

/-- To produce m sampled letters it suffices to read H+m roots. -/
theorem paddedRetained_rank_lt (H m : ℕ) (keep : List (Fin 2) → Prop) (z : ℕ → Fin 2)
    (j : Fin m) : Nat.nth (paddedRetainedFlag H keep z) j.val < H+m := by
  let P := paddedRetainedFlag H keep z
  let t := Nat.nth P j.val
  have hcnt : retained P t = j.val := (retained_eq_natCount _ _).trans
    (Nat.count_nth_of_infinite (paddedRetained_infinite H keep z) j.val)
  by_contra! h
  have hm := (retainedIntervalBound P (H+m) (t-(H+m))).1
  rw [Nat.add_sub_of_le h] at hm
  have H' := paddedRetained_count_ge H m keep z
  change m ≤ retained P (H+m) at H'
  exact (not_lt_of_ge (H'.trans (hm.trans_eq hcnt))) j.isLt

/-- The sampled vector depends only on its bounded physical and
padding roots. This is the finite horizon needed in the fiber test. -/
theorem paddedRetainedSample_congr (H m : ℕ) (keep : List (Fin 2) → Prop) (x y : ℕ → Fin 2)
    (h : ∀ i < H+m, x i = y i) (j : Fin m) :
    paddedRetainedSample H keep x j.val = paddedRetainedSample H keep y j.val := by
  let P := paddedRetainedFlag H keep x
  let Q := paddedRetainedFlag H keep y
  let t := Nat.nth P j.val
  have ht : t < H+m := paddedRetained_rank_lt H m keep x j
  have he (i : ℕ) (hi : i ≤ t) : P i ↔ Q i := by
    have hh : prefixList x i = prefixList y i := by
      apply congrArg List.ofFn
      funext k
      exact h k.val (k.isLt.trans_le hi |>.trans ht)
    unfold P Q paddedRetainedFlag
    rw [hh]
  have hp : P t := Nat.nth_mem_of_infinite (paddedRetained_infinite H keep x) j.val
  have hq : Q t := (he _ le_rfl).mp hp
  have hc : retained P t = retained Q t := by
    unfold retained
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (fun hi => he i hi.le)
  have hpcount : retained P t = j.val := (retained_eq_natCount _ _).trans
    (Nat.count_nth_of_infinite (paddedRetained_infinite H keep x) j.val)
  have hqcount : retained Q t = j.val := hc.symm.trans hpcount
  have htime : Nat.nth Q j.val = t := by
    rw [← hqcount,retained_eq_natCount]
    exact Nat.nth_count hq
  unfold paddedRetainedSample
  change x t = y (Nat.nth Q j.val)
  rw [htime]
  exact h t ht

/-- Every test on a finite vector of predictably sampled letters
has the same mass as the test on an ordinary fair vector. -/
theorem paddedRetainedSample_test (H m : ℕ) (keep : List (Fin 2) → Prop)
    (test : (Fin m → Fin 2) → Prop) :
    fairRootLaw ℕ {z | test (fun j : Fin m => paddedRetainedSample H keep z j.val)} =
      rootTestFraction test := by
  let S (z : ℕ → Fin 2) (j : Fin m) := paddedRetainedSample H keep z j.val
  let C (v : Fin m → Fin 2) : Set (ℕ → Fin 2) := {z | S z = v}
  let W := (Finset.univ : Finset (Fin m → Fin 2)).filter test
  have hm (v : Fin m → Fin 2) : fairRootLaw ℕ (C v) = ((2 : ℝ≥0∞)⁻¹)^m := by
    let pad (i : ℕ) := if hi : i < m then v ⟨i,hi⟩ else 0
    have he : C v = {z | ∀ j < m, paddedRetainedSample H keep z j = pad j} := by
      ext z
      simp only [C,Set.mem_ofPred_eq,funext_iff,S]
      constructor
      · intro hz j hj
        simpa only [pad,dite_eq_left hj] using hz ⟨j,hj⟩
      · intro hz j
        simpa only [pad,dite_eq_left j.isLt] using hz j.val j.isLt
    rw [he]
    exact paddedRetainedSample_cylinder H m keep pad
  have hmeas (v : Fin m → Fin 2) : MeasurableSet (C v) := by
    apply measurableSet_of_finite_root_read (Finset.range (H+m))
    intro x y h
    have he : S x = S y := funext (fun j => paddedRetainedSample_congr H m keep x y
      (fun i hi => h i (Finset.mem_range.mpr hi)) j)
    simp only [C,Set.mem_ofPred_eq,he]
  have hd : (W : Set (Fin m → Fin 2)).PairwiseDisjoint C := by
    intro u _ v _ hne
    exact Set.disjoint_left.mpr (fun z hu hv => hne (hu.symm.trans hv))
  have hE : {z | test (S z)} = ⋃ v ∈ W, C v := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,W,Finset.mem_filter,Finset.mem_univ,true_and,C]
    exact ⟨fun h => ⟨S z,h,rfl⟩,fun ⟨v,hv,he⟩ => he.symm ▸ hv⟩
  change fairRootLaw ℕ {z | test (S z)} = _
  rw [hE,measure_biUnion_finset hd (fun v _ => hmeas v)]
  simp only [hm,Finset.sum_const,nsmul_eq_mul,rootTestFraction,W]

/-- Extend a finite root vector by a constant letter beyond its
horizon. The padded sample uses no such extended coordinate. -/
def paddedRetainedInput {N : ℕ} (v : Fin N → Fin 2) (i : ℕ) : Fin 2 :=
  if hi : i < N then v ⟨i,hi⟩ else 0

/-- The fair fraction of a test after the finite padded extraction
is the fair fraction of that test on independent sampled letters. -/
theorem paddedRetainedSample_finite_test (H m : ℕ) (keep : List (Fin 2) → Prop)
    (test : (Fin m → Fin 2) → Prop) :
    rootTestFraction (fun v : Fin (H+m) → Fin 2 =>
      test (fun j : Fin m => paddedRetainedSample H keep (paddedRetainedInput v) j.val)) =
      rootTestFraction test := by
  let T (v : Fin (H+m) → Fin 2) :=
    test (fun j : Fin m => paddedRetainedSample H keep (paddedRetainedInput v) j.val)
  let a (j : Fin (H+m)) := j.val
  have h := fairRoot_finiteEvent_test (∅ : Finset ℕ) Set.univ
    (fun _ _ _ => Iff.rfl) a (fun i j h => Fin.ext h) (fun j => Finset.notMem_empty (a j)) T
  simp only [Set.univ_inter,measure_univ,one_mul] at h
  rw [show rootTestFraction (fun v : Fin (H+m) → Fin 2 =>
      test (fun j : Fin m => paddedRetainedSample H keep (paddedRetainedInput v) j.val)) =
      rootTestFraction T from rfl,← show fairRootLaw ℕ {z | T (fun j => z (a j))} = rootTestFraction T from h]
  have he : {z : ℕ → Fin 2 | T (fun j => z (a j))} =
      {z | test (fun j : Fin m => paddedRetainedSample H keep z j.val)} := by
    ext z
    change test (fun j : Fin m => paddedRetainedSample H keep
      (paddedRetainedInput (fun j : Fin (H+m) => z j.val)) j.val) ↔ _
    have hword : (fun j : Fin m => paddedRetainedSample H keep
        (paddedRetainedInput (fun j : Fin (H+m) => z j.val)) j.val) =
        fun j => paddedRetainedSample H keep z j.val := by
      funext j
      apply paddedRetainedSample_congr H m keep
      intro i hi
      simp only [paddedRetainedInput,dite_eq_left hi]
    rw [hword,Set.mem_ofPred_eq]
  rw [he,paddedRetainedSample_test]

/-- A fresh target vector remains independent of a padded, predictably
sampled source vector. The test may use both in an arbitrary manner. -/
theorem paddedRetainedSample_joint_test (H m n : ℕ) (keep : List (Fin 2) → Prop)
    (test : (Fin n → Fin 2) → (Fin m → Fin 2) → Prop) :
    rootTestFraction (fun v : Fin (n+(H+m)) → Fin 2 =>
      test (fun i => v (i.castAdd (H+m)))
        (fun j => paddedRetainedSample H keep
          (paddedRetainedInput (fun i => v (i.natAdd n))) j.val)) =
    rootTestFraction (fun v : Fin (n+m) → Fin 2 =>
      test (fun i => v (i.castAdd m)) (fun j => v (j.natAdd n))) := by
  rw [rootTestFraction_split (fun u v => test u
    (fun j => paddedRetainedSample H keep (paddedRetainedInput v) j.val)),rootTestFraction_split test]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  exact paddedRetainedSample_finite_test H m keep (test u)

end
end Agafonov.Algthermo.Heads
