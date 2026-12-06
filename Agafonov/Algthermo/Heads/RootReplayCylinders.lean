module
public import Agafonov.Algthermo.Heads.FairRootPredictable
public import Mathlib.Data.Fin.VecNotation
@[expose] public section

/-!
# Extension of a finite root replay cylinder

For a fixed flag environment in the adaptive three-head separation
(§7), each tape cell is either fixed or an additive translate of one
data root. An old read view and a finite leader prefix determine a
finite cylinder. Extending in a new data root halves its mass.
-/

namespace Agafonov.Algthermo.Heads

open Function MeasureTheory
open scoped BigOperators ENNReal Classical

/-- A cell in a fixed environment has a constant part and may query a root. -/
def addressedCell {I : Type*} (address : ℕ → Option I) (offset : ℕ → Fin 2)
    (z : I → Fin 2) (i : ℕ) : Fin 2 :=
  (address i).elim (offset i) (fun a => z a+offset i)

/-- A leader cell queries a fresh root if that root occurs at no earlier
leader cell in the block and at no position in the old read view. -/
def freshReplayCell {I : Type*} (address : ℕ → Option I) (old : Finset ℕ) (N n : ℕ) : Prop :=
  ∃ a, address (N+n) = some a ∧
    (∀ i ∈ old, address i ≠ some a) ∧ ∀ i < n, address (N+i) ≠ some a

/-- A prescribed old view followed by a prescribed part of the leader word. -/
def rootReplayCylinder {I : Type*} (address : ℕ → Option I) (offset : ℕ → Fin 2)
    (old : Finset ℕ) (v : old → Fin 2) (N : ℕ) {n : ℕ} (w : Fin n → Fin 2) :
    Set (I → Fin 2) :=
  {z | (∀ i : old, addressedCell address offset z i.val = v i) ∧
    ∀ i : Fin n, addressedCell address offset z (N+i.val) = w i}

private theorem addressedCell_measurable {I : Type*} (address : ℕ → Option I) (offset : ℕ → Fin 2)
    (i : ℕ) : Measurable (fun z : I → Fin 2 => addressedCell address offset z i) := by
  unfold addressedCell
  cases address i with
  | none => exact measurable_const
  | some a => exact (measurable_of_finite (fun b : Fin 2 => b+offset i)).comp (measurable_pi_apply a)

/-- Fixed views and short words give measurable root events. -/
theorem rootReplayCylinder_measurable {I : Type*} (address : ℕ → Option I) (offset : ℕ → Fin 2)
    (old : Finset ℕ) (v : old → Fin 2) (N : ℕ) {n : ℕ} (w : Fin n → Fin 2) :
    MeasurableSet (rootReplayCylinder address offset old v N w) := by
  have hm (j : ℕ) (a : Fin 2) : MeasurableSet {z : I → Fin 2 | addressedCell address offset z j = a} :=
    addressedCell_measurable address offset j (measurableSet_singleton a)
  have he : rootReplayCylinder address offset old v N w =
      (⋂ i : old, {z | addressedCell address offset z i.val = v i}) ∩
        (⋂ i : Fin n, {z | addressedCell address offset z (N+i.val) = w i}) := by
    ext z
    simp only [rootReplayCylinder,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  exact (MeasurableSet.iInter (fun i : old => hm i.val (v i))).inter
    (MeasurableSet.iInter (fun i : Fin n => hm (N+i.val) (w i)))

private theorem rootReplayCylinder_snoc {I : Type*} (address : ℕ → Option I) (offset : ℕ → Fin 2)
    (old : Finset ℕ) (v : old → Fin 2) (N : ℕ) {n : ℕ} (w : Fin n → Fin 2) (b : Fin 2) :
    rootReplayCylinder address offset old v N (Fin.snoc w b) =
      rootReplayCylinder address offset old v N w ∩ {z | addressedCell address offset z (N+n) = b} := by
  ext z
  constructor
  · rintro ⟨hv,hw⟩
    exact ⟨⟨hv,fun i => by simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hw i.castSucc⟩,
      by simpa only [Fin.val_last,Fin.snoc_last,Set.mem_ofPred_eq] using hw (Fin.last n)⟩
  · rintro ⟨⟨hv,hw⟩,hb⟩
    refine ⟨hv,fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,Fin.snoc_last,Set.mem_ofPred_eq] using hb
    · simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hw j

/-- A new data root splits a local replay cylinder into two equal masses. -/
theorem rootReplayCylinder_fresh {I : Type*} [DecidableEq I]
    (address : ℕ → Option I) (offset : ℕ → Fin 2)
    (old : Finset ℕ) (v : old → Fin 2) (N : ℕ) {n : ℕ} (w : Fin n → Fin 2)
    (b : Fin 2) (h : freshReplayCell address old N n) :
     fairRootLaw I (rootReplayCylinder address offset old v N (Fin.snoc w b)) =
      fairRootLaw I (rootReplayCylinder address offset old v N w)*(2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨a,ha,hold,hprefix⟩ := h
  let positions := old ∪ (Finset.range n).image (fun j => N+j)
  let S := positions.biUnion (fun i => (address i).elim ∅ fun r => {r})
  have hS (r : I) : r ∈ S ↔ ∃ i ∈ positions, address i = some r := by
    rw [Finset.mem_biUnion]
    refine exists_congr (fun i => and_congr_right (fun _ => ?_))
    cases address i <;> simp [eq_comm]
  have haf : a ∉ S := by
    intro hmem
    obtain ⟨i,hi,he⟩ := (hS a).mp hmem
    rcases Finset.mem_union.mp hi with h | h
    · exact hold i h he
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact hprefix j (Finset.mem_range.mp hj) he
  have hl (x y : I → Fin 2) (heq : ∀ i ∈ S, x i = y i) (i : ℕ) (hi : i ∈ positions) :
      addressedCell address offset x i = addressedCell address offset y i := by
    unfold addressedCell
    cases ht : address i with
    | none => rfl
    | some r => exact congrArg (fun b => b+offset i) (heq r ((hS r).mpr ⟨i,hi,ht⟩))
  have hP (x y : I → Fin 2) (heq : ∀ i ∈ S, x i = y i) :
      x ∈ rootReplayCylinder address offset old v N w ↔ y ∈ rootReplayCylinder address offset old v N w := by
    exact and_congr (forall_congr' (fun i => by rw [hl x y heq i.val (Finset.mem_union_left _ i.property)]))
      (forall_congr' (fun i => by rw [hl x y heq (N+i.val)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt)))]))
  rw [rootReplayCylinder_snoc]
  have hb : {z | addressedCell address offset z (N+n) = b} = {z | z a = b-offset (N+n)} := by
    ext z
    simp only [Set.mem_ofPred_eq,addressedCell,ha,Option.elim_some]
    exact (eq_sub_iff_add_eq).symm
  rw [hb,fairRoot_finiteEvent_letter S _ hP a haf]

/-- The next-letter cylinders always partition their parent. -/
theorem rootReplayCylinder_extension_sum {I : Type*} (address : ℕ → Option I) (offset : ℕ → Fin 2)
    (old : Finset ℕ) (v : old → Fin 2) (N : ℕ) {n : ℕ} (w : Fin n → Fin 2) :
    (∑ b : Fin 2, fairRootLaw I (rootReplayCylinder address offset old v N (Fin.snoc w b))) =
      fairRootLaw I (rootReplayCylinder address offset old v N w) := by
  let C (b : Fin 2) := rootReplayCylinder address offset old v N (Fin.snoc w b)
  have hu : (⋃ b, C b) = rootReplayCylinder address offset old v N w := by
    ext z
    simp only [C,rootReplayCylinder_snoc,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩
  have hd : Pairwise (Disjoint on C) := by
    intro a b h
    simp only [C,rootReplayCylinder_snoc]
    exact Set.disjoint_left.mpr (fun _ h₁ h₂ => h (h₁.2.symm.trans h₂.2))
  change (∑ b : Fin 2, fairRootLaw I (C b)) = _
  calc
    _ = ∑' b : Fin 2, fairRootLaw I (C b) := (tsum_fintype _).symm
    _ = fairRootLaw I (⋃ b, C b) :=
      (measure_iUnion hd (fun b => rootReplayCylinder_measurable address offset old v N (Fin.snoc w b))).symm
    _ = _ := congrArg (fairRootLaw I) hu

end Agafonov.Algthermo.Heads
