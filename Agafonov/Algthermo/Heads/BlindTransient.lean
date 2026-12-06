module
public import Agafonov.Algthermo.Heads.BlindClassEntrance
public import Agafonov.Algthermo.Heads.FiniteUniformLaw
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Agafonov.Algthermo.Heads.FairWindowIndependence
@[expose] public section

/-!
# Geometric transient bound for erased blind movements

In the restricted blind separator (§2.3), the same nonempty
leader word sends every bounded erased record to a closed class.
Disjoint fair trials of that word give a geometric transient bound
at deterministic physical cutoffs for every entrance record.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

private theorem blindDrift_fold_bounded (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (hs : s.1.length ≤ k) (w : List (Fin 2)) :
    (w.foldl (blindDriftStep k F) s).1.length ≤ k := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (by simp [blindDriftStep])

private theorem blindDrift_fold_closed (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (C : Finset BlindDriftState) (hC : ClosedLetterClass (blindDriftStep k F) C)
    (s : BlindDriftState) (hs : s ∈ C) (w : List (Fin 2)) :
    w.foldl (blindDriftStep k F) s ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (hC.2.1 s hs a)

/-- Under fair leader bits, the probability that a bounded
erased record remains transient after `m` common-word trials
is bounded geometrically, uniformly over the starting record. -/
theorem blindDrift_transient_tail (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    ∃ L : ℕ, 0 < L ∧ ∀ (s : BlindDriftState), s.1.length ≤ k → ∀ m : ℕ,
      fairRootLaw ℕ {x | ¬ ∃ C : Finset BlindDriftState,
        ClosedLetterClass (blindDriftStep k F) C ∧
        (prefixList x (m*L)).foldl (blindDriftStep k F) s ∈ C} ≤
        (1-((2 : ℝ≥0∞)⁻¹)^L)^m := by
  obtain ⟨W,hW,hw⟩ := blindDrift_closed_word k F
  let L := W.length
  have hL : 0 < L := List.length_pos_iff.mpr hW
  refine ⟨L,hL,?_⟩
  intro s hs m
  let D (i : Fin m) (j : Fin L) := i.val*L+j.val
  let test (_ : Fin m) (v : Fin L → Fin 2) := decide (List.ofFn v ≠ W)
  have hD : Function.Injective (fun p : (i : Fin m) × Fin L => D p.1 p.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change i.val*L+a.val = j.val*L+b.val at h
    have ha := a.isLt
    have hb := b.isLt
    have he : i = j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hij|hij|hij
      · have H := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hij)
        rw [Nat.succ_mul] at H
        omega
      · exact hij
      · have H := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hij)
        rw [Nat.succ_mul] at H
        omega
    subst j
    exact congrArg (fun v : Fin L => (⟨i,v⟩ : (i : Fin m) × Fin L)) (Fin.ext (by omega))
  have hsub : {x | ¬ ∃ C : Finset BlindDriftState,
      ClosedLetterClass (blindDriftStep k F) C ∧
      (prefixList x (m*L)).foldl (blindDriftStep k F) s ∈ C} ⊆
      {x | (fun i => test i (fun j => x (D i j))) = fun _ => true} := by
    intro x hx
    funext i
    change decide (List.ofFn (fun j : Fin L => x (D i j)) ≠ W) = true
    rw [decide_eq_true_eq]
    intro hi
    let N := i.val*L
    let u := prefixList x N
    let z := u.foldl (blindDriftStep k F) s
    let v := prefixList (fun j => x (N+L+j)) (m*L-(N+L))
    have hc : N+L ≤ m*L := by
      rw [show N+L = (i.val+1)*L by unfold N; rw [Nat.succ_mul]]
      exact Nat.mul_le_mul_right L i.isLt
    have hp : prefixList x (N+L) = u++W := by
      rw [prefix_add]
      exact congrArg (fun a => u++a) hi
    have hfull : prefixList x (m*L) = (u++W)++v := by
      have he := prefix_add x (N+L) (m*L-(N+L))
      rw [Nat.add_sub_of_le hc,hp] at he
      exact he
    obtain ⟨C,hC,henter⟩ := hw z (blindDrift_fold_bounded k F s hs u)
    apply hx
    refine ⟨C,hC,?_⟩
    rw [hfull,List.foldl_append,List.foldl_append]
    exact blindDrift_fold_closed k F C hC _ henter v
  apply (measure_mono hsub).trans
  rw [fairRoot_window_test_product (fun _ : Fin m => L) D hD test]
  have hfail (i : Fin m) : fairRootLaw (Fin L) {v | test i v = true} = 1-((2 : ℝ≥0∞)⁻¹)^L := by
    let w : Fin L → Fin 2 := fun j => W[j.val]
    have hword : List.ofFn w = W := List.ofFn_getElem
    have hset : {v | test i v = true} = ({w} : Set (Fin L → Fin 2))ᶜ := by
      ext v
      change decide (List.ofFn v ≠ W) = true ↔ v ≠ w
      rw [decide_eq_true_eq,← hword]
      exact not_congr List.ofFn_inj
    rw [hset,measure_compl (measurableSet_singleton _) (measure_ne_top _ _),measure_univ]
    congr 1
    have he : ({w} : Set (Fin L → Fin 2)) = {v | ∀ i : Fin L, v i = w i} := by
      ext x
      exact ⟨fun h => congrFun (Set.mem_singleton_iff.mp h),fun h => Set.mem_singleton_iff.mpr (funext h)⟩
    rw [he]
    simpa only [Fintype.card_fin,id] using fairRoot_injective_mass id w Function.injective_id
  simp only [hfail,Finset.prod_const,Finset.card_univ,Fintype.card_fin,le_rfl]

end
end Agafonov.Algthermo.Heads
