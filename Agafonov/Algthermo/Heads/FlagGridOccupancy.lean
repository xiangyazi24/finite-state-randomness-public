module
public import Agafonov.Algthermo.Heads.BackwardFlagLag
public import Agafonov.Algthermo.Heads.FairWindowIndependence
public import Agafonov.Algthermo.Heads.FlagCountTail
public import Agafonov.Algthermo.Heads.FlagResidueOccupancy
@[expose] public section

/-!
# Occupation of lag bands on a fixed grid

In the flag-and-copy proof of *Selection-based multi-head Kamae–Weiss*
(§3.7.2), backwards flag windows at deterministic block starts split
into independent residue rows. Counting on the block grid keeps
the bound proportional to the number of sampled blocks.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem grid_displacement {M : ℕ → ℕ} (hM : StrictMono M) (i d : ℕ) :
    M i+d ≤ M (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hM (Nat.lt_succ_self (i+d))
    change M (i+d) < M (i+(d+1)) at h
    omega

private theorem reversed_windows_injective {M : ℕ → ℕ} (hM : StrictMono M)
    (a L H : ℕ) (hmin : H ≤ M a) (r : Fin H) :
    Function.Injective (fun (u : ↥(residueIndices a L H r) × Fin H) => M u.1.val-1-u.2.val) := by
  have hsep (i j : ↥(residueIndices a L H r)) (h : i.val < j.val) : H ≤ j.val-i.val := by
    have hi := (Finset.mem_filter.mp i.property).2
    have hj := (Finset.mem_filter.mp j.property).2
    change i.val%H = r.val at hi
    change j.val%H = r.val at hj
    have hi' := Nat.mod_add_div i.val H
    have hj' := Nat.mod_add_div j.val H
    rw [hi] at hi'
    rw [hj] at hj'
    have hq : i.val/H < j.val/H := by
      by_contra! hq
      have he := Nat.mul_le_mul_left H hq
      omega
    have he := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at he
    omega
  have hstart (i : ↥(residueIndices a L H r)) : H ≤ M i.val :=
    hmin.trans (hM.monotone (Finset.mem_Ico.mp (Finset.mem_filter.mp i.property).1).1)
  have hordered (i j : ↥(residueIndices a L H r)) (h : i.val < j.val) (u v : Fin H) :
      M i.val-1-u.val < M j.val-1-v.val := by
    have hdist := grid_displacement hM i.val (j.val-i.val)
    rw [Nat.add_sub_of_le h.le] at hdist
    have hs := hsep i j h
    have hv := v.isLt
    have hi := hstart i
    omega
  intro u v huv
  have he : u.1.val = v.1.val := by
    rcases lt_trichotomy u.1.val v.1.val with h | h | h
    · exact ((hordered u.1 v.1 h u.2 v.2).ne huv).elim
    · exact h
    · exact ((hordered v.1 u.1 h v.2 u.2).ne huv.symm).elim
  have hcast := hstart u.1
  have he' : M u.1.val = M v.1.val := congrArg M he
  change M u.1.val-1-u.2.val = M v.1.val-1-v.2.val at huv
  have hu := u.2.isLt
  have hv := v.2.isLt
  exact Prod.ext (Subtype.ext he) (Fin.ext (by omega))

private def localFlagBand (κ H z w : ℕ) (u : Fin H → Fin 2) : Prop :=
  ∃ t : Fin H, z ≤ 2*(t.val+1) ∧ 2*(t.val+1) < z+w ∧
    u t = 1 ∧ retained (fun i => ∃ hi : i < H, u ⟨i,hi⟩ = 1) t.val = κ-1

private theorem retained_localFlagBand (f : ℕ → Fin 2) (M H n : ℕ) (hn : n ≤ H) :
    retained (fun i => ∃ _ : i < H, reversedFlags f M i = 1) n =
      retained (fun i => reversedFlags f M i = 1) n := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [retained_succ, retained_succ, ih (by omega)]
    have he : (∃ _ : n < H, reversedFlags f M n = 1) ↔ reversedFlags f M n = 1 :=
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨by omega,h⟩⟩
    by_cases h : reversedFlags f M n = 1
    · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun hh => h (he.mp hh))]

private theorem localFlagBand_iff (f : ℕ → Fin 2) (M κ H z w : ℕ) :
    localFlagBand κ H z w (fun t => reversedFlags f M t.val) ↔
      backwardFlagBand f M κ H z w := by
  constructor
  · rintro ⟨t,hz,hw,hf,hcnt⟩
    rw [retained_localFlagBand f M H t.val t.isLt.le] at hcnt
    exact ⟨t.val,t.isLt,hz,hw,hf,hcnt⟩
  · rintro ⟨t,ht,hz,hw,hf,hcnt⟩
    rw [← retained_localFlagBand f M H t ht.le] at hcnt
    exact ⟨⟨t,ht⟩,hz,hw,hf,hcnt⟩

private theorem finiteBoolean_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b : Ω → Bool) (hb : Measurable b) (v : Bool) :
    μ {x | b x = v} =
      ENNReal.ofReal (if v then (μ {x | b x = true}).toReal
        else 1-(μ {x | b x = true}).toReal) := by
  cases v
  · have he : {x | b x = false} = {x | b x = true}ᶜ := by
      ext x
      change (b x = false) ↔ ¬b x = true
      cases b x <;> decide
    have hm : MeasurableSet {x | b x = true} := hb (measurableSet_singleton true)
    have hn : μ {x | b x = true} ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simp only [Bool.false_eq_true,ite_false]
    rw [he, measure_compl hm (measure_ne_top μ _), measure_univ,
      ← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le hn ENNReal.one_ne_top,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
  · exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

/-- For a deterministic strictly increasing grid, the number of lag
band hits has a linear bound with a residue-row error and an exponential
tail. The bound is uniform in the deterministic grid and band. -/
theorem flagGrid_lag_tail {I : Type*} [DecidableEq I]
    (addr : ℕ → I) (ha : Function.Injective addr) (M : ℕ → ℕ) (hM : StrictMono M)
    (a L H κ z w : ℕ) (hH : 0 < H) (hmin : H ≤ M a) (hκ : 0 < κ) (t : ℝ) :
    let q := (w : ℝ)/Real.sqrt (κ : ℝ)
    let hit (x : I → Fin 2) (j : ℕ) := backwardFlagBand (fun i => x (addr i)) (M j) κ H z w
    fairRootLaw I {x | 2*q*(L : ℝ)+(H : ℝ)*t <
      (((Finset.Ico a (a+L)).filter (hit x)).card : ℝ)} ≤
        (H : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  intro q hit
  apply lagOccupancy_of_residue_bounds _ hit a L H hH (2*q) t
  intro r
  let S := residueIndices a L H r
  let n := S.card
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u (i : Fin n) (j : Fin H) := addr (M (e i).val-1-j.val)
  let test (_ : Fin n) (y : Fin H → Fin 2) := decide (localFlagBand κ H z w y)
  let m := (fairRootLaw (Fin H)) {y | decide (localFlagBand κ H z w y) = true}
  let Y (x : I → Fin 2) (i : Fin n) := test i (fun j => x (u i j))
  have hbelow (i : Fin n) : H ≤ M (e i).val :=
    hmin.trans (hM.monotone (Finset.mem_Ico.mp (Finset.mem_filter.mp (e i).property).1).1)
  have hu : Function.Injective (fun p : (i : Fin n) × Fin H => u p.1 p.2) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have h := reversed_windows_injective hM a L H hmin r (a₁ := (e i,j)) (a₂ := (e i',j'))
      (show M (e i).val-1-j.val = M (e i').val-1-j'.val from ha h)
    have hi : i = i' := e.injective (congrArg Prod.fst h)
    have hj : j = j' := congrArg Prod.snd h
    subst i'
    subst j'
    rfl
  have hY (x : I → Fin 2) (i : Fin n) : Y x i = true ↔ hit x (e i).val := by
    simp only [Y,test,decide_eq_true_eq,hit,u]
    exact localFlagBand_iff (fun j => x (addr j)) (M (e i).val) κ H z w
  have hm_le : m ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hm (i : Fin n) : m = fairRootLaw I {x | hit x (e i).val} := by
    let f (x : I → Fin 2) (j : Fin H) := x (u i j)
    have hmi : Measurable f := Measurable.of_eval (fun j => measurable_pi_apply (u i j))
    have hmap : (fairRootLaw I).map f = fairRootLaw (Fin H) := by
      unfold fairRootLaw f
      apply Measure.map_infinitePi_infinitePi_of_inj
      intro j j' h
      apply Fin.ext
      have h' := ha h
      have h0 := hbelow i
      have h1 := j.isLt
      have h2 := j'.isLt
      omega
    change fairRootLaw (Fin H) {y | decide (localFlagBand κ H z w y) = true} = _
    rw [← hmap, Measure.map_apply hmi MeasurableSet.of_discrete]
    exact congrArg _ (Set.ext (fun x => hY x i))
  have hq (i : Fin n) : m.toReal ≤ q := by
    rw [hm i]
    have Hbound := backwardFlagBand_mass_le addr ha (M (e i).val) κ H z w (hbelow i) hκ
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top Hbound).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hrow (v : Fin n → Bool) : fairRootLaw I {x | Y x = v} =
      ENNReal.ofReal (∏ i, if v i then m.toReal else 1-m.toReal) := by
    rw [fairRoot_window_test_product (fun _ => H) u hu test v]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl (fun i _ => finiteBoolean_measure _ (test i)
        (measurable_of_countable _) (v i))
    · intro i _
      split
      · positivity
      · have h := ENNReal.toReal_mono ENNReal.one_ne_top hm_le
        simpa only [sub_nonneg,ENNReal.toReal_one] using h
  have hcount (x : I → Fin 2) : bandHitCount (Y x) = (S.filter (hit x)).card := by
    unfold bandHitCount
    apply Finset.card_bij (fun i _ => (e i).val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).property,(hY x i).1 (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact e.injective (Subtype.ext he)
    · intro v hv
      obtain ⟨hvS,hvx⟩ := Finset.mem_filter.mp hv
      let i := e.symm ⟨v,hvS⟩
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hY x i).2 ?_⟩,?_⟩
      · simpa [i] using hvx
      · simp [i]
  have h := bandHitCount_mass_le (fairRootLaw I) Y (fun _ => m.toReal) q t
    (fun _ => ENNReal.toReal_nonneg)
    (fun _ => by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top hm_le) hq hrow
  simpa only [hcount,n,S] using h

end
end Agafonov.Algthermo.Heads
