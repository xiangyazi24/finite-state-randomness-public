module
public import Agafonov.Algthermo.Heads.BlindFlankLaw
public import Agafonov.Algthermo.Heads.BernoulliLowerTail
@[expose] public section

/-!
# Supply of guarded source centers in the virtual target

For the physical stage of the restricted blind separator (§2.2),
first run the target from idle with untouched fair bits. Different
guard slots use disjoint seven-letter words. Given the virtual target,
the guard centers use disjoint four-letter flank sets in the source.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private def blindGuardWord (i : Fin 7) : Fin 2 := if i.val = 6 then 1 else 0

private theorem blindGuardWord_iff (v : ℕ → Fin 2) (j : ℕ) :
    (fun i : Fin 7 => v (16*j+i.val)) = blindGuardWord ↔ blindSlotGuard v 0 j := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · have H := congrFun h (⟨i,by omega⟩ : Fin 7)
      simpa only [Nat.zero_add,blindGuardWord,ite_eq_right (by omega : i ≠ 6)] using H
    · simpa [blindGuardWord] using congrFun h (6 : Fin 7)
  · rintro ⟨h₀,h₁⟩
    funext i
    by_cases hi : i.val = 6
    · simpa only [blindGuardWord,hi,ite_true,Nat.zero_add] using h₁
    · simpa only [blindGuardWord,ite_eq_right hi,Nat.zero_add] using h₀ i.val (by have := i.isLt; omega)

private theorem blindGuardWord_mass :
    fairRootLaw (Fin 7) {v | v = blindGuardWord} = (1/128 : ℝ≥0∞) := by
  have h := fairRoot_injective_mass (id : Fin 7 → Fin 7) blindGuardWord Function.injective_id
  rw [Fintype.card_fin] at h
  have he : {v | v = blindGuardWord} = {v | ∀ i, v i = blindGuardWord i} :=
    Set.ext (fun _ => ⟨congrFun,funext⟩)
  rw [he]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹)^7 := h
    _ = _ := by rw [← ENNReal.inv_pow,one_div]; norm_num

/-- The guarded slots of a virtual fair target form an independent
row with success probability one over 128. -/
theorem blindVirtualGuard_product (m : ℕ) (w : Fin m → Bool) :
    fairRootLaw ℕ {v | (fun j : Fin m => decide (blindSlotGuard v 0 j.val)) = w} =
      ∏ j, if w j then (1/128 : ℝ≥0∞) else 127/128 := by
  let address (j : Fin m) (i : Fin 7) := 16*j.val+i.val
  let test (_ : Fin m) (u : Fin 7 → Fin 2) := decide (u = blindGuardWord)
  have hinj : Function.Injective (fun p : (j : Fin m) × Fin 7 => address p.1 p.2) := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    change 16*i.val+j.val = 16*u.val+v.val at h
    have hi : i = u := Fin.ext (by have := j.isLt; have := v.isLt; omega)
    subst u
    have hj : j = v := Fin.ext (by omega)
    subst v
    rfl
  have htest (v : ℕ → Fin 2) (j : Fin m) :
      decide (blindSlotGuard v 0 j.val) = test j (fun i => v (address j i)) := by
    simp only [test,address,blindGuardWord_iff]
  simp_rw [htest]
  rw [fairRoot_window_test_product (fun _ => 7) address hinj test w]
  apply Finset.prod_congr rfl
  intro j _
  cases hj : w j
  · have he : {v : Fin 7 → Fin 2 | test j v = false} = {v | v = blindGuardWord}ᶜ := by
      ext v
      simp [test]
    rw [ite_eq_right Bool.false_ne_true,he]
    change fairRootLaw (Fin 7) ({blindGuardWord}ᶜ) = _
    have hm : fairRootLaw (Fin 7) {blindGuardWord} = (1/128 : ℝ≥0∞) := blindGuardWord_mass
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),measure_univ,hm]
    have h₁ : (1/128 : ℝ≥0∞) = ENNReal.ofReal (1/128) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [h₁,← ENNReal.ofReal_one,← ENNReal.ofReal_sub,
      show (1 : ℝ)-1/128 = 127/128 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]; norm_num
  · simpa only [hj,test,ite_true,decide_eq_true_eq] using blindGuardWord_mass

/-- Number of guarded slots of the virtual continuation. -/
def blindVirtualGuards (v : ℕ → Fin 2) (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => blindSlotGuard v 0 j.val)

/-- The virtual target has at least half the expected guard count
outside an exponentially small event. -/
theorem blindVirtualGuard_lower_tail (m : ℕ) :
    fairRootLaw ℕ {v | ((blindVirtualGuards v m).card : ℝ) < (m : ℝ)/256} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(m : ℝ))) := by
  let Y (v : ℕ → Fin 2) (j : Fin m) := decide (blindSlotGuard v 0 j.val)
  have hm (w : Fin m → Bool) :
      fairRootLaw ℕ {v | Y v = w} =
        ENNReal.ofReal (∏ j : Fin m, if w j then (1/128 : ℝ) else 1-1/128) := by
    rw [blindVirtualGuard_product m w,ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro j _
      cases w j <;> norm_num [ENNReal.ofReal_div_of_pos]
    · intro j _
      cases w j <;> norm_num
  have H := bernoulli_half_lower_tail (fairRootLaw ℕ) Y (1/128) (by norm_num) (by norm_num) hm
  simpa only [bandHitCount,Y,decide_eq_true_eq,blindVirtualGuards,
    show ∀ x : ℝ, 1/128*x/2 = x/256 by intro x; ring,
    show (1-Real.log 2)*(1/128)/2 = (1-Real.log 2)/256 by ring] using H

/-- Local source address at a guard in the virtual target. The two
initial source cells leave room for the left flank. -/
def blindVirtualCenter (v : ℕ → Fin 2) (j : ℕ) : ℕ :=
  2+blindSlotSource v 0 j

/-- The retained raw slots in a fixed virtual continuation. -/
def blindVirtualRetained (v x : ℕ → Fin 2) (m : ℕ) : Finset (Fin m) :=
  (blindVirtualGuards v m).filter (fun j => blindFlankQualified x (blindVirtualCenter v j.val) = true)

/-- For every virtual target, the relative loss from four-flank
qualification has the independent lower tail in the guard count. -/
theorem blindVirtualFlank_lower_tail (v : ℕ → Fin 2) (m : ℕ) :
    fairRootLaw ℕ {x | ((blindVirtualRetained v x m).card : ℝ) < ((blindVirtualGuards v m).card : ℝ)/32} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)/32)*((blindVirtualGuards v m).card : ℝ))) := by
  let S := blindVirtualGuards v m
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let c (i : Fin S.card) := blindVirtualCenter v (e i).val.val
  let Y (x : ℕ → Fin 2) (i : Fin S.card) := blindFlankQualified x (c i)
  have hc (i : Fin S.card) : 2 ≤ c i := by unfold c blindVirtualCenter; omega
  have hg (i : Fin S.card) : blindSlotGuard v 0 (e i).val.val :=
    (Finset.mem_filter.mp (e i).property).2
  have hspace (i j : Fin S.card) (h : i ≠ j) : c i+5 ≤ c j ∨ c j+5 ≤ c i := by
    rcases lt_trichotomy (e i).val.val (e j).val.val with hi | hi | hi
    · exact Or.inl (Nat.add_le_add_left (blindSlotSource_separated v 0 _ _ hi (hg j)) 2)
    · exact (h (e.injective (Subtype.ext (Fin.ext hi)))).elim
    · exact Or.inr (Nat.add_le_add_left (blindSlotSource_separated v 0 _ _ hi (hg i)) 2)
  have hm (w : Fin S.card → Bool) :
      fairRootLaw ℕ {x | Y x = w} =
        ENNReal.ofReal (∏ j : Fin S.card, if w j then (1/16 : ℝ) else 1-1/16) := by
    rw [blindFlank_product c hc hspace w,ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro j _
      cases w j <;> norm_num [ENNReal.ofReal_div_of_pos]
    · intro j _
      cases w j <;> norm_num
  have hcount (x : ℕ → Fin 2) : bandHitCount (Y x) = (blindVirtualRetained v x m).card := by
    unfold bandHitCount blindVirtualRetained
    apply Finset.card_bij (fun i _ => (e i).val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).property,(Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact e.injective (Subtype.ext he)
    · intro j hj
      obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hj
      refine ⟨e.symm ⟨j,hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · simpa only [Y,c,Equiv.apply_symm_apply] using ht
      · simp only [Equiv.apply_symm_apply]
  have H := bernoulli_half_lower_tail (fairRootLaw ℕ) Y (1/16) (by norm_num) (by norm_num) hm
  simpa only [hcount,S,show ∀ x : ℝ, 1/16*x/2 = x/32 by intro x; ring,
    show (1-Real.log 2)*(1/16)/2 = (1-Real.log 2)/32 by ring] using H

end
end Agafonov.Algthermo.Heads
