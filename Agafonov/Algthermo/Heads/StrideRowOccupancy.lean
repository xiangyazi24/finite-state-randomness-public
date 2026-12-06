module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Adding the stride rows of an interval

The lag occupation estimates in the adaptive three-head separation
(§5) and *Selection-based multi-head Kamae–Weiss* (§3.9) use
independent or adapted estimates at fixed stride. The first
element of each residue is charged once, and the linear terms
sum over the disjoint later elements.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

/-- The sum of linear bounds on stride rows gives a linear count
bound on the interval, with one additive charge per residue. -/
theorem strideRowOccupancy_le (hit : ℕ → Prop) (a L d : ℕ) (hd : 0 < d)
    (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hrow : ∀ r < d, r < L →
      (((Finset.range ((L-1-r)/d)).filter (fun j => hit (a+r+(j+1)*d))).card : ℝ) ≤
        p*((((L-1-r)/d : ℕ) : ℝ))+t) :
    ((((Finset.Ico a (a+L)).filter hit).card : ℕ) : ℝ) ≤ p*L+d*(t+1) := by
  let m (r : Fin d) := (L-1-r.val)/d
  let I (r : Fin d) := (Finset.range (m r)).image (fun j => a+r.val+(j+1)*d)
  let H (r : Fin d) := (I r).filter hit
  let Z := (Finset.range d).image (fun r => a+r)
  have hlt (r : Fin d) (j : ℕ) (hj : j < m r) : a+r.val+(j+1)*d < a+L := by
    have hj' : j+1 ≤ m r := hj
    have hm := (Nat.mul_le_mul_right d hj').trans (Nat.div_mul_le_self (L-1-r.val) d)
    have hpos : 0 < (j+1)*d := Nat.mul_pos (Nat.succ_pos _) hd
    omega
  have hi (r : Fin d) : Function.Injective (fun j : ℕ => a+r.val+(j+1)*d) := by
    apply StrictMono.injective
    intro i j h
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h) hd) _
  have hcard (r : Fin d) : (I r).card = m r := by
    rw [show I r = _ from rfl,Finset.card_image_of_injective _ (hi r),Finset.card_range]
  have hrem (r : Fin d) (j : ℕ) : (a+r.val+(j+1)*d-a)%d = r.val := by
    rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mod]
    simp [Nat.mod_eq_of_lt r.isLt]
  have hdis : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint I := by
    intro r _ s _ hrs
    apply Finset.disjoint_left.mpr
    intro x hxr hxs
    obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp hxr
    obtain ⟨j,_,hj'⟩ := Finset.mem_image.mp hxs
    have he := congrArg (fun n => (n-a)%d) (hi'.trans hj'.symm)
    rw [hrem,hrem] at he
    exact hrs (Fin.ext he)
  have hsub : Finset.univ.biUnion I ⊆ Finset.Ico a (a+L) := by
    intro x hx
    obtain ⟨r,_,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ico.mpr ⟨by omega,hlt r j (Finset.mem_range.mp hj)⟩
  have hmsum : (∑ r : Fin d, m r) ≤ L := by
    calc
      _ = (Finset.univ.biUnion I).card := by rw [Finset.card_biUnion hdis]; simp only [hcard]
      _ ≤ (Finset.Ico a (a+L)).card := Finset.card_le_card hsub
      _ = _ := by simp
  have hcount (r : Fin d) : ((H r).card : ℝ) ≤ p*(m r : ℝ)+t := by
    by_cases hr : r.val < L
    · have he : H r = ((Finset.range (m r)).filter (fun j => hit (a+r.val+(j+1)*d))).image
          (fun j => a+r.val+(j+1)*d) := by
        ext x
        simp only [H,I,Finset.mem_filter,Finset.mem_image]
        constructor
        · rintro ⟨⟨j,hj,rfl⟩,hx⟩
          exact ⟨j,⟨hj,hx⟩,rfl⟩
        · rintro ⟨j,⟨hj,hx⟩,rfl⟩
          exact ⟨⟨j,hj,rfl⟩,hx⟩
      rw [he,Finset.card_image_of_injective _ (hi r)]
      exact hrow r.val r.isLt hr
    · have hm : m r = 0 := by unfold m; rw [show L-1-r.val = 0 by omega,Nat.zero_div]
      simpa only [H,I,hm,Finset.range_zero,Finset.image_empty,Finset.filter_empty,Finset.card_empty,
        Nat.cast_zero,mul_zero,zero_add] using ht
  have hcover : (Finset.Ico a (a+L)).filter hit ⊆ Z ∪ Finset.univ.biUnion H := by
    intro x hx
    obtain ⟨hxI,hxHit⟩ := Finset.mem_filter.mp hx
    obtain ⟨hax,hxL⟩ := Finset.mem_Ico.mp hxI
    let q := (x-a)/d
    let r : Fin d := ⟨(x-a)%d,Nat.mod_lt _ hd⟩
    have he : x = a+r.val+q*d := by
      have h := Nat.mod_add_div (x-a) d
      change r.val+d*q = x-a at h
      rw [Nat.mul_comm d q] at h
      omega
    by_cases hq : q = 0
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨r.val,Finset.mem_range.mpr r.isLt,by rw [he,hq,zero_mul,Nat.add_zero]⟩
    · have hqm : q ≤ m r := by
        change q ≤ (L-1-r.val)/d
        have hmul : q*d+r.val ≤ L-1 := by omega
        exact (Nat.le_div_iff_mul_le hd).2 (Nat.le_sub_of_add_le hmul)
      have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      have hj : q-1 < m r := (Nat.sub_lt hqpos (by decide)).trans_le hqm
      have he' : a+r.val+(q-1+1)*d = x := by rw [Nat.sub_add_cancel hqpos,← he]
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨q-1,Finset.mem_range.mpr hj,he'⟩,hxHit⟩⟩
  have hZ : Z.card ≤ d := Finset.card_image_le.trans_eq (Finset.card_range _)
  have htotal : ((Finset.Ico a (a+L)).filter hit).card ≤ d+∑ r, (H r).card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hZ Finset.card_biUnion_le))
  calc
    _ ≤ (d : ℝ)+∑ r : Fin d, ((H r).card : ℝ) := by
      rw [← Nat.cast_sum,← Nat.cast_add]
      exact Nat.cast_le.mpr htotal
    _ ≤ (d : ℝ)+∑ r : Fin d, (p*(m r : ℝ)+t) :=
      add_le_add le_rfl (Finset.sum_le_sum (fun r _ => hcount r))
    _ = (d : ℝ)+p*(∑ r : Fin d, (m r : ℝ))+(d : ℝ)*t := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left
        (show (∑ r : Fin d, (m r : ℝ)) ≤ (L : ℝ) by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hmsum) hp
      linarith

end
end Agafonov.Algthermo.Heads
