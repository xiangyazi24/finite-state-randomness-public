module
public import Agafonov.Algthermo.Order.MultiplicativeMoments
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section

/-!
# A unique root in maximal-slope blocks

For the block kernel of item 7, Proposition B, factorial-spaced candidate
offsets let each smaller slope rule out at most one candidate.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo
open scoped BigOperators

private theorem reduced_slope_dvd {s t : ℕ} (hs : 0 < s) {z : ℤ}
    (h : (s : ℤ) ∣ z * (t : ℤ)) :
    ((s / s.gcd t : ℕ) : ℤ) ∣ z := by
  let g := s.gcd t
  let a := s / g
  let b := t / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hs
  have ha : a * g = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  have hb : b * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right s t)
  have ha' : (a : ℤ) * g = s := by exact_mod_cast ha
  have hb' : (b : ℤ) * g = t := by exact_mod_cast hb
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hab : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa only [Int.gcd, Int.natAbs_natCast, a, b, g] using
      Nat.gcd_div_gcd_div_gcd_of_pos_left (m := t) hs
  obtain ⟨k, hk⟩ := h
  have he : z * (b : ℤ) = a * k := by
    apply mul_right_cancel₀ hg'
    rw [← ha', ← hb'] at hk
    linear_combination hk
  exact Int.dvd_of_dvd_mul_left_of_gcd_one ⟨k, he⟩ hab

private theorem reduced_slope_gt_one {s t : ℕ} (ht : 0 < t) (hst : t < s) :
    1 < s / s.gcd t := by
  have hs : 0 < s := ht.trans hst
  have hp := Nat.div_gcd_pos_of_pos_left t hs
  by_contra! H
  have he : s / s.gcd t = 1 := by omega
  have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  rw [he, one_mul] at hmul
  have hh := Nat.gcd_le_right s ht
  omega

private theorem factorial_candidates_disjoint (K : ℕ) (C : ℕ) (hC : C = K.factorial)
    (A : ℤ) (d : ℕ) (hd : 1 < d) :
    ((Finset.univ : Finset (Fin K)).filter (fun m =>
      (d : ℤ) ∣ (C : ℤ) * (A + (m.val : ℤ)) + 1)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro m hm n hn
  have hm' := (Finset.mem_filter.mp hm).2
  have hn' := (Finset.mem_filter.mp hn).2
  have hg : Int.gcd (d : ℤ) (C : ℤ) = 1 := by
    let g := Int.gcd (d : ℤ) (C : ℤ)
    have hg₁ : (g : ℤ) ∣ d := Int.gcd_dvd_left _ _
    have hg₂ : (g : ℤ) ∣ C := Int.gcd_dvd_right _ _
    have hg₃ := hg₁.trans hm'
    have hh := dvd_sub hg₃ (dvd_mul_of_dvd_left hg₂ (A + (m.val : ℤ)))
    rw [add_sub_cancel_left] at hh
    exact_mod_cast (Int.eq_one_of_dvd_one (Int.natCast_nonneg g) hh)
  have hlarge : K < d := by
    by_contra! H
    have hCdiv := Nat.dvd_factorial (by omega : 0 < d) H
    rw [← hC] at hCdiv
    have hCdiv' : (d : ℤ) ∣ C := by exact_mod_cast hCdiv
    have H' := dvd_sub hm' (dvd_mul_of_dvd_left hCdiv' (A + (m.val : ℤ)))
    rw [add_sub_cancel_left] at H'
    have he := Int.eq_one_of_dvd_one (Int.natCast_nonneg d) H'
    omega
  have hdiff : (d : ℤ) ∣ ((m.val : ℤ) - n.val) * (C : ℤ) := by
    have he : (C : ℤ) * (A + (m.val : ℤ)) + 1 - ((C : ℤ) * (A + (n.val : ℤ)) + 1) =
        ((m.val : ℤ) - n.val) * (C : ℤ) := by ring
    exact he ▸ dvd_sub hm' hn'
  have hdiv := Int.dvd_of_dvd_mul_left_of_gcd_one hdiff hg
  have hAbs : d ∣ ((m.val : ℤ) - n.val).natAbs := Int.ofNat_dvd_left.mp hdiv
  apply Fin.ext
  by_contra! he
  have hpos : 0 < ((m.val : ℤ) - n.val).natAbs := by omega
  have hle := Nat.le_of_dvd hpos hAbs
  have hmK := m.isLt
  have hnK := n.isLt
  omega

/-- Length of a block with enough candidate roots for an order bound. -/
def kernelBlockLength (h : ℕ) : ℕ :=
  (2 * h) * (2 * h).factorial

/-- The multiplicative witness uses a positive block length at positive order. -/
theorem kernelBlockLength_pos {h : ℕ} (hh : 0 < h) : 0 < kernelBlockLength h := by
  unfold kernelBlockLength
  exact Nat.mul_pos (by omega) (Nat.factorial_pos _)

/-- The affine forms contributing to a block-product test. -/
def blockAffineForm {I : Type*} {Q : ℕ} (hQ : 0 < Q) (f : I → AffineForm)
    (i : I × Fin Q) : AffineForm :=
  ⟨Q * (f i.1).slope, Nat.mul_pos hQ (f i.1).positive,
    (Q : ℤ) * (f i.1).offset + i.2.val⟩

/-- Among the expanded block forms of an admissible test, one form has a
rational root distinct from that of every other form. -/
theorem exists_unique_block_root {I : Type*} [Fintype I] [Nonempty I]
    {h : ℕ} (hh : 0 < h) (f : I → AffineForm) (hf : Function.Injective f)
    (hs : (Finset.univ.image (fun i => (f i).slope)).card ≤ h) :
    let f' := blockAffineForm (kernelBlockLength_pos hh) f
    ∃ i, ∀ j, (f' j).offset * ((f' i).slope : ℤ) =
      (f' i).offset * ((f' j).slope : ℤ) → j = i := by
  classical
  dsimp only
  let K := 2 * h
  let C := K.factorial
  let Q := K * C
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hC : 2 ≤ C := by
    simpa [C] using Nat.factorial_le hK
  have hQ : 0 < Q := kernelBlockLength_pos hh
  let D := (Finset.univ : Finset I).image (fun i => (f i).slope)
  have hD : D.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let s := D.max' hD
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (D.max'_mem hD)
  have hmax (a : I) : (f a).slope ≤ s :=
    Finset.le_max' D (f a).slope (Finset.mem_image_of_mem (fun i => (f i).slope) (Finset.mem_univ a))
  let bad (t : ℕ) : Finset (Fin K) :=
    Finset.univ.filter (fun m => ((s / s.gcd t : ℕ) : ℤ) ∣
      (C : ℤ) * ((K : ℤ) * (f i).offset + (m.val : ℤ)) + 1)
  let U := (D.erase s).biUnion bad
  have hcard (t : ℕ) (ht : t ∈ D.erase s) : (bad t).card ≤ 1 := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ht).2
    have htpos : 0 < t := ha ▸ (f a).positive
    have htlt : t < s := lt_of_le_of_ne (ha ▸ hmax a) (Finset.mem_erase.mp ht).1
    exact factorial_candidates_disjoint K C rfl _ _ (reduced_slope_gt_one htpos htlt)
  have hU : U.card < (Finset.univ : Finset (Fin K)).card := by
    have hc : U.card ≤ D.card := by
      calc
        _ ≤ ∑ t ∈ D.erase s, (bad t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ D.erase s, 1 := Finset.sum_le_sum hcard
        _ ≤ D.card := by simpa using Finset.card_le_card (Finset.erase_subset s D)
    simp only [Finset.card_univ, Fintype.card_fin]
    have H : U.card ≤ h := hc.trans hs
    dsimp [K]
    omega
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  let j₀ := 1 + m.val * C
  have hj₀ : j₀ < Q := by
    have hle : (m.val + 1) * C ≤ Q := Nat.mul_le_mul_right C m.isLt
    rw [Nat.add_mul, one_mul] at hle
    dsimp [j₀]
    omega
  let j : Fin Q := ⟨j₀, hj₀⟩
  refine ⟨(i, j), ?_⟩
  rintro ⟨i', j'⟩ H
  let z : ℤ := (Q : ℤ) * (f i).offset + j.val
  let z' : ℤ := (Q : ℤ) * (f i').offset + j'.val
  have hQz : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  have H' : z' * (s : ℤ) = z * ((f i').slope : ℤ) := by
    apply mul_left_cancel₀ hQz
    change z' * ((Q * (f i).slope : ℕ) : ℤ) =
      z * ((Q * (f i').slope : ℕ) : ℤ) at H
    rw [hi] at H
    push_cast at H
    linear_combination H
  have his : (f i').slope = s := by
    by_contra hs'
    have hdiv := reduced_slope_dvd (hi ▸ (f i).positive) ⟨z', by rw [← H']; ring⟩
    have hval : z = (C : ℤ) * ((K : ℤ) * (f i).offset + (m.val : ℤ)) + 1 := by
      dsimp [z, j, j₀, Q]
      ring
    rw [hval] at hdiv
    have hmem : (f i').slope ∈ D.erase s :=
      Finset.mem_erase.mpr ⟨hs', Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact hm (Finset.mem_biUnion.mpr
      ⟨_, hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv⟩⟩)
  have hsz : (s : ℤ) ≠ 0 := by
      have hpos : 0 < s := by simpa only [s, ← hi] using (f i).positive
      exact_mod_cast hpos.ne'
  have hz : z' = z := mul_right_cancel₀ hsz (by simpa only [his] using H')
  have hmod (c : ℤ) (a : Fin Q) :
      ((Q : ℤ) * c + a.val) % (Q : ℤ) = a.val := by
    rw [Int.add_emod, Int.mul_emod, Int.emod_self, zero_mul, Int.zero_emod, zero_add,
      Int.emod_emod]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast a.isLt)
  have hj : j' = j := by
    apply Fin.ext
    have Hg := congrArg (fun n : ℤ => n % (Q : ℤ)) hz
    change ((Q : ℤ) * (f i').offset + j'.val) % (Q : ℤ) =
      ((Q : ℤ) * (f i).offset + j.val) % (Q : ℤ) at Hg
    have He : (j'.val : ℤ) = (j.val : ℤ) :=
      (hmod (f i').offset j').symm.trans (Hg.trans (hmod (f i).offset j))
    exact_mod_cast He
  have hoff : (f i').offset = (f i).offset := by
    apply mul_left_cancel₀ hQz
    change (Q : ℤ) * (f i').offset + j'.val = (Q : ℤ) * (f i).offset + j.val at hz
    rw [hj] at hz
    exact add_right_cancel hz
  exact Prod.ext (hf (forms_eq_of_coordinates _ _ (his.trans hi.symm) hoff)) hj

end Agafonov.Algthermo.Order
