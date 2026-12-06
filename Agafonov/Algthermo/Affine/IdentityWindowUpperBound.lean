module
public import Agafonov.Algthermo.Affine.IdentityWindowUpper
@[expose] public section

/-!
# Summing the finite identity-window upper estimate

Proposition B0 follows by grouping interior slots by their physical
residue. Conditioning additionally on the residue can decrease entropy.
The omitted slots are charged to the alphabet entropy bound.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo
open scoped BigOperators

private theorem sampleConditionalBitSum_sum_residues_le {A C : Type*} (x : ℕ → A)
    (c : ℕ → C) (N : ℕ) {a : ℕ} (ha : 0 < a) :
    (∑ r ∈ Finset.range a, sampleConditionalBitSum ((Finset.Icc 1 N).filter fun t => t % a = r) x c) ≤
      sampleConditionalBitSum (Finset.Icc 1 N) x c := by
  let S := Finset.Icc 1 N
  let phase (t : ℕ) := t % a
  let F (r : ℕ) := sampleConditionalBitSum (S.filter fun t => phase t = r) x c
  have hsub : S.image phase ⊆ Finset.range a := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt t ha)
  have hsum : (∑ r ∈ S.image phase, F r) = ∑ r ∈ Finset.range a, F r := by
    apply Finset.sum_subset hsub
    intro r _ hr
    have hempty : S.filter (fun t => phase t = r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
      exact hr (Finset.mem_image.mpr ⟨t,ht,he⟩)
    simp [F,hempty,sampleConditionalBitSum]
  change (∑ r ∈ Finset.range a, F r) ≤ sampleConditionalBitSum S x c
  rw [← hsum]
  have hx := sampleConditionalBitSum_split S x c phase
  change sampleConditionalBitSum S x (fun t => (phase t,c t)) = (∑ r ∈ S.image phase,F r) at hx
  rw [← hx]
  rw [sampleConditionalBitSum_Icc, sampleConditionalBitSum_Icc]
  exact mul_le_mul_of_nonneg_left
    (empiricalBits_factor x (fun t => (phase t,c t)) Prod.snd N) (Nat.cast_nonneg _)

/-- Finite B0 with a logarithmic endpoint error. The exceptional slots of an
interior dilation cost at most `2B` alphabet charges. All the slots of a
noninterior dilation cost at most `R` alphabet charges. -/
theorem identityUpper_finite_bound {A : Type*} [Fintype A] (z : ℕ → A) (C : PastContext)
    (D E : Finset ℕ) (R B : ℕ) (hED : E ⊆ D) (hD : ∀ a ∈ D, 0 < a)
    (hE : ∀ a ∈ E, IdentityUpperDilation C D a)
    (hB : ∀ p ∈ C.forms, |p.offset| ≤ p.slope * (B : ℚ)) :
    ∃ K L : ℕ, ∀ N : ℕ,
      (N : ℝ) * conditionalBits (identityWindowRows z D R N) (identityActivity D N) N ≤
      (N : ℝ) * (Real.log ((D.card * (C.cuts.card + 1) + 1 : ℕ) : ℝ) / Real.log 2 +
        (R : ℝ) * E.card * conditionalBits z (C.observe z N) N +
        ((R * (D \ E).card + 2 * B * E.card : ℕ) : ℝ) * (Real.log (Fintype.card A : ℝ) / Real.log 2)) +
      (K : ℝ) * ((Real.log ((N : ℝ) + L + 1) + 1) / Real.log 2) := by
  classical
  let M := D.sup id * R
  let Q := insert (0 : ℝ) (insert 1 C.cuts)
  let K₀ := D.sup id * M + 2*M + 2*Q.card*(2*M+1) + M
  refine ⟨(identityWindowKeys D R).card * K₀, M, fun N => ?_⟩
  let L := Real.log (Fintype.card A : ℝ) / Real.log 2
  let ε := (Real.log ((N : ℝ) + M + 1) + 1) / Real.log 2
  let P := Real.log ((D.card * (C.cuts.card + 1) + 1 : ℕ) : ℝ) / Real.log 2
  let F := sampleConditionalBitSum (Finset.Icc 1 N) z (C.observe z N)
  let good (a c : ℕ) := B ≤ c ∧ c+B < a*R
  let residue (a c : ℕ) := sampleConditionalBitSum ((Finset.Icc 1 N).filter fun t => t % a = c % a)
    z (C.observe z N)
  let charge (v : ℕ × ℕ) : ℝ :=
    if v.1 ∈ E then residue v.1 v.2 + (if good v.1 v.2 then 0 else (N : ℝ)*L)
    else ((N / v.1 : ℕ) : ℝ) * L
  let : Nonempty A := ⟨z 0⟩
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))) (Real.log_nonneg (by norm_num))
  have hε : 0 ≤ ε := div_nonneg (by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + M + 1 by
      linarith only [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) M])
    linarith) (Real.log_nonneg (by norm_num))
  have hpoint (i : Fin (identityWindowKeys D R).card) :
      sampleConditionalBitSum (Finset.Icc 1 N) (fun n => identityWindowLetter z D R N n i)
          (identityUpperPreceding z C D R N i) ≤ charge (identityWindowIndex D R i) + (K₀ : ℝ)*ε := by
    let a := (identityWindowIndex D R i).1
    let c := (identityWindowIndex D R i).2
    change _ ≤ charge (a,c) + (K₀ : ℝ)*ε
    have hbase := identityUpper_coordinate_le z C D R N i hD
    change _ ≤ ((N/a : ℕ) : ℝ)*L at hbase
    by_cases ha : a ∈ E
    · by_cases hg : good a c
      · have hslot := identityUpper_goodCoordinate_nominal_le z C D R B N i hD (hE a ha) hB hg.1 hg.2
        have haM : a ≤ D.sup id := Finset.le_sup (f := id) (identityWindowIndex_mem D R i).1
        have hcM : c ≤ M := (identityWindowIndex_mem D R i).2.le.trans (Nat.mul_le_mul_right R haM)
        have hlog (c' : ℕ) (h : c' ≤ M) :
            (Real.log ((N : ℝ) + c' + 1) + 1) / Real.log 2 ≤ ε := by
          apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          apply add_le_add_left
          apply Real.log_le_log (by positivity)
          exact add_le_add (add_le_add le_rfl (Nat.cast_le.mpr h)) le_rfl
        have hK : a*M + 2*c + 2*Q.card*(2*c+1) ≤ K₀ - M := by
          have h₁ := Nat.mul_le_mul_right M haM
          have h₂ := Nat.mul_le_mul_left 2 hcM
          have h₃ := Nat.mul_le_mul_left (2*Q.card) (Nat.add_le_add_right h₂ 1)
          dsimp only [K₀]
          omega
        have herr₁ := (mul_le_mul_of_nonneg_left (hlog c hcM)
          (Nat.cast_nonneg (a*M + 2*c + 2*Q.card*(2*c+1)))).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hε)
        have herr₂ := mul_le_mul_of_nonneg_left (hlog 0 (Nat.zero_le M)) (Nat.cast_nonneg M)
        simp only [Nat.cast_zero, add_zero] at herr₂
        have hKM : ((K₀-M : ℕ) : ℝ) + M = K₀ := by
          exact_mod_cast Nat.sub_add_cancel (show M ≤ K₀ by dsimp only [K₀]; omega)
        have herr := add_le_add herr₁ herr₂
        rw [← add_mul, hKM] at herr
        change _ ≤ (if a ∈ E then residue a c + (if good a c then 0 else (N : ℝ)*L)
          else ((N/a : ℕ) : ℝ)*L) + (K₀ : ℝ)*ε
        rw [ite_eq_left ha,ite_eq_left hg,add_zero]
        apply hslot.trans
        rw [add_assoc]
        exact add_le_add le_rfl herr
      · have hnon : 0 ≤ residue a c := sampleConditionalBitSum_nonneg_on N _ (Finset.filter_subset _ _) _ _
        have hdiv : ((N / a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N a
        have h := hbase.trans (mul_le_mul_of_nonneg_right hdiv hL)
        change _ ≤ (if a ∈ E then residue a c + (if good a c then 0 else (N : ℝ)*L)
          else ((N/a : ℕ) : ℝ)*L) + (K₀ : ℝ)*ε
        rw [ite_eq_left ha,ite_eq_right hg]
        linarith only [h,hnon,mul_nonneg (Nat.cast_nonneg K₀) hε]
    · change _ ≤ (if a ∈ E then residue a c + (if good a c then 0 else (N : ℝ)*L)
        else ((N/a : ℕ) : ℝ)*L) + (K₀ : ℝ)*ε
      rw [ite_eq_right ha]
      exact hbase.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hε))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, sum_identityWindowIndex] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hinner (a : ℕ) (ha : a ∈ E) :
      (∑ c ∈ Finset.range (a*R), charge (a,c)) ≤ (R : ℝ)*F + ((2*B : ℕ) : ℝ)*(N : ℝ)*L := by
    simp only [charge, ite_eq_left ha, Finset.sum_add_distrib]
    have hres := sampleConditionalBitSum_sum_residues_le z (C.observe z N) N (hD a (hED ha))
    have hre : (∑ c ∈ Finset.range (a*R), residue a c) ≤ (R : ℝ)*F := by
      rw [sum_identityWindow_offset_residues a R (fun r => sampleConditionalBitSum
        ((Finset.Icc 1 N).filter fun t => t % a = r) z (C.observe z N))]
      exact mul_le_mul_of_nonneg_left hres (Nat.cast_nonneg R)
    apply add_le_add hre
    have hb := identityUpper_badOffsets_card a R B
    have hite : (∑ c ∈ Finset.range (a*R), if good a c then 0 else (N : ℝ)*L) =
        (((Finset.range (a*R)).filter fun c => ¬ good a c).card : ℝ) * ((N : ℝ)*L) := by
      calc
        _ = ∑ _c ∈ (Finset.range (a*R)).filter (fun c => ¬ good a c), (N : ℝ)*L := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : good a c <;> simp [hc]
        _ = _ := by simp [nsmul_eq_mul]
    rw [hite, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (mul_nonneg (Nat.cast_nonneg N) hL)
  have houter (a : ℕ) (ha : a ∉ E) :
      (∑ c ∈ Finset.range (a*R), charge (a,c)) ≤ (R : ℝ)*(N : ℝ)*L := by
    simp only [charge, ite_eq_right ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    have H : (a : ℝ) * ((N / a : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (show a * (N/a) ≤ N by
        simpa only [Nat.mul_comm a (N/a)] using Nat.div_mul_le_self N a)
    nlinarith only [mul_le_mul_of_nonneg_right H (mul_nonneg (Nat.cast_nonneg R) hL)]
  rw [← Finset.sum_sdiff (f := fun a => ∑ c ∈ Finset.range (a*R), charge (a,c)) hED] at hsum
  have hsplit := add_le_add
    (Finset.sum_le_sum (s := D \ E) fun a ha => houter a (Finset.mem_sdiff.mp ha).2)
    (Finset.sum_le_sum (s := E) fun a ha => hinner a ha)
  have hpre := mul_le_mul_of_nonneg_left (identityUpper_phase_refinement_bound z C D R N)
    (Nat.cast_nonneg N)
  rw [mul_add, identityUpper_chain] at hpre
  change _ ≤ (N : ℝ)*P + _ at hpre
  have hF : F = (N : ℝ)*conditionalBits z (C.observe z N) N := sampleConditionalBitSum_Icc z _ N
  simp only [Finset.sum_const, nsmul_eq_mul, hF] at hsplit
  change _ ≤ (N : ℝ) * (P + _ + ((R * (D \ E).card + 2 * B * E.card : ℕ) : ℝ)*L) +
    (((identityWindowKeys D R).card * K₀ : ℕ) : ℝ)*ε
  push_cast at hsplit ⊢
  nlinarith only [hpre,hsum,hsplit]

end Agafonov.Algthermo.Affine
