module
public import Agafonov.Algthermo.Affine.IdentityWindowLimits
@[expose] public section

/-!
# Identity window approximations

Corollary B1 approximates a fixed past context by an identity window of
sufficient depth, using the asymptotic estimate on a dilation interior.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- The fixed-context bound used in Corollary B1, uniformly for all sufficiently
long windows once the dilation box is chosen. -/
theorem exists_identityWindow_upper_approximation {A : Type*} [Fintype A] (z : ℕ → A)
    (C : PastContext) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Finset ℕ, D.Nonempty ∧ (∀ a ∈ D, 0 < a) ∧ ∃ R₀ : ℕ, 0 < R₀ ∧
      ∀ R ≥ R₀, limsup (fun N => conditionalBits (identityWindowRows z D R N)
        (identityActivity D N) N) atTop / ((R : ℝ) * D.card) ≤
        limsup (fun N => conditionalBits z (C.observe z N) N) atTop + ε := by
  let L := Real.log (Fintype.card A : ℝ) / Real.log 2
  let H := limsup (fun N => conditionalBits z (C.observe z N) N) atTop
  let : Nonempty A := ⟨z 0⟩
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))) (Real.log_nonneg (by norm_num))
  have hH : 0 ≤ H := le_limsup_of_frequently_le
    (Eventually.of_forall (fun N => conditionalBits_nonnegative z (C.observe z N) N)).frequently
    (isBoundedUnder_of ⟨_, fun N => conditionalBits_le_card_div_log z (C.observe z N) N⟩)
  let δ := min (1/2 : ℝ) (ε / (4*(L+1)))
  have hLp : 0 < L+1 := by linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ' : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδL : δ * L ≤ ε / 2 := by
    have hc := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hLp)).mp
      (min_le_right (1/2 : ℝ) (ε / (4*(L+1))))
    nlinarith only [hc,hε,hδ]
  obtain ⟨D,E,hD,hED,hDP,hcard,hE⟩ := exists_identityUpperDilation C δ hδ hδ'
  obtain ⟨B,hB⟩ := exists_identityUpperOffsetBound C
  let P := Real.log ((D.card*(C.cuts.card+1)+1 : ℕ) : ℝ) / Real.log 2
  let U := ((2*B*E.card : ℕ) : ℝ) * L + P
  have hcardP : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  have hden : 0 < ε / 2 * (D.card : ℝ) := mul_pos (by positivity) hcardP
  obtain ⟨r,hr⟩ := exists_nat_gt (U / (ε / 2 * (D.card : ℝ)))
  refine ⟨D,hD,hDP,r+1,Nat.succ_pos _,fun R hR => ?_⟩
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have ha : 0 < (R : ℝ) * D.card := mul_pos hRp hcardP
  have hrR : (r : ℝ) ≤ R := by exact_mod_cast (show r ≤ R by omega)
  have hsmall := ((div_lt_iff₀ hden).mp hr).le.trans (mul_le_mul_of_nonneg_right hrR hden.le)
  have hcardE : (E.card : ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card hED)
  have hdiff : ((D \ E).card : ℝ) + E.card = D.card := by
    rw [Finset.card_sdiff_of_subset hED]
    exact_mod_cast Nat.sub_add_cancel (Finset.card_le_card hED)
  have hbad : ((D \ E).card : ℝ) ≤ δ * D.card := by linarith only [hdiff,hcard]
  have hmain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardE hH) hRp.le
  have hlost := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbad hL) hRp.le
  have hloss := mul_le_mul_of_nonneg_left hδL ha.le
  have h := identityUpper_limsup_bound z C D E R B hED hDP hE hB
  apply (div_le_iff₀ ha).mpr
  change _ ≤ (H + ε) * ((R : ℝ) * D.card)
  have h' : limsup (fun N => conditionalBits (identityWindowRows z D R N)
      (identityActivity D N) N) atTop ≤
      (R : ℝ) * E.card * H + (R : ℝ) * (D \ E).card * L + U := by
    refine h.trans_eq ?_
    dsimp only [U, L, P, H]
    push_cast
    ring
  nlinarith only [h',hmain,hlost,hloss,hsmall]

/-- Corollary B1 supplies the upper half of the identity entropy formula. -/
theorem truncatedIdentity_le_pastEntropy {A : Type*} [Fintype A] (z : ℕ → A) :
    truncatedEntropy z [⟨1,Nat.zero_lt_one,0⟩] ≤ pastEntropy z := by
  classical
  let : Nonempty PastContext := ⟨⟨[],1,Nat.zero_lt_one,∅,by simp⟩⟩
  unfold pastEntropy
  apply le_ciInf
  intro C
  by_contra! h
  let H := limsup (fun N => conditionalBits z (C.observe z N) N) atTop
  let ε := (truncatedEntropy z [⟨1,Nat.zero_lt_one,0⟩] - H)/2
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨D,hD,hDP,R,hR,hupper⟩ := exists_identityWindow_upper_approximation z C ε hε
  let V := limsup (fun N => conditionalBits (identityWindowRows z D R N) (identityActivity D N) N)
    atTop / ((R : ℝ)*D.card)
  have hV : V ≤ H + ε := hupper R le_rfl
  have htrunc : truncatedEntropy z [⟨1,Nat.zero_lt_one,0⟩] ≤ V := by
    unfold truncatedEntropy
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro v ⟨D',hD',hDP',R',hR',rfl⟩
      change 0 ≤ limsup (fun N => conditionalBits (identityWindowRows z D' R' N)
        (identityActivity D' N) N) atTop / ((R' : ℝ)*D'.card)
      apply div_nonneg _ (by positivity)
      have hu : atTop.IsBoundedUnder (· ≤ ·) (fun N =>
          conditionalBits (identityWindowRows z D' R' N) (identityActivity D' N) N) := by
        apply isBoundedUnder_of
        refine ⟨(Fintype.card (Fin (identityWindowKeys D' R').card → Option A) : ℝ) / Real.log 2,fun N => ?_⟩
        rw [conditionalBits_congr_observations (identityWindowRows z D' R' N)
          (fun t i => identityWindowLetter z D' R' N t i) _ N (identityWindowRows_eq_iff z D' R' N)]
        exact conditionalBits_le_card_div_log _ _ N
      exact le_limsup_of_frequently_le
        (Eventually.of_forall (fun N => conditionalBits_nonnegative _ _ N)).frequently hu
    · exact ⟨D,hD,hDP,R,hR,rfl⟩
  dsimp only [ε] at hV
  linarith only [h,hV,htrunc]

end Agafonov.Algthermo.Affine
