module
public import Agafonov.Algthermo.Heads.BlindStageJointGood
@[expose] public section

/-!
# Numerical budgets for the prepared blind extension

A small centered tolerance controls the signed toggle gain.
The chosen scale makes the total radius veto less than half
the raw retained supply and the visibility charge small
enough for every record in the finite packet.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical BigOperators

/-- For a fixed packet, sufficiently large scales satisfy
all deterministic correlation and record-budget inequalities. -/
theorem blindStage_budget_scale {m : ℕ} (l M : Fin m → ℕ) (B : Fin m → ℝ) (hB : ∀ j, 0 ≤ B j)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    let δ := min (η/(2:ℝ)^22) (ε/8)
    ∃ J : ℕ, 2 ≤ J ∧ ∀ K ≥ J, ∀ N, K^16 ≤ N/2-5 →
      let L : ℕ := N/2-5
      let S : ℕ := (N/2)/K^4+1
      (∀ j, M j ≤ K) ∧ (∀ j, l j < K^4) ∧
      (∑ j, ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2) ≤ ((L/16 : ℕ) : ℝ)/16384 ∧
      2*δ*(L : ℝ)+1 ≤ η*(L : ℝ)/(2:ℝ)^20 ∧
      ∀ j, 2*δ*(L : ℝ)+1+η*((l j : ℝ)+3*(S : ℝ)*(K : ℝ)^3) ≤ ε*(L : ℝ) := by
  intro δ
  let C := ∑ j, ((M j : ℝ)+8*B j+2)
  let J₀ := 2+∑ j, (M j+l j+1)
  obtain ⟨J₁,hJ₁⟩ := exists_nat_gt (524288*C+((2:ℝ)^21)/η+4/ε+48*η/ε+
    ∑ j, (4*η*(l j : ℝ)/ε))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => by linarith [hB j,Nat.cast_nonneg (α := ℝ) (M j)])
  refine ⟨max J₀ J₁,by unfold J₀; omega,?_⟩
  intro K hK N hscale L S
  have hK₀ : J₀ ≤ K := (le_max_left _ _).trans hK
  have hK₂ : 2 ≤ K := by unfold J₀ at hK₀; omega
  have hKp : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hJ : 524288*C+((2:ℝ)^21)/η+4/ε+48*η/ε+
      ∑ j, (4*η*(l j : ℝ)/ε) ≤ (K : ℝ) :=
    hJ₁.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hK))
  have hsum : 0 ≤ ∑ j, (4*η*(l j : ℝ)/ε) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hCterm : 0 ≤ 524288*C := mul_nonneg (by norm_num) hC
  have hηterm : 0 ≤ ((2:ℝ)^21)/η := div_nonneg (by positivity) hη.le
  have hεterm : 0 ≤ 4/ε := div_nonneg (by norm_num) hε.le
  have hηεterm : 0 ≤ 48*η/ε := div_nonneg (mul_nonneg (by norm_num) hη.le) hε.le
  have hK_L : K ≤ L := by
    have H : K^1 ≤ K^16 := pow_le_pow_right₀ (by omega : 1 ≤ K) (by decide)
    rw [pow_one] at H
    exact H.trans hscale
  have hL32 : 32 ≤ L := by
    have H := Nat.pow_le_pow_left hK₂ 16
    norm_num at H
    exact (by omega : 32 ≤ 65536).trans (H.trans hscale)
  have hLreal : (K : ℝ) ≤ L := by exact_mod_cast hK_L
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ₀ : δ ≤ η/(2:ℝ)^22 := min_le_left _ _
  have hδ₁ : δ ≤ ε/8 := min_le_right _ _
  have hU2 : ((N/2 : ℕ) : ℝ) ≤ 2*(L : ℝ) := by
    exact_mod_cast (show N/2 ≤ 2*L by unfold L at *; omega)
  have hS : 3*(S : ℝ)*(K : ℝ)^3 ≤ 12*(L : ℝ)/(K : ℝ) := by
    have H := blindStage_visibility_scale K (N/2) (by omega) (hscale.trans (Nat.sub_le _ _))
    refine H.trans ?_
    apply div_le_div_of_nonneg_right _ hKp.le
    linarith only [hU2]
  have hO : ∑ j, ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2 ≤ ((L/16 : ℕ) : ℝ)/16384 := by
    have hCQ : 524288*C ≤ (K : ℝ)^2 := by
      have H : 524288*C ≤ (K : ℝ) := by linarith only [hJ,hηterm,
        hεterm,hηεterm,hsum]
      nlinarith only [H,mul_nonneg (sub_nonneg.mpr hK1) hKp.le]
    have hc : C/(K : ℝ)^2 ≤ 1/524288 := (div_le_iff₀ (by positivity : 0 < (K : ℝ)^2)).2 (by linarith only [hCQ])
    have he : (∑ j, ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2) = C/(K : ℝ)^2*(L : ℝ) := by
      calc
        _ = ∑ j, ((M j : ℝ)+8*B j+2)*((L : ℝ)/(K : ℝ)^2) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = C*((L : ℝ)/(K : ℝ)^2) := by unfold C; rw [Finset.sum_mul]
        _ = _ := by ring
    have hslots : (L : ℝ) ≤ 32*((L/16 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ 32*(L/16) by omega)
    rw [he]
    exact (mul_le_mul_of_nonneg_right hc hLpos.le).trans (by linarith only [hslots])
  have hLη : 1 ≤ η*(L : ℝ)/(2:ℝ)^21 := by
    have H : (2:ℝ)^21/η ≤ (L : ℝ) := by
      linarith only [hJ,hLreal,hCterm,hεterm,
        hηεterm,hsum]
    have H' := (div_le_iff₀ hη).mp H
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^21)).2
    linarith
  have hLε : 1 ≤ ε*(L : ℝ)/4 := by
    have H : 4/ε ≤ (L : ℝ) := by
      linarith only [hJ,hLreal,hCterm,hηterm,
        hηεterm,hsum]
    have H' := (div_le_iff₀ hε).mp H
    linarith
  have hKε : 48*η/ε ≤ (K : ℝ) := by
    linarith only [hJ,hCterm,hηterm,
      hεterm,hsum]
  have hvis : η*(3*(S : ℝ)*(K : ℝ)^3) ≤ ε*(L : ℝ)/4 := by
    have H := (div_le_iff₀ hε).mp hKε
    calc
      _ ≤ η*(12*(L : ℝ)/(K : ℝ)) := mul_le_mul_of_nonneg_left hS hη.le
      _ = ((48*η)/(K : ℝ))/4*(L : ℝ) := by ring
      _ ≤ _ := by
        have H' : 48*η/(K : ℝ) ≤ ε := (div_le_iff₀ hKp).2 (by linarith only [H])
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right H' (by norm_num)) hLpos.le).trans_eq (by ring)
  refine ⟨?_,?_,hO,?_,?_⟩
  · intro j
    have H := Finset.single_le_sum (f := fun j => M j+l j+1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold J₀ at hK₀
    omega
  · intro j
    have H := Finset.single_le_sum (f := fun j => M j+l j+1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold J₀ at hK₀
    have H' : K^1 ≤ K^4 := pow_le_pow_right₀ (by omega : 1 ≤ K) (by decide)
    rw [pow_one] at H'
    omega
  · have H := mul_le_mul_of_nonneg_right hδ₀ hLpos.le
    norm_num only [(show (2:ℝ)^22 = 4194304 by norm_num),(show (2:ℝ)^21 = 2097152 by norm_num),
      (show (2:ℝ)^20 = 1048576 by norm_num)] at H hLη ⊢
    linarith only [H,hLη]
  · intro j
    have H := Finset.single_le_sum (f := fun j => 4*η*(l j : ℝ)/ε)
      (fun _ _ => by positivity) (Finset.mem_univ j)
    have H' : 4*η*(l j : ℝ)/ε ≤ (L : ℝ) := by
      linarith only [H,hJ,hLreal,hCterm,
        hηterm,hεterm,hηεterm]
    have hl := (div_le_iff₀ hε).mp H'
    have hδ' := mul_le_mul_of_nonneg_right hδ₁ hLpos.le
    linarith only [hδ',hLε,hl,hvis]

end Agafonov.Algthermo.Heads
