module
public import Agafonov.Algthermo.Heads.BlindStageUniformOccupation
public import Agafonov.Algthermo.Heads.BlindStageUniformVisibility
public import Agafonov.Algthermo.Heads.BlindStageUniformCentered
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# The joint stage failure probability tends to zero

Every interface multiplicity is polynomial in the scale
because the stage length lies between successive sixteenth
powers. Each failed supply, radius, visibility or centered
test has an exponential tail in that scale.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology
open scoped ENNReal Classical BigOperators

noncomputable section

/-- The explicit sum of all four failure probability bounds. -/
def blindStageFailureBound {m : ℕ} (k M : Fin m → ℕ) (δ : ℝ) (N K : ℕ) : ℝ≥0∞ :=
  let U : ℕ := N/2
  let L : ℕ := U-5
  let slots : ℕ := L/16
  let D : ℕ := U+4*N
  let S : ℕ := U/K^4+1
  let G : ℕ := Fintype.card (∀ j, BlindBehavioralEntrance (k j) (6*N))
  let V := δ*(L : ℝ)
  let supply : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(U : ℝ)/1800))+
    ENNReal.ofReal (Real.exp (-(N : ℝ)/128))+
    ENNReal.ofReal (Real.exp (-(L : ℝ)/1800))+
    (ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(slots : ℝ)))+
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(slots : ℝ))))
  let occupation : ℝ≥0∞ := (G : ℝ≥0∞)*∑ j, ((1-((2 : ℝ≥0∞)⁻¹)^(M j))^K+
    ((K^12 : ℕ) : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-(K : ℝ))))
  let visibility : ℝ≥0∞ := (G : ℝ≥0∞)*(m : ℝ≥0∞)*((6*N+1 : ℕ) : ℝ≥0∞)*((L+2 : ℕ) : ℝ≥0∞)*
    (S : ℝ≥0∞)*3*(2*(K^4+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(K : ℝ)^2/2))
  let centered : ℝ≥0∞ := ((m+1 : ℕ) : ℝ≥0∞)*((2*(D+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ))))+
    (2*(L+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(8*(L : ℝ)))))
  supply+occupation+visibility+centered

private theorem blindScale_polynomial_tendsto (p : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1)^p*Real.exp (-c*(n : ℝ))) atTop (𝓝 0) := by
  let r := Real.exp (-c)
  have hr : ‖r‖ < 1 := by
    unfold r
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have H := (summable_pow_mul_geometric_of_norm_lt_one p hr).mul_left (1/r)
  have H' := (summable_nat_add_iff (f := fun n : ℕ => (1/r)*((n : ℝ)^p*r^n)) 1).2 H
  apply H'.tendsto_atTop_zero.congr
  intro n
  unfold r
  push_cast
  rw [pow_succ]
  have he : Real.exp (-c*(n : ℝ)) = Real.exp (-c)^n := by rw [mul_comm,Real.exp_nat_mul]
  rw [he]
  field_simp

private theorem blindStageScaleBounds (K N : ℕ) (hK₂ : 2 ≤ K)
    (hscale : K^16 ≤ N/2-5) (hscale' : N/2-5 < (K+1)^16) :
    let x := K+1
    let U := N/2
    let L := U-5
    let slots := L/16
    let D := U+4*N
    let S := U/K^4+1
    32 ≤ L ∧ K ≤ L ∧ K ≤ U ∧ K ≤ N ∧ L ≤ 32*slots ∧
      D ≤ 15*L ∧ 1 ≤ x ∧ 1 ≤ x^16 ∧ 6*N+1 ≤ 19*x^16 ∧
      L+2 ≤ 3*x^16 ∧ S ≤ 4*x^16 ∧ K^4+1 ≤ 2*x^4 ∧ D+1 ≤ 16*x^16 := by
  intro x U L slots D S
  have hL : 32 ≤ L := by
    have H := Nat.pow_le_pow_left hK₂ 16
    norm_num at H
    exact (by omega : 32 ≤ 2^16).trans (H.trans hscale)
  have hN : N ≤ 3*L := by unfold L U at *; omega
  have hK_L : K ≤ L := by
    have H := pow_le_pow_right₀ (show 1 ≤ K by omega) (by decide : 1 ≤ 16)
    rw [pow_one] at H
    exact H.trans hscale
  have hU : K ≤ U := hK_L.trans (Nat.sub_le _ _)
  have hKN : K ≤ N := hU.trans (Nat.div_le_self _ _)
  have hslot : L ≤ 32*slots := by unfold slots; omega
  have hD : D ≤ 15*L := by unfold D; have H := Nat.div_le_self N 2; omega
  have hxp : 1 ≤ x := by unfold x; omega
  have hxpow : 1 ≤ x^16 := one_le_pow₀ hxp
  have hn' : N ≤ 3*x^16 := hN.trans (Nat.mul_le_mul_left 3 hscale'.le)
  have h6N : 6*N+1 ≤ 19*x^16 := by omega
  have hL' : L+2 ≤ 3*x^16 := by omega
  have hS : S ≤ 4*x^16 := by
    have H := Nat.div_le_self U (K^4)
    have H' := Nat.div_le_self N 2
    unfold S U at *
    omega
  have hR : K^4+1 ≤ 2*x^4 := by
    have H : K^4 ≤ x^4 := Nat.pow_le_pow_left (Nat.le_succ K) 4
    have H' : 1 ≤ x^4 := one_le_pow₀ hxp
    omega
  have hD' : D+1 ≤ 16*x^16 := by omega
  exact ⟨hL,hK_L,hU,hKN,hslot,hD,hxp,hxpow,h6N,hL',hS,hR,hD'⟩

private theorem blindEntrance_polynomial_le {m : ℕ}
    (k : Fin m → ℕ) (N x : ℕ) (h : 6*N+1 ≤ 19*x^16) :
    Fintype.card (∀ j, BlindBehavioralEntrance (k j) (6*N)) ≤
      (19^m * ∏ j, (Fintype.card (ReplayRegister (Fin 2 × Bool) (k j))*2)) *
        x^(16*m) := by
  rw [blindBehavioralEntrance_card]
  calc
    _ ≤ (19*x^16)^m*∏ j, (Fintype.card (ReplayRegister (Fin 2 × Bool) (k j))*2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h m)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

private theorem blindGeometric_tail_le (A a K : ℕ) (γ : ℝ)
    (ha : a ≤ A) (hγ : γ ≤ (1/2 : ℝ)^A) :
    (1-((2 : ℝ≥0∞)⁻¹)^a)^K ≤ ENNReal.ofReal (Real.exp (-γ*(K : ℝ))) := by
  have hKreal : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hpow : (1/2 : ℝ)^A ≤ (1/2 : ℝ)^a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have hp : 0 ≤ (1/2 : ℝ)^a := by positivity
  have hp' : (1/2 : ℝ)^a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : (1-((2 : ℝ≥0∞)⁻¹)^a)^K = ENNReal.ofReal ((1-(1/2 : ℝ)^a)^K) := by
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr hp'),ENNReal.ofReal_sub _ hp,ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity),one_div,ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-(1/2 : ℝ)^a)^K := pow_le_pow_left₀ (sub_nonneg.mpr hp') (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (-(1/2 : ℝ)^a*(K : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (hγ.trans hpow) hKreal])

private theorem blindStageTailBounds (K U N L D slots : ℕ) (δ γ : ℝ)
    (hK₂ : 2 ≤ K) (hU : K ≤ U) (hKN : K ≤ N) (hK_L : K ≤ L)
    (hslot : L ≤ 32*slots) (hD : D ≤ 15*L) (hDp : 0 < (D : ℝ))
    (hLp : 0 < (L : ℝ)) (hlogdiff : 0 < 1-Real.log 2)
    (hγ₃ : γ ≤ 1/1800) (hγ₄ : γ ≤ (1-Real.log 2)/262144) (hγ₅ : γ ≤ δ^2/30) :
    let V := δ*(L : ℝ)
    let Q := ENNReal.ofReal (Real.exp (-γ*(K : ℝ)))
    (ENNReal.ofReal (Real.exp (-(U : ℝ)/1800))+
      ENNReal.ofReal (Real.exp (-(N : ℝ)/128))+ENNReal.ofReal (Real.exp (-(L : ℝ)/1800))+
      (ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(slots : ℝ)))+
        ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(slots : ℝ))))) ≤ 5*Q ∧
    ENNReal.ofReal (Real.exp (-(K : ℝ)^2/2)) ≤ Q ∧
    ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ)))) ≤ Q ∧
    ENNReal.ofReal (Real.exp (-V^2/(8*(L : ℝ)))) ≤ Q := by
  intro V Q
  have hKreal : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hsupply₀ : ENNReal.ofReal (Real.exp (-(U : ℝ)/1800)) ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (K : ℝ) ≤ U := by exact_mod_cast hU
    nlinarith only [H,mul_le_mul_of_nonneg_right hγ₃ hKreal]
  have hsupply₁ : ENNReal.ofReal (Real.exp (-(N : ℝ)/128)) ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (K : ℝ) ≤ N := by exact_mod_cast hKN
    nlinarith only [H,mul_le_mul_of_nonneg_right hγ₃ hKreal]
  have hsupply₂ : ENNReal.ofReal (Real.exp (-(L : ℝ)/1800)) ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (K : ℝ) ≤ L := by exact_mod_cast hK_L
    nlinarith only [H,mul_le_mul_of_nonneg_right hγ₃ hKreal]
  have hsupply₄ : ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(slots : ℝ))) ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (K : ℝ) ≤ 32*(slots : ℝ) := by exact_mod_cast hK_L.trans hslot
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ (1-Real.log 2)/262144 by linarith)
    nlinarith only [H',mul_le_mul_of_nonneg_right hγ₄ hKreal]
  have hsupply₃ : ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(slots : ℝ))) ≤ Q := by
    apply le_trans _ hsupply₄
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (show 0 ≤ 1-Real.log 2 by linarith) (Nat.cast_nonneg (α := ℝ) slots)]
  have hvis : ENNReal.ofReal (Real.exp (-(K : ℝ)^2/2)) ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (2 : ℝ) ≤ K := by exact_mod_cast hK₂
    nlinarith only [H,mul_le_mul_of_nonneg_right hγ₃ hKreal,mul_nonneg (sub_nonneg.mpr H) hKreal]
  have hcenter₀ : ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ)))) ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (D : ℝ) ≤ 15*(L : ℝ) := by exact_mod_cast hD
    have H' : (K : ℝ) ≤ L := by exact_mod_cast hK_L
    have hV : V^2/(2*(D : ℝ)) ≥ δ^2*(L : ℝ)/30 := by
      unfold V
      calc
        _ = (δ*(L : ℝ))^2/(30*(L : ℝ)) := by field_simp [hLp.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [neg_div,neg_mul]
    apply neg_le_neg
    calc
      γ*(K : ℝ) ≤ (δ^2/30)*(K : ℝ) := mul_le_mul_of_nonneg_right hγ₅ hKreal
      _ ≤ (δ^2/30)*(L : ℝ) := mul_le_mul_of_nonneg_left H' (by positivity)
      _ = δ^2*(L : ℝ)/30 := by ring
      _ ≤ V^2/(2*(D : ℝ)) := hV
  have hcenter₁ : ENNReal.ofReal (Real.exp (-V^2/(8*(L : ℝ)))) ≤ Q := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (K : ℝ) ≤ L := by exact_mod_cast hK_L
    have hV : V^2/(8*(L : ℝ)) = δ^2*(L : ℝ)/8 := by unfold V; field_simp [hLp.ne']
    rw [neg_div,hV]
    nlinarith only [mul_le_mul_of_nonneg_right hγ₅ hKreal,
      mul_le_mul_of_nonneg_left H (show 0 ≤ δ^2/30 by positivity),mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) L)]
  have H := add_le_add (add_le_add (add_le_add hsupply₀ hsupply₁) hsupply₂) (add_le_add hsupply₃ hsupply₄)
  have he : Q+Q+Q+(Q+Q) = 5*Q := by ring
  exact ⟨H.trans_eq he,hvis,hcenter₀,hcenter₁⟩

private theorem blindStageCountBounds (K N L S D G G₀ m x : ℕ)
    (hx : x = K+1) (hxp : 1 ≤ x) (_ : 1 ≤ x^16)
    (h6N : 6*N+1 ≤ 19*x^16) (hL' : L+2 ≤ 3*x^16)
    (hS : S ≤ 4*x^16) (hR : K^4+1 ≤ 2*x^4)
    (hD' : D+1 ≤ 16*x^16) (hG : G ≤ G₀*x^(16*m))
    (hLbound : L ≤ x^16) :
    let P₀ := x^(16*m+52)
    G*m*(6*N+1)*(L+2)*S*3*(2*(K^4+1)) ≤ (G₀*m*19*3*4*3*4)*P₀ ∧
    G*m*(1+K^12) ≤ (2*G₀*m)*P₀ ∧
    (m+1)*(2*(D+1)+2*(L+1)) ≤ (36*(m+1))*P₀ := by
  intro P₀
  have hR₂ : 2*(K^4+1) ≤ 4*x^4 := by omega
  have hVcount : G*m*(6*N+1)*(L+2)*S*3*(2*(K^4+1)) ≤ (G₀*m*19*3*4*3*4)*P₀ := by
    calc
      _ ≤ (G₀*x^(16*m))*m*(19*x^16)*(3*x^16)*(4*x^16)*3*(4*x^4) := by gcongr
      _ = _ := by unfold P₀; rw [pow_add,show x^52 = x^16*x^16*x^16*x^4 by ring]; ring
  have hOcount : G*m*(1+K^12) ≤ (2*G₀*m)*P₀ := by
    have h12 : K^12 ≤ x^12 := Nat.pow_le_pow_left (by omega) _
    have h12' : 1 ≤ x^12 := one_le_pow₀ hxp
    calc
      _ ≤ (G₀*x^(16*m))*m*(2*x^12) := by gcongr; omega
      _ = (2*G₀*m)*x^(16*m+12) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hxp (by omega))
  have hCcount : (m+1)*(2*(D+1)+2*(L+1)) ≤ (36*(m+1))*P₀ := by
    have hL'' : L+1 ≤ 2*x^16 := by omega
    calc
      _ ≤ (m+1)*(2*(16*x^16)+2*(2*x^16)) := by gcongr
      _ = (36*(m+1))*x^16 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hxp (by omega))
  exact ⟨hVcount,hOcount,hCcount⟩

private theorem blindNatENNReal_mono (a b : ℕ) (h : a ≤ b) :
    (a : ℝ≥0∞) ≤ (b : ℝ≥0∞) := by
  exact_mod_cast h

private theorem blindStageEnvelope_combine {m : ℕ}
    (G G₀ K N L S D P₀ : ℕ)
    (Q supply vis center₀ center₁ half : ℝ≥0∞)
    (tail : Fin m → ℝ≥0∞)
    (hP : 1 ≤ P₀) (hs : supply ≤ 5*Q)
    (hv : vis ≤ Q) (hc₀ : center₀ ≤ Q) (hc₁ : center₁ ≤ Q)
    (hh : half ≤ Q) (ht : ∀ j, tail j ≤ Q)
    (hV : G*m*(6*N+1)*(L+2)*S*3*(2*(K^4+1)) ≤ (G₀*m*19*3*4*3*4)*P₀)
    (hO : G*m*(1+K^12) ≤ (2*G₀*m)*P₀)
    (hC : (m+1)*(2*(D+1)+2*(L+1)) ≤ (36*(m+1))*P₀) :
    supply + ((G : ℝ≥0∞)*∑ j, (tail j+((K^12 : ℕ) : ℝ≥0∞)*half)) +
      (G : ℝ≥0∞)*(m : ℝ≥0∞)*((6*N+1 : ℕ) : ℝ≥0∞)*((L+2 : ℕ) : ℝ≥0∞)*
        (S : ℝ≥0∞)*3*(2*(K^4+1 : ℕ) : ℝ≥0∞)*vis +
      ((m+1 : ℕ) : ℝ≥0∞)*((2*(D+1 : ℕ) : ℝ≥0∞)*center₀+(2*(L+1 : ℕ) : ℝ≥0∞)*center₁) ≤
      ((5+2*G₀*m+G₀*m*19*3*4*3*4+36*(m+1) : ℕ) : ℝ≥0∞)*(P₀ : ℝ≥0∞)*Q := by
  have HO : (G : ℝ≥0∞)*∑ j, (tail j+((K^12 : ℕ) : ℝ≥0∞)*half) ≤
      ((2*G₀*m : ℕ) : ℝ≥0∞)*(P₀ : ℝ≥0∞)*Q := by
    calc
      _ ≤ (G : ℝ≥0∞)*∑ _j : Fin m, (Q+((K^12 : ℕ) : ℝ≥0∞)*Q) := by
        apply mul_le_mul_right
        apply Finset.sum_le_sum
        intro j _
        exact add_le_add (ht j) (mul_le_mul_right hh ((K^12 : ℕ) : ℝ≥0∞))
      _ = ((G*m*(1+K^12) : ℕ) : ℝ≥0∞)*Q := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ _ := by
        have H := blindNatENNReal_mono _ _ hO
        push_cast at H ⊢
        exact mul_le_mul_left H Q
  have HV : (G : ℝ≥0∞)*(m : ℝ≥0∞)*((6*N+1 : ℕ) : ℝ≥0∞)*((L+2 : ℕ) : ℝ≥0∞)*
      (S : ℝ≥0∞)*3*(2*(K^4+1 : ℕ) : ℝ≥0∞)*vis ≤
        ((G₀*m*19*3*4*3*4 : ℕ) : ℝ≥0∞)*(P₀ : ℝ≥0∞)*Q := by
    refine (mul_le_mul_right hv _).trans ?_
    have H := blindNatENNReal_mono _ _ hV
    push_cast at H ⊢
    exact mul_le_mul_left H Q
  have HC : ((m+1 : ℕ) : ℝ≥0∞)*((2*(D+1 : ℕ) : ℝ≥0∞)*center₀+(2*(L+1 : ℕ) : ℝ≥0∞)*center₁) ≤
      ((36*(m+1) : ℕ) : ℝ≥0∞)*(P₀ : ℝ≥0∞)*Q := by
    calc
      _ ≤ ((m+1 : ℕ) : ℝ≥0∞)*((2*(D+1 : ℕ) : ℝ≥0∞)*Q+(2*(L+1 : ℕ) : ℝ≥0∞)*Q) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right hc₀ _) (mul_le_mul_right hc₁ _)) _
      _ = (((m+1)*(2*(D+1)+2*(L+1)) : ℕ) : ℝ≥0∞)*Q := by push_cast; ring
      _ ≤ _ := by
        have H := blindNatENNReal_mono _ _ hC
        push_cast at H ⊢
        exact mul_le_mul_left H Q
  have HS : supply ≤ 5*(P₀ : ℝ≥0∞)*Q := by
    have hp : (1 : ℝ≥0∞) ≤ (P₀ : ℝ≥0∞) := by
      simpa only [Nat.cast_one] using blindNatENNReal_mono 1 P₀ hP
    calc
      _ ≤ 5*Q := hs
      _ = 5*1*Q := by rw [mul_one]
      _ ≤ _ := mul_le_mul_left (mul_le_mul_right hp 5) Q
  apply (add_le_add (add_le_add (add_le_add HS HO) HV) HC).trans
  push_cast
  ring_nf
  rfl

private theorem blindEnvelope_ofReal (C K P : ℕ) (γ : ℝ) :
    ENNReal.ofReal ((C : ℝ)*((K : ℝ)+1)^P*Real.exp (-γ*(K : ℝ))) =
    (C : ℝ≥0∞)*(((K+1)^P : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-γ*(K : ℝ))) := by
  have hbase : ENNReal.ofReal ((K : ℝ)+1) = ((K+1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast (K+1),Nat.cast_add,Nat.cast_one]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by positivity),hbase,Nat.cast_pow]

private theorem blindStageFailureBound_envelope {m : ℕ} (k M : Fin m → ℕ) (δ γ : ℝ)
    (K N : ℕ) (hK₂ : 2 ≤ K) (hscale : K^16 ≤ N/2-5)
    (hscale' : N/2-5 < (K+1)^16) (hlogdiff : 0 < 1-Real.log 2)
    (hγ₁ : γ ≤ (1/2 : ℝ)^((∑ j, M j)+1)) (hγ₂ : γ ≤ Real.log 2)
    (hγ₃ : γ ≤ 1/1800) (hγ₄ : γ ≤ (1-Real.log 2)/262144) (hγ₅ : γ ≤ δ^2/30) :
    let G₀ := 19^m*∏ j, (Fintype.card (ReplayRegister (Fin 2 × Bool) (k j))*2)
    let P := 16*m+52
    let C := 5+2*G₀*m+G₀*m*19*3*4*3*4+36*(m+1)
    blindStageFailureBound k M δ N K ≤ ENNReal.ofReal ((C : ℝ)*((K : ℝ)+1)^P*Real.exp (-γ*(K : ℝ))) := by
  intro G₀ P C
  let A := (∑ j, M j)+1
  let x := K+1
  let U : ℕ := N/2
  let L : ℕ := U-5
  let slots : ℕ := L/16
  let D : ℕ := U+4*N
  let S : ℕ := U/K^4+1
  let G : ℕ := Fintype.card (∀ j, BlindBehavioralEntrance (k j) (6*N))
  let V := δ*(L : ℝ)
  let Q := ENNReal.ofReal (Real.exp (-γ*(K : ℝ)))
  obtain ⟨hL,hK_L,hU,hKN,hslot,hD,hxp,hxpow,h6N,hL',hS,hR,hD'⟩ :=
    blindStageScaleBounds K N hK₂ hscale hscale'
  have hG : G ≤ G₀*x^(16*m) := blindEntrance_polynomial_le k N x h6N
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDp : 0 < (D : ℝ) := Nat.cast_pos.mpr (by unfold D; omega)
  obtain ⟨hsupply,hvis,hcenter₀,hcenter₁⟩ :=
    blindStageTailBounds K U N L D slots δ γ hK₂ hU hKN hK_L hslot hD hDp hLp hlogdiff hγ₃ hγ₄ hγ₅
  have hKreal : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hγK (c : ℝ) (hc : γ ≤ c) : ENNReal.ofReal (Real.exp (-c*(K : ℝ))) ≤ Q :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc hKreal]))
  have htail (j : Fin m) : (1-((2 : ℝ≥0∞)⁻¹)^M j)^K ≤ Q := by
    have hA : M j ≤ A := by
      unfold A
      have H := Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    exact blindGeometric_tail_le A (M j) K γ hA hγ₁
  have hhalf : ENNReal.ofReal ((2 : ℝ)^(-(K : ℝ))) ≤ Q := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he : Real.log 2*(-(K : ℝ)) = -Real.log 2*(K : ℝ) := by ring
    rw [he]
    exact hγK _ hγ₂
  let P₀ := x^P
  have hP₀ : 1 ≤ P₀ := one_le_pow₀ hxp
  obtain ⟨hVcount,hOcount,hCcount⟩ :=
    blindStageCountBounds K N L S D G G₀ m x rfl hxp hxpow h6N hL' hS hR hD' hG hscale'.le
  let supply := ENNReal.ofReal (Real.exp (-(U : ℝ)/1800))+
    ENNReal.ofReal (Real.exp (-(N : ℝ)/128))+ENNReal.ofReal (Real.exp (-(L : ℝ)/1800))+
    (ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(slots : ℝ)))+
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(slots : ℝ))))
  have ht := blindStageEnvelope_combine G G₀ K N L S D P₀ Q supply
    (ENNReal.ofReal (Real.exp (-(K : ℝ)^2/2)))
    (ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ)))))
    (ENNReal.ofReal (Real.exp (-V^2/(8*(L : ℝ)))))
    (ENNReal.ofReal ((2 : ℝ)^(-(K : ℝ)))) (fun j => (1-((2 : ℝ≥0∞)⁻¹)^M j)^K)
    hP₀ hsupply hvis hcenter₀ hcenter₁ hhalf htail hVcount hOcount hCcount
  change blindStageFailureBound k M δ N K ≤ (C : ℝ≥0∞)*(P₀ : ℝ≥0∞)*Q at ht
  exact ht.trans_eq (blindEnvelope_ofReal C K P γ).symm

/-- For every fixed watched packet and positive centered tolerance,
the joint failure bound is eventually strictly below one, uniformly
over the physical horizons represented by the scale. -/
theorem blindStageFailureBound_small {m : ℕ} (k M : Fin m → ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ K ≥ J, ∀ N, K^16 ≤ N/2-5 → N/2-5 < (K+1)^16 →
      blindStageFailureBound k M δ N K < 1 := by
  let A := (∑ j, M j) + 1
  let γ := min ((1/2 : ℝ)^A) (min (Real.log 2) (min (1/1800) (min ((1-Real.log 2)/262144) (δ^2/30))))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : Real.log 2 < 1 := by
    have H := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    norm_num at H
    exact H
  have hlogdiff : 0 < 1-Real.log 2 := sub_pos.mpr hlog'
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ₁ : γ ≤ (1/2 : ℝ)^A := min_le_left _ _
  have hγ₂ : γ ≤ Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₃ : γ ≤ 1/1800 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₄ : γ ≤ (1-Real.log 2)/262144 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ₅ : γ ≤ δ^2/30 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let G₀ := 19^m*∏ j, (Fintype.card (ReplayRegister (Fin 2 × Bool) (k j))*2)
  let P := 16*m+52
  let C := 5+2*G₀*m+G₀*m*19*3*4*3*4+36*(m+1)
  have hlim := (blindScale_polynomial_tendsto P γ hγ).const_mul (C : ℝ)
  rw [mul_zero] at hlim
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 1 zero_lt_one)
  refine ⟨max J 2,le_max_right _ _,?_⟩
  intro K hK N hscale hscale'
  have hsmall := hJ K ((le_max_left _ _).trans hK)
  have H := blindStageFailureBound_envelope k M δ γ K N ((le_max_right _ _).trans hK)
    hscale hscale' hlogdiff hγ₁ hγ₂ hγ₃ hγ₄ hγ₅
  refine H.trans_lt ?_
  change ENNReal.ofReal ((C : ℝ)*((K : ℝ)+1)^P*Real.exp (-γ*(K : ℝ))) < 1
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
    (by simpa only [mul_assoc] using hsmall)

end
end Agafonov.Algthermo.Heads
