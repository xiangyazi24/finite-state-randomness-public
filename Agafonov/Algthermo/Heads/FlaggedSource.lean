module
public import Agafonov.Algthermo.Heads.FlagPhaseBudget
public import Agafonov.Algthermo.Heads.PhaseLengthSums
@[expose] public section

/-!
# Almost-sure adaptive normality of the flagged source

Theorem E of *Selection-based multi-head Kamae–Weiss* (§3.7.2)
combines the checked conditional block law with the short-density
and phase-occupation bounds. The adaptive machine is fixed before
the exceptional lengths are counted, and the result intersects
the countable family of machines.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead Topology
open scoped BigOperators Classical

noncomputable section

private theorem flagPhase_rank_tendsto (f : ℕ → Fin 2)
    (hdata : ∀ᶠ j : ℕ in atTop,
      flagLagWindow j ≤ 2^j-1 ∧
      ∀ a, a+flagDensityWidth j ≤ 2^(j+6) → flagDensityWidth j ≤
        4*(retained (fun v => f v = 1) (a+flagDensityWidth j)-retained (fun v => f v = 1) a)) :
    Tendsto (fun n => retained (fun v => f v = 1) n/2) atTop atTop := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hdata
  apply tendsto_atTop.2
  intro m
  let j := max J m
  let D := (2 : ℕ)^(j+6)
  let R := retained (fun v => f v = 1)
  obtain ⟨hW,hden⟩ := hJ j (le_max_left _ _)
  have hsp := flagRank_span f (flagDensityWidth j) D (by unfold flagDensityWidth; positivity)
    hden 0 D (by omega)
  have hzero : R 0 = 0 := by simp [R,retained]
  change D ≤ 4*(R (0+D)-R 0)+flagDensityWidth j at hsp
  rw [Nat.zero_add,hzero,Nat.sub_zero] at hsp
  unfold flagLagWindow at hW
  have hm : m ≤ (2 : ℕ)^j := (le_max_right J m).trans (Nat.lt_two_pow_self : j < 2^j).le
  have hD : D = (2 : ℕ)^j*64 := by dsimp [D]; rw [pow_add]; norm_num
  have hbound : m ≤ R D/2 := by omega
  filter_upwards [eventually_ge_atTop D] with n hn
  have h := (retainedIntervalBound (fun v => f v = 1) D (n-D)).1
  rw [Nat.add_sub_of_le hn] at h
  exact hbound.trans (Nat.div_le_div_right h)

private theorem flagLag_coefficient (k : ℕ) :
    Tendsto (fun j : ℕ => 49*(k : ℝ)*
      (2*((4*flagLagWidth j : ℕ)/Real.sqrt (flagLagRank j : ℝ)))) atTop (𝓝 0) := by
  have H : Tendsto (fun j : ℕ => 49*(k : ℝ)*7072*(1/((j : ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (49*(k : ℝ)*7072)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun _ => ha.trans_le (by positivity))
  · intro a ha
    filter_upwards [(tendsto_order.1 H).2 a ha] with j hj
    apply lt_of_le_of_lt _ hj
    let u := (j : ℝ)+1
    have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hW : (flagLagWidth j : ℝ) ≤ 884*u^2 := by
      unfold flagLagWidth flagDensityWidth
      push_cast
      have h₁ : ((j : ℝ)+7)^2 ≤ (7*u)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        dsimp [u]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have h₂ : u ≤ u^2 := by nlinarith only [hu,sq_nonneg (u-1)]
      have h₃ : 1 ≤ u^2 := one_le_pow₀ hu
      nlinarith only [h₁,h₂,h₃]
    have hκ : u^3 ≤ Real.sqrt (flagLagRank j : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      unfold flagLagRank
      push_cast
      dsimp [u]
      nlinarith only [show 0 ≤ ((j : ℝ)+1)^6 by positivity]
    have hκpos : 0 < Real.sqrt (flagLagRank j : ℝ) :=
      (show 0 < u^3 by dsimp [u]; positivity).trans_le hκ
    have hrate : 2*((4*flagLagWidth j : ℕ)/Real.sqrt (flagLagRank j : ℝ)) ≤ 7072*(1/u) := by
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hκpos).2
      have hmult := mul_le_mul_of_nonneg_left hκ (show 0 ≤ 7072*(1/u) by positivity)
      have he : 7072*(1/u)*u^3 = 7072*u^2 := by field_simp
      rw [he] at hmult
      linarith only [hW,hmult]
    calc
      _ ≤ (49*(k : ℝ))*(7072*(1/u)) := mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = _ := by dsimp [u]; ring

private def flagBudgetConstant (k : ℕ) : ℝ := 49*(794+417*208*30*(k : ℝ))

private theorem flagPhase_error_poly (k j : ℕ) :
    let C : ℕ := 8*(j+1)^6+8*(j+7)^2+2*flagDensityWidth j+10
    let e := (flagLagWindow j : ℝ)*(30*((j : ℝ)+1))
    ((j+7 : ℕ) : ℝ)^2*((C : ℝ)+
      (k : ℝ)*(((2*flagLagWindow j)/(2*flagLagWidth j)+1 : ℕ) : ℝ)*e) ≤
      flagBudgetConstant k*((j : ℝ)+1)^15 := by
  intro C e
  let u := (j : ℝ)+1
  have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hu2 : u^2 ≤ u^6 := pow_le_pow_right₀ hu (by decide)
  have hu1 : u ≤ u^6 := by simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ 6)
  have hu0 : 1 ≤ u^6 := one_le_pow₀ hu
  have hL : ((j+7 : ℕ) : ℝ)^2 ≤ 49*u^2 := by
    have H : (j : ℝ)+7 ≤ 7*u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) j]
    push_cast
    simpa only [mul_pow,show (7 : ℝ)^2 = 49 by norm_num] using
      (pow_le_pow_left₀ (by positivity) H 2)
  have hC : (C : ℝ) ≤ 794*u^6 := by
    dsimp only [C,flagDensityWidth]
    push_cast
    change 8*u^6+8*((j : ℝ)+7)^2+2*(192*u)+10 ≤ 794*u^6
    push_cast at hL
    nlinarith only [hL,hu2,hu1,hu0]
  have hH : (flagLagWindow j : ℝ) ≤ 208*u^6 := by
    dsimp only [u]
    exact_mod_cast flagLagWindow_upper j
  have hD : (((2*flagLagWindow j)/(2*flagLagWidth j)+1 : ℕ) : ℝ) ≤ 417*u^6 := by
    have h := Nat.div_le_self (2*flagLagWindow j) (2*flagLagWidth j)
    have hh : (((2*flagLagWindow j)/(2*flagLagWidth j) : ℕ) : ℝ) ≤ 2*(flagLagWindow j : ℝ) :=
      by exact_mod_cast h
    push_cast
    linarith only [hh,hH,hu0]
  have hE : e ≤ 208*u^6*(30*u) := by
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  have hU : u^6 ≤ u^13 := pow_le_pow_right₀ hu (by decide)
  have he₀ : 0 ≤ e := by
    dsimp only [e]
    positivity
  have hnonneg : 0 ≤ (C : ℝ)+(k : ℝ)*
      (((2*flagLagWindow j)/(2*flagLagWidth j)+1 : ℕ) : ℝ)*e :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) he₀)
  calc
    _ ≤ (49*u^2)*(794*u^6+(k : ℝ)*(417*u^6)*(208*u^6*(30*u))) := by
      apply mul_le_mul hL _ hnonneg (by positivity)
      exact add_le_add hC
        (mul_le_mul (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg k))
          hE he₀ (by positivity))
    _ ≤ (49*u^2)*(794*u^13+(k : ℝ)*(417*u^6)*(208*u^6*(30*u))) := by gcongr
    _ = _ := by unfold flagBudgetConstant; dsimp [u]; ring

private theorem flaggedExceptions_ae_sublinear (q k : ℕ)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) :
    ∀ᵐ x ∂(fairRootLaw FlagCopyRoots), Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, if flaggedExceptional copyLagSchedule G x i then
        (flagBlockLength (flagBlockStart i) : ℝ) else 0) / (flagBlockStart n : ℝ))
      atTop (𝓝 0) := by
  filter_upwards [flagScales_ae] with x hx
  let R := retained (fun v => copyFlags x v = 1)
  let φ (i : ℕ) := copyPhase (R (flagBlockStart i)/2)
  have hm (a b : ℕ) (h : a ≤ b) : R a ≤ R b := by
    have H := (retainedIntervalBound (fun v => copyFlags x v = 1) a (b-a)).1
    rwa [Nat.add_sub_of_le h] at H
  have hφ : Monotone φ := fun a b h => copyPhase_mono
    (Nat.div_le_div_right (hm _ _ (flagBlockStart_strictMono.monotone h)))
  have hr := flagPhase_rank_tendsto (copyFlags x) (hx.mono (fun j h => ⟨h.1,h.2.1⟩))
  have hφt : Tendsto φ atTop atTop :=
    copyPhase_tendsto.comp (hr.comp flagBlockStart_strictMono.tendsto_atTop)
  have hφlog (i : ℕ) : φ i ≤ copyPhase (flagBlockStart i) :=
    copyPhase_mono ((Nat.div_le_self _ _).trans (retained_le _ _))
  refine flagGrid_sublinear_of_phase_budget φ hφ hφt hφlog
    (flaggedExceptional copyLagSchedule G x)
    15 (flagBudgetConstant k) (by unfold flagBudgetConstant; positivity) ?_
  intro a ha
  filter_upwards [hx,eventually_ge_atTop (2 : ℕ),(tendsto_order.1 (flagLag_coefficient k)).2 a ha]
    with j hj hj₂ hcoef
  intro s m hs
  have H := flagPhase_exception_length G x s m j hj₂ hj.1 hs hj.2.1 hj.2.2
  have hpos : 0 ≤ (flagBlockStart (s+m) : ℝ)-flagBlockStart s :=
    sub_nonneg.mpr (Nat.cast_le.mpr (flagBlockStart_strictMono.monotone (by omega)))
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef.le hpos) (flagPhase_error_poly k j))

/-- Almost every canonical flag-and-copy tape is normal for every
finite positive adaptive head count. -/
theorem flaggedRoot_ae_allHeadNormal :
    ∀ᵐ x ∂(fairRootLaw FlagCopyRoots), AllHeadNormal (flaggedRootTape copyLagSchedule x) :=
  flaggedRoot_ae_normal_of_exception_length copyLagSchedule flaggedExceptions_ae_sublinear

end
end Agafonov.Algthermo.Heads
