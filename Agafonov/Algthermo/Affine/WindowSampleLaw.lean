module
public import Agafonov.Algthermo.AffineProbeScores
public import Agafonov.Algthermo.AffineSelection
public import Agafonov.Algthermo.SelectionRanks
public import Agafonov.Algthermo.VectorInformation
public import Agafonov.Algthermo.Affine.IntervalAverages
public import Agafonov.Algthermo.Affine.WindowPhases
public import Agafonov.Kamae1973.AbramovFiniteEntropyTools
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UnitInterval
@[expose] public section

/-!
# Empirical window laws and activity phases

The sample law on starts 1 through N represents the window entropy.
Each activity interval retains the limiting frequencies of source values
after weighting by its mass (KR, §6.2).
-/

namespace Agafonov.Algthermo.Affine

section
open Agafonov Algthermo Filter Topology
open scoped Classical
noncomputable section

/-- The finite law on starts 1 through N. -/
def windowSampleLaw {A : Type*} (x : ℕ → A) (N : ℕ) (a : A) : ℝ :=
  frequency (fun t => x (t+1) = a) N

private theorem sum_succ_range {A : Type*} [AddCommMonoid A] (g : ℕ → A) (N : ℕ) :
    (∑ t ∈ Finset.range N, g (t+1)) = ∑ t ∈ Finset.Icc 1 N, g t := by
  refine Finset.sum_bij (fun t _ => t+1) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp ht)⟩
  · intro t _ s _ h
    omega
  · intro t ht
    have hh := Finset.mem_Icc.mp ht
    exact ⟨t-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t _
    rfl

/-- Averages over starts 1 through N are expectations for the sample law. -/
theorem windowSample_mean {A : Type*} [Fintype A] (x : ℕ → A)
    (score : A → ℝ) (N : ℕ) :
    (∑ t ∈ Finset.Icc 1 N, score (x t)) / (N : ℝ) =
      ∑ a : A, windowSampleLaw x N a * score a := by
  have hsum := sum_succ_range (score ∘ x) N
  simp only [Function.comp_apply] at hsum
  have H := affineEmpiricalScore_eq (fun t => x (t+1)) score N
  rw [hsum] at H
  exact H

/-- Each sample-law mass is its count divided by N. -/
theorem windowSampleLaw_eq_count {A : Type*} (x : ℕ → A) (N : ℕ) (a : A) :
    windowSampleLaw x N a =
      ((Finset.Icc 1 N).filter (fun t => x t = a)).card / (N : ℝ) := by
  classical
  have hsum := sum_succ_range (fun t => if x t = a then (1 : ℝ) else 0) N
  rw [windowSampleLaw, event_frequency_eq_sum, hsum, ← Finset.sum_filter]
  simp [nsmul_eq_mul]

/-- The sample law is normalized at every positive horizon. -/
theorem windowSampleLaw_sum {A : Type*} [Fintype A] (x : ℕ → A)
    {N : ℕ} (hN : 0 < N) : ∑ a, windowSampleLaw x N a = 1 := by
  have H := windowSample_mean x (fun _ => 1) N
  have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simpa only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
    div_self hN'] using H.symm

/-- A map of observations pushes the sample law forward. -/
theorem windowSampleLaw_map {A B : Type*} [Fintype A] [Fintype B]
    (x : ℕ → A) (f : A → B) (N : ℕ) (b : B) :
    windowSampleLaw (f ∘ x) N b =
      ∑ a, if f a = b then windowSampleLaw x N a else 0 := by
  classical
  have h₁ := windowSample_mean x (fun a => if f a = b then (1 : ℝ) else 0) N
  have h₂ := windowSample_mean (f ∘ x) (fun a => if a = b then (1 : ℝ) else 0) N
  simp only [Function.comp_apply, mul_ite, mul_zero, mul_one] at h₁ h₂
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h₂
  exact h₂.symm.trans h₁

/-- The first marginal of the joint sample law is the sample law of the first coordinate. -/
theorem windowSampleLaw_fst {A B : Type*} [Fintype A] [Fintype B]
    (x : ℕ → A) (y : ℕ → B) (N : ℕ) :
    finiteFstMarginal (windowSampleLaw (fun t => (x t, y t)) N) = windowSampleLaw x N := by
  classical
  funext a
  have H := windowSampleLaw_map (fun t => (x t, y t)) Prod.fst N a
  rw [show Prod.fst ∘ (fun t => (x t, y t)) = x from rfl] at H
  rw [Fintype.sum_prod_type, Finset.sum_comm] at H
  simpa only [finiteFstMarginal, Prod.fst,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using H.symm

private theorem sampleLaw_log_mean {A : Type*} [Fintype A] (x : ℕ → A) (N : ℕ) :
    (∑ t ∈ Finset.Icc 1 N, -Real.log (windowSampleLaw x N (x t))) / (N : ℝ) =
      finiteLawEntropy (windowSampleLaw x N) := by
  rw [windowSample_mean x (fun a => -Real.log (windowSampleLaw x N a))]
  unfold finiteLawEntropy
  apply Finset.sum_congr rfl
  intro a _
  unfold Real.negMulLog
  ring

private theorem sampleLaw_observed_pos {A : Type*} (x : ℕ → A) (N t : ℕ)
    (hN : 0 < N) (ht : t ∈ Finset.Icc 1 N) :
    0 < windowSampleLaw x N (x t) := by
  classical
  rw [windowSampleLaw_eq_count]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩))
    (Nat.cast_pos.mpr hN)

/-- The frozen conditional bits equal the conditional nats of the
joint sample law divided by log 2. -/
theorem conditionalBits_eq_windowSample {A C : Type*} [Fintype A] [Fintype C]
    (x : ℕ → A) (c : ℕ → C) {N : ℕ} (hN : 0 < N) :
    conditionalBits x c N =
      finiteConditionalEntropy (windowSampleLaw (fun t => (c t, x t)) N) / Real.log 2 := by
  classical
  let cx := fun t => (c t, x t)
  have ha := sampleLaw_log_mean cx N
  have hb := sampleLaw_log_mean c N
  unfold finiteConditionalEntropy
  rw [windowSampleLaw_fst, ← ha, ← hb]
  unfold conditionalBits
  rw [← sub_div, ← Finset.sum_sub_distrib, div_right_comm,
    Finset.sum_div _ _ (Real.log 2)]
  apply congrArg (fun s : ℝ => s / (N : ℝ))
  apply Finset.sum_congr rfl
  intro t ht
  have hp := sampleLaw_observed_pos c N t hN ht
  have hq := sampleLaw_observed_pos cx N t hN ht
  have he : -Real.log (windowSampleLaw cx N (cx t)) -
      -Real.log (windowSampleLaw c N (c t)) =
      Real.log (windowSampleLaw c N (c t)) - Real.log (windowSampleLaw cx N (cx t)) := by ring
  rw [he, ← Real.log_div hp.ne' hq.ne', ← Real.logb]
  congr 1
  rw [windowSampleLaw_eq_count, windowSampleLaw_eq_count,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hN.ne')]
  simp only [cx, Prod.mk.injEq]

/-- A horizon-dependent finite observation has a joint empirical limit
along a further subsequence of any cofinal cutoffs. -/
theorem exists_windowSample_limit {A : Type*} [Fintype A] (obs : ℕ → ℕ → A)
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : A → ℝ, (∀ a, 0 ≤ p a) ∧
      (∑ a, p a) = 1 ∧ ∀ a, Tendsto
        (fun n => windowSampleLaw (obs (cut (φ n))) (cut (φ n)) a) atTop (𝓝 (p a)) := by
  classical
  let : Encodable A := Fintype.toEncodable A
  let u : ℕ → (A → unitInterval) := fun n a =>
    ⟨windowSampleLaw (obs (cut n)) (cut n) a, frequency_mem_unitInterval _ _⟩
  have hc : IsCompact (Set.univ : Set (A → unitInterval)) := isCompact_univ
  let : MetricSpace (A → unitInterval) := PiCountable.metricSpace
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    hc.tendsto_subseq (x := u) (fun n => Set.mem_univ (u n))
  let p (a : A) := (v a : ℝ)
  have hp (a : A) : Tendsto
      (fun n => windowSampleLaw (obs (cut (φ n))) (cut (φ n)) a) atTop (𝓝 (p a)) := by
    have hi : Tendsto (fun n => u (φ n) a) atTop (𝓝 (v a)) := (tendsto_pi_nhds.1 hv) a
    exact (continuous_subtype_val.tendsto (v a)).comp hi
  have hsum := tendsto_finsetSum (Finset.univ : Finset A) (fun a _ => hp a)
  have hnorm : ∀ᶠ n in atTop, ∑ a, windowSampleLaw (obs (cut (φ n))) (cut (φ n)) a = 1 := by
    filter_upwards [(hcut.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)]
      with n hn
    exact windowSampleLaw_sum _ hn
  exact ⟨φ, hφ, p, (fun a => (v a).property.1),
    tendsto_nhds_unique hsum (tendsto_const_nhds.congr' (hnorm.mono (fun _ h => h.symm))), hp⟩

/-- A finite joint sample limit integrates every fixed score. -/
theorem windowSample_limit_score {A : Type*} [Fintype A]
    (obs : ℕ → ℕ → A) (cut : ℕ → ℕ) (p : A → ℝ)
    (hlim : ∀ a, Tendsto (fun n => windowSampleLaw (obs (cut n)) (cut n) a)
      atTop (𝓝 (p a))) (G : A → ℝ) :
    Tendsto (fun n => (∑ t ∈ Finset.Icc 1 (cut n), G (obs (cut n) t)) / (cut n : ℝ))
      atTop (𝓝 (∑ a, p a * G a)) := by
  simp only [windowSample_mean]
  exact tendsto_finsetSum (Finset.univ : Finset A) (fun a _ => (hlim a).mul_const (G a))

/-- The joint limit passes through a map of finite observation alphabets. -/
theorem windowSample_projection_limit {A B : Type*} [Fintype A] [Fintype B]
    (obs : ℕ → ℕ → A) (cut : ℕ → ℕ) (p : A → ℝ)
    (hlim : ∀ a, Tendsto (fun n => windowSampleLaw (obs (cut n)) (cut n) a)
      atTop (𝓝 (p a))) (f : A → B) (b : B) :
    Tendsto (fun n => windowSampleLaw (f ∘ obs (cut n)) (cut n) b)
      atTop (𝓝 (projected_law p f b)) := by
  classical
  simp only [windowSampleLaw_map, projected_law]
  apply tendsto_finsetSum
  intro a _
  by_cases h : f a = b
  · simpa only [h, ite_true] using hlim a
  · simpa only [h, ite_false] using (tendsto_const_nhds (x := (0 : ℝ)))

end

end

section
open Agafonov.Algthermo Filter Topology
noncomputable section

/-- Restriction to an activity phase retains the source frequency
after weighting by the phase's mass. -/
theorem windowPhase_mass_error_tendsto {X : Type*} (x : ℕ → X) (a : X) (q : ℝ)
    (hq : 0 ≤ q ∧ q ≤ 1)
    (hx : Tendsto (frequency (fun t => x t = a)) atTop (𝓝 q))
    (D : Finset ℕ) (hD : ∀ i ∈ D, 0 < i) (s : D → Bool) :
    Tendsto (fun N => windowSampleLaw (fun t => (x t, windowPhaseCode D N t)) N (a,s) -
      q * windowSampleLaw (windowPhaseCode D N) N s) atTop (𝓝 0) := by
  classical
  let v (t : ℕ) : ℝ := (if x t = a then 1 else 0) - q
  have hv (t : ℕ) : |v t| ≤ 1 := by
    unfold v
    split <;> exact abs_le.mpr ⟨by linarith [hq.1, hq.2], by linarith [hq.1, hq.2]⟩
  have hz : Tendsto (scalarCesaro v) atTop (𝓝 0) := by
    have ht := hx.sub (tendsto_const_nhds (x := q))
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [event_frequency_eq_sum]
    unfold scalarCesaro v
    rw [Finset.sum_sub_distrib, sub_div]
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (show N ≠ 0 by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (N : ℝ) q,
      mul_div_assoc q (N : ℝ), div_self hn, mul_one]
  let S := windowPhaseDecode D s
  have hS : S ⊆ D := Finset.filter_subset _ _
  have H := tendsto_intervalSum_scaled_zero v 1 zero_le_one hv hz
    (activityLower D S) (activityUpper S) (activityUpper_le S)
  refine H.congr fun N => ?_
  rw [windowSampleLaw_eq_count, windowSampleLaw_eq_count, ← mul_div_assoc, ← sub_div]
  have hs : (Finset.Icc 1 N).filter (fun t => windowPhaseCode D N t = s) =
      Finset.Ioc (activityLower D S N) (activityUpper S N) := by
    rw [← affineWindowActivity_sample_eq D S N hD hS]
    ext t
    simp only [Finset.mem_filter, windowPhaseCode_eq_iff, S]
  rw [← hs]
  congr 1
  unfold v
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  have he : ((Finset.Icc 1 N).filter (fun t => windowPhaseCode D N t = s)).filter
      (fun t => x t = a) =
      (Finset.Icc 1 N).filter (fun t => (x t, windowPhaseCode D N t) = (a,s)) := by
    ext t
    simp only [Finset.mem_filter, Prod.mk.injEq]
    tauto
  rw [he]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [mul_comm _ q]
  refine congrArg₂ (fun a b : ℝ => a - q * b) ?_ ?_
  all_goals
    apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
    ext t
    simp only [Finset.mem_filter]

end

end

end Agafonov.Algthermo.Affine
