module
public import Agafonov.Algthermo.AffineProbeScores
public import Agafonov.Algthermo.ChannelDeficitTilt
public import Agafonov.Algthermo.NormalOutput
public import Agafonov.Algthermo.NullKernelProgressions
public import Agafonov.Algthermo.SelectionRanks
public import Agafonov.Algthermo.UniformProjection
public import Agafonov.Algthermo.Affine.AffineWindowPacking
public import Agafonov.Algthermo.Affine.ClockInitialState
public import Agafonov.Algthermo.Affine.InformationPacking
public import Agafonov.Kamae1973.SectionFiveFactorEntropy
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Empirical laws for affine orthogonality with clocks

For KR §2, a finite joint limit law records the original mask, the source
coordinates, and the finite initial descriptions of the clocks. Orthogonality
gives a uniform product source conditional on the original mask. The cost of
the clock information is then charged to the initial descriptions.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A cofinal sequence of cutoffs admits a further empirical limit on any
finite observation alphabet. -/
theorem exists_affine_observation_limit {E : Type*} [Fintype E]
    (obs : ℕ → E) (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : E → ℝ, (∀ e, 0 ≤ p e) ∧
      (∑ e, p e) = 1 ∧ ∀ e,
        Tendsto (fun n => frequency (fun t => obs t = e) (cut (φ n)))
          atTop (𝓝 (p e)) := by
  classical
  let : Encodable E := Fintype.toEncodable E
  let u : ℕ → (E → unitInterval) := fun n e =>
    ⟨frequency (fun t => obs t = e) (cut n), frequency_mem_unitInterval _ _⟩
  have hcompact : IsCompact (Set.univ : Set (E → unitInterval)) := isCompact_univ
  let : MetricSpace (E → unitInterval) := PiCountable.metricSpace
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    hcompact.tendsto_subseq (x := u) (fun n => Set.mem_univ (u n))
  let p (e : E) := (v e : ℝ)
  have hlim (e : E) : Tendsto (fun n => frequency (fun t => obs t = e) (cut (φ n)))
      atTop (𝓝 (p e)) := by
    have hcoord : Tendsto (fun n => u (φ n) e) atTop (𝓝 (v e)) := by
      simpa only [Function.comp_apply] using (tendsto_pi_nhds.1 hv) e
    exact (continuous_subtype_val.tendsto (v e)).comp hcoord
  have hsum := tendsto_finsetSum (Finset.univ : Finset E) (fun e _ => hlim e)
  have hone : ∀ᶠ n in atTop, (∑ e, frequency (fun t => obs t = e) (cut (φ n))) = 1 := by
    filter_upwards [(hcut.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)]
      with n hn
    have hpos : 0 < cut (φ n) := hn
    calc
      _ = (∑ _t ∈ Finset.range (cut (φ n)), (1 : ℝ)) / (cut (φ n) : ℝ) := by
        simpa only [mul_one] using (affineEmpiricalScore_eq obs (fun _ => 1) (cut (φ n))).symm
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          div_self (Nat.cast_ne_zero.mpr hpos.ne')]
  exact ⟨φ, hφ, p, (fun e => (v e).property.1),
    tendsto_nhds_unique hsum (tendsto_const_nhds.congr' (hone.mono fun _ hn => hn.symm)), hlim⟩

/-- A finite empirical limit integrates every fixed score on the observation
alphabet. -/
theorem affine_observation_limit_score {E : Type*} [Fintype E]
    (obs : ℕ → E) (cut : ℕ → ℕ) (p : E → ℝ)
    (hlim : ∀ e, Tendsto (fun n => frequency (fun t => obs t = e) (cut n))
      atTop (𝓝 (p e))) (G : E → ℝ) :
    Tendsto (fun n => scalarCesaro (fun t => G (obs t)) (cut n))
      atTop (𝓝 (∑ e, p e * G e)) := by
  simp only [scalarCesaro, affineEmpiricalScore_eq]
  exact tendsto_finsetSum (Finset.univ : Finset E) (fun e _ => (hlim e).mul_const (G e))

/-- A score of a projection can be integrated by pulling it back to the
original joint law. -/
private theorem sum_projected_law_mul {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (f : A → B) (G : B → ℝ) :
    (∑ b, projected_law p f b * G b) = ∑ a, p a * G (f a) := by
  classical
  unfold projected_law
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul, eq_comm]

/-- In a limit law with an arbitrary extra observation, the source marginal
conditional on the original affine mask trace is uniform. -/
theorem affine_observation_source_mask_factorization
    {α Y : Type*} [Fintype α] [Fintype Y] {b m s : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : JointAll x)
    (z : ℕ → α) (hz : AffineOrthogonal z)
    (f : Fin m → AffineForm) (hf : Function.Injective f) (g : Fin s → AffineForm)
    (y : ℕ → Y) (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop)
    (p : ((Fin m → Fin b) × Y) × (Fin s → α) → ℝ)
    (hlim : ∀ a, Tendsto (fun n => frequency (fun t =>
      ((fun i => x ((f i).cell t), y t), fun j => z ((g j).cell t)) = a) (cut n))
      atTop (𝓝 (p a))) :
    ∀ a c, (∑ y', p ((a, y'), c)) =
      finiteSndMarginal p c / (b : ℝ) ^ m := by
  classical
  let obs (t : ℕ) := ((fun i => x ((f i).cell t), y t), fun j => z ((g j).cell t))
  let π : ((Fin m → Fin b) × Y) × (Fin s → α) → (Fin m → Fin b) × (Fin s → α) :=
    fun e => (e.1.1, e.2)
  let q := projected_law p π
  have hq (a : Fin m → Fin b) (c : Fin s → α) :
      q (a, c) = ∑ y', p ((a, y'), c) := by
    unfold q projected_law
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [π, Prod.mk.injEq]
    have hinner (a' : Fin m → Fin b) (y' : Y) :
        (∑ c', if a' = a ∧ c' = c then p ((a', y'), c') else 0) =
          if a' = a then p ((a', y'), c) else 0 := by
      by_cases h : a' = a <;> simp [h]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp
  intro a c
  let G (e : (Fin m → Fin b) × (Fin s → α)) :=
    centeredSourceWord a e.1 * (if e.2 = c then 1 else 0)
  have hscore := affine_observation_limit_score obs cut p hlim (G ∘ π)
  have hAO := (hz b hb x hx m s f g hf (centeredSourceWord a)
    (fun e => if e = c then 1 else 0) (centeredSourceWord_sum a)).comp hcut
  have h0 : (∑ e, p e * G (π e)) = 0 := tendsto_nhds_unique hscore hAO
  have h0' : (∑ e, q e * G e) = 0 := (sum_projected_law_mul p π G).trans h0
  rw [Fintype.sum_prod_type] at h0'
  have hinner (u : Fin m → Fin b) :
      (∑ c', q (u, c') * G (u, c')) = q (u, c) * centeredSourceWord a u := by
    simp [G, mul_ite]
  simp_rw [hinner, centeredSourceWord, mul_sub, mul_one, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0'
  let M := (b : ℝ) ^ m
  have hM : M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))
  have hmass : (∑ u, q (u, c)) = finiteSndMarginal p c := by
    simp only [hq, finiteSndMarginal, Fintype.sum_prod_type]
  rw [← hq]
  apply (eq_div_iff hM).2
  exact (sub_eq_zero.mp h0').trans hmass

/-- The squared mean of a score under a probability vector is bounded by
its weighted second moment. -/
private theorem sq_weighted_mean_le {P : Type*} [Fintype P]
    (w H : P → ℝ) (hw : ∀ c, 0 ≤ w c) (hs : ∑ c, w c = 1) :
    (∑ c, w c * H c) ^ 2 ≤ ∑ c, w c * H c ^ 2 := by
  simpa only [channelMoment, mul_one, one_pow, hs] using
    channelMoment_cauchySchwarz w H (fun _ => 1) hw

/-- Conditionally uniform source words admit the covariance decomposition
and the conditional information packing bound. -/
private theorem affine_phase_covariance_decomposition
    {A P Y J : Type*} [Fintype A] [Nonempty A] [Fintype P] [Fintype Y] [Fintype J]
    {m s K : ℕ} (p : ((Fin m → A) × Y) × P → ℝ)
    (hp : ∀ z, 0 ≤ p z)
    (hfactor : ∀ a c, (∑ y, p ((a, y), c)) =
      finiteSndMarginal p c / (Fintype.card A : ℝ) ^ m)
    (f : J → Fin s → Fin m) (hf : ∀ j, Function.Injective (f j))
    (hoverlap : ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (f j)).card ≤ K)
    (u : J → (Fin s → A) → ℝ) (v : P → J → Y → ℝ)
    (hu : ∀ j, ∑ a, u j a = 0) (hU : ∀ j a, |u j a| ≤ 1)
    (hV : ∀ c j y, |v c j y| ≤ 1) :
    let w := finiteSndMarginal p
    let q (c : P) (z : (Fin m → A) × Y) := p (z, c) / w c
    ∃ C : P → J → ℝ,
      (∀ c j, w c * C c j =
        ∑ z, p (z, c) * (u j (fun i => z.1 (f j i)) * v c j z.2)) ∧
      (∀ c j, (∀ y, v c j y = 0) → C c j = 0) ∧
      (∑ c, w c * ∑ j, C c j ^ 2) ≤
        2 * (K : ℝ) * ∑ c, w c * finiteLawEntropy (finiteSndMarginal (q c)) := by
  classical
  let w := finiteSndMarginal p
  let q (c : P) (z : (Fin m → A) × Y) := p (z, c) / w c
  let pr (j : J) (z : (Fin m → A) × Y) := ((fun i => z.1 (f j i)), z.2)
  let cov (c : P) (j : J) := finiteCovariance (projected_law (q c) (pr j)) (u j) (v c j)
  have hw (c : P) : 0 ≤ w c := finiteSndMarginal_nonneg p hp c
  have hq0 (c : P) (_hc : 0 < w c) (z : (Fin m → A) × Y) : 0 ≤ q c z :=
    div_nonneg (hp _) (hw c)
  have hq1 (c : P) (hc : 0 < w c) : (∑ z, q c z) = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self hc.ne'
  have hqu (c : P) (hc : 0 < w c) (a : Fin m → A) :
      finiteFstMarginal (q c) a = 1 / (Fintype.card A : ℝ) ^ m := by
    unfold finiteFstMarginal q
    rw [← Finset.sum_div, hfactor]
    change (w c / (Fintype.card A : ℝ) ^ m) / w c = _
    rw [div_right_comm, div_self hc.ne']
  have hmul (c : P) (z : (Fin m → A) × Y) : w c * q c z = p (z, c) := by
    by_cases hc : w c = 0
    · have hz := (joint_le_finiteSndMarginal p hp z c).trans (le_of_eq hc)
      simp only [hc, zero_mul, le_antisymm hz (hp _)]
    · unfold q
      rw [mul_comm, div_mul_cancel₀ _ hc]
  have hmean (c : P) (hc : 0 < w c) (j : J) :
      (∑ a, finiteFstMarginal (projected_law (q c) (pr j)) a * u j a) = 0 := by
    have hproj (a : Fin s → A) :
        finiteFstMarginal (projected_law (q c) (pr j)) a =
          1 / (Fintype.card A : ℝ) ^ s := by
      change (∑ y, projected_law (q c) (pr j) (a, y)) = _
      rw [← projected_law_fst, projected_law_comp]
      rw [← show projected_law (projected_law (q c) Prod.fst) (fun x => x ∘ f j) =
          projected_law (q c) (Prod.fst ∘ pr j) from projected_law_comp (q c) _ _]
      have H : projected_law (q c) Prod.fst =
          fun _ => 1 / (Fintype.card A : ℝ) ^ m := by
        funext z
        rw [projected_law_fst]
        exact hqu c hc z
      rw [H]
      simpa only [projected_law, Fintype.card_fin] using uniform_projection (f j) (hf j) a
    simp_rw [hproj]
    rw [← Finset.mul_sum, hu, mul_zero]
  have heq (c : P) (j : J) :
      w c * cov c j = ∑ z, p (z, c) * (u j (fun i => z.1 (f j i)) * v c j z.2) := by
    by_cases hc : 0 < w c
    · unfold cov
      rw [finiteCovariance_eq_mixed_mean _ _ _ (hmean c hc j),
        sum_projected_law_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [← mul_assoc, hmul]
    · have hz : w c = 0 := le_antisymm (le_of_not_gt hc) (hw c)
      rw [hz, zero_mul]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro z _
      have hz' : p (z, c) = 0 := by simpa only [hz, zero_mul] using (hmul c z).symm
      rw [hz', zero_mul]
  refine ⟨cov, heq, ?_, ?_⟩
  · intro c j hz
    simp [cov, finiteCovariance, hz]
  · exact weighted_uniform_window_covariance_sq_le w hw q hq0 hq1 hqu f hf hoverlap
      (fun _ => u) v (fun _ => hU) hV

/-- If the source is uniform conditional on the original mask phase, the
squared mixed scores across shifted source windows are bounded by the
logarithmic size of the extra observation. -/
theorem affine_clock_mixed_scores_sq_le
    {A P Y J : Type*} [Fintype A] [Nonempty A] [Fintype P] [Fintype Y] [Fintype J]
    {m s K : ℕ} (p : ((Fin m → A) × Y) × P → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (hfactor : ∀ a c, (∑ y, p ((a, y), c)) =
      finiteSndMarginal p c / (Fintype.card A : ℝ) ^ m)
    (f : J → Fin s → Fin m) (hf : ∀ j, Function.Injective (f j))
    (hoverlap : ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (f j)).card ≤ K)
    (u : J → (Fin s → A) → ℝ) (v : P → J → Y → ℝ)
    (hu : ∀ j, ∑ a, u j a = 0) (hU : ∀ j a, |u j a| ≤ 1)
    (hV : ∀ c j y, |v c j y| ≤ 1) :
    (∑ j, (∑ z, p z * (u j (fun i => z.1.1 (f j i)) * v z.2 j z.1.2)) ^ 2) ≤
      2 * (K : ℝ) * Real.log (Fintype.card Y : ℝ) := by
  classical
  let w := finiteSndMarginal p
  let q (c : P) (z : (Fin m → A) × Y) := p (z, c) / w c
  have hw (c : P) : 0 ≤ w c := finiteSndMarginal_nonneg p hp c
  have hws : (∑ c, w c) = 1 := finiteSndMarginal_sum p hs
  have hq0 (c : P) (z : (Fin m → A) × Y) : 0 ≤ q c z := div_nonneg (hp _) (hw c)
  have hq1 (c : P) (hc : 0 < w c) : (∑ z, q c z) = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self hc.ne'
  obtain ⟨cov, heq, _, hpack⟩ :=
    affine_phase_covariance_decomposition p hp hfactor f hf hoverlap u v hu hU hV
  have hJ (j : J) : (∑ z, p z * (u j (fun i => z.1.1 (f j i)) * v z.2 j z.1.2)) =
      ∑ c, w c * cov c j := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => (heq c j).symm)
  have hentropy : (∑ c, w c * finiteLawEntropy (finiteSndMarginal (q c))) ≤
      Real.log (Fintype.card Y : ℝ) := by
    calc
      _ ≤ ∑ c, w c * Real.log (Fintype.card Y : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : 0 < w c
        · apply mul_le_mul_of_nonneg_left _ (hw c)
          simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
            (Kamae1973.finiteLawEntropy_le_log_ncard_of_support
              (finiteSndMarginal (q c)) Set.univ Set.finite_univ
              (finiteSndMarginal_nonneg _ (hq0 c))
              (finiteSndMarginal_sum _ (hq1 c hc)) (fun _ _ => Set.mem_univ _))
        · simp only [le_antisymm (le_of_not_gt hc) (hw c), zero_mul, le_refl]
      _ = _ := by rw [← Finset.sum_mul, hws, one_mul]
  calc
    _ ≤ ∑ j, ∑ c, w c * cov c j ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [hJ]
      exact sq_weighted_mean_le w (fun c => cov c j) hw hws
    _ = ∑ c, w c * ∑ j, cov c j ^ 2 := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ 2 * (K : ℝ) * ∑ c, w c * finiteLawEntropy (finiteSndMarginal (q c)) := hpack
    _ ≤ _ := mul_le_mul_of_nonneg_left hentropy (mul_nonneg zero_le_two (Nat.cast_nonneg _))

/-- A total mixed score across activity phases obeys the same information
packing bound scaled by the expected number of active windows. -/
theorem affine_active_mixed_score_sq_le
    {A P Y J : Type*} [Fintype A] [Nonempty A] [Fintype P] [Fintype Y] [Fintype J]
    {m s K : ℕ} (p : ((Fin m → A) × Y) × P → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hfactor : ∀ a c, (∑ y, p ((a, y), c)) =
      finiteSndMarginal p c / (Fintype.card A : ℝ) ^ m)
    (f : J → Fin s → Fin m) (hf : ∀ j, Function.Injective (f j))
    (hoverlap : ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (f j)).card ≤ K)
    (u : J → (Fin s → A) → ℝ) (v : P → J → Y → ℝ)
    (hu : ∀ j, ∑ a, u j a = 0) (hU : ∀ j a, |u j a| ≤ 1)
    (hV : ∀ c j y, |v c j y| ≤ 1)
    (active : P → J → Prop) [∀ c, DecidablePred (active c)]
    (hactive : ∀ c j, ¬ active c j → ∀ y, v c j y = 0) :
    let w := finiteSndMarginal p
    let q (c : P) (z : (Fin m → A) × Y) := p (z, c) / w c
    (∑ j, ∑ z, p z * (u j (fun i => z.1.1 (f j i)) * v z.2 j z.1.2)) ^ 2 ≤
      (∑ c, w c * ((Finset.univ.filter (active c)).card : ℝ)) *
        (2 * (K : ℝ) * ∑ c, w c * finiteLawEntropy (finiteSndMarginal (q c))) := by
  classical
  let w := finiteSndMarginal p
  let W (a : P × J) := if active a.1 a.2 then w a.1 else 0
  obtain ⟨C, hC, hzero, hpack⟩ :=
    affine_phase_covariance_decomposition p hp hfactor f hf hoverlap u v hu hU hV
  have hW (a : P × J) : 0 ≤ W a := by
    unfold W
    split
    · exact finiteSndMarginal_nonneg p hp a.1
    · exact le_rfl
  have hdesc (G : ℝ → ℝ) (hG : G 0 = 0) :
      (∑ a : P × J, W a * G (C a.1 a.2)) = ∑ c, w c * ∑ j, G (C c j) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : active c j
    · simp only [W, hj, ite_true]
    · simp only [W, hj, ite_false, hzero c j (hactive c j hj), hG, mul_zero]
  have hmass : (∑ a : P × J, W a) =
      ∑ c, w c * ((Finset.univ.filter (active c)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    simp only [W, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hscore : (∑ a : P × J, W a * C a.1 a.2) =
      ∑ j, ∑ z, p z * (u j (fun i => z.1.1 (f j i)) * v z.2 j z.1.2) := by
    have hmix (j : J) :
        (∑ c, w c * C c j) = ∑ z, p z * (u j (fun i => z.1.1 (f j i)) * v z.2 j z.1.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => hC c j)
    calc
      _ = ∑ c, w c * ∑ j, C c j := hdesc id rfl
      _ = ∑ c, ∑ j, w c * C c j := by simp only [Finset.mul_sum]
      _ = ∑ j, ∑ c, w c * C c j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun j _ => hmix j)
  have H := channelMoment_cauchySchwarz W (fun _ => 1) (fun a => C a.1 a.2) hW
  simp only [channelMoment, one_mul, one_pow, mul_one] at H
  rw [hscore, hmass, hdesc (fun r => r ^ 2) (by simp)] at H
  have hmass0 : 0 ≤ ∑ c, w c * ((Finset.univ.filter (active c)).card : ℝ) := by
    rw [← hmass]
    exact Finset.sum_nonneg (fun a _ => hW a)
  exact H.trans (mul_le_mul_of_nonneg_left hpack hmass0)

/-- The average entropy of the conditional window marginals is the
conditional entropy of the phase/window marginal. -/
theorem finitePhaseConditionalEntropy_eq
    {A P Y : Type*} [Fintype A] [Fintype P] [Fintype Y]
    (p : (A × Y) × P → ℝ) (hp : ∀ z, 0 ≤ p z) :
    let w := finiteSndMarginal p
    let q (c : P) (z : A × Y) := p (z, c) / w c
    (∑ c, w c * finiteLawEntropy (finiteSndMarginal (q c))) =
      finiteConditionalEntropy (fun cy : P × Y => ∑ a, p ((a, cy.2), cy.1)) := by
  classical
  let w := finiteSndMarginal p
  let q (c : P) (z : A × Y) := p (z, c) / w c
  let M (cy : P × Y) := ∑ a, p ((a, cy.2), cy.1)
  have hm : finiteFstMarginal M = w := by
    funext c
    unfold finiteFstMarginal M w finiteSndMarginal
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hrow (c : P) (y : Y) : w c * finiteSndMarginal (q c) y = M (c, y) := by
    unfold finiteSndMarginal q M
    rw [← Finset.sum_div]
    by_cases hc : w c = 0
    · have hz (a : A) : p ((a, y), c) = 0 :=
        le_antisymm ((joint_le_finiteSndMarginal p hp (a, y) c).trans (le_of_eq hc)) (hp _)
      simp only [hc, zero_mul, hz, Finset.sum_const_zero]
    · rw [mul_comm, div_mul_cancel₀ _ hc]
  change (∑ c, w c * finiteLawEntropy (finiteSndMarginal (q c))) = finiteConditionalEntropy M
  unfold finiteConditionalEntropy
  rw [hm]
  simp only [finiteLawEntropy]
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : w c = 0
  · simp only [← hrow, hc, zero_mul, Real.negMulLog_zero, Finset.sum_const_zero, sub_zero]
  · have hsum : (∑ y, finiteSndMarginal (q c) y) = 1 := by
      apply finiteSndMarginal_sum
      unfold q
      rw [← Finset.sum_div]
      exact div_self hc
    simp only [← hrow, Real.negMulLog_mul, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul]
    ring

/-- A fixed shift has no effect on the limit of bounded Cesàro means, even
when convergence is known only on the chosen cofinal cutoffs. -/
private theorem scalarCesaro_shift_on_cutoffs
    (G : ℕ → ℝ) (hG : ∀ t, |G t| ≤ 1) (j : ℕ)
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop) (δ : ℝ)
    (hlim : Tendsto (fun n => scalarCesaro G (cut n)) atTop (𝓝 δ)) :
    Tendsto (fun n => scalarCesaro (fun t => G (t + j)) (cut n)) atTop (𝓝 δ) := by
  have hwindow (k : ℕ) : |∑ i ∈ Finset.range j, G (k + i)| ≤ (j : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range j, |G (k + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hG (k + i))
      _ = _ := by simp
  have hbound (N : ℕ) :
      |scalarCesaro (fun t => G (t + j)) N - scalarCesaro G N| ≤
        (2 * (j : ℝ)) / (N : ℝ) := by
    have hp := Finset.sum_range_add G j N
    have hq := Finset.sum_range_add G N j
    rw [Nat.add_comm j N] at hp
    have hsum :
        (∑ t ∈ Finset.range N, G (t + j)) - (∑ t ∈ Finset.range N, G t) =
          (∑ t ∈ Finset.range j, G (N + t)) - ∑ t ∈ Finset.range j, G t := by
      simp only [Nat.add_comm _ j]
      linarith only [hp, hq]
    unfold scalarCesaro
    rw [← sub_div, hsum, abs_div, show |(N : ℝ)| = (N : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg N)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    calc
      _ ≤ |∑ t ∈ Finset.range j, G (N + t)| + |∑ t ∈ Finset.range j, G t| := abs_sub _ _
      _ ≤ (j : ℝ) + (j : ℝ) := add_le_add (hwindow N) (by simpa only [zero_add] using hwindow 0)
      _ = _ := (two_mul _).symm
  have herr : Tendsto (fun n => (2 * (j : ℝ)) / (cut n : ℝ)) atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat (2 * (j : ℝ))).comp hcut
  have hdiff : Tendsto (fun n =>
      scalarCesaro (fun t => G (t + j)) (cut n) - scalarCesaro G (cut n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero (fun _ => abs_nonneg _) (fun n => hbound (cut n)) herr)
  have H := hlim.add hdiff
  rw [add_zero] at H
  exact H.congr (fun _ => by ring)

/-- A common subsequential mixed limit of an affine source test against
clock zero tests obeys the finite-window packing bound. The source slots
may share a master form across different shifts, with multiplicity at most
`K`. The mask phase records all observations determining the increments. -/
theorem affine_clock_subseq_score_sq_le
    {α I : Type*} [Fintype α] [Fintype I] {b r s m p L K : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : JointAll x)
    (z : ℕ → α) (hz : AffineOrthogonal z)
    (f : Fin r → AffineForm) (g : Fin s → AffineForm)
    (F : Fin m → AffineForm) (hF : Function.Injective F) (B : Fin p → AffineForm)
    (slot : Fin L → Fin r → Fin m) (hslot : ∀ j, Function.Injective (slot j))
    (maskSlot : Fin L → Fin s → Fin p)
    (hsource : ∀ t j i, (F (slot j i)).cell t = (f i).cell (t + j.val))
    (hmask : ∀ t j i, (B (maskSlot j i)).cell t = (g i).cell (t + j.val))
    (hoverlap : ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (slot j)).card ≤ K)
    (D : I → ℕ) (X : I → ℕ → ℤ) (step : I → (Fin s → α) → ℤ)
    (hD : ∀ i t, |X i (t + 1) - X i t| ≤ (D i : ℤ))
    (hstep : ∀ i t, X i (t + 1) - X i t = step i (fun a => z ((g a).cell t)))
    (u : (Fin r → Fin b) → ℝ) (v : (Fin s → α) → (I → Bool) → ℝ)
    (hu : ∑ a, u a = 0) (hU : ∀ a, |u a| ≤ 1) (hV : ∀ a q, |v a q| ≤ 1)
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop) (δ : ℝ)
    (hlim : Tendsto (fun n => scalarCesaro
      (fun t => u (fun i => x ((f i).cell t)) *
        v (fun i => z ((g i).cell t)) (fun i => decide (X i t = 0))) (cut n)) atTop (𝓝 δ)) :
    (L : ℝ) * δ ^ 2 ≤ 2 * (K : ℝ) *
      Real.log (Fintype.card (∀ i, ClockInitialState (D i) L) : ℝ) := by
  classical
  let : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  let Y := ∀ i, ClockInitialState (D i) L
  let ini (t : ℕ) : Y := fun i => clockInitialCode (D i) L (X i t)
  let obs (t : ℕ) := ((fun i => x ((F i).cell t), ini t), fun j => z ((B j).cell t))
  obtain ⟨φ, hφ, μ, hμ, hμ1, hμlim⟩ := exists_affine_observation_limit obs cut hcut
  let σ (n : ℕ) := cut (φ n)
  have hσ : Tendsto σ atTop atTop := hcut.comp hφ.tendsto_atTop
  have hfactor := affine_observation_source_mask_factorization hb x hx z hz F hF B
    ini σ hσ μ hμlim
  let V (c : Fin p → α) (j : Fin L) (y : Y) :=
    v (fun i => c (maskSlot j i))
      (fun i => clockZeroDecode (y i) (fun k => step i (fun a => c (maskSlot k a))) j)
  let G (t : ℕ) := u (fun i => x ((f i).cell t)) *
    v (fun i => z ((g i).cell t)) (fun i => decide (X i t = 0))
  have hG (t : ℕ) : |G t| ≤ 1 := by
    rw [show G t = u (fun i => x ((f i).cell t)) *
      v (fun i => z ((g i).cell t)) (fun i => decide (X i t = 0)) from rfl, abs_mul]
    simpa only [one_mul] using (mul_le_mul (hU _) (hV _ _) (abs_nonneg _) zero_le_one)
  have hscore (j : Fin L) :
      (∑ e, μ e * (u (fun i => e.1.1 (slot j i)) * V e.2 j e.1.2)) = δ := by
    have hobs : (fun t => u (fun i => (obs t).1.1 (slot j i)) * V (obs t).2 j (obs t).1.2) =
        fun t => G (t + j.val) := by
      funext t
      dsimp only [obs, G, V]
      simp only [hsource, hmask]
      refine congrArg (fun flags : I → Bool =>
        u (fun i => x ((f i).cell (t + j.val))) *
          v (fun i => z ((g i).cell (t + j.val))) flags) ?_
      funext i
      have hinc : (fun k : Fin L => step i (fun a => z ((g a).cell (t + k.val)))) =
          clockIncrementWord (X i) t L := by
        funext k
        rw [← hstep, clockIncrementWord, Nat.add_assoc]
      rw [hinc]
      exact congrFun (clockZeroDecode_eq (X i) (D i) t L (hD i)) j
    have h := affine_observation_limit_score obs σ μ hμlim
      (fun e => u (fun i => e.1.1 (slot j i)) * V e.2 j e.1.2)
    rw [hobs] at h
    exact tendsto_nhds_unique h
      ((scalarCesaro_shift_on_cutoffs G hG j.val cut hcut δ hlim).comp hφ.tendsto_atTop)
  have hf' (a : Fin m → Fin b) (c : Fin p → α) :
      (∑ y, μ ((a, y), c)) = finiteSndMarginal μ c / (Fintype.card (Fin b) : ℝ) ^ m := by
    simpa only [Fintype.card_fin] using hfactor a c
  have H := affine_clock_mixed_scores_sq_le μ hμ hμ1 hf' slot hslot hoverlap
    (fun _ => u) V (fun _ => hu) (fun _ => hU) (fun _ _ _ => hV _ _)
  simpa only [hscore, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Y] using H

/-- List the distinct shifted source forms once, retaining the source slots
for every shift. A form is used in at most one shift for each source role. -/
private theorem affine_clock_source_slots {r L : ℕ}
    (f : Fin r → AffineForm) (hf : Function.Injective f) :
    ∃ (m : ℕ) (F : Fin m → AffineForm) (slot : Fin L → Fin r → Fin m),
      Function.Injective F ∧ (∀ j, Function.Injective (slot j)) ∧
        (∀ t j i, (F (slot j i)).cell t = (f i).cell (t + j.val)) ∧
        ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (slot j)).card ≤ r := by
  classical
  let shift (j : Fin L) (i : Fin r) := affineAtWindow (f i) 1 j.val Nat.zero_lt_one
  let S := Finset.univ.image (fun p : Fin L × Fin r => shift p.1 p.2)
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let F (a : Fin S.card) : AffineForm := (e.symm a).val
  let slot (j : Fin L) (i : Fin r) :=
    e ⟨shift j i, Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩⟩
  have hval (j : Fin L) (i : Fin r) : F (slot j i) = shift j i := by
    unfold F slot
    rw [Equiv.symm_apply_apply]
  have hF : Function.Injective F := Subtype.val_injective.comp e.symm.injective
  refine ⟨S.card, F, slot, hF, ?_, ?_, ?_⟩
  · intro j i k h
    apply hf
    apply affineAtWindow_source_injective (a := 1) (c := j.val) Nat.zero_lt_one
    exact (hval j i).symm.trans ((congrArg F h).trans (hval j k))
  · intro t j i
    rw [hval]
    unfold shift
    rw [affineAtWindow_cell, one_mul]
  · intro a
    let T := Finset.univ.filter fun j => a ∈ Finset.univ.image (slot j)
    have hT (j : T) : ∃ i, slot j.val i = a := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp j.property).2
      exact ⟨i, hi⟩
    choose role hrole using hT
    have hrole_inj : Function.Injective role := by
      intro j k h
      apply Subtype.ext
      apply Fin.ext
      have hj : shift j.val (role j) = F a :=
        (hval _ _).symm.trans (congrArg F (hrole j))
      have hk : shift k.val (role k) = F a :=
        (hval _ _).symm.trans (congrArg F (hrole k))
      have he : shift j.val (role k) = shift k.val (role k) :=
        (congrArg (shift j.val) h.symm).trans (hj.trans hk.symm)
      have hw : ((⟨1, Nat.zero_lt_one⟩ : {a : ℕ // 0 < a}), j.val.val) =
          (⟨1, Nat.zero_lt_one⟩, k.val.val) :=
        affineAtWindow_window_injective (f (role k)) he
      exact congrArg Prod.snd hw
    simpa only [T, Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective role hrole_inj

/-- The empirical means of an affine source test against the original mask
and any finite family of bounded-increment clock zero tests tend to zero.
The clock increments may be arbitrary fixed functions of the finite mask
trace. -/
theorem affine_clock_zero_tests_orthogonal
    {α I : Type*} [Fintype α] [Fintype I] {b r s : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : JointAll x)
    (z : ℕ → α) (hz : AffineOrthogonal z)
    (f : Fin r → AffineForm) (hf : Function.Injective f) (g : Fin s → AffineForm)
    (D : I → ℕ) (X : I → ℕ → ℤ) (step : I → (Fin s → α) → ℤ)
    (hD : ∀ i t, |X i (t + 1) - X i t| ≤ (D i : ℤ))
    (hstep : ∀ i t, X i (t + 1) - X i t = step i (fun a => z ((g a).cell t)))
    (u : (Fin r → Fin b) → ℝ) (v : (Fin s → α) → (I → Bool) → ℝ)
    (hu : ∑ a, u a = 0) (hU : ∀ a, |u a| ≤ 1) (hV : ∀ a q, |v a q| ≤ 1) :
    Tendsto (scalarCesaro (fun t => u (fun i => x ((f i).cell t)) *
      v (fun i => z ((g i).cell t)) (fun i => decide (X i t = 0)))) atTop (𝓝 0) := by
  classical
  let G (t : ℕ) := u (fun i => x ((f i).cell t)) *
    v (fun i => z ((g i).cell t)) (fun i => decide (X i t = 0))
  change Tendsto (scalarCesaro G) atTop (𝓝 0)
  by_contra hnot
  have hG (t : ℕ) : |G t| ≤ 1 := by
    unfold G
    rw [abs_mul]
    simpa only [one_mul] using (mul_le_mul (hU _) (hV _ _) (abs_nonneg _) zero_le_one)
  have hmean (N : ℕ) : scalarCesaro G N ∈ Set.Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    unfold scalarCesaro
    rw [abs_div, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]
    have H : |∑ t ∈ Finset.range N, G t| ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ t ∈ Finset.range N, |G t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hG t)
        _ = _ := by simp
    exact (div_le_div_of_nonneg_right H (Nat.cast_nonneg N)).trans (div_self_le_one _)
  have hn := fun H : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (scalarCesaro G n) 0 < ε =>
    hnot (Metric.tendsto_atTop.2 H)
  obtain ⟨ε, hε⟩ := not_forall.mp hn
  have hεpos : 0 < ε := by
    by_contra H
    exact hε (fun h => (H h).elim)
  have hbad (N : ℕ) : ∃ n ≥ N, ε ≤ dist (scalarCesaro G n) 0 := by
    by_contra H
    exact hε (fun _ => ⟨N, fun n hn' =>
      lt_of_not_ge (fun he => H ⟨n, hn', he⟩)⟩)
  choose cut hcut hfar using hbad
  have hcut' : Tendsto cut atTop atTop := tendsto_atTop.2 fun N =>
    (eventually_ge_atTop N).mono fun n hn' => hn'.trans (hcut n)
  have hcompact : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨δ, _, φ, hφ, hδ⟩ := hcompact.tendsto_subseq
    (x := fun n => scalarCesaro G (cut n)) (fun n => hmean (cut n))
  let σ := cut ∘ φ
  have hσ : Tendsto σ atTop atTop := hcut'.comp hφ.tendsto_atTop
  have hδlim : Tendsto (fun n => scalarCesaro G (σ n)) atTop (𝓝 δ) := hδ
  have hδabs : ε ≤ |δ| := by
    apply ge_of_tendsto hδlim.abs
    exact Eventually.of_forall fun n => by
      simpa only [σ, Function.comp_apply, Real.dist_eq, sub_zero] using hfar (φ n)
  have hsq (L : ℕ) : (L : ℝ) * δ ^ 2 ≤ 2 * (r : ℝ) *
      Real.log (Fintype.card (∀ i, ClockInitialState (D i) L) : ℝ) := by
    obtain ⟨m, F, slot, hF, hslot, hsource, hoverlap⟩ :=
      affine_clock_source_slots (L := L) f hf
    let e := Fintype.equivFin (Fin L × Fin s)
    let B (a : Fin (Fintype.card (Fin L × Fin s))) :=
      affineAtWindow (g (e.symm a).2) 1 (e.symm a).1.val Nat.zero_lt_one
    let maskSlot (j : Fin L) (i : Fin s) := e (j, i)
    have hmask (t : ℕ) (j : Fin L) (i : Fin s) :
        (B (maskSlot j i)).cell t = (g i).cell (t + j.val) := by
      simp only [B, maskSlot, Equiv.symm_apply_apply, affineAtWindow_cell, one_mul]
    exact affine_clock_subseq_score_sq_le hb x hx z hz f g F hF B slot hslot maskSlot
      hsource hmask hoverlap D X step hD hstep u v hu hU hV σ hσ δ hδlim
  let C := ∑ i, Real.log ((2 * D i + 2 : ℕ) : ℝ)
  have hL : Tendsto (fun L : ℕ => ((L + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun L : ℕ => Real.log ((L + 1 : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hL
    change Tendsto (fun L : ℕ =>
      Real.log ((L + 1 : ℕ) : ℝ) ^ 1 / (1 * ((L + 1 : ℕ) : ℝ) + -1)) atTop (𝓝 0) at h
    simpa only [pow_one, one_mul, Nat.cast_add, Nat.cast_one, add_neg_cancel_right] using h
  have hbudget : Tendsto (fun L : ℕ => 2 * (r : ℝ) *
      ((C + (Fintype.card I : ℝ) * Real.log ((L + 1 : ℕ) : ℝ)) / (L : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, zero_add, add_div] using
      ((tendsto_const_div_atTop_nhds_zero_nat C).add
        (hlog.const_mul (Fintype.card I : ℝ))).const_mul (2 * (r : ℝ))
  have hnonpos : δ ^ 2 ≤ 0 := by
    apply ge_of_tendsto hbudget
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < L from hL))).2
    rw [mul_comm (δ ^ 2)]
    exact (hsq L).trans (mul_le_mul_of_nonneg_left
      (log_clockInitialState_card_le D L) (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
  have hzero : δ = 0 := sq_eq_zero_iff.mp (le_antisymm hnonpos (sq_nonneg _))
  rw [hzero, abs_zero] at hδabs
  exact (not_le_of_gt hεpos) hδabs

end

end Agafonov.Algthermo.Affine
