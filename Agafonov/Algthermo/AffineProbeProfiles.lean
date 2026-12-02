import Agafonov.Algthermo.AffineEmpiricalMarginals
import Agafonov.Algthermo.AffineProbeScores
import Agafonov.Algthermo.SelectionRanks
import Mathlib.Logic.Encodable.Pi
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval

/-!
# Empirical profiles and affine probe capital

A failed coordinate of a finite sample has a cofinal nonuniform
limiting law. A conditional defect of an ordered block profile
is realized by the autonomous probe clock.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead AffineProbeSchedule
open scoped BigOperators

noncomputable section

/-- A failed empirical coordinate has a cofinal limiting probability
law on the entire finite observation alphabet, with that coordinate
different from its proposed limit. -/
theorem affineProfile_of_failed_frequency {D : Type*} [Fintype D]
    (y : ℕ → D) (z : D) (a : ℝ)
    (hnot : ¬ Tendsto (frequency (fun t => y t = z)) atTop (𝓝 a)) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∃ p : D → ℝ, (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧
        p z ≠ a ∧ ∀ w,
          Tendsto (fun n => frequency (fun t => y t = w) (f n))
            atTop (𝓝 (p w)) := by
  classical
  have hn := fun H : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dist (frequency (fun t => y t = z) n) a < ε =>
    hnot (Metric.tendsto_atTop.2 H)
  obtain ⟨ε, hε⟩ := not_forall.mp hn
  have hεpos : 0 < ε := by
    by_cases h : 0 < ε
    · exact h
    · exact (hε (fun he => (h he).elim)).elim
  have hex (N : ℕ) :
      ∃ n ≥ N, ε ≤ dist (frequency (fun t => y t = z) n) a := by
    by_cases H : ∃ n ≥ N, ε ≤ dist (frequency (fun t => y t = z) n) a
    · exact H
    · exact (hε (fun _ => ⟨N, fun n hn' =>
        lt_of_not_ge (fun he => H ⟨n, hn', he⟩)⟩)).elim
  let cut : ℕ → ℕ := fun n => Classical.choose (hex (n + 1))
  have hcut (n : ℕ) : n + 1 ≤ cut n := (Classical.choose_spec (hex (n + 1))).1
  have hbad (n : ℕ) : ε ≤ dist (frequency (fun t => y t = z) (cut n)) a :=
    (Classical.choose_spec (hex (n + 1))).2
  have hc : Tendsto cut atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact hn'.trans ((Nat.le_succ n).trans (hcut n))
  letI : Encodable D := Fintype.toEncodable D
  let u : ℕ → (D → unitInterval) := fun n w =>
    ⟨frequency (fun t => y t = w) (cut n),
      frequency_mem_unitInterval (fun t => y t = w) (cut n)⟩
  have hcompact : IsCompact (Set.univ : Set (D → unitInterval)) := isCompact_univ
  letI : MetricSpace (D → unitInterval) := PiCountable.metricSpace
  obtain ⟨v, _, φ, hφ, hv⟩ := hcompact.tendsto_subseq (x := u)
    (fun n => Set.mem_univ (u n))
  let f := cut ∘ φ
  let p : D → ℝ := fun w => (v w : ℝ)
  have hf : Tendsto f atTop atTop := hc.comp hφ.tendsto_atTop
  have hlim (w : D) :
      Tendsto (fun n => frequency (fun t => y t = w) (f n))
        atTop (𝓝 (p w)) := by
    have hcoord : Tendsto (fun n => u (φ n) w) atTop (𝓝 (v w)) := by
      have H := (tendsto_pi_nhds.1 hv) w
      simpa only [Function.comp_apply] using H
    exact (continuous_subtype_val.tendsto (v w)).comp hcoord
  have hsum : Tendsto (fun n => ∑ w, frequency (fun t => y t = w) (f n))
      atTop (𝓝 (∑ w, p w)) :=
    tendsto_finsetSum Finset.univ (fun w _ => hlim w)
  have hone (n : ℕ) : (∑ w, frequency (fun t => y t = w) (f n)) = 1 := by
    have hpos : 0 < f n := (Nat.succ_pos (φ n)).trans_le (hcut (φ n))
    calc
      _ = (∑ t ∈ Finset.range (f n), (1 : ℝ)) / (f n : ℝ) := by
        simpa only [mul_one] using (affineEmpiricalScore_eq y (fun _ => 1) (f n)).symm
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          div_self (Nat.cast_ne_zero.mpr hpos.ne')]
  have hsumone : (∑ w, p w) = 1 :=
    tendsto_nhds_unique hsum (tendsto_const_nhds.congr (fun n => (hone n).symm))
  have hne : p z ≠ a := by
    intro he
    have H := hlim z
    rw [he] at H
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 H ε hεpos
    exact (not_lt_of_ge (hbad (φ N))) (hN N le_rfl)
  exact ⟨f, hf, p, fun w => (v w).property.1, hsumone, hne, hlim⟩

/-- The common block alphabet, with no change in the physical alphabet. -/
def affineBlockCode (b d : ℕ) : (Fin d → Fin b) ≃ Fin (b ^ d) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Encoding an ordered family of equal length affine blocks. -/
def affineBlockSample {b r : ℕ} (d : ℕ) (x : ℕ → Fin b)
    (a c : Fin r → ℕ) (t : ℕ) : Fin r → Fin (b ^ d) :=
  fun i => affineBlockCode b d (fun u => x (c i + t * a i + u.val))

/-- A nonuniform limit of an ordered separated block sample supplies
an actual exponential winner. The last retained track is the leader;
the earlier tracks are captured during the first d clock phases. -/
theorem affineProbeGain_of_nonuniform_profile {b h r d : ℕ} (hb : 2 ≤ b)
    (hrh : r ≤ h) (hd : 0 < d)
    (x : ℕ → Fin b) (a c : Fin r → ℕ)
    (ha : StrictMono a) (hstride : ∀ i, d + d ≤ a i)
    (hc : ∀ i, d ≤ c i)
    (hsep : ∀ i j, i < j → c i + d ≤ c j)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (p : (Fin r → Fin (b ^ d)) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hs : (∑ w, p w) = 1)
    (hdef : ∃ w, p w ≠ (((b ^ d : ℕ) : ℝ) ^ r)⁻¹)
    (hlim : ∀ w, Tendsto
      (fun n => frequency (fun t => affineBlockSample d x a c t = w) (f n))
      atTop (𝓝 (p w))) :
    ∃ t q, ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h - 1),
      ExponentialGain (G.normalizedCapital x) := by
  classical
  have hK : 2 ≤ b ^ d := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    rw [hm, pow_add, pow_one]
    exact hb.trans (Nat.le_mul_of_pos_right b (Nat.pow_pos (by omega)))
  obtain ⟨j, hj, q, hmarg, hq, hmass, hrow⟩ :=
    orderedTrack_conditional_defect (by omega : 0 < b ^ d) r p hp hs hdef
  obtain ⟨e, he, hprofile⟩ :=
    orderedTrack_frequency_limit hmarg (affineBlockSample d x a c) f hlim
  obtain ⟨Q, hQ, hfair, hgain⟩ := orderedTrack_rational_predictor hK q hq hmass hrow
  let u := e (Fin.last j)
  have horder (i : Fin j) : e i.castSucc < u := by
    change (e i.castSucc).val < (e (Fin.last j)).val
    rw [he i.castSucc, he (Fin.last j)]
    exact i.isLt
  let S : AffineProbeSchedule j :=
    { warmup := c u - d
      period := a u
      period_pos := by have H := hstride u; omega
      offset := fun i => c (e i.castSucc)
      offset_le := fun i => by
        have H := hsep (e i.castSucc) u (horder i)
        omega
      stride := fun i => a (e i.castSucc)
      stride_le := fun i => (ha (horder i)).le }
  have hperiod : d + d ≤ S.period := hstride u
  have hstride' : ∀ i, d ≤ S.stride i := by
    intro i
    have H := hstride (e i.castSucc)
    change d ≤ a (e i.castSucc)
    omega
  let E := affineBlockCode b d
  let C : ProbeBuffer b j d ≃ (Fin j → Fin (b ^ d)) :=
    Equiv.piCongrRight (fun _ => E)
  let J : (ProbeBuffer b j d × (Fin d → Fin b)) ≃ (Fin (j + 1) → Fin (b ^ d)) :=
    (C.prodCongr E).trans ((Equiv.prodComm _ _).trans
      (Fin.snocEquiv (fun _ : Fin (j + 1) => Fin (b ^ d))))
  let Q' (v : ProbeBuffer b j d) (w : Fin d → Fin b) : ℚ := Q (C v) (E w)
  let p' (z : ProbeBuffer b j d × (Fin d → Fin b)) : ℝ := q (J z)
  have hQ' (v : ProbeBuffer b j d) (w : Fin d → Fin b) : 0 < Q' v w :=
    hQ (C v) (E w)
  have hfair' (v : ProbeBuffer b j d) : (∑ w, Q' v w) = 1 :=
    (E.sum_comp (Q (C v))).trans (hfair (C v))
  have hread (t : ℕ) :
      affineBlockSample d x a c t ∘ e =
        J (S.probeWagerContext (d := d) x t, S.probeWagerTarget (d := d) x t) := by
    let y := affineBlockSample d x a c t ∘ e
    change y = Fin.snoc (C (S.probeWagerContext x t)) (E (S.probeWagerTarget x t))
    have hctx : Fin.init y = C (S.probeWagerContext x t) := by
      funext i
      rfl
    have htarget : y (Fin.last j) = E (S.probeWagerTarget x t) := by
      change E (fun v : Fin d => x (c u + t * a u + v.val)) =
        E (fun v : Fin d => x ((c u - d) + t * a u + d + v.val))
      apply congrArg E
      funext v
      apply congrArg x
      have H := hc u
      omega
    calc
      y = Fin.snoc (Fin.init y) (y (Fin.last j)) := (Fin.snoc_init_self y).symm
      _ = _ := by rw [hctx, htarget]
  have hlim' (z : ProbeBuffer b j d × (Fin d → Fin b)) :
      Tendsto (fun n => frequency (fun t =>
        (S.probeWagerContext x t, S.probeWagerTarget x t) = z) (f n))
        atTop (𝓝 (p' z)) := by
    have H := hprofile (J z)
    have hevent : (fun t => affineBlockSample d x a c t ∘ e = J z) =
        (fun t => (S.probeWagerContext (d := d) x t, S.probeWagerTarget (d := d) x t) = z) := by
      funext t
      apply propext
      rw [hread t]
      exact ⟨fun ht => J.injective ht, fun ht => congrArg J ht⟩
    rw [hevent] at H
    exact H
  have hscore : 0 < ∑ z, p' z * Real.log ((b : ℝ) ^ d * (Q' z.1 z.2 : ℝ)) := by
    rw [Fintype.sum_prod_type]
    change 0 < ∑ v : ProbeBuffer b j d, ∑ w : Fin d → Fin b,
      q (Fin.snoc (C v) (E w)) * Real.log ((b : ℝ) ^ d * (Q (C v) (E w) : ℝ))
    have hcast : ((b ^ d : ℕ) : ℝ) = (b : ℝ) ^ d := Nat.cast_pow b d
    rw [← hcast]
    calc
      0 < ∑ v : Fin j → Fin (b ^ d), ∑ w : Fin (b ^ d),
          q (Fin.snoc v w) * Real.log (((b ^ d : ℕ) : ℝ) * (Q v w : ℝ)) := hgain
      _ = ∑ v : ProbeBuffer b j d, ∑ w : Fin (b ^ d),
          q (Fin.snoc (C v) w) * Real.log (((b ^ d : ℕ) : ℝ) * (Q (C v) w : ℝ)) :=
        (C.sum_comp (fun v => ∑ w : Fin (b ^ d),
          q (Fin.snoc v w) * Real.log (((b ^ d : ℕ) : ℝ) * (Q v w : ℝ)))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        exact (E.sum_comp (fun w => q (Fin.snoc (C v) w) *
          Real.log (((b ^ d : ℕ) : ℝ) * (Q (C v) w : ℝ)))).symm
  exact S.probeWager_gain_of_profile hb (by omega : j ≤ h - 1) hd hperiod
    hstride' x Q' hQ' hfair' p' f hf hlim' hscore

/-- If there is no exponential winner, every ordered separated block
sample has its uniform law. No independence assumption on the sample
is needed. -/
theorem affineBlockSample_uniform_of_no_gain {b h r d : ℕ} (hb : 2 ≤ b)
    (hrh : r ≤ h) (hd : 0 < d) (x : ℕ → Fin b)
    (a c : Fin r → ℕ) (ha : StrictMono a) (hstride : ∀ i, d+d ≤ a i)
    (hc : ∀ i, d ≤ c i) (hsep : ∀ i j, i < j → c i+d ≤ c j)
    (hno : ¬ ∃ t q, ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h-1),
      ExponentialGain (G.normalizedCapital x)) :
    ∀ w, Tendsto (frequency (fun t => affineBlockSample d x a c t = w))
      atTop (𝓝 ((((b ^ d : ℕ) : ℝ) ^ r)⁻¹)) := by
  intro w
  by_cases H : Tendsto (frequency (fun t => affineBlockSample d x a c t = w))
      atTop (𝓝 ((((b ^ d : ℕ) : ℝ) ^ r)⁻¹))
  · exact H
  · obtain ⟨f, hf, p, hp, hs, hbad, hlim⟩ :=
      affineProfile_of_failed_frequency (affineBlockSample d x a c) w _ H
    exact (hno (affineProbeGain_of_nonuniform_profile hb hrh hd x a c ha
      hstride hc hsep f hf p hp hs ⟨w,hbad⟩ hlim)).elim

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.affineProfile_of_failed_frequency
#print axioms Agafonov.Algthermo.affineProbeGain_of_nonuniform_profile
#print axioms Agafonov.Algthermo.affineBlockSample_uniform_of_no_gain
