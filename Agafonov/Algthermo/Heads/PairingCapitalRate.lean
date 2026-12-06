module
public import Agafonov.Algthermo.Heads.PairingController
public import Agafonov.Algthermo.Heads.PairingLogClock
public import Agafonov.Algthermo.Heads.PairingMaskLaw
public import Agafonov.Algthermo.Heads.PolynomialCapital
public import Agafonov.Algthermo.Heads.PairingPrefixDominance
@[expose] public section

/-!
# Polynomial rate of the three-head alarm capital

For the adaptive three-head separation (§4), power-of-two completed
pairs define the alarm opportunities. The fair predictable masks
win on half of those opportunities. A monotone interpolation
passes the resulting exponent to every physical prefix.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead Topology

private theorem pairingOpportunities_tendsto (A B : ℕ → Fin 2)
    (hr : Tendsto (fun n : ℕ => (retained (pairingMaskTime A B) (n+2) : ℝ)*Real.log 2 /
      Real.log (n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => retained (pairingMaskTime A B) (n+2)) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.1 hr).1 (1/2) (by norm_num),
    ht.eventually (eventually_ge_atTop (2*(m : ℝ)*Real.log 2)),
    eventually_ge_atTop (2 : ℕ)] with n hn hs hn₂
  have hh := (lt_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).mp hn
  have hlow : (m : ℝ)*Real.log 2 ≤ (1/2 : ℝ)*Real.log (n : ℝ) := by
    linarith only [hs]
  have H : (m : ℝ) ≤ (retained (pairingMaskTime A B) (n+2) : ℝ) := by
    apply le_of_not_gt
    intro hg
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hg.le hp.le)) (hlow.trans_lt hh)
  exact_mod_cast H

private theorem logClock_relative (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hle : ∀ᶠ n : ℕ in atTop, b n ≤ n) (hlarge : ∀ᶠ n : ℕ in atTop, n ≤ 16*b n) :
    Tendsto (fun n : ℕ => Real.log (b n : ℝ)/Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hc : Tendsto (fun n : ℕ => Real.log 16/Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_order.2
  constructor
  · intro r hr
    filter_upwards [hlarge,hb.eventually (eventually_ge_atTop (2 : ℕ)),
      eventually_ge_atTop (2 : ℕ),(tendsto_order.1 hc).2 (1-r) (sub_pos.mpr hr)]
      with n hn hb₀ hn₀ hs
    have hnb : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have h := Real.log_le_log (by positivity : 0 < (n : ℝ)) (by exact_mod_cast hn :
      (n : ℝ) ≤ 16*(b n : ℝ))
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    have H := (div_lt_iff₀ hnb).mp hs
    apply (lt_div_iff₀ hnb).mpr
    linarith only [h,H]
  · intro r hr
    filter_upwards [hle,hb.eventually (eventually_ge_atTop (2 : ℕ)),
      eventually_ge_atTop (2 : ℕ)] with n hb' hb₀ hn₀
    have hnb : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hs := Real.log_le_log (by positivity : 0 < (b n : ℝ)) (by exact_mod_cast hb' : (b n : ℝ) ≤ n)
    apply (div_lt_iff₀ hnb).mpr
    exact hs.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hr hnb)

private theorem interpolate_four (u : ℕ → ℝ) (hu : Monotone u) (a : ℝ)
    (hr : Tendsto (fun n : ℕ => u (4*(n+2))/Real.log (n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => u n/Real.log (n : ℝ)) atTop (𝓝 a) := by
  let b (n : ℕ) := n/4-2
  let c (n : ℕ) := b n+1
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (4*(m+2))] with n hn
    change m ≤ n/4-2
    omega
  have hc : Tendsto c atTop atTop := (tendsto_add_atTop_nat 1).comp hb
  have hB : Tendsto (fun n : ℕ => Real.log (b n : ℝ)/Real.log (n : ℝ)) atTop (𝓝 1) :=
    logClock_relative b hb (Eventually.of_forall (fun n => by dsimp [b]; omega))
      ((eventually_ge_atTop (16 : ℕ)).mono (fun n hn => by dsimp [b]; omega))
  have hC : Tendsto (fun n : ℕ => Real.log (c n : ℝ)/Real.log (n : ℝ)) atTop (𝓝 1) :=
    logClock_relative c hc ((eventually_ge_atTop (16 : ℕ)).mono (fun n hn => by dsimp [b,c]; omega))
      ((eventually_ge_atTop (16 : ℕ)).mono (fun n hn => by dsimp [b,c]; omega))
  have hleft := (hr.comp hb).mul hB
  have hright := (hr.comp hc).mul hC
  have hlo : Tendsto (fun n : ℕ => u (4*(b n+2))/Real.log (n : ℝ)) atTop (𝓝 a) := by
    rw [mul_one] at hleft
    apply hleft.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    change u (4*(b n+2))/Real.log (b n : ℝ)*(Real.log (b n : ℝ)/Real.log (n : ℝ)) = _
    have h := Real.log_pos (by exact_mod_cast (show 1 < b n by omega) : (1 : ℝ) < b n)
    field_simp [h.ne']
  have hhi : Tendsto (fun n : ℕ => u (4*(c n+2))/Real.log (n : ℝ)) atTop (𝓝 a) := by
    rw [mul_one] at hright
    apply hright.congr'
    filter_upwards [hc.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    change u (4*(c n+2))/Real.log (c n : ℝ)*(Real.log (c n : ℝ)/Real.log (n : ℝ)) = _
    have h := Real.log_pos (by exact_mod_cast (show 1 < c n by omega) : (1 : ℝ) < c n)
    field_simp [h.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (hu (by dsimp [b]; omega))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  · filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (hu (by dsimp [c,b]; omega))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

/-- The same three-head gambler has monotone capital and exponent
one half on almost every pairing tape. -/
theorem pairing_ae_alarm_exponent :
    ∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 2),
      ∀ᵐ z ∂pairingReferenceLaw,
      let tape := pairedProductTape z
      let d := fun n => G.finiteNormalizedCapital (prefixList tape n)
      Monotone d ∧ Tendsto (fun n => Real.log (d n)/Real.log (n : ℝ)) atTop (𝓝 (1/2 : ℝ)) ∧
        StrongSuccess G.finiteNormalizedCapital tape := by
  obtain ⟨q,G,hG⟩ := pairingTape_exists_alarm_capital
  refine ⟨q,G,?_⟩
  have hinj (i : Fin 2) : Function.Injective (fun n : ℕ => (i,n)) :=
    fun _ _ h => congrArg Prod.snd h
  filter_upwards [pairingReference_fst_ae _ pairingMask_ae_half,
    pairingReference_fst_ae _ (pairing_ae_dyadic_count (fun j => (0,j)) (fun j => (1,j))
      (hinj 0) (hinj 1))] with z hz hd
  let A := fun j => z.1 (0,j)
  let B := fun j => z.1 (1,j)
  let U := fun j => z.2 (Sum.inl j)
  let V := fun j => z.2 (Sum.inr j)
  let tape := pairingTape A B U V
  let d := fun n => G.finiteNormalizedCapital (prefixList tape n)
  let m := fun n => retained (pairingMaskTime A B) (n+2)
  let y := fun j => A (Nat.nth (pairingMaskTime A B) j)
  have hcap (n : ℕ) : d n = (2 : ℝ)^retained (pairingAlarmAt A B) n := hG A B U V n
  have hlog (n : ℕ) : Real.log (d n) = (retained (pairingAlarmAt A B) n : ℝ)*Real.log 2 := by
    rw [hcap,Real.log_pow]
  have hmono : Monotone d := by
    intro i j hij
    rw [hcap,hcap]
    apply pow_le_pow_right₀ (by norm_num)
    have H := (retainedIntervalBound (pairingAlarmAt A B) i (j-i)).1
    rwa [Nat.add_sub_of_le hij] at H
  have hmonolog : Monotone (fun n => Real.log (d n)) :=
    fun i j h => Real.log_le_log (by rw [hcap]; positivity) (hmono h)
  have hr := pairingMask_log_rate A B hd
  have hm := pairingOpportunities_tendsto A B hr
  have hs : Tendsto (fun n : ℕ => (stepBlockCount y [1] 1 0 n : ℝ)/n) atTop (𝓝 (1/2 : ℝ)) := hz
  have hlim : Tendsto (fun n : ℕ => Real.log (d (4*(n+2)))/Real.log (n : ℝ))
      atTop (𝓝 (1/2 : ℝ)) := by
    have H := (hs.comp hm).mul hr
    rw [mul_one] at H
    apply H.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
    change ((stepBlockCount y [1] 1 0 (m n) : ℝ)/(m n : ℝ))*
      ((m n : ℝ)*Real.log 2/Real.log (n : ℝ)) = _
    rw [hlog,pairingAlarm_count_sample]
    have hpos : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < m n).ne'
    change _ = (stepBlockCount y [1] 1 0 (m n) : ℝ)*Real.log 2/Real.log (n : ℝ)
    field_simp [hpos]
  have hexp := interpolate_four _ hmonolog (1/2) hlim
  exact ⟨hmono,hexp,threeHead_strongSuccess_of_exponent G tape hexp⟩

end Agafonov.Algthermo.Heads
