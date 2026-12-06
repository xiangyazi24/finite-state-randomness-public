module
public import Agafonov.Algthermo.MirrorEndpointAssembly
public import Agafonov.Algthermo.CutMirrorSuccess
public import Agafonov.Algthermo.MirrorDimensionAssembly
public import Agafonov.Algthermo.NormalMirror
@[expose] public section

namespace Agafonov.Algthermo.Storage
open Filter Topology
open scoped BigOperators
noncomputable section

/-- A uniform coefficient for the completed dyadic stages. -/
def mirrorEndpointRate (t : ℕ) : ℝ :=
  ((2:ℝ)^t+t+1)/(2*(2:ℝ)^t)

theorem mirrorEndpointRate_nonneg (t : ℕ) : 0 ≤ mirrorEndpointRate t := by
  unfold mirrorEndpointRate
  positivity

private theorem square_le_dyadic (t : ℕ) (ht : 4≤t) : t*t≤2^t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => decide
  | succ d ih =>
    have h : (4+d+1)*(4+d+1) ≤ 2*((4+d)*(4+d)) := by nlinarith
    exact h.trans (by
      rw [show 4+(d+1)=4+d+1 by omega, pow_succ]
      calc
        2*((4+d)*(4+d)) ≤ 2*2^(4+d) := Nat.mul_le_mul_left 2 ih
        _ = _ := Nat.mul_comm _ _)

theorem mirrorEndpointRate_exists (s : ℝ) (hs : 1/2<s) :
    ∃ t : ℕ, mirrorEndpointRate t<s := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(s-1/2))
  let t := d+4
  have ht : 4≤t := by dsimp [t]; omega
  have htr : (0:ℝ)<t := by positivity
  have hd' : 1/(s-1/2)<(t:ℝ) := hd.trans_le (Nat.cast_le.mpr (by dsimp [t]; omega))
  have hδ : 0<s-1/2 := sub_pos.mpr hs
  have hprod : 1<(t:ℝ)*(s-1/2) := (div_lt_iff₀ hδ).mp hd'
  have hpow : (t:ℝ)*(t:ℝ)≤(2:ℝ)^t := by exact_mod_cast square_le_dyadic t ht
  have ht1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have hv := mul_lt_mul_of_pos_left hprod htr
  have hw := mul_le_mul_of_nonneg_right hpow hδ.le
  refine ⟨t,?_⟩
  unfold mirrorEndpointRate
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith

private theorem cost_of_nat_power (G : PushdownGambler) (x : Tape) (n b : ℕ)
    (h : (1/2:ℝ)^b≤G.wordMass (prefixList x n)) : cutReadCost G x n≤b := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL := Real.log_le_log (by positivity : (0:ℝ)<(1/2)^b) h
  rw [Real.log_pow,one_div,Real.log_inv] at hL
  unfold cutReadCost logBits
  rw [one_div,Real.log_inv]
  apply (div_le_iff₀ h2).mpr
  linarith

/-- Uniform endpoint cost for any positive stage schedule with
sufficiently late dyadically aligned half-words. -/
theorem _root_.Agafonov.Algthermo.Pushdown.mirrorEndpointCost_realtime (u : ℕ → Word) (hu : ∀ j,0<(u (j+1)).length)
    (t J₀ : ℕ) (hd : ∀ J≥J₀, (2^t:ℕ) ∣ (u (J+1)).length) (τ : Timing) :
    let st := fun j => mirror (u j)
    let x := concatenate st
    let H := fun J => (stageJoin st J).length
    ∃ G : PushdownGambler, (∀ bounded, G.InClass τ bounded) ∧
      (∀ n, G.toPushdown.control.Defined G.timing (prefixList x n)) ∧
      (∀ q a b, 0<((G.bet q a).weight b:ℝ)) ∧
      (∀ c, G.toPushdown.control.silent c = false) ∧ G.start.tail = [] ∧
      (∀ (w : Word) r, r ≤ w.length → ∃ c, G.toPushdown.control.trace w r = some (c,r)) ∧
      ∀ J≥J₀, cutReadCost G x (H J)≤mirrorEndpointRate t*(H J:ℝ)+(t+1:ℝ)*H J₀ := by
  intro st x H
  let k : ℕ := 2^t
  have hk : 0<k := by positivity
  let ε : ℚ := (1/2)^(t+1)
  have he : 0<ε := by positivity
  have hle : ε≤1/2 := by
    change (1/2:ℚ)^(t+1)≤1/2
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨phase,hphase⟩ := mirrorMacroGambler_aligned_start k hk ε he hle τ (H J₀)
  let G := mirrorMacroGambler k hk phase ε he hle τ
  refine ⟨G,mirrorMacroGambler_inClass k hk phase ε he hle τ,fun n =>
    mirrorMacroGambler_defined k hk phase ε he hle τ _,?_,
    mirrorMacroGambler_noSilent k hk phase ε he hle τ,rfl,?_,?_⟩
  · intro q a b
    change (0:ℝ)<(mirrorWagerWeight ε _ b:ℝ)
    exact (Rat.cast_pos (K:=ℝ)).2 (mirrorWagerWeight_pos ε he hle _ _)
  · intro w r hr
    obtain ⟨c,hc,_⟩ := mirrorMacroGambler_trace k hk phase ε he hle τ w r hr
    exact ⟨c,hc⟩
  · intro J hj
    obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hj
    let W := prefixList x (H (J₀+D))
    have hW : W=stageJoin st (J₀+D) := by
      apply concatenate_stageJoin st _ (J₀+D)
      intro j
      have := hu j
      simp [st,mirror]
      omega
    have hH : H J₀≤W.length := by
      obtain ⟨tail,htail⟩ := stageJoin_extends st (show J₀≤J₀+D by omega)
      rw [hW,htail,List.length_append]
      exact Nat.le_add_right _ _
    obtain ⟨s,hs,ht⟩ := hphase W hH
    obtain ⟨q,hq,hM⟩ := mirrorEndpoint_window t hk phase he hle τ u J₀ hd W D hW s hs ht
    have hlen : H (J₀+D)=H J₀+2*q*k := (prefix_length x _).symm.trans hq
    have hC := cost_of_nat_power G x (H (J₀+D)) _ hM
    have hrate : mirrorEndpointRate t*(2*(q:ℝ)*k) = ((k:ℝ)+t+1)*q := by
      unfold mirrorEndpointRate
      have hkn : (2:ℝ)^t ≠ 0 := by positivity
      push_cast [k]
      field_simp
    calc
      _ ≤ (((t+1)*H J₀+(k+t+1)*q:ℕ):ℝ) := hC
      _ = (t+1:ℝ)*H J₀+mirrorEndpointRate t*(2*(q:ℝ)*k) := by rw [hrate]; push_cast; rfl
      _ ≤ mirrorEndpointRate t*(H (J₀+D):ℝ)+(t+1:ℝ)*H J₀ := by
        rw [hlen]
        push_cast
        nlinarith [mul_nonneg (mirrorEndpointRate_nonneg t) (Nat.cast_nonneg (α:=ℝ) (H J₀))]

/-- Endpoint cost with the original public witness interface. -/
theorem mirrorEndpointCost (u : ℕ → Word) (hu : ∀ j,0<(u (j+1)).length)
    (t J₀ : ℕ) (hd : ∀ J≥J₀, (2^t:ℕ) ∣ (u (J+1)).length) (τ : Timing) :
    let st := fun j => mirror (u j)
    let x := concatenate st
    let H := fun J => (stageJoin st J).length
    ∃ G : PushdownGambler, (∀ bounded, G.InClass τ bounded) ∧
      (∀ n, G.toPushdown.control.Defined G.timing (prefixList x n)) ∧
      (∀ q a b, 0<((G.bet q a).weight b:ℝ)) ∧
      ∀ J≥J₀, cutReadCost G x (H J)≤mirrorEndpointRate t*(H J:ℝ)+(t+1:ℝ)*H J₀ := by
  intro st x H
  obtain ⟨G,hG,hd,hbet,_,_,_,hb⟩ :=
    Agafonov.Algthermo.Pushdown.mirrorEndpointCost_realtime u hu t J₀ hd τ
  exact ⟨G,hG,hd,hbet,hb⟩

theorem mirrorEndpointSuccess (G : PushdownGambler) (x : Tape)
    (P : ℕ → ℕ) (hP : Tendsto P atTop atTop)
    (ρ d s : ℝ) (hρs : ρ<s) (J₀ : ℕ)
    (hpos : ∀ n,0<G.wordMass (prefixList x n))
    (hb : ∀ J≥J₀,cutReadCost G x (P J)≤ρ*(P J:ℝ)+d) :
    succeeds false G.wordMass s x := by
  obtain ⟨u,hu,hus⟩ := exists_between hρs
  have hsmall : ∀ᶠ J : ℕ in atTop, d≤(u-ρ)*(P J:ℝ) := by
    have hU : 0<u-ρ := sub_pos.mpr hu
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).comp hP |>.eventually
      (eventually_ge_atTop (d/(u-ρ)))] with j hj
    exact ((div_le_iff₀ hU).mp hj).trans_eq (mul_comm _ _)
  let a := Real.log 2*(s-u)
  have ha : 0<a := mul_pos (Real.log_pos (by norm_num)) (sub_pos.mpr hus)
  have hlin : Tendsto (fun j : ℕ => a*(P j:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).comp hP |>.eventually
      (eventually_ge_atTop (B/a))] with j hj
    exact ((div_le_iff₀ ha).mp hj).trans_eq (mul_comm _ _)
  have hg : Tendsto (fun j => gale G.wordMass s (prefixList x (P j))) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (Real.tendsto_exp_atTop.comp hlin)
    filter_upwards [hsmall,eventually_ge_atTop J₀] with j hD hJ
    have hc : cutReadCost G x (P j)≤u*(P j:ℝ) := by
      linarith [hb j hJ]
    have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hmass : (2:ℝ)^(-u*(P j:ℝ))≤G.wordMass (prefixList x (P j)) := by
      have H := (div_le_iff₀ hlog).mp hc
      change Real.log (1/G.wordMass (prefixList x (P j)))≤_ at H
      rw [one_div,Real.log_inv] at H
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
        (hpos _)).mp
      rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
      linarith
    change Real.exp (a*(P j:ℝ))≤_
    calc
      _=(2:ℝ)^(s*(P j:ℝ))*(2:ℝ)^(-u*(P j:ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
        congr 1
        dsimp [a]
        ring
      _≤_ := by
        unfold gale
        rw [prefix_length]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
  change ∀ B : ℝ, ∃ n : ℕ, B≤gale G.wordMass s (prefixList x n)
  intro B
  obtain ⟨j,hj⟩ := (tendsto_atTop.1 hg B).exists
  exact ⟨P j,hj⟩

theorem mirrorTape_dyadic_upper (τ : Timing) (bounded : Bool) (t : ℕ) :
    pdDim τ bounded false mirrorTape≤mirrorEndpointRate t := by
  let P := fun J => (stageJoin (fun j => mirror (lexStage j)) J).length
  obtain ⟨G,hG,hd,hbet,hb⟩ := mirrorEndpointCost lexStage (fun j => by
    rw [lexStage_length]
    positivity) t t (fun j hj => lexStage_macro_dvd t (j+1) (by omega)) τ
  change ∀ J≥t, cutReadCost G mirrorTape (P J)≤mirrorEndpointRate t*(P J:ℝ)+(t+1:ℝ)*P t at hb
  have htend : Tendsto P atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact hj.trans (mirrorStageAssembly_length_ge j)
  obtain ⟨β,hβ,_,hfloor⟩ := pushdown_positive_wager_floor G hbet
  apply le_of_not_gt
  intro hh
  obtain ⟨s,hs,hslt⟩ := exists_between hh
  have hwin := mirrorEndpointSuccess G mirrorTape P htend _ _ s hs t
    (cutReadProbability_mass_pos G mirrorTape hd β hβ hfloor) hb
  exact (not_le_of_gt hslt) (pushdownDimension_le_success G τ bounded false (hG bounded)
    mirrorTape s ((mirrorEndpointRate_nonneg t).trans hs.le) hwin)

theorem cutMirrorTape_dyadic_upper (τ : Timing) (bounded strong : Bool) (t : ℕ) :
    pdDim τ bounded strong cutMirrorTape≤mirrorEndpointRate t := by
  let u := fun j => prefixList (fun n => lexTape ((∑ i ∈ Finset.range j,cutSize i)+n)) (cutSize j)
  let J₀ : ℕ := 2^(2^t)
  obtain ⟨G,hG,hd,hbet,hb⟩ := mirrorEndpointCost u
    (fun j => by simpa [u] using cutSize_positive (j+1) (Nat.succ_pos j))
    t J₀ (fun j hj => by simpa [u] using cutSize_dyadic_dvd t (j+1) (by omega : J₀≤j+1)) τ
  apply cutMirrorDimension_le_endpoint_rate G τ bounded (hG bounded) hd hbet
    (mirrorEndpointRate t) ((t+1:ℝ)*cutHorizon J₀) (mirrorEndpointRate_nonneg t) J₀ _ strong
  intro J hj
  have H := hb J hj
  change cutReadCost G cutMirrorTape (stageJoin (cutSourceStage lexTape) J).length ≤
    mirrorEndpointRate t*((stageJoin (cutSourceStage lexTape) J).length:ℝ)+
      (t+1:ℝ)*(stageJoin (cutSourceStage lexTape) J₀).length at H
  simpa only [cutSourceJoin_length] using H

theorem normalMirror_holds : normalMirrorStatement := by
  apply normalMirror_of_normal_and_upper mirrorTape_isNormal
  intro τ bounded
  apply le_of_not_gt
  intro hh
  obtain ⟨t,ht⟩ := mirrorEndpointRate_exists _ hh
  exact (not_le_of_gt ht) (mirrorTape_dyadic_upper τ bounded t)

theorem strongNormalMirror_holds : strongNormalMirrorStatement := by
  apply strongNormalMirror_of_lex_and_upper lexTape_isNormal
  intro τ bounded strong
  apply le_of_not_gt
  intro hh
  obtain ⟨t,ht⟩ := mirrorEndpointRate_exists _ hh
  exact (not_le_of_gt ht) (cutMirrorTape_dyadic_upper τ bounded strong t)

end
end Agafonov.Algthermo.Storage
