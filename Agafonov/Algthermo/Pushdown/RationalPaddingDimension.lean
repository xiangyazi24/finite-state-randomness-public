module
public import Agafonov.Algthermo.Pushdown.RationalPaddingRealtimeMass
public import Agafonov.Algthermo.Pushdown.RationalPaddingFiniteDimension
public import Agafonov.Algthermo.Pushdown.RationalOptimalityAssembly
public import Agafonov.Algthermo.MirrorUpperAssembly
@[expose] public section

/-! Periodic padding realizes every positive rational point on the
half-barrier line, for both pushdown wager timings (Corollary 4.4). -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage Filter
noncomputable section

private theorem pad_realtime_success (G : PushdownGambler) (p q : ℕ)
    (hp : 0<p) (hq : 0<q) (hpq : p≤q)
    (hsil : ∀ c, G.toPushdown.control.silent c = false)
    (ht : ∀ (w : Word) r, r ≤ w.length → ∃ c, G.toPushdown.control.trace w r = some (c,r))
    (x : Tape) (s : ℝ) (hs : 0≤s)
    (hpos : ∀ n, 0<G.wordMass (prefixList x n))
    (hwin : succeeds false G.wordMass s x) :
    succeeds false (liftPadGambler G p q hp hq).wordMass (s*p/q)
      (periodicPad p q 0 x) := by
  let H := liftPadGambler G p q hp hq
  change ∀ B : ℝ, ∃ n : ℕ, B ≤ gale H.wordMass (s*p/q) (prefixList (periodicPad p q 0 x) n)
  change ∀ B : ℝ, ∃ n : ℕ, B ≤ gale G.wordMass s (prefixList x n) at hwin
  intro B
  let C : ℝ := (2:ℝ)^(s*(p:ℝ))
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨n,hn⟩ := hwin (B*C)
  let k := n/p
  have hpk : p*k≤n := Nat.mul_div_le n p
  have hnear : n<p*k+p := (precedingPaddingCut hp n).2
  have hm := pushdownMass_tape_mono G x (p*k) n hpk
  have hmass : H.wordMass (prefixList (periodicPad p q 0 x) (q*k)) =
      G.wordMass (prefixList x (p*k)) := by
    rw [liftPad_wordMass_realtime G p q hp hq hpq hsil ht x, retainedRank_block p q k hq]
  have hexp : s*(n:ℝ) ≤ s*((p*k:ℕ):ℝ)+s*(p:ℝ) := by
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ hs
    exact_mod_cast hnear.le
  have hscale : (s*(p:ℝ)/(q:ℝ))*((q*k:ℕ):ℝ)=s*((p*k:ℕ):ℝ) := by
    have hqR : (q:ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    push_cast
    calc
      (s*(p:ℝ)/(q:ℝ))*((q:ℝ)*(k:ℝ)) =
          ((s*(p:ℝ)/(q:ℝ))*(q:ℝ))*(k:ℝ) := by ring
      _ = (s*(p:ℝ))*(k:ℝ) := by rw [div_mul_cancel₀ _ hqR]
      _ = s*((p:ℝ)*(k:ℝ)) := by ring
  refine ⟨q*k, ?_⟩
  refine le_of_mul_le_mul_right ?_ hC
  calc
    B*C ≤ gale G.wordMass s (prefixList x n) := hn
    _ ≤ (2:ℝ)^(s*((p*k:ℕ):ℝ)+s*(p:ℝ))*G.wordMass (prefixList x (p*k)) := by
      unfold gale
      rw [prefix_length]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (hpos n).le).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = gale H.wordMass (s*p/q) (prefixList (periodicPad p q 0 x) (q*k))*C := by
      unfold gale
      rw [prefix_length, hmass, hscale, Real.rpow_add (by norm_num : (0:ℝ)<2)]
      dsimp [C]
      ring

theorem padded_mirror_upper (p q : ℕ) (hp : 0<p) (hpq : p≤q)
    (τ : Timing) :
    pdDim τ true false (periodicPad p q 0 mirrorTape) ≤ ((p:ℝ)/q)/2 := by
  have hq : 0<q := hp.trans_le hpq
  have hpr : (0:ℝ)<p := by positivity
  have hqr : (0:ℝ)<q := by positivity
  apply le_of_not_gt
  intro hbad
  have hbound : (1/2:ℝ) < pdDim τ true false (periodicPad p q 0 mirrorTape) * q / p := by
    apply (lt_div_iff₀ hpr).mpr
    have H := (div_lt_iff₀ hqr).mp (show (p:ℝ)/q <
        2*pdDim τ true false (periodicPad p q 0 mirrorTape) by linarith)
    nlinarith
  obtain ⟨s,hs,hst⟩ := exists_between hbound
  obtain ⟨t,ht⟩ := mirrorEndpointRate_exists s hs
  let P := fun J => (stageJoin (fun j => mirror (lexStage j)) J).length
  obtain ⟨G,hG,hd,hbet,hsil,hstart,htrace,hb⟩ :=
    mirrorEndpointCost_realtime lexStage (fun j => by rw [lexStage_length]; positivity)
      t t (fun j hj => lexStage_macro_dvd t (j+1) (by omega)) τ
  change ∀ J≥t, cutReadCost G mirrorTape (P J) ≤ mirrorEndpointRate t*(P J:ℝ)+(t+1:ℝ)*P t at hb
  have htend : Tendsto P atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact hj.trans (mirrorStageAssembly_length_ge j)
  obtain ⟨β,hβ,_,hfloor⟩ := pushdown_positive_wager_floor G hbet
  have hpos := cutReadProbability_mass_pos G mirrorTape hd β hβ hfloor
  have hw := mirrorEndpointSuccess G mirrorTape P htend _ _ s ht t hpos hb
  let H := liftPadGambler G p q hp hq
  have hh : H.InClass τ true := by
    rw [← (hG true).1]
    exact liftPad_inClass_realtime G p q hp hq hsil hstart true
  have hwin := pad_realtime_success G p q hp hq hpq hsil htrace mirrorTape s
    (by linarith) hpos hw
  have hdim := pushdownDimension_le_success H τ true false hh _ _ (by positivity) hwin
  have hst' : s*p/q < pdDim τ true false (periodicPad p q 0 mirrorTape) := by
    apply (div_lt_iff₀ hqr).mpr
    exact (lt_div_iff₀ hpr).mp hst
  exact (not_lt_of_ge hdim) hst'

end
end Agafonov.Algthermo.Pushdown

namespace Agafonov.Algthermo.Storage

open Agafonov.Algthermo.Pushdown

/-- Corollary 4.4: each rational rate in (0,1) is attained on the
half-barrier line by one tape for all four pushdown classes. -/
theorem rationalOptimality_holds : rationalOptimalityStatement := by
  apply rationalOptimality_of_boundedRateWitness
  intro d hd hd1
  let p := d.num.natAbs
  let q := d.den
  have hp : 0<p := Int.natAbs_pos.mpr (Rat.num_pos.mpr hd).ne'
  have hq : 0<q := d.den_pos
  have he : (d:ℝ)=(p:ℝ)/(q:ℝ) := by
    have hn : 0≤d.num := (Rat.num_pos.mpr hd).le
    have H := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hn)
    rw [Int.cast_natCast] at H
    unfold p q
    rw [Rat.cast_def,H]
  have hpq : p<q := by
    have h1 : (d:ℝ)<1 := by exact_mod_cast hd1
    rw [he] at h1
    exact_mod_cast ((div_lt_one (by positivity : (0:ℝ)<q)).mp h1)
  let x := periodicPad p q 0 mirrorTape
  refine ⟨x,?_,?_⟩
  · have H := periodicPad_fsDim_lower mirrorTape mirrorTape_fsDim_one p (q-p) hp
    rw [Nat.add_sub_of_le hpq.le] at H
    rw [he]
    exact H
  · intro τ
    rw [he]
    exact padded_mirror_upper p q hp hpq.le τ

end Agafonov.Algthermo.Storage
