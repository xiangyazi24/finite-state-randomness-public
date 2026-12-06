module
public import Agafonov.Algthermo.ProgressionNormalOutput
public import Agafonov.Algthermo.Affine.ClockOrthogonality
public import Agafonov.Algthermo.Affine.PackedWindowScore
public import Agafonov.Algthermo.Affine.WindowMaster
public import Agafonov.Algthermo.Affine.WindowSampleLaw
@[expose] public section

/-!
# Truncated affine windows and source orthogonality

In KR §6.2, the source law remains uniform within each limiting activity phase.
Conditional information packing bounds the total mixed score in terms of the
entropy of the truncated mask window. A nonvanishing mixed score therefore
forces a positive lower bound on the normalized window entropy.
-/

namespace Agafonov.Algthermo.Affine
open Agafonov Algthermo Filter Topology
noncomputable section

/-- Conditioning the joint limit on the activity code preserves
the source law when the full-prefix source frequencies converge. -/
theorem windowLimit_phase_factor {X Y : Type*} [Fintype X] [Fintype Y]
    (x : ℕ → X) (law : X → ℝ)
    (hlo : ∀ a, 0 ≤ law a ∧ law a ≤ 1)
    (hx : ∀ a, Tendsto (frequency (fun t => x t = a)) atTop (𝓝 (law a)))
    (D : Finset ℕ) (hD : ∀ i ∈ D, 0 < i) (y : ℕ → ℕ → Y)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (p : (X × Y) × (D → Bool) → ℝ)
    (hl : ∀ a, Tendsto (fun n =>
      windowSampleLaw (fun t => ((x t, y (cut n) t), windowPhaseCode D (cut n) t)) (cut n) a)
      atTop (𝓝 (p a))) (a : X) (s : D → Bool) :
    (∑ v, p ((a,v),s)) = law a * finiteSndMarginal p s := by
  classical
  let obs (N t : ℕ) := ((x t, y N t), windowPhaseCode D N t)
  have ha := windowSample_projection_limit obs cut p hl
    (fun a => (a.1.1, a.2)) (a,s)
  have hs := windowSample_projection_limit obs cut p hl Prod.snd s
  have hproj :
      projected_law p (fun a => (a.1.1, a.2)) (a,s) = ∑ v, p ((a,v),s) := by
    unfold projected_law
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    have hinner (a' : X) (v : Y) :
        (∑ s', if a' = a ∧ s' = s then p ((a', v), s') else 0) =
          if a' = a then p ((a', v), s) else 0 := by
      by_cases h : a' = a <;> simp [h]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp
  rw [hproj] at ha
  have hsnd : projected_law p Prod.snd s = finiteSndMarginal p s := by
    unfold projected_law finiteSndMarginal
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single s]
    · rw [ite_eq_left rfl]
    · intro t _ ht
      exact ite_eq_right ht
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsnd] at hs
  have hlim := ha.sub (hs.const_mul (law a))
  have H := (windowPhase_mass_error_tendsto x a (law a) (hlo a) (hx a) D hD s).comp hc
  have he := tendsto_nhds_unique hlim H
  exact sub_eq_zero.mp he

/-- The window conditional entropy converges to that of the phase and
window marginal of a joint empirical limit. -/
theorem windowLimit_entropy {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P]
    (x : ℕ → X) (y : ℕ → ℕ → Y) (c : ℕ → ℕ → P)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (p : (X × Y) × P → ℝ)
    (hl : ∀ a, Tendsto (fun n =>
      windowSampleLaw (fun t => ((x t, y (cut n) t), c (cut n) t)) (cut n) a)
      atTop (𝓝 (p a))) :
    Tendsto (fun n => conditionalBits (y (cut n)) (c (cut n)) (cut n))
      atTop (𝓝 (finiteConditionalEntropy (fun cy : P × Y => ∑ a, p ((a,cy.2),cy.1)) /
        Real.log 2)) := by
  classical
  let obs (N t : ℕ) := ((x t, y N t), c N t)
  have hproj (q : P × Y) :
      projected_law p (fun a => (a.2, a.1.2)) q = ∑ a, p ((a,q.2),q.1) := by
    rcases q with ⟨s, w⟩
    unfold projected_law
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    have hinner (a : X) (v : Y) :
        (∑ s', if s' = s ∧ v = w then p ((a, v), s') else 0) =
          if v = w then p ((a, v), s) else 0 := by
      by_cases h : v = w <;> simp [h]
    simp_rw [hinner]
    simp
  have hlim (q : P × Y) : Tendsto
      (fun n => windowSampleLaw (fun t => (c (cut n) t, y (cut n) t)) (cut n) q)
      atTop (𝓝 (∑ a, p ((a,q.2),q.1))) := by
    have H := windowSample_projection_limit obs cut p hl (fun a => (a.2, a.1.2)) q
    rw [hproj] at H
    exact H
  have H := (Kamae1973.finiteConditionalEntropy_entrywise_tendsto _ _ hlim).div_const (Real.log 2)
  refine H.congr' ?_
  filter_upwards [hc.eventually (eventually_ge_atTop 1)] with n hn
  exact (conditionalBits_eq_windowSample (y (cut n)) (c (cut n)) hn).symm

end

end Agafonov.Algthermo.Affine


namespace Agafonov.Algthermo.Affine
open Agafonov Algthermo Filter Topology
noncomputable section

/-- Upper limiting entropy in bits per retained unit of window length. -/
def normalizedWindowCost {A : Type*} (z : ℕ → A) (F : List AffineForm)
    (D : Finset ℕ) (R : ℕ) : ℝ :=
  limsup (fun N => conditionalBits (affineWindowRows z F D R N)
    (affineWindowActivity D N) N) atTop / ((R : ℝ) * D.card)

private theorem exists_gap_cutoffs (u : ℕ → ℝ) {ε : ℝ}
    (h : ∃ᶠ N in atTop, ε ≤ |u N|) :
    ∃ cut : ℕ → ℕ, Tendsto cut atTop atTop ∧ ∀ n, ε ≤ |u (cut n)| := by
  rw [frequently_atTop] at h
  choose cut hcut hgap using h
  refine ⟨cut, ?_, hgap⟩
  exact tendsto_atTop.mpr fun N =>
    (eventually_ge_atTop N).mono (fun n hn => hn.trans (hcut n))

/-- Every normalized window cost bounds the squared persistent discrepancy
of a bounded centered source test. -/
theorem normalizedWindowCost_ge_of_mixed_gap
    {b k r s : ℕ} (hb : 0 < b) (hr : 0 < r)
    (x : ℕ → Fin b) (hx : JointAll x) (z : ℕ → Fin k)
    (f : Fin r → AffineForm) (hf : Function.Injective f) (g : Fin s → AffineForm)
    (u : (Fin r → Fin b) → ℝ) (v : (Fin s → Fin k) → ℝ)
    (hu : ∑ a, u a = 0) (hU : ∀ a, |u a| ≤ 1) (hV : ∀ a, |v a| ≤ 1)
    {ε : ℝ} (hε : 0 < ε)
    (hgap : ∃ᶠ N in atTop, ε ≤ |scalarCesaro
      (fun t => u (fun i => x ((f i).cell t)) * v (fun i => z ((g i).cell t))) N|)
    (D : Finset ℕ) (hD : ∀ a ∈ D, 0 < a) (hD₀ : D.Nonempty) (R : ℕ) (hR : 0 < R) :
    ε ^ 2 / (2 * (r : ℝ) * Real.log 2) ≤ normalizedWindowCost z (List.ofFn g) D R := by
  classical
  let F := List.ofFn g
  let m := (windowMasterForms f D R hD).card
  let X := Fin m → Fin b
  let Y := (WindowSlot D R × Fin F.length) → Option (Fin k)
  let C := D → Bool
  let J := WindowSlot D R
  let master (t : ℕ) (j : Fin m) := x (((windowMasterEquiv f D R hD) j).val.cell t)
  let win (N t : ℕ) : Y := affineWindowVector z F D R N t
  let phase (N t : ℕ) : C := windowPhaseCode D N t
  let obs (N t : ℕ) : (X × Y) × C := ((master t, win N t), phase N t)
  let slot := windowMasterEmbed f D R hD
  let active (c : C) (j : J) : Prop := c j.1 = true
  let conv : Fin s ≃ Fin F.length := finCongr (show F.length = s by simp [F]).symm
  have hform (i : Fin s) : F.get (conv i) = g i :=
    (List.get_ofFn g (conv i)).trans (congrArg g (Fin.ext rfl))
  let V (c : C) (j : J) (y : Y) :=
    if active c j then v (fun i => (y (j, conv i)).getD (z 0)) else 0
  let G (p : (X × Y) × C) : ℝ :=
    ∑ j : J, u (fun i => p.1.1 (slot j i)) * V p.2 j p.1.2
  let W (p : (X × Y) × C) : ℝ := ((Finset.univ.filter (active p.2)).card : ℝ)
  let mix (t : ℕ) := u (fun i => x ((f i).cell t)) * v (fun i => z ((g i).cell t))
  let len : ℝ := (R : ℝ) * D.card
  have hlen : 0 < len := mul_pos (Nat.cast_pos.mpr hR) (Nat.cast_pos.mpr (Finset.card_pos.mpr hD₀))
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨cut₀, hc₀, hcut₀⟩ := exists_gap_cutoffs (scalarCesaro mix) hgap
  obtain ⟨φ, hφ, p, hp, _, hlim₀⟩ := exists_windowSample_limit obs cut₀ hc₀
  let cut := cut₀ ∘ φ
  have hc : Tendsto cut atTop atTop := hc₀.comp hφ.tendsto_atTop
  have hlim : ∀ a, Tendsto (fun n => windowSampleLaw (obs (cut n)) (cut n) a)
      atTop (𝓝 (p a)) := hlim₀
  have hm : 0 < m := by
    obtain ⟨a, ha⟩ := hD₀
    let j : WindowSlot D R := ⟨⟨a,ha⟩, ⟨0, Nat.mul_pos (hD a ha) hR⟩⟩
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨(j, ⟨0,hr⟩), Finset.mem_univ _, rfl⟩⟩
  have hfct := windowLimit_phase_factor master (fun _ => 1 / (b : ℝ)^m)
    (fun _ => ⟨by positivity, (div_le_one (pow_pos (Nat.cast_pos.mpr hb) _)).mpr
      (one_le_pow₀ (show (1 : ℝ) ≤ b by exact_mod_cast hb))⟩)
    (fun a => windowMaster_uniform hx hb f D R hD hm a) D hD win cut hc p hlim
  have hG (N t : ℕ) :
      G (obs N t) = ∑ j : J, if j.1.val * t ≤ N then mix (j.1.val*t+j.2.val) else 0 := by
    unfold G
    apply Finset.sum_congr rfl
    intro j _
    by_cases ha : j.1.val * t ≤ N
    · have hac : active (phase N t) j := by simp [active, phase, windowPhaseCode, ha]
      have hmask (i : Fin s) :
          (win N t (j, conv i)).getD (z 0) = z ((g i).cell (j.1.val*t+j.2.val)) := by
        obtain ⟨a,c⟩ := j
        simp only [win, affineWindowVector, ite_eq_left ha, Option.getD_some, hform]
      simp only [obs, V, hac, ha, ite_true, hmask, slot, master, windowMasterEmbed_cell, mix]
    · have hac : ¬ active (phase N t) j := by simp [active, phase, windowPhaseCode, ha]
      simp only [obs, V, ite_eq_right hac, mul_zero, ite_eq_right ha]
  have hW (N t : ℕ) :
      W (obs N t) = ∑ j : J, if j.1.val * t ≤ N then (1 : ℝ) else 0 := by
    unfold W
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul, obs, active, phase, windowPhaseCode]
  have hScore : Tendsto (fun n => packedWindowScore mix D R (cut n)) atTop
      (𝓝 (∑ a, p a * G a)) := by
    simpa only [hG, packedWindowScore] using windowSample_limit_score obs cut p hlim G
  have hActive : Tendsto (fun n => packedWindowScore (fun _ => 1) D R (cut n)) atTop
      (𝓝 (∑ a, p a * W a)) := by
    simpa only [hW, packedWindowScore] using windowSample_limit_score obs cut p hlim W
  have hMass :
      (∑ c, finiteSndMarginal p c * ((Finset.univ.filter (active c)).card : ℝ)) = len := by
    have h := tendsto_nhds_unique hActive ((packedWindowScore_const_tendsto D hD R).comp hc)
    unfold W at h
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h
    simpa only [finiteSndMarginal, Finset.sum_mul] using h
  have hboundV (c : C) (j : J) (y : Y) : |V c j y| ≤ 1 := by
    unfold V
    split
    · exact hV _
    · norm_num
  have hfactor (a : X) (c : C) : (∑ y, p ((a,y),c)) =
      finiteSndMarginal p c / (Fintype.card (Fin b) : ℝ)^m := by
    simpa only [Fintype.card_fin, div_eq_mul_inv, one_mul, mul_comm] using hfct a c
  have hpack := affine_active_mixed_score_sq_le p hp hfactor slot
    (windowMasterEmbed_injective f hf D R hD) (windowMasterEmbed_overlap f D R hD)
    (fun _ => u) V (fun _ => hu) (fun _ => hU) hboundV active
    (fun c j h y => ite_eq_right h)
  let E := finiteConditionalEntropy (fun cy : C × Y => ∑ a : X, p ((a,cy.2),cy.1))
  have hcost : (∑ a, p a * G a)^2 ≤ len * (2 * (r : ℝ) * E) := by
    dsimp only at hpack
    rw [hMass, finitePhaseConditionalEntropy_eq p hp] at hpack
    unfold G
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact hpack
  have hMix (t : ℕ) : |mix t| ≤ 1 := by
    unfold mix
    rw [abs_mul]
    simpa only [one_mul] using
      mul_le_mul (hU _) (hV _) (abs_nonneg _) zero_le_one
  have hPacked : Tendsto (fun n =>
      packedWindowScore mix D R (cut n) - len * scalarCesaro mix (cut n)) atTop (𝓝 0) :=
    (packedWindowScore_tendsto_sub mix 1 zero_le_one hMix D hD R).comp hc
  have hscale : Tendsto (fun n => len * scalarCesaro mix (cut n)) atTop (𝓝 (∑ a, p a * G a)) := by
    simpa only [sub_sub_cancel, sub_zero] using hScore.sub hPacked
  have hscore : len * ε ≤ |∑ a, p a * G a| := by
    apply ge_of_tendsto hscale.abs
    exact Eventually.of_forall (fun n => by
      rw [abs_mul, abs_of_pos hlen]
      exact mul_le_mul_of_nonneg_left (hcut₀ (φ n)) hlen.le)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hsquare : (len * ε)^2 ≤ len * (2 * (r : ℝ) * E) := by
    exact ((sq_le_sq₀ (mul_nonneg hlen.le hε.le) (abs_nonneg _)).mpr hscore).trans
      (by simpa only [sq_abs] using hcost)
  have hcore : len * ε^2 ≤ 2 * (r : ℝ) * E := by
    apply (mul_le_mul_iff_of_pos_left hlen).mp
    calc
      len * (len * ε^2) = (len * ε)^2 := by ring
      _ ≤ len * (2 * (r : ℝ) * E) := hsquare
  have hE := windowLimit_entropy master win phase cut hc p hlim
  have hRows (N : ℕ) :
      conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N =
        conditionalBits (win N) (phase N) N := by
    rw [conditionalBits_affineWindowRows_eq_vector]
    by_cases hN : N = 0
    · subst N
      simp [conditionalBits]
    · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      apply mul_left_cancel₀ hN'
      rw [← sampleConditionalBitSum_Icc, ← sampleConditionalBitSum_Icc]
      have he (s t : ℕ) : affineWindowActivity D N s = affineWindowActivity D N t ↔
          phase N s = phase N t := by
        change affineWindowActivity D N s = affineWindowActivity D N t ↔
          windowPhaseCode D N s = windowPhaseCode D N t
        rw [windowPhaseCode_eq_iff D N s (windowPhaseCode D N t), windowPhaseDecode_code]
      exact sampleConditionalBitSum_congr _ _ _ _ _
        (fun s _ t _ => he s t)
        (fun s _ t _ => by simp only [Prod.mk.injEq, he s t, win])
  let H (N : ℕ) := conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N
  have hElim : Tendsto (fun n => H (cut n)) atTop (𝓝 (E / Real.log 2)) :=
    hE.congr fun n => (hRows (cut n)).symm
  have hbounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) H :=
    Filter.isBoundedUnder_of ⟨Real.log (Fintype.card Y : ℝ) / Real.log 2,
      fun N => (hRows N).trans_le (conditionalBits_le_log_card_div_log (win N) (phase N) N)⟩
  have hElower : E / Real.log 2 ≤ limsup H atTop := by
    apply le_of_not_gt
    intro hh
    obtain ⟨a, ha, hA⟩ := exists_between hh
    have he := (hc.eventually (eventually_lt_of_limsup_lt ha hbounded)).mono fun _ b => b.le
    exact (not_le_of_gt hA) (le_of_tendsto hElim he)
  change ε^2 / (2 * (r : ℝ) * Real.log 2) ≤ limsup H atTop / len
  apply (le_div_iff₀ hlen).mpr
  apply le_trans _ hElower
  have H' : ε^2 / (2 * (r : ℝ) * Real.log 2) * len =
      (len * ε^2 / (2 * (r : ℝ))) / Real.log 2 := by
    field_simp [hr'.ne', hlog.ne']
  rw [H']
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ))).mpr (by simpa only [mul_comm] using hcore))
    hlog.le

end

end Agafonov.Algthermo.Affine


namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo Filter Topology
noncomputable section

private theorem exists_windowCost {A : Type*} (z : ℕ → A) (F : List AffineForm) :
    {v | ∃ D : Finset ℕ, D.Nonempty ∧ (∀ a ∈ D, 0 < a) ∧ ∃ R : ℕ, 0 < R ∧
      v = normalizedWindowCost z F D R}.Nonempty := by
  refine ⟨normalizedWindowCost z F {1} 1, {1}, by simp, ?_, 1, by decide, rfl⟩
  intro a ha
  simpa only [Finset.mem_singleton.mp ha] using (Nat.zero_lt_one : 0 < 1)

/-- Truncated affine-window entropy is nonnegative. -/
theorem truncatedEntropy_nonnegative {A : Type*} [Fintype A]
    (z : ℕ → A) (F : List AffineForm) : 0 ≤ truncatedEntropy z F := by
  classical
  change 0 ≤ sInf {v | ∃ D : Finset ℕ, D.Nonempty ∧ (∀ a ∈ D, 0 < a) ∧ ∃ R : ℕ,
    0 < R ∧ v = normalizedWindowCost z F D R}
  apply le_csInf (exists_windowCost z F)
  rintro _ ⟨D, _, _, R, _, rfl⟩
  unfold normalizedWindowCost
  apply div_nonneg _ (by positivity)
  let H (N : ℕ) := conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N
  have hub (N : ℕ) : H N ≤ Real.log (Fintype.card ((WindowSlot D R × Fin F.length) → Option A) : ℝ) /
      Real.log 2 := by
    unfold H
    rw [conditionalBits_affineWindowRows_eq_vector]
    exact conditionalBits_le_log_card_div_log _ _ N
  exact le_limsup_of_frequently_le
    (Eventually.of_forall fun N => conditionalBits_nonnegative _ _ N).frequently
    (Filter.isBoundedUnder_of ⟨_, hub⟩)

/-- An empty observation family exposes no letters and has zero entropy. -/
theorem truncatedEntropy_empty {A : Type*} (z : ℕ → A) :
    truncatedEntropy z [] = 0 := by
  classical
  let S := {v | ∃ D : Finset ℕ, D.Nonempty ∧ (∀ a ∈ D, 0 < a) ∧ ∃ R : ℕ,
    0 < R ∧ v = normalizedWindowCost z [] D R}
  change sInf S = 0
  have hz (D : Finset ℕ) (R : ℕ) : normalizedWindowCost z [] D R = 0 := by
    have h (N : ℕ) : conditionalBits (affineWindowRows z [] D R N)
        (affineWindowActivity D N) N = 0 := by
      rw [conditionalBits_affineWindowRows_eq_vector]
      apply conditionalBits_zero_of_determined
      intro t u _
      funext slot
      exact slot.2.elim0
    unfold normalizedWindowCost
    simp only [h, limsup_const, zero_div]
  have hS : S = {0} := by
    ext v
    constructor
    · rintro ⟨D, _, _, R, _, rfl⟩
      exact Set.mem_singleton_iff.mpr (hz D R)
    · intro hv
      have he := Set.mem_singleton_iff.mp hv
      subst v
      refine ⟨{1}, by simp, fun a ha => ?_, 1, by decide, (hz _ _).symm⟩
      simpa only [Finset.mem_singleton.mp ha] using (Nat.zero_lt_one : 0 < 1)
  rw [hS, csInf_singleton]

private theorem test_bound {X : Type*} [Fintype X] (f : X → ℝ) (a : X) :
    |f a| ≤ ∑ x, |f x| :=
  Finset.single_le_sum (fun b _ => abs_nonneg (f b)) (Finset.mem_univ a)

/-- If every finite affine window family has zero entropy, then every
jointly affine-normal source is orthogonal to the mask. -/
theorem affineOrthogonal_of_zero_truncatedEntropy {k : ℕ} (z : ℕ → Fin k)
    (hzero : ∀ F, truncatedEntropy z F = 0) : AffineOrthogonal z := by
  classical
  intro b hb x hx r s f g hf u v hu
  by_cases hr : 0 < r
  · let U := 1 + ∑ a, |u a|
    let V := 1 + ∑ a, |v a|
    have hU : 0 < U := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hV : 0 < V := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    let u₀ := fun a => u a / U
    let v₀ := fun a => v a / V
    have hu₀ : ∑ a, u₀ a = 0 := by simp only [u₀, ← Finset.sum_div, hu, zero_div]
    have hU₀ (a) : |u₀ a| ≤ 1 := by
      unfold u₀
      rw [abs_div, show |U| = U from abs_of_pos hU]
      exact (div_le_one hU).mpr ((test_bound u a).trans (by dsimp [U]; linarith))
    have hV₀ (a) : |v₀ a| ≤ 1 := by
      unfold v₀
      rw [abs_div, show |V| = V from abs_of_pos hV]
      exact (div_le_one hV).mpr ((test_bound v a).trans (by dsimp [V]; linarith))
    let mix (t : ℕ) := u₀ (fun i => x ((f i).cell t)) * v₀ (fun i => z ((g i).cell t))
    have hz : Tendsto (scalarCesaro mix) atTop (𝓝 0) := by
      by_contra hn
      rw [Metric.tendsto_atTop] at hn
      push Not at hn
      obtain ⟨ε, hε, hgap⟩ := hn
      have hfq : ∃ᶠ N in atTop, ε ≤ |scalarCesaro mix N| := by
        rw [frequently_atTop]
        simpa only [Real.dist_eq, sub_zero] using hgap
      let lower := ε^2 / (2 * (r : ℝ) * Real.log 2)
      have hlower : 0 < lower := div_pos (pow_pos hε _) (by positivity)
      have hI : lower ≤ truncatedEntropy z (List.ofFn g) := by
        change lower ≤ sInf {v | ∃ D : Finset ℕ, D.Nonempty ∧ (∀ a ∈ D, 0 < a) ∧ ∃ R : ℕ,
          0 < R ∧ v = normalizedWindowCost z (List.ofFn g) D R}
        apply le_csInf (exists_windowCost z _)
        rintro _ ⟨D, hD₀, hD, R, hR, rfl⟩
        exact normalizedWindowCost_ge_of_mixed_gap (by omega) hr x hx z f hf g u₀ v₀ hu₀
          hU₀ hV₀ hε hfq D hD hD₀ R hR
      rw [hzero] at hI
      exact hlower.not_ge hI
    have H := hz.const_mul (U*V)
    rw [mul_zero] at H
    apply H.congr
    intro N
    unfold scalarCesaro
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    dsimp [mix, u₀, v₀]
    field_simp [hU.ne', hV.ne']
  · have he : r = 0 := by omega
    subst r
    have hz (a : Fin 0 → Fin b) : u a = 0 := by
      rw [Fintype.sum_unique] at hu
      have ha : a = (default : Fin 0 → Fin b) := funext fun i => i.elim0
      rwa [ha]
    simp only [hz, zero_mul, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds

end

end Agafonov.Algthermo.Affine
