module
public import Agafonov.Algthermo.Pushdown.RationalPaddingPrefixes
public import Agafonov.Algthermo.Pushdown.RationalPaddingEndpoints
public import Agafonov.Algthermo.NormalMirror
@[expose] public section

/-! Removing periodic zero wagers preserves rational finite-state
gambler success at the rescaled exponent. Corollary 4.4. -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage
noncomputable section

private theorem padding_fair_full : fairLaw.FullSupport := by
  intro a
  change (0:ℝ) < (2:ℝ)⁻¹
  positivity

/-- The binary gale exponent normalizes the finite-state probability mass. -/
theorem padding_galeValue {Q : Type} (F : WeightedGambler fairLaw Q)
    (s : ℝ) (w : Word) :
    F.galeValue s F.start w = (2 : ℝ)^(s * (w.length : ℝ)) * startedMass F F.start w := by
  have hm : fairLaw.wordMass w = (2 : ℝ)^(-(w.length : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
    exact LetterDistribution.uniform_wordMass 2 (by decide) w
  unfold WeightedGambler.galeValue startedMass
  rw [hm, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  rw [show -(w.length : ℝ)*(1-s)=s*(w.length : ℝ)+ -(w.length : ℝ) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  ring

private theorem padding_fs_antitone {Q : Type} (F : WeightedGambler fairLaw Q)
    (x : Tape) :
    Antitone (fun n => startedMass F F.start (prefixList x n)) := by
  intro i j hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  change startedMass F F.start (prefixList x (i+k)) ≤ startedMass F F.start (prefixList x i)
  rw [prefix_add, startedMass_append]
  exact mul_le_of_le_one_right (startedMass_nonneg F _ _) (startedMass_le_one F _ _)

/-- The finite-state dimension of the padded tape is at least the
retained fraction, when the unpadded tape has dimension one. -/
theorem periodicPad_fsDim_lower (x : Tape) (hx : fsDim false x = 1)
    (p h : ℕ) (hp : 0 < p) :
    (p : ℝ)/(p+h : ℕ) ≤ fsDim false (periodicPad p (p+h) 0 x) := by
  let q := p+h
  let y := periodicPad p q 0 x
  have hpr : (0:ℝ)<p := by positivity
  have hq : 0<q := by dsimp [q]; omega
  have hqr : (0:ℝ)<q := by positivity
  change (p:ℝ)/(q:ℝ) ≤ sInf (finiteStateSuccessExponents fairLaw y)
  apply le_csInf (finiteStateSuccessExponents_nonempty (by decide : 2≤2)
    fairLaw padding_fair_full y)
  rintro s ⟨hs,Q,hQ,F,hF,hwin⟩
  let : Fintype Q := hQ
  let H := pullPadGambler hp h F
  have hcap : cofinalPrefixCapital (fun n => startedMass F F.start (prefixList y n)) s := by
    intro B N
    obtain ⟨n, hn, hB⟩ := hwin B N
    rw [padding_galeValue, prefix_length] at hB
    exact ⟨n, hn, hB⟩
  have hend (k : ℕ) :
      startedMass F F.start (prefixList y (q*k)) ≤
        startedMass H H.start (prefixList x (p*k)) := by
    dsimp only [y,q]
    rw [← padFromPhase_prefix_endpoint p h hp x k]
    exact pullPadGambler_mass_le hp h F _
  let t := s*(q:ℝ)/(p:ℝ)
  have hscale : s*(q:ℝ)=t*(p:ℝ) := by
    change s*(q:ℝ) = (s*(q:ℝ)/(p:ℝ))*(p:ℝ)
    exact (div_mul_cancel₀ _ hpr.ne').symm
  have hw := cofinalPrefixCapital_of_endpoints
    (fun n => startedMass F F.start (prefixList y n))
    (fun n => startedMass H H.start (prefixList x n)) hq hp hs
    (fun n => startedMass_nonneg F _ _) (padding_fs_antitone F y) hscale hend hcap
  have hH : H.GaleSucceeds t x := by
    intro B N
    obtain ⟨n, hn, hB⟩ := hw B N
    refine ⟨n, hn, ?_⟩
    rw [padding_galeValue, prefix_length]
    exact hB
  have ht : 0≤t := by dsimp [t]; positivity
  have hdim := finiteStateDimension_le_of_mem (x:=x)
    (show t ∈ finiteStateSuccessExponents fairLaw x from
      ⟨ht,Q × Fin p,inferInstance,H,pullPadGambler_rational hp h F hF,hH⟩)
  change fsDim false x ≤ t at hdim
  rw [hx] at hdim
  have hmul := (le_div_iff₀ hpr).mp (show 1≤s*(q:ℝ)/(p:ℝ) from hdim)
  exact (div_le_iff₀ hqr).mpr (by simpa [mul_comm] using hmul)

end
end Agafonov.Algthermo.Pushdown
