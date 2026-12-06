module
public import Agafonov.Algthermo.PushdownDimension
@[expose] public section

/-! The passage from a finite-word entropy bound to the half-barrier
inequalities for arbitrary and named mass classes. -/

namespace Agafonov.Algthermo.Storage

open scoped ENNReal

theorem success_fsDim_le_twice_of_finiteWordEntropy
    (hEntropy : finiteWordEntropyStatement)
    (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool)
    (hwin : succeeds strong G.wordMass s x) :
    fsDim strong x ≤ 2 * s := by
  obtain ⟨c, hc, hE⟩ := hEntropy G
  apply pushdownSuccess_fsDim_le_of_alignedCost G x s 2 c strong (by norm_num) hwin
  · intro k N hk hN hmass
    exact hE k N _ hk hN (by simp) hmass

theorem le_twice_sInf_of_forall (a : ℝ≥0∞) (S : Set ℝ≥0∞)
    (h : ∀ v ∈ S, a ≤ 2 * v) : a ≤ 2 * sInf S := by
  have hn : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [← ENNReal.div_le_iff' hn ht]
  apply le_sInf
  intro v hv
  rw [ENNReal.div_le_iff' hn ht]
  exact h v hv

theorem halfBarrier_extended_of_finiteWordEntropy
    (hEntropy : finiteWordEntropyStatement) (A : Set Mass)
    (hA : ∀ μ ∈ A, ∃ G : PushdownGambler, μ = G.wordMass)
    (x : Tape) (strong : Bool) :
    ENNReal.ofReal (fsDim strong x) ≤ 2 * extendedDim strong A x := by
  unfold extendedDim
  apply le_twice_sInf_of_forall
  rintro v ⟨s, μ, hμ, _, hwin, rfl⟩
  obtain ⟨G, rfl⟩ := hA μ hμ
  have H := ENNReal.ofReal_le_ofReal
    (success_fsDim_le_twice_of_finiteWordEntropy hEntropy G x s strong hwin)
  rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at H

theorem halfBarrier_of_finiteWordEntropy
    (hEntropy : finiteWordEntropyStatement) : halfBarrierStatement := by
  constructor
  · exact fun A hA x strong => halfBarrier_extended_of_finiteWordEntropy hEntropy A hA x strong
  · intro x τ bounded strong
    have H := halfBarrier_extended_of_finiteWordEntropy hEntropy (pdMasses τ bounded)
      (fun _ h => by obtain ⟨G, _, e⟩ := h; exact ⟨G, e⟩) x strong
    have ht : (2 : ℝ≥0∞) * extendedDim strong (pdMasses τ bounded) x ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (pushdownExtendedDim_ne_top τ bounded strong x)
    have E := (ENNReal.ofReal_le_iff_le_toReal ht).mp H
    simpa [pdDim, dimension, ENNReal.toReal_mul] using E

end Agafonov.Algthermo.Storage
