import Agafonov.Algthermo.SelectedWindowNormality
import Agafonov.Algthermo.SelectedLetterBias
import Agafonov.Algthermo.DeterministicPast

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

/-- Positive entropy and its selected-letter witness exclude ordinary
normal-output preservation. The necessity uses no linear-growth
assumption and only the binary instance of the bias theorem. -/
theorem normalOutput_entropy_necessary (hBias : EntropicBiasStatement)
    (e : ℕ → ℕ) (he : StrictMono e)
    (H : ∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x → IsNormal (x ∘ e)) :
    pastEntropy (Kamae1973.rangeIndicator e) = 0 := by
  let η := pastEntropy (Kamae1973.rangeIndicator e)
  change η = 0
  have hη : 0 ≤ η := boolPastEntropy_nonnegative _
  by_cases hz : η = 0
  · exact hz
  · have hpos : 0 < η := lt_of_le_of_ne hη (fun h => hz (Eq.symm h))
    obtain ⟨x, hx, a, ha⟩ := hBias e he hpos 2 (by decide)
    have hn : IsNormal (x ∘ e) := H 2 (by decide) x hx
    have hlim :
        Tendsto (frequency (fun t => x (e t) = a))
          atTop (𝓝 (1 / (2 : ℝ))) :=
      normal_letter_event_frequency (by decide : 0 < (2 : ℕ)) hn a
    have hh : 1 / (2 : ℝ) + η ^ 2 / (16 * (2 : ℝ)) ≤ 1 / (2 : ℝ) := by
      change 1 / (2 : ℝ) + η ^ 2 / (16 * (2 : ℝ)) ≤
        limsup (frequency (fun t => x (e t) = a)) atTop at ha
      rw [hlim.limsup_eq] at ha
      exact ha
    have hstrict : 0 < η ^ 2 / (16 * (2 : ℝ)) :=
      div_pos (pow_pos hpos _) (by norm_num)
    exact (not_le_of_gt (lt_add_of_pos_right _ hstrict) hh).elim

/-- Zero affine-past entropy yields orthogonality after binary
recoding, then the general selected-window normality argument. -/
theorem normalOutput_entropy_sufficient (hEntropy : AffineEntropyStatement)
    (e : ℕ → ℕ) (he : StrictMono e) (hlinear : Kamae1973.HasLinearGrowth e)
    (hz : pastEntropy (Kamae1973.rangeIndicator e) = 0) :
    ∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x → IsNormal (x ∘ e) := by
  let z := Kamae1973.rangeIndicator e
  have hzero : pastEntropy (finTwoEquiv.symm ∘ z) = 0 :=
    (boolPastEntropy_finTwo z).trans hz
  have horthFin : AffineOrthogonal (finTwoEquiv.symm ∘ z) :=
    (hEntropy 2 (finTwoEquiv.symm ∘ z)).mpr hzero
  have horth : AffineOrthogonal z := (boolAffineOrthogonal_finTwo z).mp horthFin
  intro b hb x hx
  exact normalOutput_of_affineOrthogonal e he hlinear horth b hb x hx

/-- The completely deterministic subcase is a consequence of the
same affine-entropy sufficiency, not a replacement for that theorem. -/
theorem normalOutput_of_deterministic_mask (hEntropy : AffineEntropyStatement)
    (e : ℕ → ℕ) (he : StrictMono e) (hlinear : Kamae1973.HasLinearGrowth e)
    (hz : IsCompletelyDeterministic (Kamae1973.rangeIndicator e)) :
    ∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x → IsNormal (x ∘ e) :=
  normalOutput_entropy_sufficient hEntropy e he hlinear (deterministicPast _ hz)

/-- Combine the two independently stated entropy inputs with the
proved rank-window implication at the exact normal-output contract. -/
theorem normalOutput_of_entropy_theorems
    (hEntropy : AffineEntropyStatement) (hBias : EntropicBiasStatement) :
    NormalOutputStatement := by
  intro e he hlinear
  exact ⟨normalOutput_entropy_necessary hBias e he,
    normalOutput_entropy_sufficient hEntropy e he hlinear⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.normalOutput_entropy_necessary
#print axioms Agafonov.Algthermo.normalOutput_entropy_sufficient
#print axioms Agafonov.Algthermo.normalOutput_of_deterministic_mask
#print axioms Agafonov.Algthermo.normalOutput_of_entropy_theorems
