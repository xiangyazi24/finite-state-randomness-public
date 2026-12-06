module
public import Agafonov.Algthermo.Heads.ToggleCapital
@[expose] public section

/-!
# Correlation criterion for the restricted blind separator

The finite toggle and gale conversion reduce the conclusion of the
restricted blind separator (§2.5) to a tape of positive cofinal guarded
correlation that passes the blind local tests.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead

/-- The exact blind separator is equivalent to existence of the same tape and
endpoints with the correlation bound, before any wager is constructed. -/
theorem blindSeparator_iff_cofinalCorrelation : BlindSeparatorStatement ↔
    ∀ η : ℚ, 0 < η → η ≤ 1/4 →
      let δ : ℚ := η / (2^20) / 52
      ∃ (x : ℕ → Fin 2) (N : ℕ → ℕ),
        IsNormal x ∧ BlindLocalNormal x ∧ StrictMono N ∧ Tendsto N atTop atTop ∧
        ∀ᶠ s in atTop, (δ : ℝ) ≤ toggleCorrelation x (N s) / N s := by
  constructor
  · intro h η hη hηmax
    obtain ⟨q,G,hG,x,N,hx,hlocal,hmono,hN,hcorr,hgain,hdim⟩ := h η hη hηmax
    exact ⟨x,N,hx,hlocal,hmono,hN,hcorr⟩
  · intro h η hη hηmax
    let δ : ℚ := η / (2^20) / 52
    obtain ⟨x,N,hx,hlocal,hmono,hN,hcorr⟩ := h η hη hηmax
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδmax : δ ≤ 2 / 3 := by dsimp [δ]; norm_num; linarith
    obtain ⟨q,G,hG,hgain,hdim⟩ := toggle_gain_of_correlation δ hδ hδmax x N hN hcorr
    exact ⟨q,G,hG,x,N,hx,hlocal,hmono,hN,hcorr,hgain,hdim⟩

end Agafonov.Algthermo.Heads
