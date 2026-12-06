module
public import Agafonov.Algthermo.QuotaReplayCompiler
public import Agafonov.Algthermo.DiscrepancyCapitalTransfer
@[expose] public section

namespace Agafonov.Algthermo

open Multihead

/-- A bounded-discrepancy finite selector can be replayed with one
complete selector group per output head, without an exact block quota. -/
theorem finiteDiscrepancyReplay_capital {b k q h m : ℕ} {A : Type} [Fintype A]
    (hb : 2 ≤ b) (R : SelectionRule b k A)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h)
    (x : ℕ → Fin b) (e : QuotaReplayHead k h ≃ Fin m)
    (hd : BoundedDiscrepancy (fun n => R.accepts (R.run x n).1 = true)) :
    ∃ p : ℕ, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin p) m,
      ∀ n, H.finiteNormalizedCapital (prefixList x n) =
        G.finiteNormalizedCapital
          (prefixList (output x (fun t => R.accepts (R.run x t).1 = true))
            (retained (fun t => R.accepts (R.run x t).1 = true) n)) := by
  obtain ⟨B,hB⟩ := discrepancyEqualIntervalBound
    (fun n => R.accepts (R.run x n).1 = true) hd
  exact finiteReplay_capital_of_intervalBound hb R G x e B hB

/-- Bounded discrepancy for a binary observation-language selector
preserves dimension normality and adaptive randomness at the product
head count. -/
theorem discrepancySelection : DiscrepancySelectionStatement := by
  apply discrepancySelection_of_finiteReplay
  intro g r hg hr A inst S x
  exact fun hd q H =>
    @finiteDiscrepancyReplay_capital 2 (g - 1) q (r - 1) (g * r - 1) A inst
      (by decide) S H x (quotaReplayHeadEquiv g r hg hr) hd

end Agafonov.Algthermo
