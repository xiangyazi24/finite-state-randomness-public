module
public import Agafonov.Algthermo.Order.MultiplicativeSelection
public import Agafonov.Algthermo.Order.NormalMultiplicativeSign
public import Agafonov.Algthermo.Order.Staircase
@[expose] public section

/-!
# Separation between the selection orders

Item 7, Theorem 2 uses a completely deterministic staircase and the
selector of a normal multiplicative sign as the two witnesses.
-/

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Order Agafonov.Kamae1973

/-- The staircase and a normal multiplicative sign realize both
separations between the selection orders. -/
theorem OrderSeparation_holds : OrderSeparationStatement := by
  refine ⟨exists_cd_incomparable, ?_⟩
  obtain ⟨f, hf, hm⟩ := exists_normal_multiplicative_sign
  obtain ⟨hp, hn⟩ := MultiplicativeSelection_holds f hf hm
  refine ⟨pairEnumerator f, pairEnumerator_strictMono f, pairEnumerator_linearGrowth f, hp, ?_⟩
  intro h hh Hpres
  obtain ⟨x, hx, hbad⟩ := hn h 2 hh (by decide)
  exact hbad ((oneSlope (by decide : 2 ≤ 2) (x ∘ pairEnumerator f)).mp (Hpres 2 (by decide) x hx))

end Agafonov.Algthermo
