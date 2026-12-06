module
public import Agafonov.Algthermo.Heads.SharpnessBias
public import Agafonov.Algthermo.Heads.SharpnessInput
public import Agafonov.Algthermo.SelectedHeadCount
@[expose] public section

/-!
# Optimality of the product head count for selection

The clocked selector in *Selection-based multi-head Kamae–Weiss*
(§3.10.1) retains one letter in each aligned block. On one tape drawn
from the parity-group law, the input has full adaptive dimension at
one less than the product head count, and the output loses dimension
at the prescribed number of heads.
-/

namespace Agafonov.Algthermo

open Algthermo.Heads MeasureTheory

/-- Head-product sharpness holds for the clocked, one-per-block selector,
including the identity-selection case at one selector head. -/
theorem HeadProductSharpness_holds : HeadProductSharpnessStatement := by
  intro g r hg hr hgr
  let k := g - 1
  let d := r * (k+1)
  have hk : k+1 = g := Nat.sub_add_cancel hg
  have hd_eq : d = g*r := by dsimp [d]; rw [hk, Nat.mul_comm]
  have hd : 0 < d := by rw [hd_eq]; omega
  have hin := sharpnessInput_ae_dimension hd (show 0 < g*r-1 by omega)
    (show g*r-1 < d by rw [hd_eq]; omega)
  have hout := sharpnessOutput_ae_dimension hr hd
  obtain ⟨ω,hω,hω'⟩ := (hin.and hout).exists
  let x := parityGroupTape hd (sharpnessGroupCell d) ω
  obtain ⟨hclock,hquota⟩ := sharpnessSelector_quota k
  exact ⟨(2^k)*(2^k), sharpnessSelector k, hclock, hquota, x, hω, hω'⟩

end Agafonov.Algthermo
