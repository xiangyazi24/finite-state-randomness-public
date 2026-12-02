import Agafonov.MultiheadInstabilityLower
import Agafonov.MultiheadInstabilityUpper

/-!
# Fixed-head union instability

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, Theorem 6.1.
For every head count at least two, the two streams built from a common
source have both singleton predimensions below one and both pair
predimensions equal to one.
-/

namespace Agafonov

/-- Theorem 6.1 with the shared-source witnesses and quantitative bounds of
the paper's proof, using eventual avoidance of summable bad prefixes. -/
theorem multihead_instability_theorem : multiheadInstabilityStatement := by
  intro h hh
  obtain ⟨R, hpair, hPairStrong⟩ := exists_instabilityStream_pair_dimensions h hh
  have hhpos : 1 ≤ h := by omega
  have hleft := instabilityStream_upper h hhpos false R
  have hright := instabilityStream_upper h hhpos true R
  have hle := Multihead.dimH_le_DimH (b := 2) (by decide) (show 0 < h by omega)
  exact ⟨R, (hle _).trans hleft, hleft, (hle _).trans hright, hright, hpair, hPairStrong⟩

/-- For every fixed head count at least two, a union of two singletons
has both predimensions strictly above their respective singleton maxima
(Theorem 6.1). -/
theorem multihead_union_instability (h : ℕ) (hh : 2 ≤ h) :
    ∃ X Z : ℕ → Fin 2,
      max (Multihead.dimH h {X}) (Multihead.dimH h {Z}) < Multihead.dimH h {X, Z} ∧
      max (Multihead.DimH h {X}) (Multihead.DimH h {Z}) < Multihead.DimH h {X, Z} := by
  obtain ⟨R, hX, hXStrong, hZ, hZStrong, hpair, hPairStrong⟩ :=
    multihead_instability_theorem h hh
  have hp : (0 : ℝ) < (MultiheadRepairedMachine.prime h : ℝ) := by
    exact_mod_cast (MultiheadRepairedMachine.prime_prime h).pos
  have hlt : 1 - 1 / (MultiheadRepairedMachine.prime h : ℝ) < 1 :=
    sub_lt_self _ (one_div_pos.mpr hp)
  refine ⟨instabilityStream h false R, instabilityStream h true R, ?_, ?_⟩
  · rw [hpair]
    exact (max_le hX hZ).trans_lt hlt
  · rw [hPairStrong]
    exact (max_le hXStrong hZStrong).trans_lt hlt

end Agafonov

#print axioms Agafonov.multihead_instability_theorem
#print axioms Agafonov.multihead_union_instability
