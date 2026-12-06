module
public import Agafonov.Algthermo.Heads.PairingGridContacts
@[expose] public section

/-!
# Interpolation between pairing horizons

The data-block estimate for the adaptive three-head separation
(§7) holds through a sequence of geometric horizons. Every prefix
lies within a fixed multiplicative factor of its next horizon.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology

noncomputable section

/-- The geometric horizons are strictly increasing. -/
theorem pairingGridHorizon_strictMono : StrictMono pairingGridHorizon := by
  intro i j h
  unfold pairingGridHorizon pairingGridWidth
  exact Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by decide : 1 < 4) h) (by decide : 8 ≠ 0)

private theorem pairingGridHorizon_succ (j : ℕ) :
    pairingGridHorizon (j+1) = 65536*pairingGridHorizon j := by
  unfold pairingGridHorizon pairingGridWidth
  rw [pow_succ' (4 : ℕ) j,mul_pow]
  rfl

/-- At any sufficiently large prefix cutoff, the next enclosing
horizon has at least the prescribed scale and costs at most a fixed
factor compared to that cutoff. -/
theorem pairingGrid_enclosing (J : ℕ) (n : ℕ) (hn : pairingGridHorizon J < n) :
    ∃ j ≥ J, n ≤ pairingGridHorizon j ∧ pairingGridHorizon j ≤ 65536*n := by
  have hex : ∃ j, n ≤ pairingGridHorizon j := ⟨n,pairingGridHorizon_strictMono.id_le n⟩
  let j := Nat.find hex
  have hj : n ≤ pairingGridHorizon j := Nat.find_spec hex
  have hJ : J < j := by
    by_contra! h
    exact (not_le_of_gt hn) (hj.trans (pairingGridHorizon_strictMono.monotone h))
  have hprev : pairingGridHorizon (j-1) < n :=
    lt_of_not_ge (Nat.find_min hex (by omega : j-1 < j))
  refine ⟨j,hJ.le,hj,?_⟩
  rw [show j = j-1+1 by omega,pairingGridHorizon_succ]
  exact Nat.mul_le_mul_left _ hprev.le

private theorem pairingGridWidth_ratio_zero :
    Tendsto (fun j : ℕ => (pairingGridWidth j : ℝ)/(pairingGridHorizon j : ℝ)) atTop (𝓝 0) := by
  have H := summable_geometric_of_norm_lt_one (by norm_num : ‖((1/4 : ℝ)^7)‖ < 1)
  refine H.tendsto_atTop_zero.congr fun j => ?_
  unfold pairingGridHorizon pairingGridWidth
  push_cast
  rw [one_div,inv_pow,inv_pow,← pow_mul,Nat.mul_comm 7 j,pow_mul]
  have hp : (0 : ℝ) < 4^j := by positivity
  field_simp

/-- The contact charges and the final partial block are negligible
compared to the grid horizon. -/
theorem pairingGridOverhead_zero (k : ℕ) :
    Tendsto (fun j : ℕ => Real.log 2*((k+1 : ℝ)*pairingGridContactBound j+pairingGridWidth j) /
      (pairingGridHorizon j : ℝ)) atTop (𝓝 0) := by
  have H := ((tendsto_const_nhds (x := (k+1 : ℝ))).mul pairingGridContactBound_tendsto).add
    pairingGridWidth_ratio_zero
  have H' := (tendsto_const_nhds (x := Real.log 2)).mul H
  simpa only [mul_zero,add_zero,mul_add,add_div,mul_div_assoc] using H'

end
end Agafonov.Algthermo.Heads
