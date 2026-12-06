module
public import Agafonov.Algthermo.Heads.CopyLagSchedule
public import Agafonov.Algthermo.Heads.RankCopyPlateau
public import Agafonov.Algthermo.Heads.RankCopyRoots
@[expose] public section

/-!
# Rank lags for the unbalanced selector

The causal source for *Selection-based multi-head Kamae–Weiss*
(§3.9) uses a lag constant on each dyadic rank phase. A fourteenth
power of the phase accommodates logarithmic physical gaps while
leaving a sublinear prediction exception count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology

/-- Prescribed lag measured in pairs of selected ranks. -/
def selectorCycleLag (i : ℕ) : ℕ := (copyPhase i+1)^14

/-- The prescribed selector lag increases only at phase changes. -/
theorem selectorCycleLag_mono : Monotone selectorCycleLag := by
  intro i j hij
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (copyPhase_mono hij) 1) 14

/-- The lag budget is sublinear in the selected-pair count. -/
theorem selectorCycleLag_sublinear (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, (selectorCycleLag i : ℝ) ≤ ε*i := by
  have hsum : Summable (fun j : ℕ => (j : ℝ)^14*((1/2 : ℝ)^j)) :=
    summable_pow_mul_geometric_of_norm_lt_one 14 (by norm_num [Real.norm_eq_abs])
  have hz : Tendsto (fun j : ℕ => (j : ℝ)^14/(2 : ℝ)^j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_mul,inv_pow] using hsum.tendsto_atTop_zero
  have hphase : Tendsto (fun i => copyPhase i+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp copyPhase_tendsto
  filter_upwards [(tendsto_order.1 (hz.comp hphase)).2 (ε/4) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with i hi hi₀
  let j := copyPhase i+1
  change (j : ℝ)^14/(2 : ℝ)^j < ε/4 at hi
  have hpow : (2 : ℕ)^j ≤ 4*i := by
    rw [show j = copyPhase i+1 from rfl,pow_succ]
    have H := (copyPhase_bounds i).1
    omega
  have hi' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^j)).1 hi
  change ((j^14 : ℕ) : ℝ) ≤ ε*i
  rw [Nat.cast_pow]
  calc
    _ ≤ (ε/4)*(4*(i : ℝ)) := hi'.le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpow) (by positivity))
    _ = _ := by ring

/-- Once the copy count catches up within a constant phase, the
odd-rank address is exactly the even root at the prescribed lag. -/
theorem rankCopyRoot_plateau (g : ℕ → ℕ) (a i : ℕ)
    (hlate : a+g a < i) (hflat : ∀ j, a ≤ j → j ≤ i → g j = g a) :
    rankCopyRoot g (2*i+1) = Sum.inl (i-g a) := by
  have hcount (j : ℕ) (hlo : a+g a < j) (hhi : j ≤ i+1) :
      rankCopyCount g j = j-g a := by
    have hja : a+(j-a) = j := by omega
    have hpos : j-a ≠ 0 := by omega
    have H := rankCopyCount_plateau g a (j-a) (fun k hk => hflat _ (by omega) (by omega))
    rw [hja,ite_eq_right hpos,max_eq_right ((rankCopyCount_le g a).trans (by omega))] at H
    exact H
  unfold rankCopyRoot
  rw [ite_eq_right (by omega : (2*i+1)%2 ≠ 0),show (2*i+1)/2=i by omega,
    hcount i hlate (by omega),hcount (i+1) (by omega) le_rfl,
    ite_eq_right (by omega : i+1-g a ≠ i-g a)]

end Agafonov.Algthermo.Heads
