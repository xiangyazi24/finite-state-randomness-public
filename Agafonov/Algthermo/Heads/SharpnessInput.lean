module
public import Agafonov.Algthermo.Heads.AdaptiveFamily
public import Agafonov.Algthermo.Heads.SharpnessWindows
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# Adaptive dimension of the sharpness input

The lower-head input of *Selection-based multi-head Kamae–Weiss*
(§3.10.1) is full-dimensional because every sufficiently late leader
block sees a proper marginal of every parity group it meets. The
finite configuration union costs only a polynomial per block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory ProbabilityTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

private def actualBlockCapital {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (N L : ℕ) : ℝ :=
  (blockTrace G (prefixList x N) (G.run x N).1 (G.run x N).2
    (prefixList (fun i => x (N + i)) L)).factors.prod

private theorem sharpnessBlock_bad_bound {d q k : ℕ} (hd : 0 < d) (hk : k+1 < d)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (c : ℝ) (_ : 0 < c) :
    let x := parityGroupTape hd (sharpnessGroupCell d)
    ∀ᶠ n : ℕ in atTop,
      sharpnessLaw hd {ω | Real.exp (c*(2*(n : ℝ)+1)) ≤ actualBlockCapital G (x ω) (n*n) (2*n+1)} ≤
        (q : ℝ≥0∞)*((n*n+1 : ℕ) : ℝ≥0∞)^k * ENNReal.ofReal (Real.exp (-c*(2*(n : ℝ)+1))) := by
  intro x
  filter_upwards [sharpnessGroup_windows_miss hd hk] with n hn
  let N := n*n
  let L := 2*n+1
  let T := Real.exp (c*(2*(n : ℝ)+1))
  let C := Fin q × (Fin k → Fin (N+1))
  let bad (z : C) : Set (Sum ℕ ℕ → Fin d → Fin 2) :=
    {ω | T ≤ (blockTrace G (prefixList (x ω) N) z.1 (fun i => (z.2 i).val)
      (prefixList (fun i => x ω (N+i)) L)).factors.prod}
  have hsub : {ω | T ≤ actualBlockCapital G (x ω) N L} ⊆ ⋃ z : C, bad z := by
    intro ω hω
    let z : C := ((G.run (x ω) N).1,
      fun i => ⟨(G.run (x ω) N).2 i, Nat.lt_succ_of_le (G.position_le (x ω) N i)⟩)
    exact Set.mem_iUnion.mpr ⟨z,hω⟩
  have hrow (z : C) : sharpnessLaw hd (bad z) ≤ ENNReal.ofReal (1 / T) :=
    parityTape_blockTrace_tail hd (fun _ => 1) (fun _ => by norm_num) (sharpnessGroupCell d)
      G z.1 (fun i => (z.2 i).val) N L T (Real.exp_pos _) (hn _)
  have hT : 1 / T = Real.exp (-c*(2*(n : ℝ)+1)) := by
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  calc
    _ ≤ sharpnessLaw hd (⋃ z : C, bad z) := measure_mono hsub
    _ ≤ ∑ z : C, sharpnessLaw hd (bad z) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _z : C, ENNReal.ofReal (1/T) := Finset.sum_le_sum (fun z _ => hrow z)
    _ = _ := by
      have hcard : Fintype.card C = q * (N+1)^k := by
        simp [C]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        Nat.cast_mul, Nat.cast_pow, hT, N]

private theorem sharpnessBlock_ae_eventually {d q k : ℕ} (hd : 0 < d) (hk : k+1 < d)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (c : ℝ) (hc : 0 < c) :
    let x := parityGroupTape hd (sharpnessGroupCell d)
    ∀ᵐ ω ∂(sharpnessLaw hd), ∀ᶠ n : ℕ in atTop,
      actualBlockCapital G (x ω) (n*n) (2*n+1) < Real.exp (c*(2*(n : ℝ)+1)) := by
  intro x
  obtain ⟨K,hK⟩ := eventually_atTop.mp (sharpnessBlock_bad_bound hd hk G c hc)
  let U := K+1
  let μ := sharpnessLaw hd
  let E (n : ℕ) : Set (Sum ℕ ℕ → Fin d → Fin 2) :=
    {ω | Real.exp (c*(2*((n+U : ℕ) : ℝ)+1)) ≤
      actualBlockCapital G (x ω) ((n+U)*(n+U)) (2*(n+U)+1)}
  let r := Real.exp (-2*c)
  let A := (q : ℝ)*2^k*Real.exp (-c)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hs : Summable (fun n : ℕ => A*((n+U : ℕ) : ℝ)^(2*k)*r^(n+U)) := by
    refine (summable_nat_add_iff (f := fun n : ℕ => A*(n : ℝ)^(2*k)*r^n) U).mpr ?_
    exact (summable_pow_mul_geometric_of_norm_lt_one (2*k) hr).mul_left A |>.congr
      (fun n => by ring)
  have hdom (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (A*((n+U : ℕ) : ℝ)^(2*k)*r^(n+U)) := by
    let m := n+U
    have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m, U]; omega)
    have hbase := hK m (by dsimp [m,U]; omega)
    apply hbase.trans
    have hp : ((m : ℝ)*(m : ℝ)+1)^k ≤ (2*(m : ℝ)^2)^k := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [hm, mul_nonneg (sub_nonneg.mpr hm) (by positivity : 0 ≤ (m : ℝ)+1)]
    have hrewrite : Real.exp (-c*(2*(m : ℝ)+1)) = Real.exp (-c)*r^m := by
      rw [show -c*(2*(m : ℝ)+1) = -c+(m : ℝ)*(-2*c) by ring, Real.exp_add, Real.exp_nat_mul]
    have hreal : (q : ℝ) * ((m : ℝ)*(m : ℝ)+1)^k * Real.exp (-c*(2*(m : ℝ)+1)) ≤
        A * (m : ℝ)^(2*k) * r^m := by
      calc
        _ ≤ (q : ℝ)*(2*(m : ℝ)^2)^k*Real.exp (-c*(2*(m : ℝ)+1)) := by gcongr
        _ = _ := by rw [hrewrite, mul_pow, ← pow_mul]; unfold A; ring
    have H := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)] at H
    have hcast : (m : ℝ)*(m : ℝ)+1 = ↑(m*m+1 : ℕ) := by push_cast; rfl
    rw [hcast, ENNReal.ofReal_natCast] at H
    exact H
  have hsum : (∑' n, μ (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hdom)
  have he := ae_eventually_notMem (μ := μ) hsum
  filter_upwards [he] with ω hω
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop (J+U)] with n hn
  have hv := hJ (n-U) (by omega)
  simpa only [E, Set.mem_ofPred_eq, Nat.sub_add_cancel (show U ≤ n by omega), not_le] using hv

/-- Almost every paired input has full adaptive dimension up to one less
than the number of roles in each parity group. -/
theorem sharpnessInput_ae_dimension {d h : ℕ} (hd : 0 < d) (hh : 0 < h) (hh' : h < d) :
    ∀ᵐ ω ∂(sharpnessLaw hd), DimensionNormal h (parityGroupTape hd (sharpnessGroupCell d) ω) := by
  apply ae_dimensionNormal_of_square_log_gains _ _ hh
  intro q G hG m
  let c : ℝ := 1/((m : ℝ)+1)
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [sharpnessBlock_ae_eventually hd (by omega : (h-1)+1 < d) G c hc] with ω hω
  filter_upwards [hω] with n hn
  let x := parityGroupTape hd (sharpnessGroupCell d) ω
  let N := n*n
  let L := 2*n+1
  have hnL : (n+1)*(n+1) = N+L := by dsimp [N,L]; ring
  have hpos (u : Fin q) (b : Fin 2) : 0 < G.factor u b := by
    apply mul_pos (by norm_num [Fintype.card_fin])
    exact_mod_cast hG u b
  have hcap := finiteCapital_append_block G x N L
  change G.finiteNormalizedCapital (prefixList x (N+L)) =
    G.finiteNormalizedCapital (prefixList x N) * actualBlockCapital G x N L at hcap
  have hstart := adaptiveTapeCapital_pos G x (fun _ => hpos _ _) N
  have hend := adaptiveTapeCapital_pos G x (fun _ => hpos _ _) (N+L)
  rw [hcap] at hend
  have hM := pos_of_mul_pos_right hend hstart.le
  rw [hnL, hcap, Real.log_mul hstart.ne' hM.ne']
  apply add_le_add_right
  exact (Real.log_lt_log hM hn).le.trans_eq (Real.log_exp _)

end
end Agafonov.Algthermo.Heads
