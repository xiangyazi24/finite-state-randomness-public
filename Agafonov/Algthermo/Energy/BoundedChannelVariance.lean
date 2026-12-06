module
public import Agafonov.Algthermo.Energy.ReturnPlantingLaw
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-!
# Bounded channel combinations and variance

For the criterion in §4 of *Partition functions of finite-state energies
and loss of normality*, a uniformly bounded nonnegative active combination
has vanishing variance per return block.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

private theorem returnWeight_hasSum {b : ℕ} (hb : 2 ≤ b)
    {v : List (Fin b)} (hv : v ≠ []) (n : ℕ) :
    HasSum (fun Y : Fin n → {y : List (Fin b) // FirstReturnWord v y} =>
      ((b : ℝ) ^ (List.ofFn fun i => (Y i).val).flatten.length)⁻¹) 1 := by
  let Q : PlantingLaw {y : List (Fin b) // FirstReturnWord v y} (fun _ => 0) :=
    ⟨firstReturnWeight, firstReturnWeight_nonneg, firstReturnWeight_hasSum hb hv,
      by simp⟩
  have hq := (plantingIIDTupleLaw Q (fun _ => le_rfl) n).total
  have he : (plantingIIDTupleLaw Q (fun _ => le_rfl) n).mass =
      (fun Y => ((b : ℝ) ^ (List.ofFn fun i => (Y i).val).flatten.length)⁻¹) := by
    funext Y
    exact firstReturnWeight_prod_eq Y
  rwa [he] at hq

private theorem returnExpectation_bound {b : ℕ} (hb : 2 ≤ b)
    {v : List (Fin b)} (hv : v ≠ []) (n : ℕ) (f : List (Fin b) → ℝ) (K : ℝ)
    (h : ∀ Y : Fin n → {y : List (Fin b) // FirstReturnWord v y},
      0 ≤ f (List.ofFn fun i => (Y i).val).flatten ∧
      f (List.ofFn fun i => (Y i).val).flatten ≤ K) :
    0 ≤ returnExpectation v n f ∧ returnExpectation v n f ≤ K := by
  let q (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}) :=
    ((b : ℝ) ^ (List.ofFn fun i => (Y i).val).flatten.length)⁻¹
  let g (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}) :=
    q Y * f (List.ofFn fun i => (Y i).val).flatten
  have hq : HasSum q 1 := returnWeight_hasSum hb hv n
  have hq0 (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}) : 0 ≤ q Y := by
    dsimp only [q]
    positivity
  have hg (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}) : 0 ≤ g Y :=
    mul_nonneg (hq0 Y) (h Y).1
  have hle (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}) : g Y ≤ q Y * K :=
    mul_le_mul_of_nonneg_left (h Y).2 (hq0 Y)
  have hs := hq.mul_right K
  have hsg := hs.summable.of_nonneg_of_le hg hle
  change 0 ≤ (∑' Y, g Y) ∧ (∑' Y, g Y) ≤ K
  refine ⟨tsum_nonneg hg, ?_⟩
  exact (hsg.tsum_le_tsum hle hs.summable).trans_eq (hs.tsum_eq.trans (one_mul K))

/-- A nonnegative, bounded combination of active orbit deficits satisfies
the frozen sublinear variance condition. -/
theorem sublinearChannelVariance_of_boundedMix {b d : ℕ} (hb : 2 ≤ b)
    (M : WeightedEdges b d) (mode : EnergyAggregation) {v : List (Fin b)} (hv : v ≠ [])
    (τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ)
    (K : ℝ)
    (hnonneg : ∀ c, M.ActiveOrbit mode v c → 0 ≤ τ c)
    (hnorm : (∑ c ∈ Finset.univ.filter (M.ActiveOrbit mode v), τ c) = 1)
    (hf : let F := fun w : List (Fin b) =>
        (∑ c ∈ Finset.univ.filter (M.ActiveOrbit mode v),
          τ c * M.orbitEnergy mode c.1 c.2 w) - uniformMeanEnergy (M.energy mode) * w.length
      ∀ n (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}),
        0 ≤ F (List.ofFn fun i => (Y i).val).flatten ∧
        F (List.ofFn fun i => (Y i).val).flatten ≤ K) :
    M.SublinearChannelVariance mode v := by
  let F := fun w : List (Fin b) =>
    (∑ c ∈ Finset.univ.filter (M.ActiveOrbit mode v),
      τ c * M.orbitEnergy mode c.1 c.2 w) - uniformMeanEnergy (M.energy mode) * w.length
  refine ⟨τ, fun c hc => hnonneg c (Finset.mem_filter.mp hc).2, hnorm, ?_⟩
  let s (n : ℕ) := returnExpectation v n (fun w => (F w - returnExpectation v n F)^2)
  change liminf (fun n : ℕ => s n / (n : ℝ)) atTop = 0
  have hs (n : ℕ) : 0 ≤ s n ∧ s n ≤ K^2 := by
    have hmean := returnExpectation_bound hb hv n F K (hf n)
    apply returnExpectation_bound hb hv n _ (K^2)
    intro Y
    have hy := hf n Y
    refine ⟨sq_nonneg _, ?_⟩
    have hdiff : |F (List.ofFn fun i => (Y i).val).flatten - returnExpectation v n F| ≤ K :=
      abs_le.mpr ⟨by linarith only [hy.1, hmean.2], by linarith only [hy.2, hmean.1]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have htop : Tendsto (fun n : ℕ => K^2 / (n : ℝ)) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hi.const_mul (K^2)
  have ht : Tendsto (fun n : ℕ => s n / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun n => div_nonneg (hs n).1 (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right (hs n).2 (Nat.cast_nonneg _))
  exact ht.liminf_eq

/-- A lower variance contribution from every disjoint window forces a
positive real liminf when the normalized variance is bounded above. -/
theorem normalizedVariance_liminf_pos (V : ℕ → ℝ) (p : ℕ) (hp : 0 < p)
    (a B : ℝ) (ha : 0 < a)
    (hlo : ∀ n : ℕ, (n / p : ℕ) * a ≤ V n)
    (hhi : ∀ n : ℕ, V n ≤ (n : ℝ) * B) :
    0 < liminf (fun n : ℕ => V n / (n : ℝ)) atTop := by
  let δ := a / (2 * (p : ℝ))
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hden : 0 < 2 * (p : ℝ) := by positivity
  have hδ : 0 < δ := div_pos ha hden
  have hupper : ∀ᶠ n in atTop, V n / (n : ℝ) ≤ B := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    exact (div_le_iff₀ hnR).mpr (by simpa only [mul_comm B] using hhi n)
  have hlower : ∀ᶠ n in atTop, δ ≤ V n / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 * p)] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcount : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hmul := Nat.mul_le_mul_right p hcount
    have hmod := Nat.mod_lt n hp
    have hrem := Nat.mod_add_div n p
    have hcover : n ≤ (n / p) * (2 * p) := by
      calc
        n = n % p + (n / p) * p := by rw [mul_comm (n / p) p, hrem]
        _ ≤ (n / p) * p + (n / p) * p := by omega
        _ = (n / p) * (2 * p) := by ring
    have hcoverR : (n : ℝ) ≤ ((n / p : ℕ) : ℝ) * (2 * (p : ℝ)) := by
      exact_mod_cast hcover
    apply (le_div_iff₀ hnR).mpr
    calc
      δ * (n : ℝ) ≤ δ * (((n / p : ℕ) : ℝ) * (2 * (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hcoverR hδ.le
      _ = ((n / p : ℕ) : ℝ) * a := by dsimp only [δ]; field_simp
      _ ≤ _ := hlo n
  exact hδ.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hupper) hlower)

end Agafonov.Algthermo.Energy
