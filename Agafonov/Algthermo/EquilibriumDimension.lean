import Agafonov.Algthermo.PressureLimits
import Agafonov.NormalityDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact
import Agafonov.Algthermo.EnergyPressure
import Agafonov.Kamae1973.ZeroEntropyDisjoint
import Agafonov.Kamae1973.CompleteDeterminism
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
/-!
# Stationary energy and the Gibbs variational inequality
A stationary cylinder law gives a subadditive expected energy.
The finite Gibbs inequality bounds entropy plus energy by the log
partition function. Passing to the limsup does not presuppose
convergence of the pressure sequence.
-/
namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators
noncomputable section
/-- Expected energy of a stationary law on words of fixed length. -/
private def stationaryWordEnergy {b : ℕ}
    (A : List (Fin b) → ℝ) (μ : BlockFamily (Fin b)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin b, μ.law n w * A (List.ofFn w)
/-- The two marginals of the split law evaluate separate word functions. -/
private theorem stationarySplit_first {b : ℕ}
    (μ : BlockFamily (Fin b)) (A : List (Fin b) → ℝ) (n m : ℕ) :
    (∑ p : (Fin n → Fin b) × (Fin m → Fin b),
      Agafonov.Kamae1973.splitBlockLaw μ n m p * A (List.ofFn p.1)) =
      stationaryWordEnergy A μ n := by
  classical
  rw [Fintype.sum_prod_type]
  change (∑ u : Fin n → Fin b, ∑ v : Fin m → Fin b,
    Agafonov.Kamae1973.splitBlockLaw μ n m (u, v) *
      A (List.ofFn u)) = _
  calc
    _ = ∑ u : Fin n → Fin b,
        (∑ v : Fin m → Fin b,
          Agafonov.Kamae1973.splitBlockLaw μ n m (u, v)) *
          A (List.ofFn u) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
    _ = stationaryWordEnergy A μ n := by
      unfold stationaryWordEnergy
      apply Finset.sum_congr rfl
      intro u _
      have hm := (Agafonov.Kamae1973.blockFamily_split_marginals μ n m).1
      have h := congrFun hm u
      change (∑ v : Fin m → Fin b,
        Agafonov.Kamae1973.splitBlockLaw μ n m (u, v)) = μ.law n u at h
      rw [h]
/-- The suffix marginal of the split law is stationary as well. -/
private theorem stationarySplit_second {b : ℕ}
    (μ : BlockFamily (Fin b)) (A : List (Fin b) → ℝ) (n m : ℕ) :
    (∑ p : (Fin n → Fin b) × (Fin m → Fin b),
      Agafonov.Kamae1973.splitBlockLaw μ n m p * A (List.ofFn p.2)) =
      stationaryWordEnergy A μ m := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ v : Fin m → Fin b, ∑ u : Fin n → Fin b,
    Agafonov.Kamae1973.splitBlockLaw μ n m (u, v) *
      A (List.ofFn v)) = _
  calc
    _ = ∑ v : Fin m → Fin b,
        (∑ u : Fin n → Fin b,
          Agafonov.Kamae1973.splitBlockLaw μ n m (u, v)) *
          A (List.ofFn v) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
    _ = stationaryWordEnergy A μ m := by
      unfold stationaryWordEnergy
      apply Finset.sum_congr rfl
      intro v _
      have hm := (Agafonov.Kamae1973.blockFamily_split_marginals μ n m).2
      have h := congrFun hm v
      change (∑ u : Fin n → Fin b,
        Agafonov.Kamae1973.splitBlockLaw μ n m (u, v)) = μ.law m v at h
      rw [h]
/-- Expected subadditivity follows solely from the two stationary marginals. -/
theorem stationaryWordEnergy_add_le {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (μ : BlockFamily (Fin b)) (n m : ℕ) :
    stationaryWordEnergy A μ (n + m) ≤
      stationaryWordEnergy A μ n + stationaryWordEnergy A μ m := by
  classical
  let U := Fin n → Fin b
  let V := Fin m → Fin b
  have hsplit :
      stationaryWordEnergy A μ (n + m) =
        ∑ p : U × V,
          Agafonov.Kamae1973.splitBlockLaw μ n m p *
            A (List.ofFn (Fin.append p.1 p.2)) := by
    unfold stationaryWordEnergy Agafonov.Kamae1973.splitBlockLaw
    exact ((Fin.appendEquiv (α := Fin b) n m).sum_comp
      (fun w : Fin (n + m) → Fin b =>
        μ.law (n + m) w * A (List.ofFn w))).symm
  calc
    stationaryWordEnergy A μ (n + m) =
        ∑ p : U × V,
          Agafonov.Kamae1973.splitBlockLaw μ n m p *
            A (List.ofFn (Fin.append p.1 p.2)) := hsplit
    _ ≤ ∑ p : U × V,
          Agafonov.Kamae1973.splitBlockLaw μ n m p *
            (A (List.ofFn p.1) + A (List.ofFn p.2)) := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left
      · simpa only [List.ofFn_fin_append] using
          hA.2.1 (List.ofFn p.1) (List.ofFn p.2)
      · exact μ.nonneg (n + m) (Fin.append p.1 p.2)
    _ = (∑ p : U × V,
          Agafonov.Kamae1973.splitBlockLaw μ n m p *
            A (List.ofFn p.1)) +
          (∑ p : U × V,
          Agafonov.Kamae1973.splitBlockLaw μ n m p *
            A (List.ofFn p.2)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
    _ = stationaryWordEnergy A μ n + stationaryWordEnergy A μ m := by
      rw [stationarySplit_first, stationarySplit_second]
/-- Linear word bounds yield two-sided bounds on stationary expectation. -/
private theorem stationaryWordEnergy_bounds {b : ℕ}
    (A : List (Fin b) → ℝ) (μ : BlockFamily (Fin b))
    (C : ℝ) (hC : ∀ w, |A w| ≤ C * (w.length : ℝ)) (n : ℕ) :
    -(C * (n : ℝ)) ≤ stationaryWordEnergy A μ n ∧
      stationaryWordEnergy A μ n ≤ C * (n : ℝ) := by
  classical
  have hterm (w : Fin n → Fin b) :
      -(C * (n : ℝ)) ≤ A (List.ofFn w) ∧
        A (List.ofFn w) ≤ C * (n : ℝ) := by
    have hb : |A (List.ofFn w)| ≤ C * (n : ℝ) := by
      simpa using hC (List.ofFn w)
    exact ⟨(neg_le_neg hb).trans (neg_abs_le _), (le_abs_self _).trans hb⟩
  constructor
  · calc
      -(C * (n : ℝ)) =
          ∑ w : Fin n → Fin b, μ.law n w * (-(C * (n : ℝ))) := by
        rw [← Finset.sum_mul, μ.normalized n, one_mul]
      _ ≤ stationaryWordEnergy A μ n := by
        unfold stationaryWordEnergy
        apply Finset.sum_le_sum
        intro w _
        exact mul_le_mul_of_nonneg_left (hterm w).1 (μ.nonneg n w)
  · calc
      stationaryWordEnergy A μ n ≤
          ∑ w : Fin n → Fin b, μ.law n w * (C * (n : ℝ)) := by
        unfold stationaryWordEnergy
        apply Finset.sum_le_sum
        intro w _
        exact mul_le_mul_of_nonneg_left (hterm w).2 (μ.nonneg n w)
      _ = C * (n : ℝ) := by
        rw [← Finset.sum_mul, μ.normalized n, one_mul]
/-- The stationary expected energy per letter converges to the frozen liminf. -/
theorem stationaryWordEnergy_tendsto {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (μ : BlockFamily (Fin b)) :
    Tendsto (fun n : ℕ => stationaryWordEnergy A μ n / (n : ℝ))
      atTop (𝓝 (lawMeanEnergy A μ)) := by
  obtain ⟨C, hC⟩ := hA.2.2
  let K : ℝ := max C 0
  have hK : 0 ≤ K := le_max_right C 0
  have hbound : ∀ w, |A w| ≤ K * (w.length : ℝ) := by
    intro w
    exact (hC w).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _))
  let u : ℕ → ℝ := stationaryWordEnergy A μ
  have hsub : Subadditive u := stationaryWordEnergy_add_le A hA μ
  have hbelow : BddBelow (Set.range (fun n : ℕ => u n / (n : ℝ))) := by
    refine ⟨-K, ?_⟩
    rintro y ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst n
      simpa using neg_nonpos.mpr hK
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      apply (le_div_iff₀ hnpos).2
      rw [neg_mul]
      exact (stationaryWordEnergy_bounds A μ K hbound n).1
  have ht := hsub.tendsto_lim hbelow
  have hid : lawMeanEnergy A μ = hsub.lim := by
    change liminf (fun n => u n / (n : ℝ)) atTop = hsub.lim
    exact ht.liminf_eq
  rw [hid]
  exact ht
/-- Finite Gibbs inequality, stated with natural logarithms and an
unnormalized strictly positive comparison weight. -/
theorem finiteGibbsEntropy_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (p r : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (hr : ∀ i, 0 < r i) :
    Agafonov.finiteLawEntropy p +
      (∑ i, p i * Real.log (r i)) ≤ Real.log (∑ i, r i) := by
  classical
  let Z : ℝ := ∑ i, r i
  have hZ : 0 < Z := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Finset.sum_pos (fun j _ => hr j) ⟨i, Finset.mem_univ i⟩
  let q : ι → ℝ := fun i => r i / Z
  have hqpos (i : ι) : 0 < q i := div_pos (hr i) hZ
  have hqsum : (∑ i, q i) = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    change Z / Z = 1
    exact div_self hZ.ne'
  have hgap :
      0 ≤ ∑ i : ι,
        (p i * (Real.log (p i) - Real.log (q i)) - (p i - q i)) := by
    apply Finset.sum_nonneg
    intro i _
    exact Agafonov.gibbsGap_nonneg (hp i) (hqpos i).le
      (fun _ => hqpos i)
  have hgap' :
      0 ≤ (∑ i : ι, p i * Real.log (p i)) -
        (∑ i : ι, p i * Real.log (q i)) := by
    calc
      0 ≤ ∑ i : ι,
          (p i * (Real.log (p i) - Real.log (q i)) - (p i - q i)) := hgap
      _ = (∑ i : ι, p i * Real.log (p i)) -
          (∑ i : ι, p i * Real.log (q i)) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, hsum, hqsum]
        ring
  have hentropy :
      Agafonov.finiteLawEntropy p +
        (∑ i : ι, p i * Real.log (q i)) ≤ 0 := by
    have heq :
        Agafonov.finiteLawEntropy p =
          -(∑ i : ι, p i * Real.log (p i)) := by
      simp only [Agafonov.finiteLawEntropy, Real.negMulLog,
        neg_mul, Finset.sum_neg_distrib]
    calc
      Agafonov.finiteLawEntropy p +
          (∑ i : ι, p i * Real.log (q i)) =
          -((∑ i : ι, p i * Real.log (p i)) -
            (∑ i : ι, p i * Real.log (q i))) := by
        rw [heq]
        ring
      _ ≤ 0 := neg_nonpos.mpr hgap'
  have hlogq (i : ι) :
      Real.log (q i) = Real.log (r i) - Real.log Z := by
    dsimp [q]
    exact Real.log_div (hr i).ne' hZ.ne'
  have hsumlog :
      (∑ i : ι, p i * Real.log (q i)) =
        (∑ i : ι, p i * Real.log (r i)) - Real.log Z := by
    simp_rw [hlogq, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  calc
    Agafonov.finiteLawEntropy p + (∑ i, p i * Real.log (r i)) =
        (Agafonov.finiteLawEntropy p +
          (∑ i, p i * Real.log (q i))) + Real.log Z := by
      rw [hsumlog]
      ring
    _ ≤ 0 + Real.log Z := add_le_add hentropy (le_refl (Real.log Z))
    _ = Real.log (∑ i, r i) := by simp [Z]
/-- A finite stationary law satisfies the finite log-partition bound,
with entropy converted from nats to bits. -/
theorem stationaryFiniteGibbs_bound {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (μ : BlockFamily (Fin b))
    (β : ℝ) (n : ℕ) :
    μ.blockEntropy n / Real.log 2 + β * stationaryWordEnergy A μ n ≤
      logBits (wordPartition A β n) := by
  classical
  have hb0 : 0 < b := by omega
  letI : Nonempty (Fin n → Fin b) := ⟨fun _ => ⟨0, hb0⟩⟩
  let r : (Fin n → Fin b) → ℝ :=
    fun w => (2 : ℝ) ^ (β * A (List.ofFn w))
  have hr (w : Fin n → Fin b) : 0 < r w :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hG := finiteGibbsEntropy_bound (μ.law n) r
    (μ.nonneg n) (μ.normalized n) hr
  have hsum :
      (∑ w : Fin n → Fin b, μ.law n w * Real.log (r w)) =
        Real.log 2 * (β * stationaryWordEnergy A μ n) := by
    have hlog (w : Fin n → Fin b) :
        Real.log (r w) = Real.log 2 * (β * A (List.ofFn w)) := by
      dsimp [r]
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      ring
    simp_rw [hlog]
    calc
      (∑ w : Fin n → Fin b,
          μ.law n w * (Real.log 2 * (β * A (List.ofFn w)))) =
          ∑ w : Fin n → Fin b,
            (Real.log 2 * β) * (μ.law n w * A (List.ofFn w)) := by
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = Real.log 2 * (β * stationaryWordEnergy A μ n) := by
        rw [← Finset.mul_sum]
        unfold stationaryWordEnergy
        ring
  change μ.blockEntropy n + (∑ w, μ.law n w * Real.log (r w)) ≤
    Real.log (wordPartition A β n) at hG
  rw [hsum] at hG
  have hlog : 0 < Real.log (2 : ℝ) :=
    Real.log_pos (by norm_num : (1 : ℝ) < 2)
  change μ.blockEntropy n / Real.log 2 + β * stationaryWordEnergy A μ n ≤
    Real.log (wordPartition A β n) / Real.log 2
  apply (le_div_iff₀ hlog).2
  calc
    (μ.blockEntropy n / Real.log 2 + β * stationaryWordEnergy A μ n) *
        Real.log 2 =
        μ.blockEntropy n + Real.log 2 * (β * stationaryWordEnergy A μ n) := by
      field_simp [hlog.ne']
    _ ≤ Real.log (wordPartition A β n) := hG
/-- Every finite partition sum is positive. -/
private theorem positiveWordPartition {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) :
    0 < wordPartition A β n := by
  classical
  have hb0 : 0 < b := by omega
  let w : Fin n → Fin b := fun _ => ⟨0, hb0⟩
  change 0 < ∑ u : Fin n → Fin b, (2 : ℝ) ^ (β * A (List.ofFn u))
  apply Finset.sum_pos
  · intro u _
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  · exact ⟨w, Finset.mem_univ w⟩
private theorem wordSum_constant (b n : ℕ) (s : ℝ) :
    (∑ _w : Fin n → Fin b, s) = (b : ℝ) ^ n * s := by
  classical
  simp
private theorem logBits_monotone {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : logBits x ≤ logBits y := by
  have hlog := Real.log_le_log hx hxy
  have hinv : 0 ≤ (Real.log 2)⁻¹ :=
    inv_nonneg.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  simpa only [logBits, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right hlog hinv
private theorem logBits_mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logBits (x * y) = logBits x + logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne']
  ring
private theorem logBits_pow (x : ℝ) (n : ℕ) :
    logBits (x ^ n) = (n : ℝ) * logBits x := by
  unfold logBits
  rw [Real.log_pow]
  ring
private theorem logBits_two_rpow (r : ℝ) :
    logBits ((2 : ℝ) ^ r) = r := by
  unfold logBits
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  field_simp [hlog]
/-- The finite pressure has an eventual upper bound depending on
temperature and the linear growth constant. -/
private theorem pressureAtLength_boundedAbove {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ) :
    Filter.atTop.IsBoundedUnder (· ≤ ·) (pressureAtLength A β) := by
  obtain ⟨C, hC⟩ := hA.2.2
  let K : ℝ := max C 0
  have hK : ∀ w, |A w| ≤ K * (w.length : ℝ) := by
    intro w
    exact (hC w).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _))
  have hbp : 0 < (b : ℝ) := by
    have hb0 : 0 < b := by omega
    exact_mod_cast hb0
  have hupper (n : ℕ) :
      wordPartition A β n ≤
        (b : ℝ) ^ n * (2 : ℝ) ^ (|β| * K * (n : ℝ)) := by
    classical
    calc
      wordPartition A β n =
          ∑ w : Fin n → Fin b,
            (2 : ℝ) ^ (β * A (List.ofFn w)) := rfl
      _ ≤ ∑ _w : Fin n → Fin b,
            (2 : ℝ) ^ (|β| * K * (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro w _
        have habs : |β * A (List.ofFn w)| ≤
            |β| * K * (n : ℝ) := by
          rw [abs_mul]
          calc
            |β| * |A (List.ofFn w)| ≤
                |β| * (K * (List.ofFn w).length) :=
              mul_le_mul_of_nonneg_left (hK _) (abs_nonneg β)
            _ = |β| * K * (n : ℝ) := by simp [mul_assoc]
        have hle : β * A (List.ofFn w) ≤
            |β| * K * (n : ℝ) := (le_abs_self _).trans habs
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = (b : ℝ) ^ n * (2 : ℝ) ^ (|β| * K * (n : ℝ)) :=
        wordSum_constant b n _
  have hlog (n : ℕ) :
      logBits (wordPartition A β n) ≤
        (logBits b + |β| * K) * (n : ℝ) := by
    have hposB : 0 < (b : ℝ) ^ n := pow_pos hbp _
    have hposP : 0 < (2 : ℝ) ^ (|β| * K * (n : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    calc
      logBits (wordPartition A β n) ≤
          logBits ((b : ℝ) ^ n * (2 : ℝ) ^ (|β| * K * (n : ℝ))) :=
        logBits_monotone (positiveWordPartition hb A β n) (hupper n)
      _ = (logBits b + |β| * K) * (n : ℝ) := by
        rw [logBits_mul _ _ hposB hposP, logBits_pow, logBits_two_rpow]
        ring
  refine ⟨logBits b + |β| * K, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hnr : (0 : ℝ) < n := by
    exact_mod_cast (Nat.succ_le_iff.mp hn)
  change logBits (wordPartition A β n) / (n : ℝ) ≤
    logBits b + |β| * K
  exact (div_le_iff₀ hnr).2 (hlog n)
/-- Every stationary law lies below the asymptotic pressure at each
temperature, even when pressure convergence is not available. -/
theorem stationaryVariational_bound {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (μ : BlockFamily (Fin b)) (β : ℝ) :
    μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ ≤
      wordPressure A β := by
  have he := stationaryWordEnergy_tendsto A hA μ
  have hh :
      Tendsto (fun n : ℕ => μ.blockEntropy n / (n : ℝ))
        atTop (𝓝 μ.entropyRate) := by
    exact (tendsto_add_atTop_iff_nat 1).1
      (Agafonov.Kamae1973.entropyRate_tendsto μ)
  have hleft :
      Tendsto (fun n : ℕ =>
        (μ.blockEntropy n / (n : ℝ)) / Real.log 2 +
          β * (stationaryWordEnergy A μ n / (n : ℝ)))
        atTop (𝓝 (μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ)) :=
    (hh.div_const _).add (he.const_mul β)
  have hpoint :
      ∀ᶠ n : ℕ in atTop,
        (μ.blockEntropy n / (n : ℝ)) / Real.log 2 +
          β * (stationaryWordEnergy A μ n / (n : ℝ)) ≤
          pressureAtLength A β n := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hnr : (0 : ℝ) < n := by
      exact_mod_cast (Nat.succ_le_iff.mp hn)
    have hfin := stationaryFiniteGibbs_bound hb A μ β n
    change (μ.blockEntropy n / (n : ℝ)) / Real.log 2 +
        β * (stationaryWordEnergy A μ n / (n : ℝ)) ≤
        logBits (wordPartition A β n) / (n : ℝ)
    apply (le_div_iff₀ hnr).2
    calc
      ((μ.blockEntropy n / (n : ℝ)) / Real.log 2 +
          β * (stationaryWordEnergy A μ n / (n : ℝ))) * (n : ℝ) =
          μ.blockEntropy n / Real.log 2 +
            β * stationaryWordEnergy A μ n := by
        have hlogne : Real.log (2 : ℝ) ≠ 0 :=
          ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
        field_simp [hnr.ne', hlogne]
      _ ≤ logBits (wordPartition A β n) := hfin
  have hupper := pressureAtLength_boundedAbove hb A hA β
  have hcob :
      Filter.atTop.IsCoboundedUnder (· ≤ ·)
        (fun n : ℕ =>
          (μ.blockEntropy n / (n : ℝ)) / Real.log 2 +
            β * (stationaryWordEnergy A μ n / (n : ℝ))) := by
    have hevent := hleft.eventually
      (eventually_gt_nhds (show
        (μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ) - 1 <
        μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ by
        exact sub_lt_self _ (by norm_num : (0 : ℝ) < 1)))
    exact Filter.IsCoboundedUnder.of_frequently_ge
      (hevent.mono (fun _ h => h.le)).frequently
  have hlimsup := limsup_le_limsup hpoint hcob hupper
  change μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ ≤
    limsup (pressureAtLength A β) atTop
  rw [← hleft.limsup_eq]
  exact hlimsup
/-- Every equilibrium stationary law supplies a pressure subgradient. -/
theorem stationaryEquilibrium_subgradient {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (μ : BlockFamily (Fin b))
    (hμ : IsEnergyEquilibrium A β μ) :
    ∀ t : ℝ,
      wordPressure A β + (t - β) * lawMeanEnergy A μ ≤
        wordPressure A t := by
  have henergy : μ.entropyRate / Real.log 2 +
      β * lawMeanEnergy A μ = wordPressure A β := hμ
  intro t
  calc
    wordPressure A β + (t - β) * lawMeanEnergy A μ =
        μ.entropyRate / Real.log 2 + t * lawMeanEnergy A μ := by
      rw [← henergy]
      ring
    _ ≤ wordPressure A t := stationaryVariational_bound hb A hA μ t
/-- Equilibrium entropy is an affine image of a supporting slope. -/
theorem stationaryEquilibrium_entropySpectrum {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (μ : BlockFamily (Fin b))
    (hμ : IsEnergyEquilibrium A β μ) :
    ∃ e : ℝ,
      (∀ t : ℝ, wordPressure A β + (t - β) * e ≤ wordPressure A t) ∧
      μ.entropyRate / Real.log 2 = wordPressure A β - β * e := by
  refine ⟨lawMeanEnergy A μ,
    stationaryEquilibrium_subgradient hb A hA β μ hμ, ?_⟩
  change μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ =
    wordPressure A β at hμ
  calc
    μ.entropyRate / Real.log 2 =
        (μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ) -
          β * lawMeanEnergy A μ := by ring
    _ = wordPressure A β - β * lawMeanEnergy A μ := by rw [hμ]
/-- Every empirical equilibrium profile has entropy in the
supporting-slope spectrum, with the alphabet and bit normalizations explicit. -/
theorem equilibriumProfile_entropySpectrum {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (x : ℕ → Fin b) (hseq : IsEquilibriumSequence A β x)
    (S : Set ℕ) (μ : BlockFamily (Fin b))
    (hprofile : IsLimitProfile x S μ) :
    ∃ e : ℝ,
      (∀ t : ℝ, wordPressure A β + (t - β) * e ≤ wordPressure A t) ∧
      (μ.entropyRate / Real.log b) * logBits b =
        wordPressure A β - β * e := by
  obtain ⟨e, hgrad, hent⟩ :=
    stationaryEquilibrium_entropySpectrum hb A hA β μ (hseq S μ hprofile)
  refine ⟨e, hgrad, ?_⟩
  have hblog : Real.log (b : ℝ) ≠ 0 := by
    have hb1 : 1 < b := by omega
    exact ne_of_gt (Real.log_pos (by exact_mod_cast hb1))
  have htlog : Real.log (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  calc
    (μ.entropyRate / Real.log b) * logBits b =
        μ.entropyRate / Real.log 2 := by
      unfold logBits
      field_simp [hblog, htlog]
    _ = wordPressure A β - β * e := hent

/-- Supporting slopes of a finite real function form a compact set, possibly
empty. The two constraints one unit from the base point bound every slope. -/
private theorem supportingSlopes_compact (P : ℝ → ℝ) (β : ℝ) :
    IsCompact {e : ℝ | ∀ t : ℝ, P β + (t - β) * e ≤ P t} := by
  let K : Set ℝ := {e : ℝ | ∀ t : ℝ, P β + (t - β) * e ≤ P t}
  have hc : IsClosed K := by
    have heq : K = ⋂ t : ℝ, {e : ℝ | P β + (t - β) * e ≤ P t} := by
      ext e
      simp only [K, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    apply isClosed_iInter
    intro t
    exact isClosed_le
      (show Continuous (fun e : ℝ => P β + (t - β) * e) from
        continuous_const.add (continuous_const.mul continuous_id))
      continuous_const
  have hI : IsCompact (Set.Icc (P β - P (β - 1)) (P (β + 1) - P β)) :=
    isCompact_Icc
  apply hI.of_isClosed_subset hc
  intro e he
  change ∀ t : ℝ, P β + (t - β) * e ≤ P t at he
  have hl := he (β - 1)
  have hu := he (β + 1)
  rw [show β - 1 - β = -1 by ring, neg_one_mul, ← sub_eq_add_neg] at hl
  rw [show β + 1 - β = 1 by ring, one_mul] at hu
  exact ⟨sub_le_comm.mp hl, (le_sub_iff_add_le).2 (by simpa only [add_comm] using hu)⟩

/-- Both extrema of a nonempty set of normalized entropy values belong to
the compact normalized supporting-slope image. No extremum of the original
set is assumed attained, and the temperature may be zero. -/
private theorem supportingRate_extrema (P : ℝ → ℝ) (β L : ℝ)
    (hL : L ≠ 0) (R : Set ℝ) (hne : R.Nonempty)
    (hR : ∀ r ∈ R, ∃ e : ℝ,
      (∀ t : ℝ, P β + (t - β) * e ≤ P t) ∧ r * L = P β - β * e) :
    (∃ e : ℝ, (∀ t : ℝ, P β + (t - β) * e ≤ P t) ∧
      sInf R * L = P β - β * e) ∧
    (∃ e : ℝ, (∀ t : ℝ, P β + (t - β) * e ≤ P t) ∧
      sSup R * L = P β - β * e) := by
  let K : Set ℝ := {e : ℝ | ∀ t : ℝ, P β + (t - β) * e ≤ P t}
  let J : Set ℝ := (fun e : ℝ => (P β - β * e) / L) '' K
  have hj : IsCompact J :=
    (supportingSlopes_compact P β).image
      (show Continuous (fun e : ℝ => (P β - β * e) / L) from
        (continuous_const.sub (continuous_const.mul continuous_id)).div_const L)
  have hsub : R ⊆ J := by
    intro r hr
    obtain ⟨e, he, her⟩ := hR r hr
    exact ⟨e, he, (div_eq_iff hL).2 her.symm⟩
  have hlo : BddBelow R := BddBelow.mono hsub hj.bddBelow
  have hhi : BddAbove R := BddAbove.mono hsub hj.bddAbove
  have hcl : closure R ⊆ J := closure_minimal hsub hj.isClosed
  have hcert (r : ℝ) (hr : r ∈ J) :
      ∃ e : ℝ, (∀ t : ℝ, P β + (t - β) * e ≤ P t) ∧
        r * L = P β - β * e := by
    rcases hr with ⟨e, he, hr⟩
    exact ⟨e, he, ((div_eq_iff hL).1 hr).symm⟩
  exact ⟨hcert _ (hcl (csInf_mem_closure hne hlo)),
    hcert _ (hcl (csSup_mem_closure hne hhi))⟩

/-- A supporting slope at a differentiable point equals the derivative,
by Fermat's theorem applied after subtracting its affine function. -/
private theorem supportingSlope_eq_deriv (P : ℝ → ℝ) (β e : ℝ)
    (hd : DifferentiableAt ℝ P β)
    (he : ∀ t : ℝ, P β + (t - β) * e ≤ P t) :
    e = deriv P β := by
  have hm : IsLocalMin (P - (fun t : ℝ => t * e)) β := by
    change ∀ᶠ t in 𝓝 β, P β - β * e ≤ P t - t * e
    apply Eventually.of_forall
    intro t
    calc
      P β - β * e = P β + (t - β) * e - t * e := by ring
      _ ≤ P t - t * e := sub_le_sub_right (he t) _
  have hid : HasDerivAt (fun t : ℝ => t) 1 β := hasDerivAt_id' β
  have hh : HasDerivAt (P - (fun t : ℝ => t * e)) (deriv P β - e) β := by
    simpa only [one_mul] using hd.hasDerivAt.sub (hid.mul_const e)
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero hh)).symm

/-- At an interior point of the normal-temperature set, every supporting
slope equals the slope of the normal line. -/
private theorem supportingSlope_eq_normalMean {b : ℕ}
    (A : List (Fin b) → ℝ) (β e : ℝ)
    (hβ : β ∈ interior (normalTemperatures A))
    (he : ∀ t : ℝ, wordPressure A β + (t - β) * e ≤ wordPressure A t) :
    e = uniformMeanEnergy A := by
  let m := uniformMeanEnergy A
  have hbase_mem : β ∈ normalTemperatures A := interior_subset hβ
  have hbase : wordPressure A β = logBits b + β * m := by
    change wordPressure A β = logBits b + β * uniformMeanEnergy A at hbase_mem
    exact hbase_mem
  have hnear : ∀ᶠ t in 𝓝 β, t ∈ interior (normalTemperatures A) :=
    isOpen_interior.mem_nhds hβ
  have hm : IsLocalMin (fun t : ℝ => t * (m - e)) β := by
    change ∀ᶠ t in 𝓝 β, β * (m - e) ≤ t * (m - e)
    filter_upwards [hnear] with t ht
    have ht_mem : t ∈ normalTemperatures A := interior_subset ht
    have hline : wordPressure A t = logBits b + t * m := by
      change wordPressure A t = logBits b + t * uniformMeanEnergy A at ht_mem
      exact ht_mem
    have h := he t
    rw [hbase, hline] at h
    calc
      β * (m - e) =
          logBits b + β * m + (t - β) * e - t * e - logBits b := by ring
      _ ≤ logBits b + t * m - t * e - logBits b :=
        sub_le_sub_right (sub_le_sub_right h _) _
      _ = t * (m - e) := by ring
  have hid : HasDerivAt (fun t : ℝ => t) 1 β := hasDerivAt_id' β
  have hh : HasDerivAt (fun t : ℝ => t * (m - e)) (m - e) β := by
    simpa only [one_mul] using hid.mul_const (m - e)
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero hh)).symm

/-- Every empirical limit profile of a normal sequence has uniform cylinders. -/
private theorem normalProfile_uniform {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : IsNormal x) (S : Set ℕ) (μ : BlockFamily (Fin b))
    (hμ : IsLimitProfile x S μ) : IsUniformCylinderLaw μ := by
  have hbpos : 0 < b := by omega
  have hn := (isWeightedNormal_uniform_iff hbpos x).2 hx
  letI : (atTop ⊓ Filter.principal S).NeBot := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  intro n w
  have ht : Tendsto (fun N : ℕ => empiricalLaw x N n w) atTop
      (𝓝 (((b : ℝ) ^ n)⁻¹)) := by
    simpa only [empiricalLaw, wordCount_fin_eq_blockCount,
      LetterDistribution.uniform_wordMass, List.length_ofFn] using hn (List.ofFn w)
  exact tendsto_nhds_unique (hμ.2 n w) (ht.mono_left inf_le_left)

/-- The entropy rate of uniform cylinders is the natural logarithm of the
alphabet size. -/
private theorem uniformProfile_entropy {b : ℕ} (μ : BlockFamily (Fin b))
    (hμ : IsUniformCylinderLaw μ) : μ.entropyRate = Real.log b := by
  have hblock (n : ℕ) : μ.blockEntropy n = (n : ℝ) * Real.log b := by
    classical
    have hterm (w : Fin n → Fin b) :
        Real.negMulLog (μ.law n w) = μ.law n w * ((n : ℝ) * Real.log b) := by
      have hlog : Real.log (μ.law n w) = -((n : ℝ) * Real.log b) := by
        rw [hμ n w, Real.log_inv, Real.log_pow]
      unfold Real.negMulLog
      rw [hlog]
      ring
    unfold BlockFamily.blockEntropy finiteLawEntropy
    simp_rw [hterm]
    rw [← Finset.sum_mul, μ.normalized n, one_mul]
  have heq : (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ)) =
      fun _ : ℕ => Real.log (b : ℝ) := by
    funext k
    rw [hblock]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk]
  have ht := Agafonov.Kamae1973.entropyRate_tendsto μ
  rw [heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The stationary energy rate of uniform cylinders is the uniform mean
energy, since their finite expectations agree at every length. -/
private theorem uniformProfile_meanEnergy {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (μ : BlockFamily (Fin b))
    (hμ : IsUniformCylinderLaw μ) : lawMeanEnergy A μ = uniformMeanEnergy A := by
  have heq : (fun n : ℕ => stationaryWordEnergy A μ n / (n : ℝ)) =
      uniformEnergyAtLength A := by
    funext n
    unfold stationaryWordEnergy uniformEnergyAtLength
    simp_rw [hμ n]
    rw [← Finset.mul_sum]
    simp only [div_eq_mul_inv]
    ring
  have he := stationaryWordEnergy_tendsto A hA μ
  rw [heq] at he
  exact tendsto_nhds_unique he (energyPressure b hb A hA).2.1

/-- The entropy-rate spectrum and its consequences for a fixed
equilibrium sequence. -/
private theorem equilibriumDimension_core
    (b : ℕ) (hb : 2 ≤ b) (A : List (Fin b) → ℝ)
    (hA : IsWordEnergy A) (β : ℝ) (x : ℕ → Fin b)
    (hx : IsEquilibriumSequence A β x) :
    let P := wordPressure A
    let α := LetterDistribution.uniform b (by omega)
    let D := finiteStateDimension α x
    let U := finiteStateStrongDimension α x
    let spectrum : Set ℝ := {y | ∃ e : ℝ,
      (∀ t : ℝ, P β + (t - β) * e ≤ P t) ∧ y = P β - β * e}
    D * logBits b ∈ spectrum ∧ U * logBits b ∈ spectrum ∧
      (DifferentiableAt ℝ P β →
        D = (P β - β * deriv P β) / logBits b ∧ U = D) ∧
      (β ∈ interior (normalTemperatures A) → IsNormal x) ∧
      (β ∉ normalTemperatures A → ¬ IsNormal x) := by
  let α := LetterDistribution.uniform b (by omega)
  let D := finiteStateDimension α x
  let U := finiteStateStrongDimension α x
  let R : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r = μ.entropyRate / Real.log b}
  let spectrum : Set ℝ := {y | ∃ e : ℝ,
    (∀ t : ℝ, wordPressure A β + (t - β) * e ≤ wordPressure A t) ∧
      y = wordPressure A β - β * e}
  change D * logBits b ∈ spectrum ∧ U * logBits b ∈ spectrum ∧
    (DifferentiableAt ℝ (wordPressure A) β →
      D = (wordPressure A β - β * deriv (wordPressure A) β) / logBits b ∧ U = D) ∧
    (β ∈ interior (normalTemperatures A) → IsNormal x) ∧
    (β ∉ normalTemperatures A → ¬ IsNormal x)
  have hbReal : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hL : 0 < logBits b :=
    div_pos (Real.log_pos hbReal) (Real.log_pos (by norm_num))
  obtain ⟨S, _, μ, hμ⟩ :=
    Agafonov.exists_isLimitProfile_subset x Set.univ Set.infinite_univ
  have hne : R.Nonempty := ⟨μ.entropyRate / Real.log b, S, μ, hμ, rfl⟩
  have hr (r : ℝ) (hr' : r ∈ R) :
      ∃ e : ℝ, (∀ t : ℝ, wordPressure A β + (t - β) * e ≤ wordPressure A t) ∧
        r * logBits b = wordPressure A β - β * e := by
    rcases hr' with ⟨T, ν, hν, rfl⟩
    exact equilibriumProfile_entropySpectrum hb A hA β x hx T ν hν
  have hdim : D = sInf R ∧ U = sSup R := empiricalDimension b hb x
  have hext := supportingRate_extrema (wordPressure A) β (logBits b) hL.ne' R hne hr
  have hD : D * logBits b ∈ spectrum := by
    rw [hdim.1]
    exact hext.1
  have hU : U * logBits b ∈ spectrum := by
    rw [hdim.2]
    exact hext.2
  refine ⟨hD, hU, ?_, ?_, ?_⟩
  · intro hd
    obtain ⟨e, he, hde⟩ := hD
    obtain ⟨f, hf, huf⟩ := hU
    rw [supportingSlope_eq_deriv _ _ _ hd he] at hde
    rw [supportingSlope_eq_deriv _ _ _ hd hf] at huf
    have hdval := (eq_div_iff hL.ne').2 hde
    have huval := (eq_div_iff hL.ne').2 huf
    exact ⟨hdval, huval.trans hdval.symm⟩
  · intro hβ
    obtain ⟨e, he, hde⟩ := hD
    have hβ_mem : β ∈ normalTemperatures A := interior_subset hβ
    have hline : wordPressure A β = logBits b + β * uniformMeanEnergy A := by
      change wordPressure A β = logBits b + β * uniformMeanEnergy A at hβ_mem
      exact hβ_mem
    have heq := supportingSlope_eq_normalMean A β e hβ he
    have hnum : wordPressure A β - β * e = logBits b := by
      rw [heq, hline]
      ring
    rw [hnum] at hde
    have hdval : D = 1 := ((eq_div_iff hL.ne').2 hde).trans (div_self hL.ne')
    exact (finiteStateDimension_uniform_eq_one_iff_normal hb x).1 hdval
  · intro hout hn
    have hu := normalProfile_uniform hb x hn S μ hμ
    have hent := uniformProfile_entropy μ hu
    have hen := uniformProfile_meanEnergy hb A hA μ hu
    have heq : μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ =
        wordPressure A β := hx S μ hμ
    rw [hent, hen] at heq
    exact hout heq.symm

/-- The dimension frame follows from stationary equilibrium subgradients,
the empirical entropy formulas, and the local normal line. -/
theorem equilibriumDimension : EquilibriumDimensionStatement := by
  intro b hb A hA β x hx
  exact equilibriumDimension_core b hb A hA β x hx
end
end Agafonov.Algthermo
#print axioms Agafonov.Algthermo.stationaryWordEnergy_add_le
#print axioms Agafonov.Algthermo.stationaryWordEnergy_tendsto
#print axioms Agafonov.Algthermo.finiteGibbsEntropy_bound
#print axioms Agafonov.Algthermo.stationaryFiniteGibbs_bound
#print axioms Agafonov.Algthermo.stationaryVariational_bound
#print axioms Agafonov.Algthermo.stationaryEquilibrium_subgradient
#print axioms Agafonov.Algthermo.stationaryEquilibrium_entropySpectrum
#print axioms Agafonov.Algthermo.equilibriumProfile_entropySpectrum
#print axioms Agafonov.Algthermo.equilibriumDimension
