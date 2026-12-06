module
public import Agafonov.Algthermo.PartitionConcatenation
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-!
# Pressure limits for word energies

The finite partition and uniform-source arguments of Proposition basic in
*Partition functions of finite-state energies and loss of normality*, Section 2.
Positive and negative inverse temperatures use opposite Fekete inequalities.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators
noncomputable section

private theorem positive_alphabet {b : ℕ} (hb : 2 ≤ b) :
    (0 : ℝ) < b := by
  have h : 0 < b := by omega
  exact_mod_cast h

private theorem energy_linear_bound {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, |A w| ≤ C * (w.length : ℝ) := by
  obtain ⟨C, hC⟩ := hA.2.2
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro w
  exact (hC w).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _))

private theorem constant_word_sum (b n : ℕ) (t : ℝ) :
    (∑ _w : Fin n → Fin b, t) = (b : ℝ) ^ n * t := by
  simp

private theorem word_count_pos {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 < (b : ℝ) ^ n :=
  pow_pos (positive_alphabet hb) _

private theorem partition_pos {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) :
    0 < wordPartition A β n := by
  classical
  have hb0 : 0 < b := by omega
  let w : Fin n → Fin b := fun _ => ⟨0, hb0⟩
  have ht : 0 < (2 : ℝ) ^ (β * A (List.ofFn w)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hs :
      (2 : ℝ) ^ (β * A (List.ofFn w)) ≤
        ∑ u : Fin n → Fin b, (2 : ℝ) ^ (β * A (List.ofFn u)) := by
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n → Fin b)))
      (f := fun u => (2 : ℝ) ^ (β * A (List.ofFn u)))
      (a := w)
      (fun u _ => (Real.rpow_pos_of_pos
        (by norm_num : (0 : ℝ) < 2) (β * A (List.ofFn u))).le)
      (Finset.mem_univ w)
  exact ht.trans_le (by simpa only [wordPartition] using hs)

private theorem partition_bounds {b : ℕ} (_hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (C : ℝ)
    (hC : ∀ w, |A w| ≤ C * (w.length : ℝ))
    (β : ℝ) (n : ℕ) :
    (b : ℝ) ^ n * (2 : ℝ) ^ (-|β| * C * n) ≤
        wordPartition A β n ∧
      wordPartition A β n ≤
        (b : ℝ) ^ n * (2 : ℝ) ^ (|β| * C * n) := by
  classical
  have ht (w : Fin n → Fin b) :
      -|β| * C * (n : ℝ) ≤ β * A (List.ofFn w) ∧
        β * A (List.ofFn w) ≤ |β| * C * (n : ℝ) := by
    have habs : |β * A (List.ofFn w)| ≤ |β| * C * (n : ℝ) := by
      rw [abs_mul]
      calc
        |β| * |A (List.ofFn w)| ≤
            |β| * (C * (List.ofFn w).length) :=
          mul_le_mul_of_nonneg_left (hC _) (abs_nonneg β)
        _ = |β| * C * (n : ℝ) := by simp [mul_assoc]
    refine ⟨?_, (le_abs_self _).trans habs⟩
    calc
      -|β| * C * (n : ℝ) = -(|β| * C * (n : ℝ)) := by ring
      _ ≤ β * A (List.ofFn w) :=
        (neg_le_neg habs).trans (neg_abs_le _)
  constructor
  · calc
      (b : ℝ) ^ n * (2 : ℝ) ^ (-|β| * C * n) =
          ∑ _w : Fin n → Fin b, (2 : ℝ) ^ (-|β| * C * n) :=
        (constant_word_sum b n _).symm
      _ ≤ ∑ w : Fin n → Fin b, (2 : ℝ) ^ (β * A (List.ofFn w)) := by
        apply Finset.sum_le_sum
        intro w _
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (ht w).1
      _ = wordPartition A β n := rfl
  · calc
      wordPartition A β n =
          ∑ w : Fin n → Fin b, (2 : ℝ) ^ (β * A (List.ofFn w)) := rfl
      _ ≤ ∑ _w : Fin n → Fin b, (2 : ℝ) ^ (|β| * C * n) := by
        apply Finset.sum_le_sum
        intro w _
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (ht w).2
      _ = (b : ℝ) ^ n * (2 : ℝ) ^ (|β| * C * n) :=
        constant_word_sum b n _

private theorem logBits_monotone {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : logBits x ≤ logBits y := by
  have hlog := Real.log_le_log hx hxy
  have htwo : 0 ≤ (Real.log 2)⁻¹ :=
    inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  simpa only [logBits, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right hlog htwo

private theorem logBits_mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logBits (x * y) = logBits x + logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne']
  ring

private theorem logBits_div (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logBits (x / y) = logBits x - logBits y := by
  unfold logBits
  rw [Real.log_div hx.ne' hy.ne']
  ring

private theorem logBits_pow (x : ℝ) (n : ℕ) :
    logBits (x ^ n) = (n : ℝ) * logBits x := by
  unfold logBits
  rw [Real.log_pow]
  ring

private theorem logBits_rpow (x r : ℝ) (hx : 0 < x) :
    logBits (x ^ r) = r * logBits x := by
  unfold logBits
  rw [Real.log_rpow hx]
  ring

private theorem logBits_two_rpow (r : ℝ) :
    logBits ((2 : ℝ) ^ r) = r := by
  rw [logBits_rpow 2 r (by norm_num)]
  unfold logBits
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [div_self hlog, mul_one]

private theorem partition_log_bounds {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (C : ℝ)
    (hC : ∀ w, |A w| ≤ C * (w.length : ℝ))
    (β : ℝ) (n : ℕ) :
    (logBits b - |β| * C) * n ≤
        logBits (wordPartition A β n) ∧
      logBits (wordPartition A β n) ≤
        (logBits b + |β| * C) * n := by
  have hbounds := partition_bounds hb A C hC β n
  have hbp := word_count_pos hb n
  have hlo : 0 < (b : ℝ) ^ n * (2 : ℝ) ^ (-|β| * C * n) :=
    mul_pos hbp (Real.rpow_pos_of_pos (by norm_num) _)
  have hloglo := logBits_monotone hlo hbounds.1
  have hloghi :=
    logBits_monotone (partition_pos hb A β n) hbounds.2
  have hloid :
      logBits ((b : ℝ) ^ n * (2 : ℝ) ^ (-|β| * C * n)) =
        (logBits b - |β| * C) * n := by
    rw [logBits_mul _ _ hbp
        (Real.rpow_pos_of_pos (by norm_num) _),
      logBits_pow, logBits_two_rpow]
    ring
  have hhiid :
      logBits ((b : ℝ) ^ n * (2 : ℝ) ^ (|β| * C * n)) =
        (logBits b + |β| * C) * n := by
    rw [logBits_mul _ _ hbp
        (Real.rpow_pos_of_pos (by norm_num) _),
      logBits_pow, logBits_two_rpow]
    ring
  exact ⟨hloid ▸ hloglo, hhiid ▸ hloghi⟩

/-- Finite Fekete convergence for the two possible inequality directions. -/
private theorem finite_fekete (u : ℕ → ℝ)
    (hlo : ∃ l : ℝ, ∀ n, l ≤ u n / n)
    (hhi : ∃ r : ℝ, ∀ n, u n / n ≤ r)
    (hs : Subadditive u ∨ Subadditive (fun n => -u n)) :
    ∃ l : ℝ, Tendsto (fun n => u n / n) atTop (𝓝 l) := by
  rcases hs with hs | hs
  · obtain ⟨l, hl⟩ := hlo
    have hb : BddBelow (Set.range fun n => u n / n) := by
      refine ⟨l, ?_⟩
      rintro x ⟨n, rfl⟩
      exact hl n
    exact ⟨hs.lim, hs.tendsto_lim hb⟩
  · obtain ⟨r, hr⟩ := hhi
    have hb : BddBelow (Set.range fun n => (-u n) / n) := by
      refine ⟨-r, ?_⟩
      rintro x ⟨n, rfl⟩
      simpa only [neg_div] using neg_le_neg (hr n)
    have ht := hs.tendsto_lim hb
    refine ⟨-hs.lim, ?_⟩
    simpa only [neg_div, neg_neg] using ht.neg

private theorem pressure_tendsto {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ) :
    Tendsto (pressureAtLength A β) atTop (𝓝 (wordPressure A β)) := by
  obtain ⟨C, hC₀, hC⟩ := energy_linear_bound A hA
  let u : ℕ → ℝ := fun n => logBits (wordPartition A β n)
  have hbase : 0 ≤ logBits b := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
      have hb1n : 1 ≤ b := by omega
      exact_mod_cast hb1n
    unfold logBits
    exact div_nonneg (Real.log_nonneg hb1)
      (Real.log_pos (by norm_num)).le
  have hbaseWeak :
      -(logBits b + |β| * C) ≤ logBits b - |β| * C := by
    calc
      -(logBits b + |β| * C) = -logBits b - |β| * C := by ring
      _ ≤ logBits b - |β| * C :=
        sub_le_sub_right ((neg_nonpos.mpr hbase).trans hbase) _
  have hlo : ∃ l : ℝ, ∀ n, l ≤ u n / n := by
    refine ⟨-(logBits b + |β| * C), ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      have hnonneg : 0 ≤ logBits b + |β| * C :=
        add_nonneg hbase (mul_nonneg (abs_nonneg _) hC₀)
      have hlower : -(logBits b + |β| * C) ≤ 0 :=
        neg_nonpos.mpr hnonneg
      simpa [u, wordPartition, logBits, hA.1] using hlower
    · have hnpos : (0 : ℝ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      apply (le_div_iff₀ hnpos).2
      calc
        -(logBits b + |β| * C) * (n : ℝ) ≤
            (logBits b - |β| * C) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hbaseWeak hnpos.le
        _ ≤ u n := (partition_log_bounds hb A C hC β n).1
  have hhi : ∃ r : ℝ, ∀ n, u n / n ≤ r := by
    refine ⟨logBits b + |β| * C, ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      have hh : 0 ≤ logBits b + |β| * C :=
        add_nonneg hbase (mul_nonneg (abs_nonneg _) hC₀)
      simpa [u, wordPartition, logBits, hA.1] using hh
    · have hnpos : (0 : ℝ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      exact (div_le_iff₀ hnpos).2
        (by simpa only [u] using (partition_log_bounds hb A C hC β n).2)
  have hside : Subadditive u ∨ Subadditive (fun n => -u n) := by
    by_cases hβ : 0 ≤ β
    · left
      intro n m
      have hproduct := (partitionProduct b hb A hA β n m).1 hβ
      have hZ := partition_pos hb A β (n + m)
      have hlog := logBits_monotone hZ hproduct
      have hmul := logBits_mul
        (wordPartition A β n) (wordPartition A β m)
        (partition_pos hb A β n) (partition_pos hb A β m)
      change logBits (wordPartition A β (n + m)) ≤
        logBits (wordPartition A β n) + logBits (wordPartition A β m)
      exact hlog.trans_eq hmul
    · right
      have hβ' : β ≤ 0 := le_of_lt (lt_of_not_ge hβ)
      intro n m
      have hproduct := (partitionProduct b hb A hA β n m).2 hβ'
      have hZ := mul_pos (partition_pos hb A β n)
        (partition_pos hb A β m)
      have hlog := logBits_monotone hZ hproduct
      have hmul := logBits_mul
        (wordPartition A β n) (wordPartition A β m)
        (partition_pos hb A β n) (partition_pos hb A β m)
      have hge :
          logBits (wordPartition A β n) +
            logBits (wordPartition A β m) ≤
              logBits (wordPartition A β (n + m)) :=
        hmul.symm ▸ hlog
      change -logBits (wordPartition A β (n + m)) ≤
        -logBits (wordPartition A β n) +
          -logBits (wordPartition A β m)
      simpa only [neg_add_rev, add_comm] using neg_le_neg hge
  obtain ⟨l, hl⟩ := finite_fekete u hlo hhi hside
  have heq : wordPressure A β = l := by
    change limsup (fun n => u n / n) atTop = l
    exact hl.limsup_eq
  rw [heq]
  exact hl

private def meanWordEnergy {b : ℕ} (A : List (Fin b) → ℝ) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin b, A (List.ofFn w)) / (b : ℝ) ^ n

private theorem meanWordEnergy_add_le {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (n m : ℕ) :
    meanWordEnergy A (n + m) ≤
      meanWordEnergy A n + meanWordEnergy A m := by
  classical
  let U := Fin n → Fin b
  let V := Fin m → Fin b
  have hrewrite :
      (∑ w : Fin (n + m) → Fin b, A (List.ofFn w)) =
        ∑ p : U × V, A (List.ofFn p.1 ++ List.ofFn p.2) := by
    calc
      _ = ∑ p : U × V, A (List.ofFn (Fin.append p.1 p.2)) := by
        exact
          (Fintype.sum_equiv (Fin.appendEquiv (α := Fin b) n m)
            (fun p : U × V => A (List.ofFn (Fin.append p.1 p.2)))
            (fun w : Fin (n + m) → Fin b => A (List.ofFn w))
            (by intro p; rfl)).symm
      _ = ∑ p : U × V, A (List.ofFn p.1 ++ List.ofFn p.2) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [List.ofFn_fin_append]
  have hfirst :
      (∑ p : U × V, A (List.ofFn p.1)) =
        (b : ℝ) ^ m * ∑ u : U, A (List.ofFn u) := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ u : U, ∑ _v : V, A (List.ofFn u)) =
          ∑ u : U, (b : ℝ) ^ m * A (List.ofFn u) := by
            apply Finset.sum_congr rfl
            intro u _
            exact constant_word_sum b m _
      _ = (b : ℝ) ^ m * ∑ u : U, A (List.ofFn u) := by
        rw [Finset.mul_sum]
  have hsecond :
      (∑ p : U × V, A (List.ofFn p.2)) =
        (b : ℝ) ^ n * ∑ v : V, A (List.ofFn v) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      (∑ v : V, ∑ _u : U, A (List.ofFn v)) =
          ∑ v : V, (b : ℝ) ^ n * A (List.ofFn v) := by
            apply Finset.sum_congr rfl
            intro v _
            exact constant_word_sum b n _
      _ = (b : ℝ) ^ n * ∑ v : V, A (List.ofFn v) := by
        rw [Finset.mul_sum]
  have hsum :
      (∑ w : Fin (n + m) → Fin b, A (List.ofFn w)) ≤
        (b : ℝ) ^ m * (∑ u : U, A (List.ofFn u)) +
          (b : ℝ) ^ n * (∑ v : V, A (List.ofFn v)) := by
    calc
      _ = ∑ p : U × V, A (List.ofFn p.1 ++ List.ofFn p.2) :=
        hrewrite
      _ ≤ ∑ p : U × V,
            (A (List.ofFn p.1) + A (List.ofFn p.2)) := by
        apply Finset.sum_le_sum
        intro p _
        exact hA.2.1 _ _
      _ = _ := by rw [Finset.sum_add_distrib, hfirst, hsecond]
  have hn : 0 < (b : ℝ) ^ n := word_count_pos hb n
  have hm : 0 < (b : ℝ) ^ m := word_count_pos hb m
  change
    (∑ w : Fin (n + m) → Fin b, A (List.ofFn w)) /
      (b : ℝ) ^ (n + m) ≤
    (∑ u : U, A (List.ofFn u)) / (b : ℝ) ^ n +
      (∑ v : V, A (List.ofFn v)) / (b : ℝ) ^ m
  rw [pow_add]
  apply (div_le_iff₀ (mul_pos hn hm)).2
  calc
    (∑ w : Fin (n + m) → Fin b, A (List.ofFn w)) ≤
        (b : ℝ) ^ m * (∑ u : U, A (List.ofFn u)) +
          (b : ℝ) ^ n * (∑ v : V, A (List.ofFn v)) := hsum
    _ = ((∑ u : U, A (List.ofFn u)) / (b : ℝ) ^ n +
          (∑ v : V, A (List.ofFn v)) / (b : ℝ) ^ m) *
            ((b : ℝ) ^ n * (b : ℝ) ^ m) := by
      field_simp [hn.ne', hm.ne']

private theorem meanWordEnergy_bounds {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (C : ℝ)
    (hC : ∀ w, |A w| ≤ C * (w.length : ℝ)) (n : ℕ) :
    -(C * (n : ℝ)) ≤ meanWordEnergy A n ∧
      meanWordEnergy A n ≤ C * n := by
  classical
  have ht (w : Fin n → Fin b) :
      -(C * (n : ℝ)) ≤ A (List.ofFn w) ∧
        A (List.ofFn w) ≤ C * n := by
    have hc : |A (List.ofFn w)| ≤ C * (n : ℝ) := by
      simpa using hC (List.ofFn w)
    exact ⟨(neg_le_neg hc).trans (neg_abs_le _),
      (le_abs_self _).trans hc⟩
  have hlow :
      -((b : ℝ) ^ n * (C * (n : ℝ))) ≤
        ∑ w : Fin n → Fin b, A (List.ofFn w) := by
    calc
      _ = ∑ _w : Fin n → Fin b, -(C * (n : ℝ)) := by
        rw [constant_word_sum]; ring
      _ ≤ ∑ w : Fin n → Fin b, A (List.ofFn w) := by
        apply Finset.sum_le_sum
        intro w _
        exact (ht w).1
  have hhigh :
      (∑ w : Fin n → Fin b, A (List.ofFn w)) ≤
        (b : ℝ) ^ n * (C * (n : ℝ)) := by
    calc
      _ ≤ ∑ _w : Fin n → Fin b, C * (n : ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        exact (ht w).2
      _ = _ := constant_word_sum b n _
  have hbn := word_count_pos hb n
  constructor
  · dsimp [meanWordEnergy]
    apply (le_div_iff₀ hbn).2
    calc
      -(C * (n : ℝ)) * (b : ℝ) ^ n =
          -((b : ℝ) ^ n * (C * (n : ℝ))) := by ring
      _ ≤ ∑ w : Fin n → Fin b, A (List.ofFn w) := hlow
  · dsimp [meanWordEnergy]
    apply (div_le_iff₀ hbn).2
    calc
      (∑ w : Fin n → Fin b, A (List.ofFn w)) ≤
          (b : ℝ) ^ n * (C * (n : ℝ)) := hhigh
      _ = C * (n : ℝ) * (b : ℝ) ^ n := by ring

private theorem uniformEnergy_tendsto {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) :
    Tendsto (uniformEnergyAtLength A) atTop
      (𝓝 (uniformMeanEnergy A)) := by
  obtain ⟨C, hC₀, hC⟩ := energy_linear_bound A hA
  let u : ℕ → ℝ := meanWordEnergy A
  have hlo : ∃ l : ℝ, ∀ n, l ≤ u n / n := by
    refine ⟨-C, ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      have hzero : meanWordEnergy A 0 = 0 := by
        simp [meanWordEnergy, hA.1]
      simp [u, hzero, hC₀]
    · have hnpos : (0 : ℝ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      exact (le_div_iff₀ hnpos).2
        (by simpa [u] using (meanWordEnergy_bounds hb A C hC n).1)
  have hhi : ∃ r : ℝ, ∀ n, u n / n ≤ r := by
    refine ⟨C, ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      have hzero : meanWordEnergy A 0 = 0 := by
        simp [meanWordEnergy, hA.1]
      simp [u, hzero, hC₀]
    · have hnpos : (0 : ℝ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      exact (div_le_iff₀ hnpos).2
        (by simpa [u] using (meanWordEnergy_bounds hb A C hC n).2)
  have hsub : Subadditive u := meanWordEnergy_add_le hb A hA
  obtain ⟨l, hl⟩ := finite_fekete u hlo hhi (Or.inl hsub)
  have heq : uniformMeanEnergy A = l := by
    change limsup (fun n => u n / n) atTop = l
    exact hl.limsup_eq
  rw [heq]
  exact hl

/-- Weighted arithmetic–geometric mean makes every finite partition sum
log-convex, including at negative temperatures. -/
private theorem partition_log_convex {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (n : ℕ)
    (x y a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    wordPartition A (a * x + c * y) n ≤
      (wordPartition A x n) ^ a * (wordPartition A y n) ^ c := by
  classical
  let zx : ℝ := wordPartition A x n
  let zy : ℝ := wordPartition A y n
  have hzx : 0 < zx := partition_pos hb A x n
  have hzy : 0 < zy := partition_pos hb A y n
  let U : (Fin n → Fin b) → ℝ :=
    fun w => (2 : ℝ) ^ (x * A (List.ofFn w))
  let V : (Fin n → Fin b) → ℝ :=
    fun w => (2 : ℝ) ^ (y * A (List.ofFn w))
  have hU (w : Fin n → Fin b) : 0 < U w :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hV (w : Fin n → Fin b) : 0 < V w :=
    Real.rpow_pos_of_pos (by norm_num) _
  let p : (Fin n → Fin b) → ℝ := fun w => U w / zx
  let q : (Fin n → Fin b) → ℝ := fun w => V w / zy
  have hp (w : Fin n → Fin b) : 0 ≤ p w :=
    div_nonneg (hU w).le hzx.le
  have hq (w : Fin n → Fin b) : 0 ≤ q w :=
    div_nonneg (hV w).le hzy.le
  have hp_sum : (∑ w : Fin n → Fin b, p w) = 1 := by
    change (∑ w : Fin n → Fin b, U w / zx) = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change zx * zx⁻¹ = 1
    exact mul_inv_cancel₀ hzx.ne'
  have hq_sum : (∑ w : Fin n → Fin b, q w) = 1 := by
    change (∑ w : Fin n → Fin b, V w / zy) = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change zy * zy⁻¹ = 1
    exact mul_inv_cancel₀ hzy.ne'
  have ham :
      (∑ w : Fin n → Fin b, (p w) ^ a * (q w) ^ c) ≤ 1 := by
    calc
      _ ≤ (∑ w : Fin n → Fin b, (a * p w + c * q w)) := by
        apply Finset.sum_le_sum
        intro w _
        exact Real.geom_mean_le_arith_mean2_weighted
          ha hc (hp w) (hq w) hac
      _ = a * (∑ w : Fin n → Fin b, p w) +
            c * (∑ w : Fin n → Fin b, q w) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by rw [hp_sum, hq_sum, mul_one, mul_one, hac]
  have hterm (w : Fin n → Fin b) :
      (2 : ℝ) ^ ((a * x + c * y) * A (List.ofFn w)) =
        (zx ^ a * zy ^ c) * ((p w) ^ a * (q w) ^ c) := by
    have hs :
        (2 : ℝ) ^ ((a * x + c * y) * A (List.ofFn w)) =
          (U w) ^ a * (V w) ^ c := by
      dsimp [U, V]
      calc
        (2 : ℝ) ^ ((a * x + c * y) * A (List.ofFn w)) =
            (2 : ℝ) ^ ((x * A (List.ofFn w)) * a +
              (y * A (List.ofFn w)) * c) := by
                congr 1
                ring
        _ = (2 : ℝ) ^ ((x * A (List.ofFn w)) * a) *
              (2 : ℝ) ^ ((y * A (List.ofFn w)) * c) :=
          Real.rpow_add (by norm_num) _ _
        _ = ((2 : ℝ) ^ (x * A (List.ofFn w))) ^ a *
              ((2 : ℝ) ^ (y * A (List.ofFn w))) ^ c := by
          have hx : (2 : ℝ) ^ ((x * A (List.ofFn w)) * a) =
              ((2 : ℝ) ^ (x * A (List.ofFn w))) ^ a :=
            Real.rpow_mul (by norm_num) _ _
          have hy : (2 : ℝ) ^ ((y * A (List.ofFn w)) * c) =
              ((2 : ℝ) ^ (y * A (List.ofFn w))) ^ c :=
            Real.rpow_mul (by norm_num) _ _
          rw [hx, hy]
    rw [hs]
    dsimp [p, q]
    rw [Real.div_rpow (hU w).le hzx.le a,
      Real.div_rpow (hV w).le hzy.le c]
    have hzxa : zx ^ a ≠ 0 :=
      (Real.rpow_pos_of_pos hzx a).ne'
    have hzya : zy ^ c ≠ 0 :=
      (Real.rpow_pos_of_pos hzy c).ne'
    field_simp [hzxa, hzya]
  calc
    wordPartition A (a * x + c * y) n =
        ∑ w : Fin n → Fin b,
          (zx ^ a * zy ^ c) * ((p w) ^ a * (q w) ^ c) := by
      unfold wordPartition
      apply Finset.sum_congr rfl
      intro w _
      exact hterm w
    _ = (zx ^ a * zy ^ c) *
          (∑ w : Fin n → Fin b, (p w) ^ a * (q w) ^ c) := by
      rw [Finset.mul_sum]
    _ ≤ (zx ^ a * zy ^ c) * 1 := by
      exact mul_le_mul_of_nonneg_left ham
        (mul_nonneg (Real.rpow_nonneg hzx.le _) (Real.rpow_nonneg hzy.le _))
    _ = (wordPartition A x n) ^ a *
          (wordPartition A y n) ^ c := by
      simp [zx, zy]

private theorem finite_pressure_convex {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (n : ℕ) (hn : 0 < n) :
    ConvexOn ℝ Set.univ (fun β => pressureAtLength A β n) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hac
  have hpart := partition_log_convex hb A n x y a c ha hc hac
  have hlog :
      logBits (wordPartition A (a * x + c * y) n) ≤
        a * logBits (wordPartition A x n) +
          c * logBits (wordPartition A y n) := by
    have h := logBits_monotone
      (partition_pos hb A (a * x + c * y) n) hpart
    have hlogpow :
        logBits ((wordPartition A x n) ^ a *
          (wordPartition A y n) ^ c) =
          a * logBits (wordPartition A x n) +
            c * logBits (wordPartition A y n) := by
      rw [logBits_mul _ _
        (Real.rpow_pos_of_pos (partition_pos hb A x n) _)
        (Real.rpow_pos_of_pos (partition_pos hb A y n) _),
        logBits_rpow _ _ (partition_pos hb A x n),
        logBits_rpow _ _ (partition_pos hb A y n)]
    exact h.trans_eq hlogpow
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnpos.le
  change
    logBits (wordPartition A (a * x + c * y) n) / (n : ℝ) ≤
      a • (logBits (wordPartition A x n) / (n : ℝ)) +
        c • (logBits (wordPartition A y n) / (n : ℝ))
  simp only [smul_eq_mul]
  calc
    logBits (wordPartition A (a * x + c * y) n) / (n : ℝ) =
        logBits (wordPartition A (a * x + c * y) n) * (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
    _ ≤ (a * logBits (wordPartition A x n) +
          c * logBits (wordPartition A y n)) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hlog hinv
    _ = a * (logBits (wordPartition A x n) / (n : ℝ)) +
          c * (logBits (wordPartition A y n) / (n : ℝ)) := by
      ring

private theorem pressure_convex {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) :
    ConvexOn ℝ Set.univ (wordPressure A) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hac
  have ht := pressure_tendsto hb A hA (a * x + c * y)
  have hx := pressure_tendsto hb A hA x
  have hy := pressure_tendsto hb A hA y
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        pressureAtLength A (a * x + c * y) n ≤
          a * pressureAtLength A x n + c * pressureAtLength A y n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : 0 < n := by omega
    have h := (finite_pressure_convex hb A n hnpos).2
      (Set.mem_univ x) (Set.mem_univ y) ha hc hac
    simpa only [smul_eq_mul] using h
  have hlim :=
    le_of_tendsto_of_tendsto ht
      ((hx.const_mul a).add (hy.const_mul c)) hbound
  simpa only [smul_eq_mul] using hlim

/-- Finite Jensen inequality, with the uniform source and logarithms in bits. -/
private theorem pressure_ge_finite_mean {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) (hn : 0 < n) :
    logBits b + β * uniformEnergyAtLength A n ≤
      pressureAtLength A β n := by
  classical
  let d : ℝ := (b : ℝ) ^ n
  have hd : 0 < d := word_count_pos hb n
  have hweights :
      (∑ _w : Fin n → Fin b, d⁻¹) = 1 := by
    calc
      _ = (b : ℝ) ^ n * d⁻¹ := constant_word_sum b n _
      _ = d * d⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hd.ne'
  have hJ := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset (Fin n → Fin b)))
    (w := fun _ : Fin n → Fin b => d⁻¹)
    (p := fun w : Fin n → Fin b =>
      Real.log 2 * (β * A (List.ofFn w)))
    (fun _ _ => inv_nonneg.mpr hd.le) hweights
    (fun _ _ => Set.mem_univ _)
  have hleft :
      (∑ w : Fin n → Fin b,
        d⁻¹ * (Real.log 2 * (β * A (List.ofFn w)))) =
      Real.log 2 * (β * meanWordEnergy A n) := by
    calc
      _ = ∑ w : Fin n → Fin b,
          (d⁻¹ * Real.log 2 * β) * A (List.ofFn w) := by
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = (d⁻¹ * Real.log 2 * β) *
          ∑ w : Fin n → Fin b, A (List.ofFn w) := by
        rw [Finset.mul_sum]
      _ = _ := by
        dsimp [meanWordEnergy, d]
        ring
  have hright :
      (∑ w : Fin n → Fin b,
        d⁻¹ * Real.exp (Real.log 2 * (β * A (List.ofFn w)))) =
      wordPartition A β n / d := by
    have heach (w : Fin n → Fin b) :
        Real.exp (Real.log 2 * (β * A (List.ofFn w))) =
          (2 : ℝ) ^ (β * A (List.ofFn w)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
    simp_rw [heach]
    rw [← Finset.mul_sum]
    change d⁻¹ * wordPartition A β n = wordPartition A β n / d
    ring
  have hJr :
      (2 : ℝ) ^ (β * meanWordEnergy A n) ≤
        wordPartition A β n / d := by
    have he :
        Real.exp (Real.log 2 * (β * meanWordEnergy A n)) =
          (2 : ℝ) ^ (β * meanWordEnergy A n) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
    simp only [smul_eq_mul] at hJ
    rw [hleft, hright, he] at hJ
    exact hJ
  have hlog := logBits_monotone
    (Real.rpow_pos_of_pos (by norm_num) _) hJr
  have hlog' :
      β * meanWordEnergy A n ≤
        logBits (wordPartition A β n) - (n : ℝ) * logBits b := by
    rw [logBits_two_rpow,
      logBits_div _ _ (partition_pos hb A β n) hd,
      show d = (b : ℝ) ^ n by rfl,
      logBits_pow] at hlog
    exact hlog
  have hsum :
      (n : ℝ) * logBits b + β * meanWordEnergy A n ≤
        logBits (wordPartition A β n) := by
    calc
      _ ≤ (n : ℝ) * logBits b +
            (logBits (wordPartition A β n) - (n : ℝ) * logBits b) :=
        add_le_add le_rfl hlog'
      _ = logBits (wordPartition A β n) := by ring
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  change
    logBits b + β *
      (meanWordEnergy A n / (n : ℝ)) ≤
        logBits (wordPartition A β n) / (n : ℝ)
  apply (le_div_iff₀ hnpos).2
  calc
    (logBits b + β * (meanWordEnergy A n / (n : ℝ))) *
        (n : ℝ) =
        (n : ℝ) * logBits b + β * meanWordEnergy A n := by
      field_simp [hnpos.ne']
    _ ≤ logBits (wordPartition A β n) := hsum

private theorem normal_line_bound {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) :
    logBits b + β * uniformMeanEnergy A ≤ wordPressure A β := by
  have hm := uniformEnergy_tendsto hb A hA
  have hp := pressure_tendsto hb A hA β
  have he :
      ∀ᶠ n : ℕ in atTop,
        logBits b + β * uniformEnergyAtLength A n ≤
          pressureAtLength A β n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact pressure_ge_finite_mean hb A β n (by omega)
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (hm.const_mul β)) hp he

private theorem pressure_zero {b : ℕ}
    (A : List (Fin b) → ℝ) :
    wordPressure A 0 = logBits b := by
  have hpart (n : ℕ) :
      wordPartition A 0 n = (b : ℝ) ^ n := by
    unfold wordPartition
    simp only [zero_mul, Real.rpow_zero]
    simpa only [mul_one] using constant_word_sum b n 1
  have ht :
      (pressureAtLength A 0) =ᶠ[atTop] (fun _ : ℕ => logBits b) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have hpos : 0 < n := by omega
      exact_mod_cast (Nat.ne_of_gt hpos)
    simp only [pressureAtLength, hpart, logBits_pow]
    exact mul_div_cancel_left₀ _ hn0
  have hlim : Tendsto (pressureAtLength A 0) atTop
      (𝓝 (logBits b)) := tendsto_const_nhds.congr' ht.symm
  unfold wordPressure
  exact hlim.limsup_eq

/-- Proposition basic: pressure and mean energy converge to the frozen
limsup values, pressure is convex, and its normal-temperature contact
set is closed and order-connected. -/
theorem energyPressure : EnergyPressureStatement := by
  intro b hb A hA
  have hp : ∀ β, Tendsto (pressureAtLength A β) atTop
      (𝓝 (wordPressure A β)) := pressure_tendsto hb A hA
  have hm := uniformEnergy_tendsto hb A hA
  have hc := pressure_convex hb A hA
  have hn := normal_line_bound hb A hA
  have hz := pressure_zero A
  have hcont : Continuous (wordPressure A) :=
    continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hclosed : IsClosed (normalTemperatures A) := by
    change IsClosed
      {β : ℝ | wordPressure A β =
        logBits b + β * uniformMeanEnergy A}
    exact isClosed_eq hcont
      (continuous_const.add (continuous_id.mul continuous_const))
  have hconv : Convex ℝ (normalTemperatures A) := by
    intro x hx y hy a c ha hc' hac
    have hxy := hc.2 (Set.mem_univ x) (Set.mem_univ y) ha hc' hac
    have hline :
        logBits b + (a * x + c * y) * uniformMeanEnergy A =
          a * (logBits b + x * uniformMeanEnergy A) +
            c * (logBits b + y * uniformMeanEnergy A) := by
      calc
        _ = (a + c) * logBits b +
            (a * x + c * y) * uniformMeanEnergy A := by
          rw [hac, one_mul]
        _ = _ := by ring
    have hupper :
        wordPressure A (a * x + c * y) ≤
          logBits b + (a * x + c * y) * uniformMeanEnergy A := by
      calc
        wordPressure A (a * x + c * y) ≤
            a * wordPressure A x + c * wordPressure A y := by
              simpa only [smul_eq_mul] using hxy
        _ = a * (logBits b + x * uniformMeanEnergy A) +
              c * (logBits b + y * uniformMeanEnergy A) := by
          rw [hx, hy]
        _ = _ := hline.symm
    have hlow := hn (a * x + c * y)
    change wordPressure A (a • x + c • y) =
      logBits b + (a • x + c • y) * uniformMeanEnergy A
    simpa only [smul_eq_mul] using le_antisymm hupper hlow
  have hconnected : Set.OrdConnected (normalTemperatures A) :=
    hconv.ordConnected
  refine ⟨hp, hm, hc, hn, ?_, hclosed, hconnected⟩
  change wordPressure A 0 = logBits b + (0 : ℝ) * uniformMeanEnergy A
  simpa only [zero_mul, add_zero] using hz

end
end Agafonov.Algthermo
