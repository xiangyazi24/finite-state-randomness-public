import Agafonov.Wall1949.WallRealFoundations
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- The number of positive-indexed observations strictly below a threshold.
Wall (1949), Introduction L22–24 and Part One L7–9. -/
private noncomputable def wallStrictCount (f : ℕ → ℝ)
    (N : ℕ) (t : ℝ) : ℕ := by
  classical
  exact ((Finset.range N).filter
    (fun j => Int.fract (f (j + 1)) < t)).card

private theorem wallStrict_le_cdf (f : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    wallStrictCount f N t ≤ wallCDFCount f N t := by
  classical
  unfold wallStrictCount wallCDFCount
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.le⟩

private theorem wallCDF_le_strict_of_lt (f : ℕ → ℝ) (N : ℕ)
    {a b : ℝ} (hab : a < b) :
    wallCDFCount f N a ≤ wallStrictCount f N b := by
  classical
  unfold wallStrictCount wallCDFCount
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_le_of_lt hj.2 hab⟩

private theorem wallRatio_le {a b N : ℕ} (h : a ≤ b) :
    (a : ℝ) / (N : ℝ) ≤ (b : ℝ) / (N : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg N)

private theorem wallCDF_eq_strict_add_point (f : ℕ → ℝ)
    (N : ℕ) (t : ℝ) :
    wallCDFCount f N t =
      wallStrictCount f N t + wallPointCount f N t := by
  classical
  unfold wallCDFCount wallStrictCount wallPointCount
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let a := Int.fract (f (j + 1))
  change (if a ≤ t then (1 : ℕ) else 0) =
    (if a < t then 1 else 0) + (if a = t then 1 else 0)
  rcases lt_trichotomy a t with h | h | h
  · simp [h, h.le, ne_of_lt h]
  · simp [h]
  · simp [not_le_of_gt h, not_lt_of_gt h, ne_of_gt h]

private theorem wallStrict_eq_interval_zero
    (f : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    wallStrictCount f N t = wallIntervalCount f N 0 t := by
  classical
  unfold wallStrictCount wallIntervalCount
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [Int.fract_nonneg, true_and]

private theorem wallStrict_partition
    (f : ℕ → ℝ) (N : ℕ) {u v : ℝ} (huv : u ≤ v) :
    wallStrictCount f N v =
      wallStrictCount f N u + wallIntervalCount f N u v := by
  classical
  unfold wallStrictCount wallIntervalCount
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let a := Int.fract (f (j + 1))
  change (if a < v then (1 : ℕ) else 0) =
    (if a < u then 1 else 0) +
      (if u ≤ a ∧ a < v then 1 else 0)
  by_cases ha : a < u
  · have hav : a < v := lt_of_lt_of_le ha huv
    simp [ha, hav, not_le_of_gt ha]
  · by_cases hb : a < v
    · have hau : u ≤ a := le_of_not_gt ha
      simp [ha, hb, hau]
    · simp [ha, hb]

private theorem wallTendsto_of_eventual_bounds
    (g : ℕ → ℝ) (a : ℝ)
    (hg : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, a - ε < g N ∧ g N < a + ε) :
    Tendsto g atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg ε hε] with N hN
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith [hN.1, hN.2]

private theorem wallStrict_tendsto_of_wallUD
    (f : ℕ → ℝ) (hf : WallUD f)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto
      (fun N : ℕ => (wallStrictCount f N t : ℝ) / (N : ℝ))
      atTop (𝓝 t) := by
  by_cases hzero : t = 0
  · subst t
    have hcount (N : ℕ) : wallStrictCount f N 0 = 0 := by
      classical
      have hneg (j : ℕ) : ¬ Int.fract (f (j + 1)) < 0 :=
        not_lt.mpr (Int.fract_nonneg _)
      simp [wallStrictCount, hneg]
    simp [hcount]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    apply wallTendsto_of_eventual_bounds
    intro ε hε
    let δ : ℝ := min (ε / 4) (t / 2)
    have hδ : 0 < δ := by
      dsimp [δ]
      exact lt_min (by linarith) (by linarith)
    have hδeps : δ ≤ ε / 4 := min_le_left _ _
    have hδt : δ < t := by
      have h := min_le_right (ε / 4) (t / 2)
      dsimp [δ]
      linarith
    have hleft : 0 ≤ t - δ := by linarith
    have hleft' : t - δ ≤ 1 := by linarith
    have hCleft :=
      Metric.tendsto_nhds.mp (hf (t - δ) hleft hleft')
        (ε / 4) (by linarith)
    have hCright :=
      Metric.tendsto_nhds.mp (hf t ht ht')
        (ε / 4) (by linarith)
    filter_upwards [hCleft, hCright] with N hL hR
    have hL' :
        t - δ - ε / 4 <
          (wallCDFCount f N (t - δ) : ℝ) / (N : ℝ) := by
      have hdist :
          |(wallCDFCount f N (t - δ) : ℝ) / (N : ℝ) -
            (t - δ)| < ε / 4 := by
        simpa only [Real.dist_eq] using hL
      linarith [(abs_lt.mp hdist).1]
    have hR' :
        (wallCDFCount f N t : ℝ) / (N : ℝ) <
          t + ε / 4 := by
      have hdist :
          |(wallCDFCount f N t : ℝ) / (N : ℝ) - t| <
            ε / 4 := by
        simpa only [Real.dist_eq] using hR
      linarith [(abs_lt.mp hdist).2]
    have hbelow :=
      wallRatio_le (N := N) (wallCDF_le_strict_of_lt f N (sub_lt_self t hδ))
    have habove := wallRatio_le (N := N) (wallStrict_le_cdf f N t)
    constructor <;> linarith

private theorem wallStrict_tendsto_of_intervalUD
    (f : ℕ → ℝ) (hf : WallIntervalUD f)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto
      (fun N : ℕ => (wallStrictCount f N t : ℝ) / (N : ℝ))
      atTop (𝓝 t) := by
  have h := hf 0 t (le_refl 0) ht ht'
  simpa only [wallStrict_eq_interval_zero, sub_zero] using h

private theorem wallCDF_one (f : ℕ → ℝ) (N : ℕ) :
    wallCDFCount f N 1 = N := by
  classical
  have hpred (j : ℕ) : Int.fract (f (j + 1)) ≤ 1 :=
    (Int.fract_lt_one _).le
  simp [wallCDFCount, hpred]

private theorem wallCDF_tendsto_of_intervalUD
    (f : ℕ → ℝ) (hf : WallIntervalUD f)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (fun N : ℕ => (wallCDFCount f N t : ℝ) / (N : ℝ))
      atTop (𝓝 t) := by
  by_cases hone : t = 1
  · subst t
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [wallCDF_one]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  · have hlt : t < 1 := lt_of_le_of_ne ht' hone
    apply wallTendsto_of_eventual_bounds
    intro ε hε
    let δ : ℝ := min (ε / 4) ((1 - t) / 2)
    have hδ : 0 < δ := by
      dsimp [δ]
      exact lt_min (by linarith) (by linarith)
    have hδeps : δ ≤ ε / 4 := min_le_left _ _
    have htplus : t + δ ≤ 1 := by
      have h := min_le_right (ε / 4) ((1 - t) / 2)
      dsimp [δ]
      linarith
    have htplus0 : 0 ≤ t + δ := by linarith
    have hSleft :=
      Metric.tendsto_nhds.mp
        (wallStrict_tendsto_of_intervalUD f hf t ht ht')
        (ε / 4) (by linarith)
    have hSright :=
      Metric.tendsto_nhds.mp
        (wallStrict_tendsto_of_intervalUD f hf
          (t + δ) htplus0 htplus)
        (ε / 4) (by linarith)
    filter_upwards [hSleft, hSright] with N hL hR
    have hL' :
        t - ε / 4 <
          (wallStrictCount f N t : ℝ) / (N : ℝ) := by
      have hdist :
          |(wallStrictCount f N t : ℝ) / (N : ℝ) - t| <
            ε / 4 := by
        simpa only [Real.dist_eq] using hL
      linarith [(abs_lt.mp hdist).1]
    have hR' :
        (wallStrictCount f N (t + δ) : ℝ) / (N : ℝ) <
          t + δ + ε / 4 := by
      have hdist :
          |(wallStrictCount f N (t + δ) : ℝ) / (N : ℝ) -
            (t + δ)| < ε / 4 := by
        simpa only [Real.dist_eq] using hR
      linarith [(abs_lt.mp hdist).2]
    have hbelow := wallRatio_le (N := N) (wallStrict_le_cdf f N t)
    have habove :=
      wallRatio_le (N := N) (wallCDF_le_strict_of_lt f N (lt_add_of_pos_right t hδ))
    constructor <;> linarith

/-- D-UD: Wall's CDF is equivalent to half-open interval frequency.
Wall (1949), Introduction L22–24 and Part One L7–9. -/
theorem wallUD_iff_intervalUD (f : ℕ → ℝ) :
    WallUD f ↔ WallIntervalUD f := by
  constructor
  · intro hf u v hu huv hv
    have hU := wallStrict_tendsto_of_wallUD f hf u hu (huv.trans hv)
    have hV := wallStrict_tendsto_of_wallUD f hf v
      (hu.trans huv) hv
    have h := hV.sub hU
    have hcount :
        (fun N : ℕ => (wallIntervalCount f N u v : ℝ) / (N : ℝ)) =
          (fun N : ℕ =>
            (wallStrictCount f N v : ℝ) / (N : ℝ) -
              (wallStrictCount f N u : ℝ) / (N : ℝ)) := by
      funext N
      have hn := wallStrict_partition f N huv
      have hr :
          (wallStrictCount f N v : ℝ) =
            (wallStrictCount f N u : ℝ) +
              (wallIntervalCount f N u v : ℝ) := by
        exact_mod_cast hn
      rw [hr, add_div]
      ring
    rw [hcount]
    exact h
  · intro hf t ht ht'
    exact wallCDF_tendsto_of_intervalUD f hf t ht ht'

/-- D-UD auxiliary: individual fractional-part endpoints have zero frequency. -/
theorem wallUD_endpoint_frequency_zero (f : ℕ → ℝ)
    (hf : WallUD f) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto
      (fun N : ℕ => (wallPointCount f N t : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  have hcdf := hf t ht ht'
  have hstrict := wallStrict_tendsto_of_wallUD f hf t ht ht'
  have hlim := hcdf.sub hstrict
  have heq :
      (fun N : ℕ => (wallPointCount f N t : ℝ) / (N : ℝ)) =
        (fun N : ℕ =>
          (wallCDFCount f N t : ℝ) / (N : ℝ) -
            (wallStrictCount f N t : ℝ) / (N : ℝ)) := by
    funext N
    have hn := wallCDF_eq_strict_add_point f N t
    have hr :
        (wallCDFCount f N t : ℝ) =
          (wallStrictCount f N t : ℝ) +
            (wallPointCount f N t : ℝ) := by
      exact_mod_cast hn
    rw [hr, add_div]
    ring
  rw [heq]
  simpa only [sub_self] using hlim

private theorem wallScaledFloor_step (r : ℕ) (x : ℝ) (n : ℕ) :
    Nat.floor ((r : ℝ) ^ (n + 1) * Int.fract x) =
      r * Nat.floor ((r : ℝ) ^ n * Int.fract x) +
        Nat.floor ((r : ℝ) *
          ((r : ℝ) ^ n * Int.fract x -
            (Nat.floor ((r : ℝ) ^ n * Int.fract x) : ℝ))) := by
  let a : ℝ := (r : ℝ) ^ n * Int.fract x
  have ha : 0 ≤ a :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) n) (Int.fract_nonneg x)
  have hz : 0 ≤ a - (Nat.floor a : ℝ) :=
    Nat.zero_le_self_sub_floor ha
  have harg :
      (r : ℝ) ^ (n + 1) * Int.fract x =
        (r : ℝ) * (a - (Nat.floor a : ℝ)) +
          ((r * Nat.floor a : ℕ) : ℝ) := by
    dsimp [a]
    rw [pow_succ]
    push_cast
    ring
  rw [harg, Nat.floor_add_natCast
    (mul_nonneg (Nat.cast_nonneg r) hz) (r * Nat.floor a)]
  dsimp [a]
  omega

private theorem wallScaledFloor_digit_step
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (n : ℕ) :
    Nat.floor ((r : ℝ) ^ (n + 1) * Int.fract x) =
      r * Nat.floor ((r : ℝ) ^ n * Int.fract x) +
        (wallDigit r hr x n).val := by
  let a : ℝ := (r : ℝ) ^ n * Int.fract x
  let e : ℕ := Nat.floor ((r : ℝ) * (a - (Nat.floor a : ℝ)))
  have ha : 0 ≤ a :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) n) (Int.fract_nonneg x)
  have hz : 0 ≤ a - (Nat.floor a : ℝ) :=
    Nat.zero_le_self_sub_floor ha
  have hzlt : a - (Nat.floor a : ℝ) < 1 :=
    Nat.self_sub_floor_lt_one a
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hprod :
      (r : ℝ) * (a - (Nat.floor a : ℝ)) < (r : ℝ) := by
    nlinarith [mul_lt_mul_of_pos_left hzlt hrpos]
  have he : e < r := by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg r) hz)).mpr
    exact hprod
  have hstep := wallScaledFloor_step r x n
  have hstep' :
      Nat.floor ((r : ℝ) ^ (n + 1) * Int.fract x) =
        r * Nat.floor ((r : ℝ) ^ n * Int.fract x) + e := by
    simpa only [e, a] using hstep
  have hmod : (wallDigit r hr x n).val = e := by
    change Nat.floor ((r : ℝ) ^ (n + 1) * Int.fract x) % r = e
    rw [hstep']
    simp [Nat.add_mod, Nat.mod_eq_of_lt he]
  rw [hmod]
  exact hstep'

/-- D-DIG arithmetic bridge: the digit is the true floor difference. -/
theorem wallDigit_eq_floor_difference
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (n : ℕ) :
    (wallDigit r hr x n).val =
      Nat.floor ((r : ℝ) ^ (n + 1) * Int.fract x) -
        r * Nat.floor ((r : ℝ) ^ n * Int.fract x) := by
  have hstep := wallScaledFloor_digit_step r hr x n
  omega

private theorem wallWordIndex_succ (r k : ℕ) (w : Fin (k + 1) → Fin r) :
    wallWordIndex r (k + 1) w =
      r * wallWordIndex r k (fun i => w i.castSucc) +
        (w (Fin.last k)).val := by
  unfold wallWordIndex
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast : k + 1 - (k + 1) = 0 := by omega
  simp only [hlast, pow_zero, mul_one]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : k + 1 - (i.val + 1) = (k - (i.val + 1)) + 1 := by
    have := i.isLt
    omega
  rw [hi, pow_succ]
  ring

private theorem wallWordIndex_reverse (r k : ℕ) (w : Fin k → Fin r) :
    wallWordIndex r k w =
      (finFunctionFinEquiv (fun i : Fin k => w (Fin.rev i))).val := by
  rw [finFunctionFinEquiv_apply]
  unfold wallWordIndex
  apply Fintype.sum_equiv (Fin.revPerm (n := k))
    (fun i : Fin k => (w i).val * r ^ (k - (i.val + 1)))
    (fun i : Fin k => (w (Fin.rev i)).val * r ^ i.val)
  intro i
  have hi : k - (i.val + 1) = (Fin.rev i).val := by
    dsimp [Fin.rev]
  simp only [Fin.revPerm_apply, Fin.rev_rev, hi]

private theorem wallWordIndex_injective (r k : ℕ) :
    Function.Injective (wallWordIndex r k) := by
  intro u v huv
  have hrev :
      finFunctionFinEquiv (fun i : Fin k => u (Fin.rev i)) =
        finFunctionFinEquiv (fun i : Fin k => v (Fin.rev i)) := by
    apply Fin.ext
    simpa only [← wallWordIndex_reverse] using huv
  have heq := finFunctionFinEquiv.injective hrev
  funext i
  have hi := congrFun heq (Fin.rev i)
  simpa only [Fin.rev_rev] using hi

private theorem wallWordIndex_lt_pow (r k : ℕ) (w : Fin k → Fin r) :
    wallWordIndex r k w < r ^ k := by
  have h := (finFunctionFinEquiv
    (fun i : Fin k => w (Fin.rev i))).isLt
  simpa only [wallWordIndex_reverse] using h

private theorem wallBlockFloor (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (n k : ℕ) :
    Nat.floor ((r : ℝ) ^ (n + k) * Int.fract x) =
      r ^ k * Nat.floor ((r : ℝ) ^ n * Int.fract x) +
        wallWordIndex r k
          (fun i : Fin k => wallDigit r hr x (n + i.val)) := by
  induction k with
  | zero =>
      simp [wallWordIndex]
  | succ k ih =>
      have hstep := wallScaledFloor_digit_step r hr x (n + k)
      have hrec := wallWordIndex_succ r k
        (fun i : Fin (k + 1) => wallDigit r hr x (n + i.val))
      calc
        Nat.floor ((r : ℝ) ^ (n + (k + 1)) * Int.fract x) =
            r * Nat.floor ((r : ℝ) ^ (n + k) * Int.fract x) +
              (wallDigit r hr x (n + k)).val := by
          simpa only [Nat.add_assoc] using hstep
        _ = r * (r ^ k *
              Nat.floor ((r : ℝ) ^ n * Int.fract x) +
                wallWordIndex r k
                  (fun i : Fin k => wallDigit r hr x (n + i.val))) +
              (wallDigit r hr x (n + k)).val := by
          rw [ih]
        _ = r ^ (k + 1) *
              Nat.floor ((r : ℝ) ^ n * Int.fract x) +
                wallWordIndex r (k + 1)
                  (fun i : Fin (k + 1) =>
                    wallDigit r hr x (n + i.val)) := by
          rw [hrec]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [pow_succ]
          ring

private theorem wallFract_orbit (r n : ℕ) (x : ℝ) :
    Int.fract (x * (r : ℝ) ^ n) =
      (r : ℝ) ^ n * Int.fract x -
        (Nat.floor ((r : ℝ) ^ n * Int.fract x) : ℝ) := by
  let a : ℝ := (r : ℝ) ^ n * Int.fract x
  have ha : 0 ≤ a :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) n) (Int.fract_nonneg x)
  have hfirst : Int.fract (x * (r : ℝ) ^ n) = Int.fract a := by
    apply (Int.fract_eq_fract).mpr
    refine ⟨⌊x⌋ * (r : ℤ) ^ n, ?_⟩
    change x * (r : ℝ) ^ n - a =
      ((⌊x⌋ * (r : ℤ) ^ n : ℤ) : ℝ)
    calc
      x * (r : ℝ) ^ n - a =
          (x - Int.fract x) * (r : ℝ) ^ n := by
            dsimp [a]
            ring
      _ = (⌊x⌋ : ℝ) * (r : ℝ) ^ n := by
            rw [Int.self_sub_fract]
      _ = ((⌊x⌋ * (r : ℤ) ^ n : ℤ) : ℝ) := by
            push_cast
            ring
  have hsecond : Int.fract a = a - (Nat.floor a : ℝ) := by
    apply (Int.fract_eq_iff).mpr
    refine ⟨Nat.zero_le_self_sub_floor ha,
      Nat.self_sub_floor_lt_one a, ⟨(Nat.floor a : ℤ), ?_⟩⟩
    push_cast
    ring
  simpa only [a] using hfirst.trans hsecond

private theorem wallCylinder_iff_wordIndex
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (n k : ℕ)
    (w : Fin k → Fin r) :
    WallCylinder r k w (x * (r : ℝ) ^ n) ↔
      wallWordIndex r k w =
        wallWordIndex r k
          (fun i : Fin k => wallDigit r hr x (n + i.val)) := by
  let y : ℝ := Int.fract x
  let a : ℝ := (r : ℝ) ^ n * y
  let b : ℝ := (r : ℝ) ^ (n + k) * y
  let A : ℕ := Nat.floor a
  let B : ℕ := Nat.floor b
  let q : ℕ := wallWordIndex r k
    (fun i : Fin k => wallDigit r hr x (n + i.val))
  let p : ℕ := wallWordIndex r k w
  have ha : 0 ≤ a :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) n) (Int.fract_nonneg x)
  have hb : 0 ≤ b :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) (n + k)) (Int.fract_nonneg x)
  have hlow : (B : ℝ) ≤ b := Nat.floor_le hb
  have hhigh : b < (B : ℝ) + 1 := Nat.lt_floor_add_one b
  have hblock : B = r ^ k * A + q := by
    simpa only [A, B, q, a, b, y] using wallBlockFloor r hr x n k
  have hblockReal : (B : ℝ) = (r : ℝ) ^ k * (A : ℝ) + (q : ℝ) := by
    exact_mod_cast hblock
  have hfrac :
      Int.fract (x * (r : ℝ) ^ n) = a - (A : ℝ) := by
    simpa only [a, A, y] using wallFract_orbit r n x
  have hscaled :
      (r : ℝ) ^ k * Int.fract (x * (r : ℝ) ^ n) =
        (q : ℝ) + (b - (B : ℝ)) := by
    calc
      (r : ℝ) ^ k * Int.fract (x * (r : ℝ) ^ n) =
          (r : ℝ) ^ k * (a - (A : ℝ)) := by rw [hfrac]
      _ = b - (r : ℝ) ^ k * (A : ℝ) := by
        dsimp [a, b]
        rw [pow_add]
        ring
      _ = (q : ℝ) + (b - (B : ℝ)) := by
        linarith [hblockReal]
  have hqlo :
      (q : ℝ) ≤
        (r : ℝ) ^ k * Int.fract (x * (r : ℝ) ^ n) := by
    rw [hscaled]
    linarith
  have hqhi :
      (r : ℝ) ^ k * Int.fract (x * (r : ℝ) ^ n) <
        (q : ℝ) + 1 := by
    rw [hscaled]
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) ^ k := by
    apply pow_pos
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  constructor
  · intro hw
    change (p : ℝ) / (r : ℝ) ^ k ≤
        Int.fract (x * (r : ℝ) ^ n) ∧
        Int.fract (x * (r : ℝ) ^ n) <
          ((p : ℝ) + 1) / (r : ℝ) ^ k at hw
    have hpLo : (p : ℝ) ≤
        (r : ℝ) ^ k * Int.fract (x * (r : ℝ) ^ n) :=
      by rw [mul_comm]; exact (div_le_iff₀ hrpos).mp hw.1
    have hpHi :
        (r : ℝ) ^ k * Int.fract (x * (r : ℝ) ^ n) <
          (p : ℝ) + 1 :=
      by rw [mul_comm]; exact (lt_div_iff₀ hrpos).mp hw.2
    have hpq : p = q := by
      have hp_le : p ≤ q := by
        by_contra h
        have hlt : q < p := Nat.lt_of_not_ge h
        have hstep : (q : ℝ) + 1 ≤ (p : ℝ) := by
          exact_mod_cast (Nat.succ_le_iff.mpr hlt)
        linarith
      have hq_le : q ≤ p := by
        by_contra h
        have hlt : p < q := Nat.lt_of_not_ge h
        have hstep : (p : ℝ) + 1 ≤ (q : ℝ) := by
          exact_mod_cast (Nat.succ_le_iff.mpr hlt)
        linarith
      exact Nat.le_antisymm hp_le hq_le
    exact hpq
  · intro hw
    change p = q at hw
    change (p : ℝ) / (r : ℝ) ^ k ≤
        Int.fract (x * (r : ℝ) ^ n) ∧
        Int.fract (x * (r : ℝ) ^ n) <
          ((p : ℝ) + 1) / (r : ℝ) ^ k
    rw [hw]
    constructor
    · exact (div_le_iff₀ hrpos).mpr (by rw [mul_comm]; exact hqlo)
    · exact (lt_div_iff₀ hrpos).mpr (by rw [mul_comm]; exact hqhi)

/-- D-DIG: exact zero-based length-k word/cylinder correspondence. -/
theorem wallWord_iff_cylinder
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (n k : ℕ) (w : Fin k → Fin r) :
    (∀ i : Fin k, wallDigit r hr x (n + i.val) = w i) ↔
      WallCylinder r k w (x * (r : ℝ) ^ n) := by
  rw [wallCylinder_iff_wordIndex r hr x n k w]
  constructor
  · intro hw
    have heq :
        (fun i : Fin k => wallDigit r hr x (n + i.val)) = w :=
      funext hw
    exact (congrArg (wallWordIndex r k) heq).symm
  · intro hw
    have heq :=
      wallWordIndex_injective r k hw
    intro i
    exact (congrFun heq i).symm

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallUD_iff_intervalUD
#print axioms Agafonov.Wall1949.wallUD_endpoint_frequency_zero
#print axioms Agafonov.Wall1949.wallDigit_eq_floor_difference
#print axioms Agafonov.Wall1949.wallWord_iff_cylinder
