import Agafonov.Wall1949.WallDigitGrouping
import Agafonov.Wall1949.WallClassTwo
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology Classical
open scoped BigOperators

namespace Agafonov.Wall1949

/-- Multiplication of a real by an integer does not change its fractional
part after first removing the integer part. Wall (1949), Section 2,
Theorem 2, integer-scaling step. -/
private theorem wall_fract_mul_nat (c : ℕ) (y : ℝ) :
    Int.fract ((c : ℝ) * y) =
      Int.fract ((c : ℝ) * Int.fract y) := by
  apply (Int.fract_eq_fract).2
  refine ⟨(c : ℤ) * ⌊y⌋, ?_⟩
  calc
    (c : ℝ) * y - (c : ℝ) * Int.fract y =
        (c : ℝ) * (y - Int.fract y) := by ring
    _ = (c : ℝ) * ⌊y⌋ := by rw [Int.self_sub_fract]
    _ = (((c : ℤ) * ⌊y⌋ : ℤ) : ℝ) := by push_cast; ring

/-- A branch of the preimage of a half-open interval under multiplication
modulo one is identified by the natural floor. Wall (1949),
Section 2, Theorem 2. -/
private theorem wall_mul_nat_interval_phase
    (c : ℕ) (hc : 0 < c) (u v y : ℝ)
    (hu : 0 ≤ u) (hv : v ≤ 1) (h : ℕ) :
    (((h : ℝ) + u) / (c : ℝ) ≤ Int.fract y ∧
        Int.fract y < ((h : ℝ) + v) / (c : ℝ)) ↔
      Nat.floor ((c : ℝ) * Int.fract y) = h ∧
        (u ≤ Int.fract ((c : ℝ) * y) ∧
          Int.fract ((c : ℝ) * y) < v) := by
  let z : ℝ := (c : ℝ) * Int.fract y
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hz : 0 ≤ z :=
    mul_nonneg hcR.le (Int.fract_nonneg y)
  have hfr : Int.fract ((c : ℝ) * y) =
      z - (Nat.floor z : ℝ) := by
    rw [wall_fract_mul_nat]
    change Int.fract z = z - (Nat.floor z : ℝ)
    rw [Int.fract, ← natCast_floor_eq_intCast_floor hz]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' := (div_le_iff₀ hcR).mp ha
    have hb' := (lt_div_iff₀ hcR).mp hb
    have hlo : (h : ℝ) ≤ z := by
      dsimp [z]
      nlinarith [ha', hu]
    have hhi : z < (h : ℝ) + 1 := by
      dsimp [z]
      nlinarith [hb', hv]
    have hfloor : Nat.floor z = h :=
      (Nat.floor_eq_iff hz).2 ⟨hlo, hhi⟩
    refine ⟨hfloor, ?_⟩
    rw [hfr, hfloor]
    constructor
    · dsimp [z]
      nlinarith [ha']
    · dsimp [z]
      nlinarith [hb']
  · rintro ⟨hfloor, ha, hb⟩
    rw [hfr, hfloor] at ha hb
    constructor
    · apply (div_le_iff₀ hcR).2
      dsimp [z] at *
      nlinarith
    · apply (lt_div_iff₀ hcR).2
      dsimp [z] at *
      nlinarith

/-- The preimage indicator is the sum of the disjoint phase indicators.
The final branch also treats an upper endpoint equal to one correctly.
Wall (1949), Section 2, Theorem 2. -/
private theorem wall_mul_nat_interval_indicator
    (c : ℕ) (hc : 0 < c) (u v y : ℝ)
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    (∑ h ∈ Finset.range c,
      if ((h : ℝ) + u) / (c : ℝ) ≤ Int.fract y ∧
          Int.fract y < ((h : ℝ) + v) / (c : ℝ)
      then (1 : ℝ) else 0) =
      if u ≤ Int.fract ((c : ℝ) * y) ∧
          Int.fract ((c : ℝ) * y) < v
      then 1 else 0 := by
  classical
  let h₀ : ℕ := Nat.floor ((c : ℝ) * Int.fract y)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hz : 0 ≤ (c : ℝ) * Int.fract y :=
    mul_nonneg hcR.le (Int.fract_nonneg y)
  have hlt : (c : ℝ) * Int.fract y < (c : ℝ) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one y) hcR
  have hmem : h₀ ∈ Finset.range c :=
    Finset.mem_range.mpr ((Nat.floor_lt hz).2 hlt)
  calc
    (∑ h ∈ Finset.range c,
      if ((h : ℝ) + u) / (c : ℝ) ≤ Int.fract y ∧
          Int.fract y < ((h : ℝ) + v) / (c : ℝ)
      then (1 : ℝ) else 0) =
        (if ((h₀ : ℝ) + u) / (c : ℝ) ≤ Int.fract y ∧
            Int.fract y < ((h₀ : ℝ) + v) / (c : ℝ)
        then 1 else 0) := by
          apply Finset.sum_eq_single h₀
          · intro h _ hne
            have hn :
                ¬ (((h : ℝ) + u) / (c : ℝ) ≤ Int.fract y ∧
                  Int.fract y < ((h : ℝ) + v) / (c : ℝ)) := by
              intro hp
              have heq :=
                ((wall_mul_nat_interval_phase c hc u v y hu hv h).1 hp).1
              exact hne heq.symm
            simp [hn]
          · intro hn
            exact (hn hmem).elim
    _ = if u ≤ Int.fract ((c : ℝ) * y) ∧
            Int.fract ((c : ℝ) * y) < v
        then 1 else 0 := by
          have hiff :
              (((h₀ : ℝ) + u) / (c : ℝ) ≤ Int.fract y ∧
                Int.fract y < ((h₀ : ℝ) + v) / (c : ℝ)) ↔
              (u ≤ Int.fract ((c : ℝ) * y) ∧
                Int.fract ((c : ℝ) * y) < v) := by
            constructor
            · intro hp
              exact ((wall_mul_nat_interval_phase
                c hc u v y hu hv h₀).1 hp).2
            · intro hp
              exact (wall_mul_nat_interval_phase
                c hc u v y hu hv h₀).2 ⟨rfl, hp⟩
          exact if_congr hiff rfl rfl

/-- An exact finite preimage-count identity for integer dilation.
Wall (1949), Section 2, Theorem 2. -/
private theorem wall_mul_nat_interval_count
    (f : ℕ → ℝ) (c : ℕ) (hc : 0 < c)
    (N : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) :
    (wallIntervalCount (fun j : ℕ => (c : ℝ) * f j) N u v : ℝ) =
      ∑ h ∈ Finset.range c,
        (wallIntervalCount f N
          (((h : ℝ) + u) / (c : ℝ))
          (((h : ℝ) + v) / (c : ℝ)) : ℝ) := by
  classical
  unfold wallIntervalCount
  simp only [Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact (wall_mul_nat_interval_indicator
    c hc u v (f (j + 1)) hu hv).symm

/-- Uniform distribution modulo one survives multiplication of the
observations by a positive integer. The proof partitions each half-open
interval preimage into exactly that many disjoint intervals.
Wall (1949), Section 2, Theorem 2. -/
theorem wallUD_mul_nat (f : ℕ → ℝ) (c : ℕ) (hc : 1 ≤ c)
    (hf : WallUD f) : WallUD (fun j : ℕ => (c : ℝ) * f j) := by
  have hI := (wallUD_iff_intervalUD f).1 hf
  apply (wallUD_iff_intervalUD _).2
  intro u v hu huv hv
  have hcpos : 0 < c := by omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hcpos
  have hphase (h : ℕ) (hh : h ∈ Finset.range c) :
      Tendsto
        (fun N : ℕ =>
          (wallIntervalCount f N
            (((h : ℝ) + u) / (c : ℝ))
            (((h : ℝ) + v) / (c : ℝ)) : ℝ) / (N : ℝ))
        atTop (𝓝 ((v - u) / (c : ℝ))) := by
    have hh' : h < c := Finset.mem_range.mp hh
    have hl : 0 ≤ ((h : ℝ) + u) / (c : ℝ) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg h) hu) hcR.le
    have hm :
        ((h : ℝ) + u) / (c : ℝ) ≤
          ((h : ℝ) + v) / (c : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add le_rfl huv) hcR.le
    have hr : (h : ℝ) + 1 ≤ (c : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hh')
    have hv' : ((h : ℝ) + v) / (c : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hcR).2
      nlinarith [hr, hv]
    have ht := hI _ _ hl hm hv'
    have hwidth :
        (((h : ℝ) + v) / (c : ℝ)) -
          (((h : ℝ) + u) / (c : ℝ)) =
            (v - u) / (c : ℝ) := by ring
    rw [hwidth] at ht
    exact ht
  have hsum :=
    tendsto_finsetSum (Finset.range c) (fun h hh => hphase h hh)
  have hlimit :
      (∑ _h ∈ Finset.range c, (v - u) / (c : ℝ)) = v - u := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (c : ℝ) * ((v - u) / (c : ℝ)) =
          ((c : ℝ) * (c : ℝ)⁻¹) * (v - u) := by ring
      _ = v - u := by simp [ne_of_gt hcR]
  rw [hlimit] at hsum
  have hcount (N : ℕ) :
      (wallIntervalCount (fun j : ℕ => (c : ℝ) * f j) N u v : ℝ) /
          (N : ℝ) =
        ∑ h ∈ Finset.range c,
          (wallIntervalCount f N
            (((h : ℝ) + u) / (c : ℝ))
            (((h : ℝ) + v) / (c : ℝ)) : ℝ) / (N : ℝ) := by
    rw [wall_mul_nat_interval_count f c hcpos N u v hu hv]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  exact hsum.congr' (.of_forall (fun N => (hcount N).symm))

/-- Every positive power of a radix at least two is again a radix
at least two. Wall (1949), Section 2, Theorem 2. -/
theorem wall_two_le_pow (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    2 ≤ r ^ n := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 1 := by
    cases n with
    | zero => omega
    | succ q => exact ⟨q, rfl⟩
  have hpow : 1 ≤ r ^ q := by
    have hp : 0 < r ^ q := pow_pos (by omega : 0 < r) q
    omega
  calc
    2 ≤ r := hr
    _ = r * 1 := (mul_one r).symm
    _ ≤ r * r ^ q := Nat.mul_le_mul_left r hpow
    _ = r ^ (q + 1) := by rw [pow_succ]; ac_rfl

/-- A positive power-step orbit is uniformly distributed exactly when
each power-base orbit, with any integral input shift, is uniformly
distributed. Wall (1949), Section 2, Theorem 2, Class III/Class II
equivalence. -/
theorem wallClassIII_iff_shifted_classII
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    WallClassIII r hr x ↔
      ∀ m n : ℕ, ∀ hn : 1 ≤ n,
        WallClassII (r ^ n) (wall_two_le_pow r n hr hn)
          (x * (r : ℝ) ^ m) := by
  constructor
  · intro hx m n hn
    have hnpos : 0 < n := by omega
    have hraw : WallUD (fun j : ℕ => x * (r : ℝ) ^ (n * j)) :=
      hx n hnpos
    have hpow : 1 ≤ r ^ m := by
      have hp : 0 < r ^ m := pow_pos (by omega : 0 < r) m
      omega
    have hscaled :=
      wallUD_mul_nat (fun j : ℕ => x * (r : ℝ) ^ (n * j))
        (r ^ m) hpow hraw
    change WallUD
      (fun j : ℕ =>
        (x * (r : ℝ) ^ m) * ((r ^ n : ℕ) : ℝ) ^ j)
    convert hscaled using 1
    funext j
    simp only [Nat.cast_pow, ← pow_mul]
    ring
  · intro hx a ha
    have hn : 1 ≤ a := by omega
    have hshift := hx 0 a hn
    change WallUD
      (fun j : ℕ =>
        (x * (r : ℝ) ^ 0) * ((r ^ a : ℕ) : ℝ) ^ j) at hshift
    change WallUD (fun j : ℕ => x * (r : ℝ) ^ (a * j))
    convert hshift using 1
    funext j
    simp only [pow_zero, mul_one, Nat.cast_pow, ← pow_mul]

/-- If k phase counts have the same limiting frequency and the
unaccounted-for phase remainder consists of at most one item per phase,
the original ungrouped count has that limiting frequency.
Wall (1949), Section 2, Theorem 2, quotient/remainder step. -/
private theorem wall_grouped_frequency
    (k : ℕ) (hk : 0 < k)
    (p q : ℕ → Fin k → ℕ) (f : ℕ → ℕ) (L : ℝ)
    (hphase : ∀ s : Fin k,
      Tendsto (fun M : ℕ => (p M s : ℝ) / (M : ℝ))
        atTop (𝓝 L))
    (hq : ∀ N : ℕ, ∀ s : Fin k, q N s ≤ 1)
    (heq : ∀ N : ℕ,
      f N = (∑ s : Fin k, p (N / k) s) +
        ∑ s : Fin k, q N s) :
    Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ))
      atTop (𝓝 L) := by
  have hkR : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hk
  have hfactor :
      Tendsto
        (fun N : ℕ =>
          (k : ℝ)⁻¹ *
            (1 - ((N % k : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 (k : ℝ)⁻¹) := by
    simpa only [sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hmod).const_mul ((k : ℝ)⁻¹))
  have hfrac (N : ℕ) (hN : 0 < N) :
      ((N / k : ℕ) : ℝ) / (N : ℝ) =
        (k : ℝ)⁻¹ *
          (1 - ((N % k : ℕ) : ℝ) / (N : ℝ)) := by
    have hnat : N % k + k * (N / k) = N := Nat.mod_add_div N k
    have hreal :
        (N % k : ℝ) + (k : ℝ) * ((N / k : ℕ) : ℝ) =
          (N : ℝ) := by exact_mod_cast hnat
    have hN0 : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp [hkR, hN0]
    nlinarith [hreal]
  have hratio :
      Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 (k : ℝ)⁻¹) := by
    apply hfactor.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (hfrac N hN).symm
  have hsum :
      Tendsto
        (fun M : ℕ => ∑ s : Fin k, (p M s : ℝ) / (M : ℝ))
        atTop (𝓝 ((k : ℝ) * L)) := by
    have ht := tendsto_finsetSum
      (Finset.univ : Finset (Fin k)) (fun s _ => hphase s)
    have hc : (∑ _s : Fin k, L) = (k : ℝ) * L := by simp
    simpa only [hc] using ht
  have hdivTop : Tendsto (fun N : ℕ => N / k) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.ne_of_gt hk)
  have hsumN := hsum.comp hdivTop
  have hsumScaled :
      Tendsto
        (fun N : ℕ =>
          (∑ s : Fin k,
            (p (N / k) s : ℝ) / ((N / k : ℕ) : ℝ)) *
            (((N / k : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 L) := by
    have ht := hsumN.mul hratio
    have hl : ((k : ℝ) * L) * (k : ℝ)⁻¹ = L := by
      calc
        ((k : ℝ) * L) * (k : ℝ)⁻¹ =
            L * ((k : ℝ) * (k : ℝ)⁻¹) := by ring
        _ = L := by simp [hkR]
    simpa only [hl, Function.comp_apply] using ht
  have hphaseScaled :
      Tendsto
        (fun N : ℕ =>
          ∑ s : Fin k, (p (N / k) s : ℝ) / (N : ℝ))
        atTop (𝓝 L) := by
    apply hsumScaled.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    have hm : 0 < N / k := Nat.div_pos hN hk
    have hm0 : ((N / k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    simp only [div_eq_mul_inv]
    calc
      ((p (N / k) s : ℝ) * ((N / k : ℕ) : ℝ)⁻¹) *
          (((N / k : ℕ) : ℝ) * (N : ℝ)⁻¹) =
          ((p (N / k) s : ℝ) *
            (((N / k : ℕ) : ℝ)⁻¹ * ((N / k : ℕ) : ℝ))) *
              (N : ℝ)⁻¹ := by ring
      _ = (p (N / k) s : ℝ) * (N : ℝ)⁻¹ := by simp [hm0]
  have hbound (N : ℕ) :
      (∑ s : Fin k, q N s) ≤ k := by
    calc
      (∑ s : Fin k, q N s) ≤
          ∑ _s : Fin k, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro s _
            exact hq N s
      _ = k := by simp
  have hrem :
      Tendsto
        (fun N : ℕ =>
          (((∑ s : Fin k, q N s) : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (.of_forall (fun N => Nat.cast_nonneg
        (∑ s : Fin k, q N s)))
      (.of_forall (fun N => Nat.cast_le.mpr (hbound N)))
      tendsto_natCast_atTop_atTop
  have hdecomp (N : ℕ) :
      (f N : ℝ) / (N : ℝ) =
        (∑ s : Fin k, (p (N / k) s : ℝ) / (N : ℝ)) +
          (((∑ s : Fin k, q N s) : ℕ) : ℝ) / (N : ℝ) := by
    simp only [heq N, Nat.cast_add, Nat.cast_sum,
      div_eq_mul_inv, Finset.sum_mul, add_mul]
  have ht := hphaseScaled.add hrem
  rw [add_zero] at ht
  exact ht.congr' (.of_forall (fun N => (hdecomp N).symm))

/-- Simple normality depends on the radix only through its value. -/
private theorem wallClassI_base_congr {a b : ℕ} (hab : a = b)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (y : ℝ) (h : WallClassI a ha y) :
    WallClassI b hb y := by
  subst hab
  exact h

/-- All shifted simple-normal inputs, in all positive power radices,
give normal digit words in each of those radices. The phase-count
identity includes the final, possibly incomplete phase.
Wall (1949), Section 2, Theorem 2. -/
private theorem wall_shifted_classI_to_normal
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (h : ∀ m n : ℕ, ∀ hn : 1 ≤ n,
      WallClassI (r ^ n) (wall_two_le_pow r n hr hn)
        (x * (r : ℝ) ^ m))
    (m n : ℕ) (hn : 1 ≤ n) :
    Agafonov.IsNormal
      (wallDigit (r ^ n) (wall_two_le_pow r n hr hn)
        (x * (r : ℝ) ^ m)) := by
  let B : ℕ := r ^ n
  let x' : ℝ := x * (r : ℝ) ^ m
  have hB : 2 ≤ B := wall_two_le_pow r n hr hn
  apply (Agafonov.isNormal_iff_all_word_frequencies
    (by omega : 0 < B) (wallDigit B hB x')).2
  intro k w
  by_cases hk : k = 0
  · subst k
    exact Agafonov.wordFrequencyUniform_zero (wallDigit B hB x') w
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hC : 2 ≤ B ^ k := wall_two_le_pow B k hB (by omega)
    let d : Fin (B ^ k) :=
      ⟨wallWordIndex B k w, wallWordIndex_lt_pow B k w⟩
    let p : ℕ → Fin k → ℕ := fun M s =>
      Agafonov.blockCount
        (wallDigit (B ^ k) hC (x' * (B : ℝ) ^ s.val)) [d] M
    let q : ℕ → Fin k → ℕ := fun N s =>
      if s.val < N % k ∧
          (wallDigit (B ^ k) hC
            (x' * (B : ℝ) ^ s.val) (N / k)).val =
              wallWordIndex B k w
      then 1 else 0
    have hbase : r ^ (n * k) = B ^ k := by
      dsimp [B]
      rw [pow_mul]
    have hshift (s : Fin k) :
        x * (r : ℝ) ^ (m + n * s.val) =
          x' * (B : ℝ) ^ s.val := by
      dsimp [x', B]
      simp only [pow_add, Nat.cast_pow, ← pow_mul]
      ring
    have hnkp : 1 ≤ n * k := by
      have hp : 0 < n * k := Nat.mul_pos (by omega) hkpos
      omega
    have hphase (s : Fin k) :
        Tendsto (fun M : ℕ => (p M s : ℝ) / (M : ℝ))
          atTop (𝓝 (((B : ℝ) ^ k)⁻¹)) := by
      have hs := h (m + n * s.val) (n * k) hnkp
      rw [hshift s] at hs
      have hd := wallClassI_base_congr hbase _ hC _ hs d
      change Tendsto (fun M : ℕ => (p M s : ℝ) / (M : ℝ))
        atTop (𝓝 (((B ^ k : ℕ) : ℝ)⁻¹)) at hd
      simpa only [Nat.cast_pow] using hd
    have hbound (N : ℕ) (s : Fin k) : q N s ≤ 1 := by
      dsimp [q]
      split_ifs <;> omega
    have hcount (N : ℕ) :
        Agafonov.blockCount (wallDigit B hB x') (List.ofFn w) N =
          (∑ s : Fin k, p (N / k) s) +
            ∑ s : Fin k, q N s := by
      simpa only [p, q, d] using
        (wallGroupedCount_general B k N hB hC x' w)
    exact wall_grouped_frequency k hkpos p q
      (fun N => Agafonov.blockCount
        (wallDigit B hB x') (List.ofFn w) N)
      (((B : ℝ) ^ k)⁻¹) hphase hbound hcount

/-- Wall's Class III is equivalently simple normality in every positive
power radix after every nonnegative digit-position shift.
Wall (1949), Section 2, Theorem 2. -/
theorem wallClassIII_iff_shifted_classI
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    WallClassIII r hr x ↔
      ∀ m n : ℕ, ∀ hn : 1 ≤ n,
        WallClassI (r ^ n) (wall_two_le_pow r n hr hn)
          (x * (r : ℝ) ^ m) := by
  constructor
  · intro hx m n hn
    exact wallClassII_implies_classI (r ^ n)
      (wall_two_le_pow r n hr hn) (x * (r : ℝ) ^ m)
      ((wallClassIII_iff_shifted_classII r hr x).1 hx m n hn)
  · intro hx
    apply (wallClassIII_iff_shifted_classII r hr x).2
    intro m n hn
    apply (wallClassII_iff_isNormal (r ^ n)
      (wall_two_le_pow r n hr hn) (x * (r : ℝ) ^ m)).2
    exact wall_shifted_classI_to_normal r hr x hx m n hn

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wall_two_le_pow
#print axioms Agafonov.Wall1949.wallUD_mul_nat
#print axioms Agafonov.Wall1949.wallClassIII_iff_shifted_classII
#print axioms Agafonov.Wall1949.wallClassIII_iff_shifted_classI
