import Agafonov.Wall1949.WallRealFoundations
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology

/-!
# Theorem 8: dense orbits along power subsequences

Wall, *Normal Numbers* (1949), Section 4, Theorem 8. If the fractional parts of
`α r ^ j` meet every open subinterval of `(0, 1)`, so do those of `α r ^ (a j)`
for every `a ≥ 1`. The proof uses the repeated-word phase alignment: a word of
length `≡ 1 (mod a)` repeated `a` times starts a copy in every residue class
modulo `a`. Density is relative to `[0, 1]`, not density in `ℝ`.
-/

namespace Agafonov.Wall1949

private theorem wallPadding (a n : ℕ) (ha : 0 < a) :
    ∃ h : ℕ, h < a ∧ (n + h) % a = 0 := by
  by_cases hz : n % a = 0
  · refine ⟨0, ha, ?_⟩
    simpa using hz
  · have hn : n % a < a := Nat.mod_lt n ha
    have hh : a - n % a < a := by omega
    refine ⟨a - n % a, hh, ?_⟩
    calc
      (n + (a - n % a)) % a =
          (n % a + (a - n % a) % a) % a := Nat.add_mod _ _ _
      _ = (n % a + (a - n % a)) % a := by rw [Nat.mod_eq_of_lt hh]
      _ = 0 := by
        have hs : n % a + (a - n % a) = a := by omega
        rw [hs]
        exact Nat.mod_self a

/-- Wall (1949), Section 4, proof of Theorem 8: a word of length
`n + h + 1`, with `h < a` and `n + h` divisible by `a`, has length
congruent to one modulo `a`. Its first `a` copy starts meet every phase. -/
theorem wallRepeatPhaseCovers (a n : ℕ) (ha : 0 < a) :
    ∃ h : ℕ, h < a ∧
      (n + h + 1) % a = 1 % a ∧
      ∀ phase : Fin a, ∃ copy : Fin a,
        (copy.val * (n + h + 1)) % a = phase.val := by
  obtain ⟨h, hh, hzero⟩ := wallPadding a n ha
  have hlength : (n + h + 1) % a = 1 % a := by
    calc
      (n + h + 1) % a =
          ((n + h) % a + 1 % a) % a := Nat.add_mod _ _ _
      _ = 1 % a := by simp [hzero]
  refine ⟨h, hh, hlength, ?_⟩
  intro phase
  refine ⟨phase, ?_⟩
  calc
    (phase.val * (n + h + 1)) % a =
        (phase.val % a * ((n + h + 1) % a)) % a := Nat.mul_mod _ _ _
    _ = (phase.val % a * (1 % a)) % a := by rw [hlength]
    _ = (phase.val * 1) % a := (Nat.mul_mod _ _ _).symm
    _ = phase.val := by simp [Nat.mod_eq_of_lt phase.isLt]

private theorem wallAlignedCopies (a step j : ℕ) (ha : 0 < a) :
    ∃ copy t : ℕ, copy < a ∧
      j + copy * (a * step + 1) = a * t := by
  obtain ⟨copy, hcopy, hzero⟩ := wallPadding a j ha
  obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hzero
  refine ⟨copy, d + copy * step, hcopy, ?_⟩
  calc
    j + copy * (a * step + 1) =
        (j + copy) + a * (copy * step) := by ring
    _ = a * d + a * (copy * step) := by rw [hd]
    _ = a * (d + copy * step) := by ring

private theorem wallPowerSucBound (r : ℕ) (hr : 2 ≤ r) (n : ℕ) :
    n + 1 ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 2 ≤ (n + 1) * 2 := by omega
        _ ≤ r ^ n * r := Nat.mul_le_mul ih hr
        _ = r ^ (n + 1) := by rw [pow_succ]

private theorem wallPeriodicDecomposition
    (R m : ℕ) (y : ℝ)
    (hperiod : y * (R : ℝ) = (m : ℝ) + y) (i : ℕ) :
    ∃ z : ℕ, y * (R : ℝ) ^ i = (z : ℝ) + y := by
  induction i with
  | zero =>
      refine ⟨0, ?_⟩
      simp
  | succ i ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z * R + m, ?_⟩
      calc
        y * (R : ℝ) ^ (i + 1) =
            (y * (R : ℝ) ^ i) * (R : ℝ) := by
              rw [pow_succ]
              ring
        _ = ((z : ℝ) + y) * (R : ℝ) := by rw [hz]
        _ = ((z * R + m : ℕ) : ℝ) + y := by
          rw [add_mul, hperiod]
          (push_cast; ring)

private theorem wallFractMulPow (r n : ℕ) (x : ℝ) :
    Int.fract (Int.fract x * (r : ℝ) ^ n) =
      Int.fract (x * (r : ℝ) ^ n) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-(⌊x⌋ * (r : ℤ) ^ n), ?_⟩
  calc
    Int.fract x * (r : ℝ) ^ n - x * (r : ℝ) ^ n =
        -(x - Int.fract x) * (r : ℝ) ^ n := by ring
    _ = -(⌊x⌋ : ℝ) * (r : ℝ) ^ n := by rw [Int.self_sub_fract]
    _ = ((-(⌊x⌋ * (r : ℤ) ^ n) : ℤ) : ℝ) := by
      (push_cast; ring)

private theorem wallDenseHitNear (r : ℕ) (α : ℝ)
    (hDense :
      ∀ u v : ℝ, 0 < u → u < v → v < 1 →
        ∃ j : ℕ, u < Int.fract (α * (r : ℝ) ^ j) ∧
          Int.fract (α * (r : ℝ) ^ j) < v)
    (y : ℝ) (hyzero : 0 < y) (hyone : y < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, dist (Int.fract (α * (r : ℝ) ^ j)) y < ε := by
  let δ : ℝ := min (ε / 2) (min (y / 2) ((1 - y) / 2))
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδε : δ ≤ ε / 2 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδy : δ ≤ y / 2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδone : δ ≤ (1 - y) / 2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hleft : 0 < y - δ := by linarith
  have hmiddle : y - δ < y + δ := by linarith
  have hright : y + δ < 1 := by linarith
  obtain ⟨j, hjlo, hjhi⟩ :=
    hDense (y - δ) (y + δ) hleft hmiddle hright
  refine ⟨j, ?_⟩
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

/-- Wall (1949), Section 4, Theorem 8. If the fractional parts of
`α * r ^ j` meet every open interval inside `(0,1)`, then so do
the fractional parts of `α * r ^ (a * j)` for every positive step `a`.
This is density relative to the unit interval, not density in `ℝ`. -/
theorem wallDensePowers (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) (α : ℝ)
    (hDense :
      ∀ u v : ℝ, 0 < u → u < v → v < 1 →
        ∃ j : ℕ, u < Int.fract (α * (r : ℝ) ^ j) ∧
          Int.fract (α * (r : ℝ) ^ j) < v) :
    ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      ∃ j : ℕ, u < Int.fract (α * (r : ℝ) ^ (a * j)) ∧
        Int.fract (α * (r : ℝ) ^ (a * j)) < v := by
  intro u v hu huv hv
  let k : ℕ := Nat.floor ((v - u)⁻¹) + 2
  let L : ℕ := a * k + 1
  let R : ℕ := r ^ L
  let q : ℝ := (R : ℝ) - 1
  have hkL : k ≤ L := by
    have haone : 1 ≤ a := by omega
    have hmul : k ≤ a * k := by
      simpa only [one_mul] using (Nat.mul_le_mul_right k haone)
    dsimp [L]
    omega
  have hpower : L + 1 ≤ R := by
    dsimp [R]
    exact wallPowerSucBound r hr L
  have hqpos : 0 < q := by
    have hLpos : 1 ≤ L := by
      dsimp [L]
      omega
    have hRtwo : 2 ≤ R := by omega
    have hRtwoReal : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRtwo
    dsimp [q]
    linarith
  have hqlarge : (v - u)⁻¹ < q := by
    have hfloor :
        (v - u)⁻¹ < (Nat.floor ((v - u)⁻¹) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hkLReal : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL
    have hpowerReal : (L : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hpower
    have hkReal :
        (k : ℝ) = (Nat.floor ((v - u)⁻¹) : ℝ) + 2 := by
      simp [k]
    dsimp [q]
    linarith
  have hgap : 1 < (v - u) * q := by
    have hpos : 0 < v - u := sub_pos.mpr huv
    have hmul := mul_lt_mul_of_pos_left hqlarge hpos
    have hid : (v - u) * (v - u)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hpos)
    nlinarith
  let m : ℕ := Nat.floor (u * q) + 1
  let y : ℝ := (m : ℝ) / q
  have hflo : (Nat.floor (u * q) : ℝ) ≤ u * q :=
    Nat.floor_le (mul_nonneg hu.le hqpos.le)
  have hmlo : u * q < (m : ℝ) := by
    dsimp [m]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (u * q))
  have hmhi : (m : ℝ) < v * q := by
    have hmle : (m : ℝ) ≤ u * q + 1 := by
      dsimp [m]
      push_cast
      linarith
    nlinarith
  have hyu : u < y := by
    change u < (m : ℝ) / q
    exact (lt_div_iff₀ hqpos).mpr hmlo
  have hyv : y < v := by
    change (m : ℝ) / q < v
    exact (div_lt_iff₀ hqpos).mpr hmhi
  have hyzero : 0 < y := lt_trans hu hyu
  have hyone : y < 1 := lt_trans hyv hv
  have hyq : y * q = (m : ℝ) := by
    change (m : ℝ) / q * q = (m : ℝ)
    exact div_mul_cancel₀ _ (ne_of_gt hqpos)
  have hperiod : y * (R : ℝ) = (m : ℝ) + y := by
    have hRq : (R : ℝ) = q + 1 := by
      dsimp [q]
      ring
    calc
      y * (R : ℝ) = y * (q + 1) := by rw [hRq]
      _ = y * q + y := by ring
      _ = (m : ℝ) + y := by rw [hyq]
  have hperiodic (i : ℕ) :
      Int.fract (y * (r : ℝ) ^ (i * L)) = y := by
    have hp : (r : ℝ) ^ (i * L) = (R : ℝ) ^ i := by
      calc
        (r : ℝ) ^ (i * L) = ((r : ℝ) ^ L) ^ i := by
          rw [mul_comm i L, pow_mul]
        _ = (R : ℝ) ^ i := by simp [R]
    rw [hp]
    obtain ⟨z, hz⟩ := wallPeriodicDecomposition R m y hperiod i
    apply Int.fract_eq_iff.mpr
    refine ⟨hyzero.le, hyone, ⟨(z : ℤ), ?_⟩⟩
    rw [hz]
    (push_cast; ring)
  have hcont (i : Fin a) :
      ContinuousAt
        (fun x : ℝ => Int.fract (x * (r : ℝ) ^ (i.val * L))) y := by
    have hnotfloor :
        y * (r : ℝ) ^ (i.val * L) ≠
          (⌊y * (r : ℝ) ^ (i.val * L)⌋ : ℝ) := by
      intro heq
      have hzero :
          Int.fract (y * (r : ℝ) ^ (i.val * L)) = (0 : ℝ) := by
        rw [heq]
        exact Int.fract_intCast _
      have hcontra : y = 0 := (hperiodic i.val).symm.trans hzero
      linarith
    have hmul :
        ContinuousAt
          (fun x : ℝ => x * (r : ℝ) ^ (i.val * L)) y :=
      continuousAt_id.mul continuousAt_const
    exact ContinuousAt.comp (x := y)
      (f := fun x : ℝ => x * (r : ℝ) ^ (i.val * L))
      (continuousAt_fract hnotfloor) hmul
  have heventual :
      ∀ᶠ x in 𝓝 y, ∀ i : Fin a,
        u < Int.fract (x * (r : ℝ) ^ (i.val * L)) ∧
          Int.fract (x * (r : ℝ) ^ (i.val * L)) < v := by
    apply (Filter.eventually_all).mpr
    intro i
    have hmem :
        Int.fract (y * (r : ℝ) ^ (i.val * L)) ∈ Set.Ioo u v := by
      rw [hperiodic i.val]
      exact ⟨hyu, hyv⟩
    exact (hcont i).eventually (isOpen_Ioo.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp heventual
  obtain ⟨j, hj⟩ :=
    wallDenseHitNear r α hDense y hyzero hyone ε hε
  let x : ℝ := Int.fract (α * (r : ℝ) ^ j)
  have hballx : x ∈ Metric.ball y ε := Metric.mem_ball.mpr hj
  obtain ⟨copy, t, hcopy, halign⟩ := wallAlignedCopies a k j ha
  have hgood :
      u < Int.fract (x * (r : ℝ) ^ (copy * L)) ∧
        Int.fract (x * (r : ℝ) ^ (copy * L)) < v :=
    (hball hballx) ⟨copy, hcopy⟩
  have hstep :
      Int.fract (x * (r : ℝ) ^ (copy * L)) =
        Int.fract (α * (r : ℝ) ^ (j + copy * L)) := by
    dsimp [x]
    calc
      Int.fract
          (Int.fract (α * (r : ℝ) ^ j) * (r : ℝ) ^ (copy * L)) =
          Int.fract
            ((α * (r : ℝ) ^ j) * (r : ℝ) ^ (copy * L)) :=
        wallFractMulPow r (copy * L) _
      _ = Int.fract (α * (r : ℝ) ^ (j + copy * L)) := by
        simp only [pow_add, mul_assoc]
  have htarget :
      u < Int.fract (α * (r : ℝ) ^ (j + copy * L)) ∧
        Int.fract (α * (r : ℝ) ^ (j + copy * L)) < v := by
    simpa only [hstep] using hgood
  have hindex : j + copy * L = a * t := by
    change j + copy * (a * k + 1) = a * t
    exact halign
  refine ⟨t, ?_⟩
  simpa only [hindex] using htarget

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallRepeatPhaseCovers
#print axioms Agafonov.Wall1949.wallDensePowers
