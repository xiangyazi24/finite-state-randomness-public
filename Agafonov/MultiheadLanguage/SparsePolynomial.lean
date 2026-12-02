import Agafonov.MultiheadLanguage.SparseFamily
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-!
# Polynomial bounds for nested sparse families

Duris, Kralovic and Pardubska, JCSS 114 (2020), Corollary 11 and
the proof on pp. 131–133. The interval contract is the same as
SparseFamily, with polynomial instead of linear length growth.
The exponential cutoff works also on positive multiples of a grain.
-/

namespace Agafonov.MultiheadLanguage

open Filter Topology

/-- The polynomial-length form of the nested sparse family contract. -/
structure PolynomialSparseFamily (α : Type) (r : ℕ) (L : Set (List α)) where
  grain : ℕ
  grain_pos : 0 < grain
  coefficient : ℕ
  degree : ℕ
  len : ℕ → ℕ
  xl : ℕ → Fin r → ℕ
  xr : ℕ → Fin r → ℕ
  yl : ℕ → Fin r → ℕ
  yr : ℕ → Fin r → ℕ
  word : (d : ℕ) → (Fin r → Fin d → Bool) → (Fin r → Fin d → Bool) → List α
  len_le : ∀ d, SparseAdmissible grain d → len d ≤ coefficient * (d + 1) ^ degree
  length_eq : ∀ d, SparseAdmissible grain d → ∀ zx zy, (word d zx zy).length = len d
  x_nonempty : ∀ d, SparseAdmissible grain d → ∀ i, xl d i < xr d i
  y_nonempty : ∀ d, SparseAdmissible grain d → ∀ i, yl d i < yr d i
  x_le_y : ∀ d, SparseAdmissible grain d → ∀ i, xr d i ≤ yl d i
  y_le_len : ∀ d, SparseAdmissible grain d → ∀ i, yr d i ≤ len d
  x_order : ∀ d, SparseAdmissible grain d → ∀ i j, i < j → xr d i ≤ xl d j
  y_order : ∀ d, SparseAdmissible grain d → ∀ i j, i < j → yr d j ≤ yl d i
  xy_order : ∀ d, SparseAdmissible grain d → ∀ i j, i < j → xr d j ≤ yl d j
  outside_agree : ∀ d, SparseAdmissible grain d → ∀ zx zy zx' zy' (p : ℕ),
    (∀ i, ¬ (xl d i ≤ p ∧ p < xr d i) ∧ ¬ (yl d i ≤ p ∧ p < yr d i)) →
      (word d zx zy)[p]? = (word d zx' zy')[p]?
  x_local : ∀ d, SparseAdmissible grain d → ∀ zx zy zx' zy' (i : Fin r) (p : ℕ),
    xl d i ≤ p → p < xr d i → zx i = zx' i → (word d zx zy)[p]? = (word d zx' zy')[p]?
  y_local : ∀ d, SparseAdmissible grain d → ∀ zx zy zx' zy' (i : Fin r) (p : ℕ),
    yl d i ≤ p → p < yr d i → zy i = zy' i → (word d zx zy)[p]? = (word d zx' zy')[p]?
  x_injective : ∀ d, SparseAdmissible grain d → ∀ zx zx' zy (i : Fin r), zx i ≠ zx' i →
    ∃ p, xl d i ≤ p ∧ p < xr d i ∧ (word d zx zy)[p]? ≠ (word d zx' zy)[p]?
  y_injective : ∀ d, SparseAdmissible grain d → ∀ zx zy zy' (i : Fin r), zy i ≠ zy' i →
    ∃ p, yl d i ≤ p ∧ p < yr d i ∧ (word d zx zy)[p]? ≠ (word d zx zy')[p]?
  yes_mem : ∀ d, SparseAdmissible grain d → ∀ z, word d z z ∈ L
  hybrid_not_mem : ∀ d, SparseAdmissible grain d → ∀ zx zy (i : Fin r),
    (∀ j, j ≠ i → zx j = zy j) → zx i ≠ zy i → word d zx zy ∉ L

private theorem polynomial_monomial_cutoff (a D : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ a * n ^ D < 2 ^ n := by
  have hlim : Tendsto (fun n : ℕ =>
      (a : ℝ) * ((n : ℝ) ^ D / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt D
        (by norm_num : (1 : ℝ) < 2)).const_mul (a : ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (a : ℝ) * ((n : ℝ) ^ D / (2 : ℝ) ^ n) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn, hpos⟩ := (hsmall.and (eventually_ge_atTop (1 : ℕ))).exists
  have hratio : (a : ℝ) * (n : ℝ) ^ D / (2 : ℝ) ^ n < 1 := by
    rw [mul_div_assoc]
    exact hn
  have hreal := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n)).mp hratio
  rw [one_mul] at hreal
  exact ⟨n, hpos, by exact_mod_cast hreal⟩

/-- Corollary 11, polynomial cutoff: the bound on the number of
patterns is strictly below the number of binary payloads at some
positive admissible length. No restriction on the polynomial degree
or the number of configurations in an individual run is needed. -/
theorem exists_polynomial_pattern_cutoff (s h c e T g : ℕ) (hg : 0 < g) :
    ∃ d : ℕ, SparseAdmissible g d ∧
      (s * (c * (d+1)^e + 1)^h)^T < 2^d := by
  let B := (c+1)*(g+1)^e
  let A := (s*B^h)^T
  obtain ⟨n,hn,hsmall⟩ := polynomial_monomial_cutoff A (e*h*T)
  let d := g*n
  have hd : SparseAdmissible g d := ⟨Nat.mul_pos hg hn,⟨n,rfl⟩⟩
  have hnle : n ≤ d := by
    change n ≤ g*n
    have hh := Nat.mul_le_mul_right n (show 1 ≤ g by omega)
    rw [Nat.one_mul] at hh
    exact hh
  have hdn : d+1 ≤ (g+1)*n := by
    change g*n+1 ≤ (g+1)*n
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hp : 1 ≤ (d+1)^e := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have hbase : c*(d+1)^e+1 ≤ B*n^e := by
    calc
      _ ≤ (c+1)*(d+1)^e := by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add le_rfl hp
      _ ≤ (c+1)*((g+1)*n)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdn e)
      _ = B*n^e := by
        change (c+1)*((g+1)*n)^e = ((c+1)*(g+1)^e)*n^e
        rw [mul_pow,Nat.mul_assoc]
  have hpow : (B*n^e)^h = B^h*n^(e*h) := by
    rw [mul_pow,pow_mul n e h]
  refine ⟨d,hd,?_⟩
  calc
    _ ≤ (s*(B*n^e)^h)^T :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hbase h)) T
    _ = ((s*B^h)*n^(e*h))^T := by rw [hpow,Nat.mul_assoc]
    _ = A*n^(e*h*T) := by
      change ((s*B^h)*n^(e*h))^T = (s*B^h)^T*n^(e*h*T)
      rw [mul_pow,pow_mul n (e*h) T]
    _ < 2^n := hsmall
    _ ≤ 2^d := Nat.pow_le_pow_of_le (by decide : 1 < 2) hnle

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.exists_polynomial_pattern_cutoff
