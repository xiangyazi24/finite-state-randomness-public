import Agafonov.MultiheadPositionalSpeed
import Agafonov.MultiheadPrimeArithmetic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positional lags and formal slopes for Theorem 5.1

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
arXiv:2509.22912v2, Theorem 5.1 and the separation argument
associated with Lemma 5.5.

The first result isolates speed-one trailing heads. Such a head
eventually reads at a fixed integral lag, using only the committed
positional speed estimate and its one-step movement bound.

The finite-arithmetic results use formal inverse-prime slopes.
A slope strictly below one has fewer inverse moves in its own
direction than the original prime depth. The geometric power
cutoff has a positive rational base and a fixed exponent witness.

The full fixed-direction separation needs an additional uniqueness
of signed prime-exponent patterns across distinct directions.
-/

namespace Agafonov.MultiheadHierarchySlopes

open scoped BigOperators

variable {α : Type u} {T : Type v} {Q : Type w} {k : ℕ}
variable [Fintype α] [Fintype T] [Fintype Q]

/-- The deficit of the trailing position from the leading position
is nondecreasing: a trailing head moves by either zero or one. -/
private theorem lagMonotone
    (G : MultiheadGambler α T Q k) (i : Fin k) :
    Monotone (fun n : ℕ => n - G.position n i) := by
  apply monotone_nat_of_le_succ
  intro n
  have hn := G.position_le n i
  rcases G.position_step n i with h | h
  · rw [h]
    omega
  · rw [h]
    omega

/-- A nondecreasing bounded natural sequence attains its maximum
and is thereafter constant. The finite set records attained values,
rather than making a choice over an infinite set. -/
private theorem boundedMonotoneStabilizes
    (f : ℕ → ℕ) (c : ℕ)
    (hmono : Monotone f) (hbound : ∀ n, f n ≤ c) :
    ∃ N ell : ℕ, ell ≤ c ∧
      ∀ n : ℕ, N ≤ n → f n = ell := by
  classical
  let S : Finset ℕ :=
    (Finset.range (c + 1)).filter (fun a => ∃ n, f n = a)
  have hzero : f 0 ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound 0)), ?_⟩
    exact ⟨0, rfl⟩
  have hne : S.Nonempty := ⟨f 0, hzero⟩
  let ell : ℕ := S.max' hne
  have hmem : ell ∈ S := Finset.max'_mem S hne
  have hell : ell ≤ c := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
  obtain ⟨N, hN⟩ := (Finset.mem_filter.mp hmem).2
  refine ⟨N, ell, hell, ?_⟩
  intro n hn
  apply le_antisymm
  · apply Finset.le_max' S (f n)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound n)),
      ⟨n, rfl⟩⟩
  · exact (hN ▸ hmono hn)

/-- If the rational slope is one, the lag is bounded by the
cardinality of the positional-state set at every time. -/
private theorem lagBoundOfUnitSpeed
    (G : MultiheadGambler α T Q k)
    (D : MultiheadGambler.PositionalSpeedData G)
    (i : Fin k) (hi : D.speed i = 1) (n : ℕ) :
    n - G.position n i ≤ Fintype.card T := by
  have hb := D.approximation i n
  rw [← MultiheadGambler.PositionalSpeedData.speed_cast] at hb
  rw [hi] at hb
  simp only [Rat.cast_one, mul_one] at hb
  have hlow :
      -(Fintype.card T : ℝ) ≤
        (G.position n i : ℝ) - (n : ℝ) := (abs_le.mp hb).1
  have hreal :
      (n : ℝ) ≤ (G.position n i : ℝ) + (Fintype.card T : ℝ) := by
    linarith
  have hnat :
      n ≤ G.position n i + Fintype.card T := by
    exact_mod_cast hreal
  omega

/-- At speed one, the nondecreasing bounded lag stabilizes.
The actual report is then exactly t minus a fixed integral lag. -/
private theorem speedOneEventuallyConstant
    (G : MultiheadGambler α T Q k)
    (D : MultiheadGambler.PositionalSpeedData G)
    (i : Fin k) (hi : D.speed i = 1) :
    ∃ N ell : ℕ, ell ≤ Fintype.card T ∧
      ∀ t : ℕ, N ≤ t → G.position t i + ell = t := by
  obtain ⟨N, ell, hell, hconst⟩ :=
    boundedMonotoneStabilizes
      (fun n => n - G.position n i) (Fintype.card T)
      (lagMonotone G i) (lagBoundOfUnitSpeed G D i hi)
  refine ⟨N, ell, hell, ?_⟩
  intro t ht
  have hval := hconst t ht
  have hle := G.position_le t i
  omega

/-- All common positional speeds are rational numbers in [0,1]. -/
private theorem speedBounds
    (G : MultiheadGambler α T Q k)
    (D : MultiheadGambler.PositionalSpeedData G)
    (i : Fin k) :
    (0 : ℚ) ≤ D.speed i ∧ D.speed i ≤ 1 := by
  have hden : (0 : ℚ) < (D.period : ℚ) := by
    exact_mod_cast D.period_pos
  have hnum :
      (G.positionMoves i D.preperiod D.period : ℚ) ≤
        (D.period : ℚ) := by
    exact_mod_cast D.numerator_le_period i
  constructor
  · change (0 : ℚ) ≤
      (G.positionMoves i D.preperiod D.period : ℚ) / (D.period : ℚ)
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  · change (G.positionMoves i D.preperiod D.period : ℚ) /
        (D.period : ℚ) ≤ 1
    exact (div_le_one hden).2 hnum

/-- The bounded-lag form of Observation 3.2, used in Theorem 5.1.

The constants c and cutoff and the entire lag vector are chosen
once for a given gambler and positional certificate, independently
of the endpoint of the future interval and independently of input
symbols. Every speed-one report during [b,n], with b at least the
cutoff and c, belongs to [b-c,t] at its reporting time t. -/
theorem speedOneLag
    (G : MultiheadGambler α T Q k)
    (D : MultiheadGambler.PositionalSpeedData G) :
    ∃ (c cutoff : ℕ) (ell : Fin k → ℕ),
      c = Fintype.card T ∧
      (∀ i, (0 : ℚ) ≤ D.speed i ∧ D.speed i ≤ 1 ∧
        ∀ t : ℕ,
          |(G.position t i : ℝ) -
              (t : ℝ) * (D.speed i : ℝ)| ≤ (c : ℝ)) ∧
      (∀ i, D.speed i = 1 →
        ell i ≤ c ∧
          ∀ t : ℕ, cutoff ≤ t → G.position t i + ell i = t) ∧
      (∀ (i : Fin k) (b t : ℕ), D.speed i = 1 →
        max cutoff c ≤ b → b ≤ t →
          b - c ≤ G.position t i ∧ G.position t i ≤ t) := by
  classical
  have hdata :
      ∀ i : Fin k, ∃ N lag : ℕ, lag ≤ Fintype.card T ∧
        (D.speed i = 1 →
          ∀ t : ℕ, N ≤ t → G.position t i + lag = t) := by
    intro i
    by_cases hi : D.speed i = 1
    · obtain ⟨N, lag, hlag, heventual⟩ :=
        speedOneEventuallyConstant G D i hi
      exact ⟨N, lag, hlag, fun _ => heventual⟩
    · exact ⟨0, 0, Nat.zero_le _, fun h => False.elim (hi h)⟩
  choose N ell hle hstable using hdata
  let cutoff : ℕ := (Finset.univ : Finset (Fin k)).sup N
  have hcut (i : Fin k) : N i ≤ cutoff := by
    dsimp [cutoff]
    exact Finset.le_sup (Finset.mem_univ i)
  refine ⟨Fintype.card T, cutoff, ell, rfl, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hlo, hhi⟩ := speedBounds G D i
    refine ⟨hlo, hhi, ?_⟩
    intro t
    have hb := D.approximation i t
    rw [← MultiheadGambler.PositionalSpeedData.speed_cast] at hb
    exact hb
  · intro i hi
    refine ⟨hle i, ?_⟩
    intro t ht
    exact hstable i hi t (le_trans (hcut i) ht)
  · intro i b t hi hb hbt
    have ht : cutoff ≤ t :=
      (le_max_left _ _).trans (hb.trans hbt)
    have heq := hstable i hi t (le_trans (hcut i) ht)
    have hell := hle i
    have hpos := G.position_le t i
    constructor <;> omega

/-- A purely rational formal slope for one initial direction j,
word depth e, and inverse-prime move multiplicities a_l. It is not
necessary for the formal slope to represent an integral index. -/
def formalSlope {h : ℕ} (p : ℕ) (primes : Fin h → ℕ)
    (j : Fin h) (e : ℕ) (a : Fin h → ℕ) : ℚ :=
  ((primes j : ℚ) / (p : ℚ)) ^ e *
    ∏ l : Fin h, (((p : ℚ) / (primes l : ℚ)) ^ (a l))

/-- Every inverse-prime ratio is at least one when its prime does
not exceed the larger prime p. -/
private theorem inverseRatioOneLe {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (hpr : ∀ i, 0 < primes i ∧ primes i ≤ p)
    (i : Fin h) :
    (1 : ℚ) ≤ (p : ℚ) / (primes i : ℚ) := by
  have hden : (0 : ℚ) < (primes i : ℚ) := by
    exact_mod_cast (hpr i).1
  have hnum : (primes i : ℚ) ≤ (p : ℚ) := by
    exact_mod_cast (hpr i).2
  exact (le_div_iff₀ hden).2 (by simpa only [one_mul] using hnum)

/-- A formal slope below one must retain a positive exponent
of its own smaller prime. Equivalently, its inverse move count in
that direction is strictly smaller than its original depth.
This implication needs only positive ordered ratios; primality
is needed later for cross-direction uniqueness. -/
theorem slopeBelowOneExponentLt {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (hpr : ∀ i, 0 < primes i ∧ primes i ≤ p)
    (j : Fin h) (e : ℕ) (a : Fin h → ℕ)
    (hsmall : formalSlope p primes j e a < 1) :
    a j < e := by
  by_contra hnot
  have hae : e ≤ a j := Nat.le_of_not_gt hnot
  let x : ℚ := (primes j : ℚ) / (p : ℚ)
  let y : ℚ := (p : ℚ) / (primes j : ℚ)
  have hpq : (p : ℚ) ≠ 0 := by
    have hp : 0 < p := lt_of_lt_of_le (hpr j).1 (hpr j).2
    exact_mod_cast hp.ne'
  have hjq : (primes j : ℚ) ≠ 0 := by
    exact_mod_cast (hpr j).1.ne'
  have hxy : x * y = 1 := by
    dsimp [x, y]
    field_simp [hpq, hjq]
  have hx : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hy : (1 : ℚ) ≤ y := inverseRatioOneLe p primes hpr j
  have hpow : y ^ e ≤ y ^ (a j) := by
    have hmore : (1 : ℚ) ≤ y ^ (a j - e) := one_le_pow₀ hy
    have hnonneg : (0 : ℚ) ≤ y ^ e :=
      pow_nonneg (zero_le_one.trans hy) _
    calc
      y ^ e = y ^ e * 1 := (mul_one _).symm
      _ ≤ y ^ e * y ^ (a j - e) :=
        mul_le_mul_of_nonneg_left hmore hnonneg
      _ = y ^ (a j) := by
        rw [← pow_add, Nat.add_sub_of_le hae]
  have hpair : (1 : ℚ) ≤ x ^ e * y ^ (a j) := by
    calc
      (1 : ℚ) = (x * y) ^ e := by rw [hxy, one_pow]
      _ = x ^ e * y ^ e := mul_pow x y e
      _ ≤ x ^ e * y ^ (a j) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg hx _)
  have hprod :
      y ^ (a j) ≤
        ∏ l : Fin h, (((p : ℚ) / (primes l : ℚ)) ^ (a l)) := by
    have hrest : (1 : ℚ) ≤
        ∏ l ∈ Finset.univ.erase j, (((p : ℚ) / (primes l : ℚ)) ^ (a l)) := by
      apply Finset.prod_induction _ (fun z : ℚ => 1 ≤ z)
      · intro u v hu hv
        exact one_le_mul_of_one_le_of_one_le hu hv
      · exact le_rfl
      · intro l _
        exact one_le_pow₀ (inverseRatioOneLe p primes hpr l)
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun l : Fin h => ((p : ℚ) / (primes l : ℚ)) ^ (a l)) (Finset.mem_univ j)
    have hpos : 0 ≤ ((p : ℚ) / (primes j : ℚ)) ^ (a j) :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    calc ((p : ℚ) / (primes j : ℚ)) ^ (a j)
        = ((p : ℚ) / (primes j : ℚ)) ^ (a j) * 1 := (mul_one _).symm
      _ ≤ ((p : ℚ) / (primes j : ℚ)) ^ (a j) *
          ∏ l ∈ Finset.univ.erase j, (((p : ℚ) / (primes l : ℚ)) ^ (a l)) :=
        mul_le_mul_of_nonneg_left hrest hpos
      _ = ∏ l : Fin h, (((p : ℚ) / (primes l : ℚ)) ^ (a l)) := hsplit
  have hfull : (1 : ℚ) ≤ formalSlope p primes j e a := by
    calc
      (1 : ℚ) ≤ x ^ e * y ^ (a j) := hpair
      _ ≤ x ^ e *
          ∏ l : Fin h, (((p : ℚ) / (primes l : ℚ)) ^ (a l)) :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg hx _)
      _ = formalSlope p primes j e a := rfl
  exact (not_lt_of_ge hfull) hsmall

/-- Given positive lower-prime data and a strictly larger last
prime, there is an explicit finite exponent cutoff K satisfying
lambda * rho^(K+1) > 2, where
lambda=(pfirst/p)^d and rho=p/pstar>1.
This is the Archimedean finite-slope cutoff of Theorem 5.1. -/
theorem existsSlopeCutoff
    (p pfirst pstar d : ℕ)
    (hfirst : 0 < pfirst) (hstar : 0 < pstar)
    (hlarge : pstar < p) :
    ∃ K : ℕ,
      (2 : ℚ) <
        ((pfirst : ℚ) / (p : ℚ)) ^ d *
          ((p : ℚ) / (pstar : ℚ)) ^ (K + 1) := by
  let lambda : ℚ := ((pfirst : ℚ) / (p : ℚ)) ^ d
  let rho : ℚ := (p : ℚ) / (pstar : ℚ)
  have hp : (0 : ℚ) < (p : ℚ) := by
    exact_mod_cast (lt_trans hstar hlarge)
  have hf : (0 : ℚ) < (pfirst : ℚ) := by
    exact_mod_cast hfirst
  have hlam : 0 < lambda := by
    dsimp [lambda]
    exact pow_pos (div_pos hf hp) _
  have hstarq : (0 : ℚ) < (pstar : ℚ) := by
    exact_mod_cast hstar
  have hlargeq : (pstar : ℚ) < (p : ℚ) := by
    exact_mod_cast hlarge
  have hρ : 1 < rho := by
    dsimp [rho]
    exact (lt_div_iff₀ hstarq).2 (by simpa only [one_mul] using hlargeq)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((2 : ℚ) / lambda) hρ
  have hρnonneg : (0 : ℚ) ≤ rho := zero_le_one.trans hρ.le
  have hgrow : rho ^ K ≤ rho ^ (K + 1) := by
    calc
      rho ^ K = rho ^ K * 1 := (mul_one _).symm
      _ ≤ rho ^ K * rho :=
        mul_le_mul_of_nonneg_left hρ.le (pow_nonneg hρnonneg _)
      _ = rho ^ (K + 1) := (pow_succ _ _).symm
  have hcancel : lambda * ((2 : ℚ) / lambda) = 2 := by
    field_simp [hlam.ne']
  refine ⟨K, ?_⟩
  change (2 : ℚ) < lambda * rho ^ (K + 1)
  calc
    (2 : ℚ) = lambda * ((2 : ℚ) / lambda) := hcancel.symm
    _ < lambda * rho ^ K := mul_lt_mul_of_pos_left hK hlam
    _ ≤ lambda * rho ^ (K + 1) :=
      mul_le_mul_of_nonneg_left hgrow hlam.le

end Agafonov.MultiheadHierarchySlopes

#print axioms Agafonov.MultiheadHierarchySlopes.speedOneLag
#print axioms Agafonov.MultiheadHierarchySlopes.slopeBelowOneExponentLt
#print axioms Agafonov.MultiheadHierarchySlopes.existsSlopeCutoff
