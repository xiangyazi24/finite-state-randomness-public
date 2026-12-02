import Agafonov.MultiheadRepairedGrowth
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime arithmetic for Multi-Head Finite-State Dimension

This module formalizes the arithmetic in Definitions 5.2 and 5.3 of
Huang, Li, Lutz, and Lutz, Multi-Head Finite-State Dimension
(arXiv:2509.22912v2), together with the two variants used in Section 6.

The paper numbers primes from one, with p_1 = 2. The committed
MultiheadRepairedGrowth.prime numbers them from zero, so primeNumber i
is the paper's p_i for i : ℕ+. The existing Schedule.transform is
the repaired well-founded interpretation of Definition 5.3: its
zero clause has priority, and every recursive input is smaller than
the output index. The definition paperF below is an alias for that
construction, not a second recursion.

The paper's F' and F'' use, respectively, the first h-1 and last h-1
prime rates with period p_(h+1). They are represented by schedules
whose transforms use addition in ZMod 2 for parity. The paper uses
these variants for h ≥ 2; the Lean definitions are total for every h.

For example, with h = 2 the map paperF is the paper's F_3: its period
is 5 and its two rates are 2 and 3. This is the arithmetic smoke
instance over ZMod 2; no evaluation command is included in this file.
-/

namespace Agafonov
namespace MultiheadPrimeArithmetic

open scoped BigOperators

noncomputable section

/-- The paper's one-based indexing of the increasing sequence of primes. -/
def primeNumber (i : ℕ+) : ℕ :=
  Agafonov.MultiheadRepairedMachine.prime (i.val - 1)

/-- Every paper-indexed prime is prime. -/
theorem primeNumber_prime (i : ℕ+) : Nat.Prime (primeNumber i) :=
  Agafonov.MultiheadRepairedMachine.prime_prime (i.val - 1)

/-- The first prime is 2, as in Definition 5.2. -/
theorem primeNumber_one : primeNumber 1 = 2 := by
  simpa [primeNumber] using Agafonov.MultiheadRepairedMachine.prime_zero

/-- The paper-indexed primes are strictly increasing. -/
theorem primeNumber_strictMono : StrictMono primeNumber := by
  intro i j hij
  change Agafonov.MultiheadRepairedMachine.prime (i.val - 1) <
    Agafonov.MultiheadRepairedMachine.prime (j.val - 1)
  apply Agafonov.MultiheadRepairedMachine.prime_strictMono
  change i.val < j.val at hij
  have hi : 0 < i.val := i.property
  omega

/-- The paper's p_(i+1) is the committed zero-based prime prime i. -/
theorem primeNumber_succ (i : ℕ) :
    primeNumber ⟨i + 1, Nat.succ_pos i⟩ =
      Agafonov.MultiheadRepairedMachine.prime i := by
  simp [primeNumber]

/-- The period of the committed prime schedule is p_(h+1). -/
theorem primeSchedule_period (h : ℕ) :
    (Agafonov.MultiheadRepairedMachine.primeSchedule h).period =
      primeNumber ⟨h + 1, Nat.succ_pos h⟩ := by
  change Agafonov.MultiheadRepairedMachine.prime h =
    primeNumber ⟨h + 1, Nat.succ_pos h⟩
  simp [primeNumber]

/-- The rates of the committed prime schedule are p_1 through p_h. -/
theorem primeSchedule_rate (h : ℕ) (i : Fin h) :
    (Agafonov.MultiheadRepairedMachine.primeSchedule h).rate i =
      primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩ := by
  change Agafonov.MultiheadRepairedMachine.prime i.val =
    primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩
  simp [primeNumber]

/-- The p-adic valuation of a positive integer, in the indexing of Definition 5.2. -/
def primeValuation (i : ℕ+) (n : ℕ+) : ℕ :=
  n.val.factorization (primeNumber i)

/-- The valuation of a product is the sum of the valuations. -/
theorem primeValuation_mul (i : ℕ+) (m n : ℕ+) :
    primeValuation i (m * n) =
      primeValuation i m + primeValuation i n := by
  change (m.val * n.val).factorization (primeNumber i) =
    m.val.factorization (primeNumber i) +
      n.val.factorization (primeNumber i)
  have h := Nat.factorization_mul (a := m.val) (b := n.val) m.ne_zero n.ne_zero
  exact (congrArg (fun f : ℕ →₀ ℕ => f (primeNumber i)) h).trans
    (Finsupp.add_apply _ _ _)

/-- The valuation of a quotient by a positive divisor is the difference
of the valuations. -/
def positiveQuotient (n d : ℕ+) (hd : d.val ∣ n.val) : ℕ+ :=
  ⟨n.val / d.val, Nat.div_pos (Nat.le_of_dvd n.2 hd) d.2⟩

/-- Quotient arithmetic for the valuation, with the divisibility hypothesis
made explicit. -/
theorem primeValuation_div (i : ℕ+) (n d : ℕ+)
    (hd : d.val ∣ n.val) :
    primeValuation i (positiveQuotient n d hd) =
      primeValuation i n - primeValuation i d := by
  change (n.val / d.val).factorization (primeNumber i) =
    n.val.factorization (primeNumber i) -
      d.val.factorization (primeNumber i)
  simpa only [Finsupp.tsub_apply] using
    congrArg (fun f : ℕ →₀ ℕ => f (primeNumber i))
      (Nat.factorization_div hd)

/-- The valuation is zero exactly when its prime does not divide the index. -/
theorem primeValuation_eq_zero_iff (i : ℕ+) (n : ℕ+) :
    primeValuation i n = 0 ↔ ¬ primeNumber i ∣ n.val := by
  constructor
  · intro hz hdiv
    have hpos := Nat.Prime.factorization_pos_of_dvd
      (primeNumber_prime i) (Nat.ne_of_gt n.2) hdiv
    change n.val.factorization (primeNumber i) = 0 at hz
    exact (Nat.ne_of_gt hpos) hz
  · intro hndiv
    exact Nat.factorization_eq_zero_of_not_dvd hndiv

/-- The valuation of a power of its defining prime is its exponent. -/
theorem primeValuation_primePow (i : ℕ+) (e : ℕ) :
    primeValuation i
      ⟨(primeNumber i) ^ e, Nat.pow_pos (primeNumber_prime i).pos⟩ = e := by
  change ((primeNumber i) ^ e).factorization (primeNumber i) = e
  exact Nat.factorization_pow_self (primeNumber_prime i)

/-- The largest power of p_i dividing n, as a positive index. -/
def primePowerIndex (i : ℕ+) (n : ℕ+) : ℕ+ :=
  ⟨(primeNumber i) ^ primeValuation i n,
    Nat.pow_pos (primeNumber_prime i).pos⟩

private theorem primePower_dvd (i : ℕ+) (n : ℕ+) :
    (primeNumber i) ^ primeValuation i n ∣ n.val := by
  change (primeNumber i) ^ n.val.factorization (primeNumber i) ∣ n.val
  exact (Nat.Prime.pow_dvd_iff_le_factorization
    (primeNumber_prime i) (Nat.ne_of_gt n.2)).2 le_rfl

/-- The part of n left after removing its full p_i-power. -/
def primeCofactor (i : ℕ+) (n : ℕ+) : ℕ+ :=
  positiveQuotient n (primePowerIndex i n) (primePower_dvd i n)

/-- The canonical p_i-power times its p_i-free cofactor is n. -/
theorem prime_decomposition (i : ℕ+) (n : ℕ+) :
    primePowerIndex i n * primeCofactor i n = n := by
  apply Subtype.ext
  change (primeNumber i) ^ primeValuation i n *
      (n.val / (primeNumber i) ^ primeValuation i n) = n.val
  calc
    (primeNumber i) ^ primeValuation i n *
        (n.val / (primeNumber i) ^ primeValuation i n) =
      (n.val / (primeNumber i) ^ primeValuation i n) *
        (primeNumber i) ^ primeValuation i n := Nat.mul_comm _ _
    _ = n.val := Nat.div_mul_cancel (primePower_dvd i n)

/-- The canonical cofactor has valuation zero. -/
private theorem primeValuation_cofactor (i : ℕ+) (n : ℕ+) :
    primeValuation i (primeCofactor i n) = 0 := by
  have hquot := primeValuation_div i n (primePowerIndex i n)
    (primePower_dvd i n)
  have hpval : primeValuation i (primePowerIndex i n) =
      primeValuation i n := by
    change ((primeNumber i) ^ primeValuation i n).factorization
      (primeNumber i) = primeValuation i n
    exact Nat.factorization_pow_self (primeNumber_prime i)
  rw [hpval] at hquot
  simpa [primeCofactor] using hquot

/-- The cofactor in the canonical decomposition is not divisible by p_i. -/
theorem prime_does_not_divide_cofactor (i : ℕ+) (n : ℕ+) :
    ¬ primeNumber i ∣ (primeCofactor i n).val :=
  (primeValuation_eq_zero_iff i (primeCofactor i n)).mp
    (primeValuation_cofactor i n)

/-- The p_i-power/cofactor representation is unique among representations
whose cofactor is not divisible by p_i. -/
theorem prime_decomposition_unique (i : ℕ+) (n : ℕ+)
    (e : ℕ) (m : ℕ+)
    (hm : ¬ primeNumber i ∣ m.val)
    (heq : (primeNumber i) ^ e * m.val = n.val) :
    e = primeValuation i n ∧ m = primeCofactor i n := by
  let a : ℕ+ :=
    ⟨(primeNumber i) ^ e, Nat.pow_pos (primeNumber_prime i).pos⟩
  have ha : primeValuation i a = e := by
    change ((primeNumber i) ^ e).factorization (primeNumber i) = e
    exact Nat.factorization_pow_self (primeNumber_prime i)
  have hmul : a * m = n := by
    apply Subtype.ext
    exact heq
  have hv : primeValuation i n = e := by
    calc
      primeValuation i n = primeValuation i (a * m) := by rw [hmul]
      _ = primeValuation i a + primeValuation i m :=
        primeValuation_mul i a m
      _ = e := by
        rw [ha, (primeValuation_eq_zero_iff i m).2 hm]
        simp
  have hmval : m.val = (primeCofactor i n).val := by
    calc
      m.val = ((primeNumber i) ^ e * m.val) /
          (primeNumber i) ^ e := by
        symm
        simpa [Nat.mul_comm] using
          (Nat.mul_div_left m.val
            (Nat.pow_pos (primeNumber_prime i).pos))
      _ = n.val / (primeNumber i) ^ primeValuation i n := by
        rw [heq, hv.symm]
      _ = (primeCofactor i n).val := rfl
  exact ⟨hv.symm, Subtype.ext hmval⟩

/-- Positive multiples of p in the interval [1,N]. -/
def multiplesUpTo (p N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => p ∣ n)

/-- The positive multiples of p up to N are exactly p times the
positive integers up to floor(N/p). -/
theorem multiplesUpTo_eq_image (p N : ℕ) (hp : 0 < p) :
    multiplesUpTo p N =
      (Finset.Ioc 0 (N / p)).image (fun k => p * k) := by
  ext n
  simp only [multiplesUpTo, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hnone, hnN⟩, hdiv⟩
    obtain ⟨k, hk⟩ := hdiv
    have hkpos : 0 < k := by
      by_contra hknot
      have hkzero : k = 0 := Nat.eq_zero_of_not_pos hknot
      rw [hkzero, mul_zero] at hk
      omega
    have hmul : k * p ≤ N := by
      calc
        k * p = p * k := Nat.mul_comm k p
        _ = n := hk.symm
        _ ≤ N := hnN
    exact ⟨k, ⟨hkpos, (Nat.le_div_iff_mul_le hp).2 hmul⟩, hk.symm⟩
  · rintro ⟨k, ⟨hkpos, hkbound⟩, rfl⟩
    refine ⟨⟨Nat.succ_le_iff.mpr (Nat.mul_pos hp hkpos), ?_⟩, ?_⟩
    · have hmul := (Nat.le_div_iff_mul_le hp).1 hkbound
      simpa [Nat.mul_comm] using hmul
    · exact ⟨k, rfl⟩

/-- The number of positive indices at most N divisible by p is floor(N/p). -/
theorem multiplesUpTo_card (p N : ℕ) (hp : 0 < p) :
    (multiplesUpTo p N).card = N / p := by
  rw [multiplesUpTo_eq_image p N hp]
  calc
    ((Finset.Ioc 0 (N / p)).image (fun k => p * k)).card =
        (Finset.Ioc 0 (N / p)).card :=
      Finset.card_image_of_injective _ (by
        intro a b hab
        exact Nat.eq_of_mul_eq_mul_left hp hab)
    _ = N / p := by simp

/-- The lower floor-division bound. -/
theorem primeDivision_lower (p N : ℕ) :
    N / p * p ≤ N :=
  Nat.div_mul_le_self N p

/-- The strict upper floor-division bound for a positive divisor. -/
theorem primeDivision_upper (p N : ℕ) (hp : 0 < p) :
    N < (N / p + 1) * p := by
  calc
    N < N / p * p + p := Nat.lt_div_mul_add hp
    _ = (N / p + 1) * p := by simp [Nat.add_mul]

/-- Definition 5.3, expressed using the committed repaired schedule transform.
The index h is the number of trailing heads, so the paper's head count is h+1. -/
def paperF (h : ℕ) (S : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  (Agafonov.MultiheadRepairedMachine.primeSchedule h).transform S

/-- The paper-numbered F is exactly the committed Schedule.transform. -/
theorem paperF_eq_schedule (h : ℕ) (S : ℕ → ZMod 2) (n : ℕ) :
    paperF h S n =
      (Agafonov.MultiheadRepairedMachine.primeSchedule h).transform S n := rfl

/-- The explicit zero clause in Definition 5.3 takes priority. -/
theorem paperF_zero (h : ℕ) (S : ℕ → ZMod 2) :
    paperF h S 0 = S 0 := by
  simpa [paperF] using
    (Agafonov.MultiheadRepairedMachine.primeSchedule h).transform_zero S

/-- The free branch of Definition 5.3: indices with nonzero remainder
read directly from the source sequence. -/
theorem paperF_free (h : ℕ) (S : ℕ → ZMod 2)
    (k r : ℕ) (hr : 0 < r)
    (hrp : r < primeNumber ⟨h + 1, Nat.succ_pos h⟩) :
    paperF h S
        (k * primeNumber ⟨h + 1, Nat.succ_pos h⟩ + r) =
      S (k * (primeNumber ⟨h + 1, Nat.succ_pos h⟩ - 1) + r) := by
  simpa only [paperF, primeSchedule_period] using
    (Agafonov.MultiheadRepairedMachine.primeSchedule h).transform_free
      S k r hr hrp

/-- The recursive branch of Definition 5.3: at a positive multiple
of p_(h+1), take the parity of the h earlier prime-rate positions. -/
theorem paperF_copy (h : ℕ) (S : ℕ → ZMod 2)
    (k : ℕ) (hk : 0 < k) :
    paperF h S
        (k * primeNumber ⟨h + 1, Nat.succ_pos h⟩) =
      ∑ i : Fin h,
        paperF h S
          (k * primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩) := by
  simpa only [paperF, primeSchedule_period, primeSchedule_rate] using
    (Agafonov.MultiheadRepairedMachine.primeSchedule h).transform_copy S hk

/-- If p_(h+1) does not divide n, the value of F is read directly
from the source at the quotient/remainder index. -/
theorem paperF_not_dvd (h : ℕ) (S : ℕ → ZMod 2)
    (n : ℕ)
    (hndiv : ¬ primeNumber ⟨h + 1, Nat.succ_pos h⟩ ∣ n) :
    paperF h S n =
      S (n / primeNumber ⟨h + 1, Nat.succ_pos h⟩ *
          (primeNumber ⟨h + 1, Nat.succ_pos h⟩ - 1) +
        n % primeNumber ⟨h + 1, Nat.succ_pos h⟩) := by
  let p := primeNumber ⟨h + 1, Nat.succ_pos h⟩
  have hp : 0 < p := (primeNumber_prime ⟨h + 1, Nat.succ_pos h⟩).pos
  have hmod : n % p ≠ 0 := by
    intro hz
    exact hndiv (Nat.dvd_iff_mod_eq_zero.mpr hz)
  have hr : 0 < n % p := Nat.pos_of_ne_zero hmod
  have hrp : n % p < p := Nat.mod_lt n hp
  have hdecomp : n / p * p + n % p = n := by
    have hh := Nat.div_add_mod n p
    rw [Nat.mul_comm] at hh
    exact hh
  calc
    paperF h S n = paperF h S (n / p * p + n % p) := by rw [hdecomp]
    _ = S (n / p * (p - 1) + n % p) :=
      paperF_free h S (n / p) (n % p) hr hrp

/-- At a positive multiple of p_(h+1), F follows its parity recursion. -/
theorem paperF_multiple (h : ℕ) (S : ℕ → ZMod 2)
    (n : ℕ) (hn : 0 < n)
    (hdiv : primeNumber ⟨h + 1, Nat.succ_pos h⟩ ∣ n) :
    paperF h S n =
      ∑ i : Fin h,
        paperF h S
          (n / primeNumber ⟨h + 1, Nat.succ_pos h⟩ *
            primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩) := by
  let p := primeNumber ⟨h + 1, Nat.succ_pos h⟩
  have hp : 0 < p := (primeNumber_prime ⟨h + 1, Nat.succ_pos h⟩).pos
  have hk : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdiv) hp
  have hdecomp : n / p * p = n := Nat.div_mul_cancel hdiv
  calc
    paperF h S n = paperF h S (n / p * p) := by rw [hdecomp]
    _ = ∑ i : Fin h,
          paperF h S
            (n / p * primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩) :=
      paperF_copy h S (n / p) hk

/-- The schedule using the first h-1 primes and period p_(h+1).
This is the schedule for F' in the paper's Section 6. -/
def firstPrimeSchedule (h : ℕ) :
    Agafonov.MultiheadRepairedMachine.Schedule (h - 1) where
  period := Agafonov.MultiheadRepairedMachine.prime h
  period_pos := (Agafonov.MultiheadRepairedMachine.prime_prime h).pos
  rate i := Agafonov.MultiheadRepairedMachine.prime i.val
  rate_pos i := (Agafonov.MultiheadRepairedMachine.prime_prime i.val).pos
  rate_lt i := Agafonov.MultiheadRepairedMachine.prime_strictMono (by omega)

/-- The schedule using the last h-1 primes p_2,...,p_h and period p_(h+1).
This is the schedule for F'' in the paper's Section 6. -/
def lastPrimeSchedule (h : ℕ) :
    Agafonov.MultiheadRepairedMachine.Schedule (h - 1) where
  period := Agafonov.MultiheadRepairedMachine.prime h
  period_pos := (Agafonov.MultiheadRepairedMachine.prime_prime h).pos
  rate i := Agafonov.MultiheadRepairedMachine.prime (i.val + 1)
  rate_pos i := (Agafonov.MultiheadRepairedMachine.prime_prime (i.val + 1)).pos
  rate_lt i := Agafonov.MultiheadRepairedMachine.prime_strictMono (by omega)

/-- The period of the F' schedule is p_(h+1). -/
theorem firstPrimeSchedule_period (h : ℕ) :
    (firstPrimeSchedule h).period =
      primeNumber ⟨h + 1, Nat.succ_pos h⟩ := by
  change Agafonov.MultiheadRepairedMachine.prime h =
    primeNumber ⟨h + 1, Nat.succ_pos h⟩
  simp [primeNumber]

/-- The rates of the F' schedule are p_1,...,p_(h-1). -/
theorem firstPrimeSchedule_rate (h : ℕ) (i : Fin (h - 1)) :
    (firstPrimeSchedule h).rate i =
      primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩ := by
  change Agafonov.MultiheadRepairedMachine.prime i.val =
    primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩
  simp [primeNumber]

/-- The period of the F'' schedule is p_(h+1). -/
theorem lastPrimeSchedule_period (h : ℕ) :
    (lastPrimeSchedule h).period =
      primeNumber ⟨h + 1, Nat.succ_pos h⟩ := by
  change Agafonov.MultiheadRepairedMachine.prime h =
    primeNumber ⟨h + 1, Nat.succ_pos h⟩
  simp [primeNumber]

/-- The rates of the F'' schedule are p_2,...,p_h. -/
theorem lastPrimeSchedule_rate (h : ℕ) (i : Fin (h - 1)) :
    (lastPrimeSchedule h).rate i =
      primeNumber ⟨i.val + 2, by omega⟩ := by
  change Agafonov.MultiheadRepairedMachine.prime (i.val + 1) =
    primeNumber ⟨i.val + 2, by omega⟩
  simp [primeNumber]

/-- The paper's F' variant, represented by its prime schedule transform. -/
def paperFLeft (h : ℕ) (S : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  (firstPrimeSchedule h).transform S

/-- The paper's F'' variant, represented by its prime schedule transform. -/
def paperFRight (h : ℕ) (S : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  (lastPrimeSchedule h).transform S

/-- F' is the transform of the schedule with the first h-1 prime rates. -/
theorem paperFLeft_eq_schedule (h : ℕ) (S : ℕ → ZMod 2) (n : ℕ) :
    paperFLeft h S n = (firstPrimeSchedule h).transform S n := rfl

/-- F'' is the transform of the schedule with the last h-1 prime rates. -/
theorem paperFRight_eq_schedule (h : ℕ) (S : ℕ → ZMod 2) (n : ℕ) :
    paperFRight h S n = (lastPrimeSchedule h).transform S n := rfl

/-- F' has the explicit source value at index zero. -/
theorem paperFLeft_zero (h : ℕ) (S : ℕ → ZMod 2) :
    paperFLeft h S 0 = S 0 := by
  simpa [paperFLeft] using (firstPrimeSchedule h).transform_zero S

/-- The free branch of F'. -/
theorem paperFLeft_free (h : ℕ) (S : ℕ → ZMod 2)
    (k r : ℕ) (hr : 0 < r)
    (hrp : r < primeNumber ⟨h + 1, Nat.succ_pos h⟩) :
    paperFLeft h S
        (k * primeNumber ⟨h + 1, Nat.succ_pos h⟩ + r) =
      S (k * (primeNumber ⟨h + 1, Nat.succ_pos h⟩ - 1) + r) := by
  simpa only [paperFLeft, firstPrimeSchedule_period] using
    (firstPrimeSchedule h).transform_free S k r hr hrp

/-- The parity branch of F' uses p_1,...,p_(h-1). -/
theorem paperFLeft_copy (h : ℕ) (S : ℕ → ZMod 2)
    (k : ℕ) (hk : 0 < k) :
    paperFLeft h S
        (k * primeNumber ⟨h + 1, Nat.succ_pos h⟩) =
      ∑ i : Fin (h - 1),
        paperFLeft h S
          (k * primeNumber ⟨i.val + 1, Nat.succ_pos i.val⟩) := by
  simpa only [paperFLeft, firstPrimeSchedule_period, firstPrimeSchedule_rate] using
    (firstPrimeSchedule h).transform_copy S hk

/-- F'' has the explicit source value at index zero. -/
theorem paperFRight_zero (h : ℕ) (S : ℕ → ZMod 2) :
    paperFRight h S 0 = S 0 := by
  simpa [paperFRight] using (lastPrimeSchedule h).transform_zero S

/-- The free branch of F''. -/
theorem paperFRight_free (h : ℕ) (S : ℕ → ZMod 2)
    (k r : ℕ) (hr : 0 < r)
    (hrp : r < primeNumber ⟨h + 1, Nat.succ_pos h⟩) :
    paperFRight h S
        (k * primeNumber ⟨h + 1, Nat.succ_pos h⟩ + r) =
      S (k * (primeNumber ⟨h + 1, Nat.succ_pos h⟩ - 1) + r) := by
  simpa only [paperFRight, lastPrimeSchedule_period] using
    (lastPrimeSchedule h).transform_free S k r hr hrp

/-- The parity branch of F'' uses p_2,...,p_h. -/
theorem paperFRight_copy (h : ℕ) (S : ℕ → ZMod 2)
    (k : ℕ) (hk : 0 < k) :
    paperFRight h S
        (k * primeNumber ⟨h + 1, Nat.succ_pos h⟩) =
      ∑ i : Fin (h - 1),
        paperFRight h S
          (k * primeNumber ⟨i.val + 2, by omega⟩) := by
  simpa only [paperFRight, lastPrimeSchedule_period, lastPrimeSchedule_rate] using
    (lastPrimeSchedule h).transform_copy S hk

end
end MultiheadPrimeArithmetic
end Agafonov

#print axioms Agafonov.MultiheadPrimeArithmetic.primeNumber_prime
#print axioms Agafonov.MultiheadPrimeArithmetic.primeNumber_one
#print axioms Agafonov.MultiheadPrimeArithmetic.primeNumber_strictMono
#print axioms Agafonov.MultiheadPrimeArithmetic.primeNumber_succ
#print axioms Agafonov.MultiheadPrimeArithmetic.primeSchedule_period
#print axioms Agafonov.MultiheadPrimeArithmetic.primeSchedule_rate
#print axioms Agafonov.MultiheadPrimeArithmetic.primeValuation_mul
#print axioms Agafonov.MultiheadPrimeArithmetic.positiveQuotient
#print axioms Agafonov.MultiheadPrimeArithmetic.primeValuation_div
#print axioms Agafonov.MultiheadPrimeArithmetic.primeValuation_eq_zero_iff
#print axioms Agafonov.MultiheadPrimeArithmetic.primeValuation_primePow
#print axioms Agafonov.MultiheadPrimeArithmetic.primePowerIndex
#print axioms Agafonov.MultiheadPrimeArithmetic.primeCofactor
#print axioms Agafonov.MultiheadPrimeArithmetic.prime_decomposition
#print axioms Agafonov.MultiheadPrimeArithmetic.prime_does_not_divide_cofactor
#print axioms Agafonov.MultiheadPrimeArithmetic.prime_decomposition_unique
#print axioms Agafonov.MultiheadPrimeArithmetic.multiplesUpTo
#print axioms Agafonov.MultiheadPrimeArithmetic.multiplesUpTo_eq_image
#print axioms Agafonov.MultiheadPrimeArithmetic.multiplesUpTo_card
#print axioms Agafonov.MultiheadPrimeArithmetic.primeDivision_lower
#print axioms Agafonov.MultiheadPrimeArithmetic.primeDivision_upper
#print axioms Agafonov.MultiheadPrimeArithmetic.paperF
#print axioms Agafonov.MultiheadPrimeArithmetic.paperF_eq_schedule
#print axioms Agafonov.MultiheadPrimeArithmetic.paperF_zero
#print axioms Agafonov.MultiheadPrimeArithmetic.paperF_free
#print axioms Agafonov.MultiheadPrimeArithmetic.paperF_copy
#print axioms Agafonov.MultiheadPrimeArithmetic.paperF_not_dvd
#print axioms Agafonov.MultiheadPrimeArithmetic.paperF_multiple
#print axioms Agafonov.MultiheadPrimeArithmetic.firstPrimeSchedule
#print axioms Agafonov.MultiheadPrimeArithmetic.lastPrimeSchedule
#print axioms Agafonov.MultiheadPrimeArithmetic.firstPrimeSchedule_period
#print axioms Agafonov.MultiheadPrimeArithmetic.firstPrimeSchedule_rate
#print axioms Agafonov.MultiheadPrimeArithmetic.lastPrimeSchedule_period
#print axioms Agafonov.MultiheadPrimeArithmetic.lastPrimeSchedule_rate
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFLeft
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFRight
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFLeft_eq_schedule
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFRight_eq_schedule
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFLeft_zero
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFLeft_free
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFLeft_copy
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFRight_zero
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFRight_free
#print axioms Agafonov.MultiheadPrimeArithmetic.paperFRight_copy
