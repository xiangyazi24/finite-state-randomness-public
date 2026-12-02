import Agafonov.MultiheadRepairedMachine
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# The prime sequence map in Definitions 5.2 and 5.3
Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
arXiv:2509.22912v2, Definitions 5.2--5.3.
A schedule carries the larger prime p and smaller rates. The extension
below allows a nonempty subset J of rates, while retaining the checked
full-head positional and well-founded schedule interface. Binary XOR
is computed as addition in ZMod 2, followed by its Boolean decoder.
The zero input position takes priority over the copy clause. The
nonmultiples of p are enumerated starting at positive source index one.
-/
namespace Agafonov.MultiheadSequenceMap
open scoped BigOperators
open MultiheadRepairedMachine
/-- Encoding of a binary value in the characteristic-two field. -/
def bitEncode (b : Bool) : ZMod 2 := if b then 1 else 0
/-- Decoding a characteristic-two field element as a Boolean. -/
def bitDecode (z : ZMod 2) : Bool := decide (z = 1)
@[simp] theorem bitDecode_encode (b : Bool) :
    bitDecode (bitEncode b) = b := by
  cases b <;> decide
@[simp] theorem bitEncode_decode (z : ZMod 2) :
    bitEncode (bitDecode z) = z := by
  fin_cases z <;> decide
/-- Characteristic-two addition is Boolean exclusive-or. -/
theorem bitDecode_add (z w : ZMod 2) :
    bitDecode (z + w) = Bool.xor (bitDecode z) (bitDecode w) := by
  fin_cases z <;> fin_cases w <;> decide
/-- The XOR over a finite type, expressed as characteristic-two addition. -/
def xorOver {ι : Type*} [Fintype ι] (f : ι → Bool) : Bool :=
  bitDecode (∑ i : ι, bitEncode (f i))
@[simp] theorem bitEncode_xorOver {ι : Type*} [Fintype ι] (f : ι → Bool) :
    bitEncode (xorOver f) = ∑ i : ι, bitEncode (f i) := by
  simp [xorOver]
/-- Exact index of a positive nonmultiple of p in the source sequence. -/
def freeIndex (p n : ℕ) : ℕ := (n / p) * (p - 1) + n % p
/-- The source index k>0 corresponds to this nonmultiple of p. -/
def freePosition (p k : ℕ) : ℕ :=
  if k = 0 then 0
  else ((k - 1) / (p - 1)) * p + ((k - 1) % (p - 1) + 1)
theorem freeIndex_block (p q r : ℕ) (hp : 0 < p) (hr : r < p) :
    freeIndex p (q * p + r) = q * (p - 1) + r := by
  have hmod : (q * p + r) % p = r := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  have hdiv : (q * p + r) / p = q := by
    calc
      (q * p + r) / p = (r + p * q) / p := by
        rw [Nat.mul_comm q p, Nat.add_comm]
      _ = r / p + q := Nat.add_mul_div_left r q hp
      _ = q := by rw [Nat.div_eq_of_lt hr, Nat.zero_add]
  simp [freeIndex, hmod, hdiv]
theorem freePosition_block (p q r : ℕ)
    (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < p) :
    freePosition p (q * (p - 1) + r) = q * p + r := by
  have hpos : 0 < q * (p - 1) + r := by omega
  have hsub : (q * (p - 1) + r) - 1 =
      q * (p - 1) + (r - 1) := by omega
  have hrlt : r - 1 < p - 1 := by omega
  have hdiv : (q * (p - 1) + (r - 1)) / (p - 1) = q := by
    calc
      (q * (p - 1) + (r - 1)) / (p - 1) =
          ((r - 1) + (p - 1) * q) / (p - 1) := by
            rw [Nat.mul_comm q (p - 1), Nat.add_comm]
      _ = (r - 1) / (p - 1) + q :=
        Nat.add_mul_div_left (r - 1) q (by omega)
      _ = q := by rw [Nat.div_eq_of_lt hrlt, Nat.zero_add]
  have hmod : (q * (p - 1) + (r - 1)) % (p - 1) = r - 1 := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hrlt]
  simp only [freePosition, if_neg hpos.ne', hsub, hdiv, hmod]
  omega
/-- The positive source indices recover their ordinal positions. -/
theorem freeIndex_freePosition (p k : ℕ) (hp : 2 ≤ p) (hk : 0 < k) :
    freeIndex p (freePosition p k) = k := by
  let q := (k - 1) / (p - 1)
  let r := (k - 1) % (p - 1) + 1
  have hr0 : 0 < r := by dsimp [r]; omega
  have hr : r < p := by
    dsimp [r]
    have hmod := Nat.mod_lt (k - 1) (show 0 < p - 1 by omega)
    omega
  have hsplit : k = q * (p - 1) + r := by
    dsimp [q, r]
    have h : (k - 1) / (p - 1) * (p - 1) +
        (k - 1) % (p - 1) = k - 1 :=
      Nat.div_add_mod' (k - 1) (p - 1)
    omega
  have hpos : freePosition p k = q * p + r := by
    rw [hsplit, freePosition_block p q r hp hr0 hr]
  rw [hpos, freeIndex_block p q r (by omega) hr]
  exact hsplit.symm
/-- Every positive nonmultiple of p has the expected inverse index. -/
theorem freePosition_freeIndex (p n : ℕ) (hp : 2 ≤ p)
    (hrem : n % p ≠ 0) :
    freePosition p (freeIndex p n) = n := by
  have hr0 : 0 < n % p := Nat.pos_of_ne_zero hrem
  have hr : n % p < p := Nat.mod_lt n (by omega)
  have h := freePosition_block p (n / p) (n % p) hp hr0 hr
  rw [← freeIndex_block p (n / p) (n % p) (by omega) hr] at h
  have hsplit : n / p * p + n % p = n :=
    Nat.div_add_mod' n p
  simpa only [hsplit] using h
/-- A closed formula for the strictly increasing enumeration. -/
theorem freePosition_eq (p k : ℕ) (hk : 0 < k) :
    freePosition p k = k + (k - 1) / (p - 1) := by
  by_cases hp : p = 0
  · subst p
    simp only [freePosition, if_neg hk.ne', Nat.zero_sub,
      Nat.div_zero, Nat.mod_zero, Nat.mul_zero,
      Nat.zero_add, Nat.add_zero]
    omega
  · have hpa : p - 1 + 1 = p := by omega
    have hdiv : (k - 1) / (p - 1) * (p - 1) +
        (k - 1) % (p - 1) = k - 1 :=
      Nat.div_add_mod' (k - 1) (p - 1)
    have hmul : (k - 1) / (p - 1) * p =
        (k - 1) / (p - 1) * (p - 1) +
          (k - 1) / (p - 1) := by
      calc
        _ = ((k - 1) / (p - 1)) * ((p - 1) + 1) :=
          congrArg (fun z : ℕ => ((k - 1) / (p - 1)) * z) hpa.symm
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    simp only [freePosition, if_neg hk.ne']
    omega
theorem freePosition_strictMono (p : ℕ) :
    StrictMonoOn (freePosition p) {k : ℕ | 0 < k} := by
  intro k hk l hl hkl
  have hd : (k - 1) / (p - 1) ≤ (l - 1) / (p - 1) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hkl.le 1)
  rw [freePosition_eq p k hk, freePosition_eq p l hl]
  omega
/-- A positive nonmultiple of p, and a positive source coordinate. -/
abbrev FreeCoordinate (p : ℕ) := {n : ℕ // 0 < n ∧ n % p ≠ 0}
abbrev PositiveCoordinate := {n : ℕ // 0 < n}
/-- The free coordinates and source coordinates are in exact bijection. -/
def freeCoordinateEquiv (p : ℕ) (hp : 2 ≤ p) :
    FreeCoordinate p ≃ PositiveCoordinate where
  toFun n := ⟨freeIndex p n.1, by
    have hr : 0 < n.val % p := Nat.pos_of_ne_zero n.property.2
    unfold freeIndex
    omega⟩
  invFun k := ⟨freePosition p k.val, by
    let q := (k.val - 1) / (p - 1)
    let r := (k.val - 1) % (p - 1) + 1
    have hr0 : 0 < r := by dsimp [r]; omega
    have hr : r < p := by
      dsimp [r]
      have hh := Nat.mod_lt (k.val - 1) (show 0 < p - 1 by omega)
      omega
    have hk : k.val = q * (p - 1) + r := by
      dsimp [q, r]
      have hh : (k.val - 1) / (p - 1) * (p - 1) +
          (k.val - 1) % (p - 1) = k.val - 1 :=
        Nat.div_add_mod' (k.val - 1) (p - 1)
      omega
    have he : freePosition p k.val = q * p + r := by
      calc
        freePosition p k.val =
            freePosition p (q * (p - 1) + r) :=
          congrArg (freePosition p) hk
        _ = q * p + r := freePosition_block p q r hp hr0 hr
    have hpmod : (q * p + r) % p = r := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    rw [he]
    exact ⟨by omega, by rw [hpmod]; omega⟩⟩
  left_inv := by
    intro n
    exact Subtype.ext (freePosition_freeIndex p n.val hp n.property.2)
  right_inv := by
    intro k
    exact Subtype.ext (freeIndex_freePosition p k.val hp k.property)
/-- A subset-copy transform, extending the committed full-index Schedule.transform.
The range J is a finite type, so its sum is characteristic-two XOR. -/
def transformSubset {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → ZMod 2) (n : ℕ) : ZMod 2 :=
  if _hn : n = 0 then R 0
  else if _hm : n % A.period = 0 then
    ∑ j : J, transformSubset A J R (n / A.period * A.rate j.val)
  else R (freeIndex A.period n)
termination_by n
decreasing_by
  exact A.copy_lt (Nat.pos_of_ne_zero _hn) _hm j.val
theorem transformSubset_zero {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → ZMod 2) :
    transformSubset A J R 0 = R 0 := by
  rw [transformSubset]
  simp
theorem transformSubset_copy {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → ZMod 2) {q : ℕ} (hq : 0 < q) :
    transformSubset A J R (q * A.period) =
      ∑ j : J, transformSubset A J R (q * A.rate j.val) := by
  rw [transformSubset]
  simp [Nat.ne_of_gt (Nat.mul_pos hq A.period_pos),
    Nat.mul_div_left _ A.period_pos]
theorem transformSubset_free {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → ZMod 2) (q r : ℕ)
    (hr0 : 0 < r) (hr : r < A.period) :
    transformSubset A J R (q * A.period + r) =
      R (freeIndex A.period (q * A.period + r)) := by
  have hmod : (q * A.period + r) % A.period = r := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  have hn : q * A.period + r ≠ 0 := by omega
  have hrem : (q * A.period + r) % A.period ≠ 0 := by
    rw [hmod]
    exact hr0.ne'
  rw [transformSubset]
  simp only [dif_neg hn, dif_neg hrem]
/-- The Boolean version of the subset-copy map F_J. -/
def F {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → Bool) (n : ℕ) : Bool :=
  bitDecode (transformSubset A J (fun t => bitEncode (R t)) n)
theorem F_zero {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → Bool) :
    F A J R 0 = R 0 := by
  simp [F, transformSubset_zero]
theorem F_free {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → Bool) (q r : ℕ)
    (hr0 : 0 < r) (hr : r < A.period) :
    F A J R (q * A.period + r) =
      R (q * (A.period - 1) + r) := by
  rw [F, transformSubset_free A J _ q r hr0 hr,
    freeIndex_block A.period q r A.period_pos hr, bitDecode_encode]
theorem F_copy {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → Bool) {q : ℕ} (hq : 0 < q) :
    F A J R (q * A.period) =
      xorOver (fun j : J => F A J R (q * A.rate j.val)) := by
  unfold F xorOver
  rw [transformSubset_copy A J _ hq]
  simp_rw [bitEncode_decode]
/-- The product of the smaller primes selected by an ordered word. -/
def choiceProduct {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    {e : ℕ} (w : Fin e → J) : ℕ :=
  ∏ t : Fin e, A.rate (w t).val
private theorem choiceProduct_succ {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) {e : ℕ} (w : Fin (e + 1) → J) :
    choiceProduct A J w =
      A.rate (w 0).val * choiceProduct A J (Fin.tail w) := by
  unfold choiceProduct
  rw [Fin.prod_univ_succ]
  rfl
private theorem choiceProduct_cons {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) {e : ℕ} (a : J) (w : Fin e → J) :
    choiceProduct A J (Fin.cons a w) =
      A.rate a.val * choiceProduct A J w := by
  rw [choiceProduct_succ]
  rfl
theorem choiceProduct_pos {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) {e : ℕ} (w : Fin e → J) :
    0 < choiceProduct A J w := by
  unfold choiceProduct
  exact Finset.prod_pos (fun t _ => A.rate_pos (w t).val)
/-- The larger prime never divides a product of smaller rates. -/
theorem choiceProduct_not_dvd {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) (hp : A.period.Prime)
    {e : ℕ} (w : Fin e → J) :
    ¬ A.period ∣ choiceProduct A J w := by
  induction e with
  | zero =>
      simp [choiceProduct, hp.not_dvd_one]
  | succ e ih =>
      rw [choiceProduct_succ]
      exact hp.not_dvd_mul
        (Nat.not_dvd_of_pos_of_lt
          (A.rate_pos (w 0).val) (A.rate_lt (w 0).val))
        (ih (Fin.tail w))
/-- Every expanded leaf is a positive nonmultiple of the larger
prime, hence refers to a genuine free source coordinate. -/
theorem expansion_coordinate_free {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) (hp : A.period.Prime)
    (s : ℕ) (hs : 0 < s) (hnot : ¬ A.period ∣ s)
    {e : ℕ} (w : Fin e → J) :
    0 < s * choiceProduct A J w ∧
      ¬ A.period ∣ s * choiceProduct A J w := by
  exact ⟨Nat.mul_pos hs (choiceProduct_pos A J w),
    hp.not_dvd_mul hnot (choiceProduct_not_dvd A J hp w)⟩
/-- Iterated child sums: at level e every terminal coordinate is free. -/
def expansionSum {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → ZMod 2) : ℕ → ℕ → ZMod 2
  | s, 0 => R (freeIndex A.period s)
  | s, e + 1 => ∑ j : J, expansionSum A J R (s * A.rate j.val) e
private theorem expansionSum_succ {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) (R : ℕ → ZMod 2) (s e : ℕ) :
    expansionSum A J R s (e + 1) =
      ∑ j : J, expansionSum A J R (s * A.rate j.val) e := rfl
/-- Recursion through all powers of the larger prime, before reindexing
the leaves by ordered words of chosen smaller primes. -/
theorem transformSubset_expansionSum {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) (hp : A.period.Prime)
    (R : ℕ → ZMod 2) :
    ∀ (e s : ℕ), 0 < s → ¬ A.period ∣ s →
      transformSubset A J R (s * A.period ^ e) =
        expansionSum A J R s e := by
  intro e
  induction e with
  | zero =>
      intro s _hs hnot
      have hmod : s % A.period ≠ 0 := by
        intro hz
        exact hnot (Nat.dvd_of_mod_eq_zero hz)
      have hrem : 0 < s % A.period := Nat.pos_of_ne_zero hmod
      have hsmall : s % A.period < A.period := Nat.mod_lt s A.period_pos
      have hfree :=
        transformSubset_free A J R (s / A.period) (s % A.period) hrem hsmall
      have hindex : s / A.period * A.period + s % A.period = s :=
        Nat.div_add_mod' s A.period
      rw [hindex] at hfree
      simpa only [pow_zero, mul_one, expansionSum] using hfree
  | succ e ih =>
      intro s hs hnot
      have hq : 0 < s * A.period ^ e :=
        Nat.mul_pos hs (pow_pos A.period_pos _)
      have hindex : s * A.period ^ (e + 1) =
          (s * A.period ^ e) * A.period := by rw [pow_succ]; ring
      rw [hindex, transformSubset_copy A J R hq,
        expansionSum_succ]
      apply Finset.sum_congr rfl
      intro j _
      have hj : ¬ A.period ∣ A.rate j.val :=
        Nat.not_dvd_of_pos_of_lt (A.rate_pos j.val) (A.rate_lt j.val)
      have hpos : 0 < s * A.rate j.val :=
        Nat.mul_pos hs (A.rate_pos j.val)
      have hnot' : ¬ A.period ∣ s * A.rate j.val :=
        hp.not_dvd_mul hnot hj
      have hrec := ih (s * A.rate j.val) hpos hnot'
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hrec
private theorem expansionSum_words {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) (R : ℕ → ZMod 2) :
    ∀ (e s : ℕ),
      expansionSum A J R s e =
        ∑ w : Fin e → J,
          R (freeIndex A.period (s * choiceProduct A J w)) := by
  intro e
  induction e with
  | zero =>
      intro s
      simp [expansionSum, choiceProduct]
  | succ e ih =>
      intro s
      rw [expansionSum_succ]
      have hrec (j : J) :
          expansionSum A J R (s * A.rate j.val) e =
            ∑ w : Fin e → J,
              R (freeIndex A.period
                (s * choiceProduct A J (Fin.cons j w))) := by
        rw [ih]
        apply Finset.sum_congr rfl
        intro w _
        rw [choiceProduct_cons]
        congr 1
        ring
      simp_rw [hrec]
      symm
      rw [← (Fin.consEquiv (fun _ : Fin (e + 1) => J)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk]
/-- The exact ordered-word expansion of the subset-copy transform.
The terms are free coordinates because no selected rate is divisible
by the larger prime. -/
theorem transformSubset_expansion {h : ℕ} (A : Schedule h)
    (J : Finset (Fin h)) (hp : A.period.Prime)
    (R : ℕ → ZMod 2) (s e : ℕ)
    (hs : 0 < s) (hnot : ¬ A.period ∣ s) :
    transformSubset A J R (s * A.period ^ e) =
      ∑ w : Fin e → J,
        R (freeIndex A.period (s * choiceProduct A J w)) := by
  rw [transformSubset_expansionSum A J hp R e s hs hnot]
  exact expansionSum_words A J R e s
/-- Definition 5.3, expanded as Boolean XOR over every ordered
e-letter choice word from J. -/
theorem F_expansion {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (hp : A.period.Prime) (R : ℕ → Bool) (s e : ℕ)
    (hs : 0 < s) (hnot : ¬ A.period ∣ s) :
    F A J R (s * A.period ^ e) =
      xorOver (fun w : Fin e → J =>
        R (freeIndex A.period (s * choiceProduct A J w))) := by
  unfold F xorOver
  rw [transformSubset_expansion A J hp _ s e hs hnot]
/-- The depth-zero expansion is exactly one free source bit. -/
theorem F_expansion_zero {h : ℕ} (A : Schedule h) (J : Finset (Fin h))
    (R : ℕ → Bool) (s : ℕ)
    (hnot : ¬ A.period ∣ s) :
    F A J R s = R (freeIndex A.period s) := by
  have hrem : 0 < s % A.period := by
    by_contra hz
    have hzero : s % A.period = 0 := by omega
    exact hnot (Nat.dvd_of_mod_eq_zero hzero)
  have hsmall : s % A.period < A.period := Nat.mod_lt s A.period_pos
  have h := F_free A J R (s / A.period) (s % A.period) hrem hsmall
  have heq : s / A.period * A.period + s % A.period = s :=
    Nat.div_add_mod' s A.period
  rw [heq] at h
  simpa only [freeIndex] using h
/-- Prime specialization of the already checked positional schedule.
The smaller rates are distinct primes and the period is a larger prime. -/
structure PrimeSchedule (h : ℕ) where
  schedule : Schedule h
  period_prime : schedule.period.Prime
  rate_prime : ∀ j, (schedule.rate j).Prime
  rate_strictMono : StrictMono schedule.rate
/-- The number of occurrences of a selected prime in an ordered word. -/
def choiceCount {h : ℕ} {J : Finset (Fin h)} {e : ℕ}
    (j : Fin h) (w : Fin e → J) : ℕ :=
  ∑ t : Fin e, if (w t).val = j then (1 : ℕ) else 0
private theorem choiceCount_succ {h : ℕ} {J : Finset (Fin h)}
    {e : ℕ} (j : Fin h) (w : Fin (e + 1) → J) :
    choiceCount j w =
      (if (w 0).val = j then (1 : ℕ) else 0) +
        choiceCount j (Fin.tail w) := by
  unfold choiceCount
  rw [Fin.sum_univ_succ]
  rfl
/-- At a distinct smaller prime, the valuation of a single rate is
one for that rate and zero for every other rate. -/
theorem rate_valuation {h : ℕ} (P : PrimeSchedule h)
    (j i : Fin h) :
    padicValNat (P.schedule.rate j) (P.schedule.rate i) =
      if i = j then 1 else 0 := by
  letI : Fact (P.schedule.rate j).Prime := ⟨P.rate_prime j⟩
  by_cases hij : i = j
  · subst i
    rw [if_pos rfl]
    exact padicValNat_self
  · have hneq : P.schedule.rate j ≠ P.schedule.rate i := by
      intro heq
      exact hij ((P.rate_strictMono.injective heq).symm)
    have hnot : ¬ P.schedule.rate j ∣ P.schedule.rate i := by
      intro hdvd
      exact hneq
        ((Nat.prime_dvd_prime_iff_eq (P.rate_prime j)
          (P.rate_prime i)).mp hdvd)
    rw [if_neg hij]
    exact padicValNat.eq_zero_of_not_dvd hnot
/-- The p_j-adic valuation of a choice product is exactly the
number of occurrences of the letter j. -/
theorem choiceProduct_valuation {h : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (j : Fin h) {e : ℕ}
    (w : Fin e → J) :
    padicValNat (P.schedule.rate j) (choiceProduct P.schedule J w) =
      choiceCount j w := by
  letI : Fact (P.schedule.rate j).Prime := ⟨P.rate_prime j⟩
  induction e with
  | zero =>
      simp [choiceProduct, choiceCount]
  | succ e ih =>
      rw [choiceProduct_succ]
      have hhead : P.schedule.rate (w 0).val ≠ 0 :=
        Nat.ne_of_gt (P.schedule.rate_pos (w 0).val)
      have htail : choiceProduct P.schedule J (Fin.tail w) ≠ 0 :=
        Nat.ne_of_gt (choiceProduct_pos P.schedule J (Fin.tail w))
      rw [padicValNat.mul hhead htail,
        rate_valuation P j (w 0).val, ih (Fin.tail w)]
      exact (choiceCount_succ j w).symm
/-- Every expanded word has the precise additive valuation claimed
in the signed-hierarchy triangularity argument. -/
theorem word_valuation {h : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (j : Fin h) (s : ℕ)
    (hs : 0 < s) {e : ℕ} (w : Fin e → J) :
    padicValNat (P.schedule.rate j)
        (s * choiceProduct P.schedule J w) =
      padicValNat (P.schedule.rate j) s + choiceCount j w := by
  letI : Fact (P.schedule.rate j).Prime := ⟨P.rate_prime j⟩
  rw [padicValNat.mul (Nat.ne_of_gt hs)
    (Nat.ne_of_gt (choiceProduct_pos P.schedule J w))]
  rw [choiceProduct_valuation P J j w]
/-- The pivot column has valuation nu_j(s) + e. -/
theorem pivot_valuation {h : ℕ} (P : PrimeSchedule h)
    (j : Fin h) (s e : ℕ) (hs : 0 < s) :
    padicValNat (P.schedule.rate j)
        (s * P.schedule.rate j ^ e) =
      padicValNat (P.schedule.rate j) s + e := by
  letI : Fact (P.schedule.rate j).Prime := ⟨P.rate_prime j⟩
  rw [padicValNat.mul (Nat.ne_of_gt hs)
      (pow_ne_zero _ (Nat.ne_of_gt (P.schedule.rate_pos j))),
    padicValNat.prime_pow]
/-- At least one non-j letter forces a strictly smaller choice count. -/
theorem choiceCount_lt {h : ℕ} {J : Finset (Fin h)}
    {e : ℕ} (j : Fin h) (w : Fin e → J)
    (hother : ∃ t : Fin e, (w t).val ≠ j) :
    choiceCount j w < e := by
  have hsum :
      (∑ t : Fin e, if (w t).val = j then (1 : ℕ) else 0) <
        ∑ _t : Fin e, (1 : ℕ) := by
    apply Finset.sum_lt_sum
    · intro t _
      split_ifs <;> omega
    · obtain ⟨t, ht⟩ := hother
      refine ⟨t, Finset.mem_univ _, ?_⟩
      simp [ht]
  simpa [choiceCount] using hsum
/-- Every off-diagonal expansion word has strictly smaller
p_j-adic valuation than the corresponding all-j pivot. -/
theorem offDiagonal_valuation {h : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (j : Fin h) (s : ℕ) (hs : 0 < s)
    {e : ℕ} (w : Fin e → J)
    (hother : ∃ t : Fin e, (w t).val ≠ j) :
    padicValNat (P.schedule.rate j)
        (s * choiceProduct P.schedule J w) <
      padicValNat (P.schedule.rate j)
        (s * P.schedule.rate j ^ e) := by
  rw [word_valuation P J j s hs w, pivot_valuation P j s e hs]
  exact Nat.add_lt_add_left (choiceCount_lt j w hother) _
/-- The all-j word has exactly the pivot product. -/
theorem allChoice_product {h : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (j : J) (e : ℕ) :
    choiceProduct P.schedule J (fun _ : Fin e => j) =
      P.schedule.rate j.val ^ e := by
  simp [choiceProduct]
/-- Other words are off-diagonal: their valuation is smaller than
that of the unique all-j product, before XOR cancellation. -/
theorem otherWord_valuation {h : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (j : J) (s e : ℕ) (hs : 0 < s)
    (w : Fin e → J) (hne : w ≠ (fun _ => j)) :
    padicValNat (P.schedule.rate j.val)
        (s * choiceProduct P.schedule J w) <
      padicValNat (P.schedule.rate j.val)
        (s * choiceProduct P.schedule J (fun _ : Fin e => j)) := by
  have hother : ∃ t : Fin e, (w t).val ≠ j.val := by
    by_contra hn
    have hall : ∀ t : Fin e, (w t).val = j.val := by
      intro t
      by_contra ht
      exact hn ⟨t, ht⟩
    have heq : w = fun _ => j := by
      funext t
      exact Subtype.ext (hall t)
    exact hne heq
  rw [allChoice_product]
  exact offDiagonal_valuation P J j.val s hs w hother
/-- The term at the all-j pivot occurs at exactly one ordered word.
Any competing word would have a strictly smaller p_j-valuation. -/
theorem pivot_word_unique {h : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (j : J) (s e : ℕ) (hs : 0 < s)
    (w : Fin e → J)
    (heq : s * choiceProduct P.schedule J w =
      s * P.schedule.rate j.val ^ e) :
    w = fun _ => j := by
  by_contra hne
  have hval := otherWord_valuation P J j s e hs w hne
  rw [allChoice_product, heq] at hval
  exact (Nat.lt_irrefl _) hval
/-- Separation propagates from the two scales a,p to every positive
power. This is the arithmetic core of block pivot injectivity. -/
private theorem scaledPower_separation {a p b n : ℕ}
    (ha : 0 < a) (hap : a < p) (hsep : n * a < b * p) :
    ∀ d : ℕ, n * a ^ (d + 1) < b * p ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
      simpa only [zero_add, pow_one] using hsep
  | succ d ih =>
      calc
        n * a ^ ((d + 1) + 1) = (n * a ^ (d + 1)) * a := by
          rw [pow_succ]
          ring
        _ < (b * p ^ (d + 1)) * a :=
          Nat.mul_lt_mul_of_pos_right ih ha
        _ ≤ (b * p ^ (d + 1)) * p :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hap)
        _ = b * p ^ ((d + 1) + 1) := by
          rw [pow_succ]
          ring
/-- Two distinct powers cannot produce the same pivot if the entire
original-index block lies inside one multiplicative separation band. -/
private theorem pivot_no_collision_lt {a p b n s t e f : ℕ}
    (ha : 0 < a) (hap : a < p) (hsep : n * a < b * p)
    (hef : e < f) (hs : b ≤ s * p ^ e) (ht : t * p ^ f ≤ n) :
    s * a ^ e ≠ t * a ^ f := by
  intro heq
  let d := f - e
  have hd : 0 < d := by dsimp [d]; omega
  have hfd : f = e + d := by dsimp [d]; omega
  have hst : s = t * a ^ d := by
    have hh : s * a ^ e = (t * a ^ d) * a ^ e := by
      calc
        s * a ^ e = t * a ^ f := heq
        _ = (t * a ^ d) * a ^ e := by
          rw [hfd, pow_add]
          ring
    exact Nat.mul_right_cancel (pow_pos ha _) hh
  have hm : (s * p ^ e) * p ^ d = (t * p ^ f) * a ^ d := by
    rw [hst, hfd, pow_add]
    ring
  have hslo : b * p ^ d ≤ (s * p ^ e) * p ^ d :=
    Nat.mul_le_mul_right _ hs
  have hthi : (t * p ^ f) * a ^ d ≤ n * a ^ d :=
    Nat.mul_le_mul_right _ ht
  have hde : d - 1 + 1 = d := by omega
  have hpow : n * a ^ d < b * p ^ d := by
    simpa only [hde] using scaledPower_separation ha hap hsep (d - 1)
  omega
/-- Block-separation hypothesis b*p > n*p_j gives an injective
(s,e) ↦ s*p_j^e, even when s itself contains factors p_j. -/
theorem pivot_pair_injective {h : ℕ} (A : Schedule h)
    (j : Fin h) (b n : ℕ)
    (hsep : n * A.rate j < b * A.period)
    {s t e f : ℕ}
    (hs : b ≤ s * A.period ^ e ∧ s * A.period ^ e ≤ n)
    (ht : b ≤ t * A.period ^ f ∧ t * A.period ^ f ≤ n)
    (heq : s * A.rate j ^ e = t * A.rate j ^ f) :
    s = t ∧ e = f := by
  rcases lt_trichotomy e f with hef | hef | hfe
  · exact False.elim
      ((pivot_no_collision_lt (A.rate_pos j) (A.rate_lt j)
        hsep hef hs.1 ht.2) heq)
  · subst f
    exact ⟨Nat.mul_right_cancel (pow_pos (A.rate_pos j) _) heq, rfl⟩
  · exact False.elim
      ((pivot_no_collision_lt (A.rate_pos j) (A.rate_lt j)
        hsep hfe ht.1 hs.2) heq.symm)
/-- Pairs (s,e) supplying the original positions s*p^e in [b,n]. -/
def pivotPairs {h : ℕ} (A : Schedule h)
    (b n d : ℕ) : Set (ℕ × ℕ) :=
  {se | 0 < se.1 ∧ ¬ A.period ∣ se.1 ∧ se.2 ≤ d ∧
    b ≤ se.1 * A.period ^ se.2 ∧ se.1 * A.period ^ se.2 ≤ n}
/-- The pivot set V_j(b,n,d), stated as a set of positive free-output
indices. The relation is an image to expose its coefficient columns. -/
def pivots {h : ℕ} (A : Schedule h) (j : Fin h)
    (b n d : ℕ) : Set ℕ :=
  (fun se : ℕ × ℕ => se.1 * A.rate j ^ se.2) '' pivotPairs A b n d
theorem mem_pivots_iff {h : ℕ} (A : Schedule h)
    (j : Fin h) (b n d r : ℕ) :
    r ∈ pivots A j b n d ↔
      ∃ s e : ℕ, 0 < s ∧ ¬ A.period ∣ s ∧ e ≤ d ∧
        b ≤ s * A.period ^ e ∧ s * A.period ^ e ≤ n ∧
        r = s * A.rate j ^ e := by
  constructor
  · rintro ⟨⟨s, e⟩, ⟨hs, hnot, he, hlo, hhi⟩, rfl⟩
    exact ⟨s, e, hs, hnot, he, hlo, hhi, rfl⟩
  · rintro ⟨s, e, hs, hnot, he, hlo, hhi, rfl⟩
    exact ⟨(s, e), ⟨hs, hnot, he, hlo, hhi⟩, rfl⟩
/-- The triangularity pivot map is injective on the whole block
when the block endpoint ratio separates different powers. -/
theorem pivot_injOn {h : ℕ} (A : Schedule h)
    (j : Fin h) (b n d : ℕ)
    (hsep : n * A.rate j < b * A.period) :
    Set.InjOn
      (fun se : ℕ × ℕ => se.1 * A.rate j ^ se.2)
      (pivotPairs A b n d) := by
  rintro ⟨s, e⟩ ⟨_hs, _hnot, _he, hlo, hhi⟩
    ⟨t, f⟩ ⟨_ht, _hnot', _hf, tlo, thi⟩ heq
  obtain ⟨hst, hef⟩ :=
    pivot_pair_injective A j b n hsep ⟨hlo, hhi⟩ ⟨tlo, thi⟩ heq
  exact Prod.ext hst hef
/-- The separation hypothesis is necessary: with p=5 and a=2,
two distinct block pairs map to the same free-coordinate pivot. -/
example :
    (2 : ℕ) * 2 ^ 0 = 1 * 2 ^ 1 ∧
    ((2, 0) : ℕ × ℕ) ≠ (1, 1) ∧
    2 ≤ (2 : ℕ) * 5 ^ 0 ∧ (2 : ℕ) * 5 ^ 0 ≤ 5 ∧
    2 ≤ (1 : ℕ) * 5 ^ 1 ∧ (1 : ℕ) * 5 ^ 1 ≤ 5 ∧
    ¬ (5 : ℕ) ∣ 2 ∧ ¬ (5 : ℕ) ∣ 1 := by
  decide
end Agafonov.MultiheadSequenceMap

#print axioms Agafonov.MultiheadSequenceMap.bitDecode_encode
#print axioms Agafonov.MultiheadSequenceMap.bitEncode_decode
#print axioms Agafonov.MultiheadSequenceMap.bitDecode_add
#print axioms Agafonov.MultiheadSequenceMap.bitEncode_xorOver
#print axioms Agafonov.MultiheadSequenceMap.freeIndex_block
#print axioms Agafonov.MultiheadSequenceMap.freePosition_block
#print axioms Agafonov.MultiheadSequenceMap.freeIndex_freePosition
#print axioms Agafonov.MultiheadSequenceMap.freePosition_freeIndex
#print axioms Agafonov.MultiheadSequenceMap.freePosition_eq
#print axioms Agafonov.MultiheadSequenceMap.freePosition_strictMono
#print axioms Agafonov.MultiheadSequenceMap.transformSubset_zero
#print axioms Agafonov.MultiheadSequenceMap.transformSubset_copy
#print axioms Agafonov.MultiheadSequenceMap.transformSubset_free
#print axioms Agafonov.MultiheadSequenceMap.F_zero
#print axioms Agafonov.MultiheadSequenceMap.F_free
#print axioms Agafonov.MultiheadSequenceMap.F_copy
#print axioms Agafonov.MultiheadSequenceMap.choiceProduct_pos
#print axioms Agafonov.MultiheadSequenceMap.choiceProduct_not_dvd
#print axioms Agafonov.MultiheadSequenceMap.expansion_coordinate_free
#print axioms Agafonov.MultiheadSequenceMap.transformSubset_expansionSum
#print axioms Agafonov.MultiheadSequenceMap.transformSubset_expansion
#print axioms Agafonov.MultiheadSequenceMap.F_expansion
#print axioms Agafonov.MultiheadSequenceMap.F_expansion_zero
#print axioms Agafonov.MultiheadSequenceMap.rate_valuation
#print axioms Agafonov.MultiheadSequenceMap.choiceProduct_valuation
#print axioms Agafonov.MultiheadSequenceMap.word_valuation
#print axioms Agafonov.MultiheadSequenceMap.pivot_valuation
#print axioms Agafonov.MultiheadSequenceMap.choiceCount_lt
#print axioms Agafonov.MultiheadSequenceMap.offDiagonal_valuation
#print axioms Agafonov.MultiheadSequenceMap.allChoice_product
#print axioms Agafonov.MultiheadSequenceMap.otherWord_valuation
#print axioms Agafonov.MultiheadSequenceMap.pivot_word_unique
#print axioms Agafonov.MultiheadSequenceMap.pivot_pair_injective
#print axioms Agafonov.MultiheadSequenceMap.mem_pivots_iff
#print axioms Agafonov.MultiheadSequenceMap.pivot_injOn
