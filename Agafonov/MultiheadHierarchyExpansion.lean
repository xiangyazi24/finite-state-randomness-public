import Agafonov.MultiheadHierarchyPivots
import Agafonov.MultiheadAffineFiber
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Ordered expansions in the multi-head hierarchy

Theorem 5.1 of *Multi-Head Finite-State Dimension*
(arXiv:2509.22912v2), and the signed K1973-14 hierarchy
decomposition, item 4. A block is ordered by the valuation of
its distinguished free coordinate, with the arithmetic row index
breaking ties. The finite Boolean fiber exposes all nonpivot
source bits as a separately fixed function.
-/

namespace Agafonov.MultiheadHierarchyExpansion
open scoped BigOperators
open Agafonov.MultiheadSequenceMap
open Agafonov.MultiheadHierarchyPivots
open Agafonov.MultiheadAffineFiber
open Agafonov.MultiheadRepairedMachine

/-- A finite block with a direction belonging to the selected set.
The separation condition ensures that distinct eligible rows have
distinct pivots. -/
structure BlockData (h : ℕ) where
  primes : PrimeSchedule h
  selected : Finset (Fin h)
  direction : selected
  b : ℕ
  n : ℕ
  d : ℕ
  b_pos : 1 ≤ b
  b_le_n : b ≤ n
  separated : n * primes.schedule.rate direction.val <
    b * primes.schedule.period

namespace BlockData
variable {h : ℕ} (C : BlockData h)

private abbrev A := C.primes.schedule

/-- The eligible arithmetic row positions, including depth zero. -/
def eligible : Finset ℕ :=
  eligibleBlock C.A.period C.d C.b C.n

/-- Length of the full observed block [b,n]. -/
def length : ℕ := C.n + 1 - C.b

/-- Number of independently varied free coordinates. -/
def rank : ℕ := C.eligible.card

/-- Exponent of the larger prime in an eligible output coordinate. -/
def exponent (m : ℕ) : ℕ := m.factorization C.A.period

/-- Its complementary factor, not divisible by the larger prime. -/
def cofactor (m : ℕ) : ℕ :=
  m / C.A.period ^ C.exponent m

/-- Arithmetic pivot, still a location in the transformed stream. -/
def pivot (m : ℕ) : ℕ :=
  pivotValue C.A C.direction.val m

/-- Valuation of the arithmetic pivot at the selected smaller prime. -/
def valuation (m : ℕ) : ℕ :=
  padicValNat (C.A.rate C.direction.val) (C.pivot m)

/-- Lexicographic row key: valuation first, arithmetic index second. -/
def key (m : ℕ) : Lex (ℕ × ℕ) :=
  toLex (C.valuation m, m)

/-- Finite ordered keys for the eligible rows. -/
def keys : Finset (Lex (ℕ × ℕ)) :=
  C.eligible.image C.key

private theorem key_injective : Function.Injective C.key := by
  intro m m' heq
  have h := congrArg (fun z : Lex (ℕ × ℕ) => (ofLex z).2) heq
  simpa [key] using h

theorem keys_card : C.keys.card = C.rank := by
  unfold keys rank
  exact Finset.card_image_of_injective _ C.key_injective

/-- The increasing bijection between row ordinals and eligible keys. -/
noncomputable def rowIso : Fin C.rank ≃o C.keys :=
  C.keys.orderIsoOfFin C.keys_card

/-- Original arithmetic coordinate of a row in valuation order. -/
noncomputable def rowValue (i : Fin C.rank) : ℕ :=
  (ofLex (C.rowIso i).val).2

private theorem key_row (i : Fin C.rank) :
    C.key (C.rowValue i) = (C.rowIso i).val := by
  have hmem := (C.rowIso i).property
  change (C.rowIso i).val ∈ C.eligible.image C.key at hmem
  obtain ⟨m, _hm, hkey⟩ := Finset.mem_image.mp hmem
  have hval : m = C.rowValue i := by
    have h := congrArg (fun z : Lex (ℕ × ℕ) => (ofLex z).2) hkey
    simpa only [key, rowValue, ofLex_toLex] using h
  simpa only [hval] using hkey

theorem row_mem (i : Fin C.rank) : C.rowValue i ∈ C.eligible := by
  have hmem := (C.rowIso i).property
  change (C.rowIso i).val ∈ C.eligible.image C.key at hmem
  obtain ⟨m, hm, hkey⟩ := Finset.mem_image.mp hmem
  have hval : m = C.rowValue i := by
    have h := congrArg (fun z : Lex (ℕ × ℕ) => (ofLex z).2) hkey
    simpa only [key, rowValue, ofLex_toLex] using h
  exact hval ▸ hm

theorem row_injective : Function.Injective C.rowValue := by
  intro i k heq
  have hkeys : C.rowIso i = C.rowIso k := Subtype.ext <|
    (C.key_row i).symm.trans
      ((congrArg C.key heq).trans (C.key_row k))
  exact C.rowIso.injective hkeys

theorem row_surjective (m : ℕ) (hm : m ∈ C.eligible) :
    ∃ i : Fin C.rank, C.rowValue i = m := by
  have hk : C.key m ∈ C.keys :=
    Finset.mem_image.mpr ⟨m, hm, rfl⟩
  obtain ⟨i, hi⟩ := C.rowIso.surjective ⟨C.key m, hk⟩
  refine ⟨i, ?_⟩
  have hv := congrArg (fun z : Lex (ℕ × ℕ) => (ofLex z).2)
    (congrArg Subtype.val hi)
  simpa only [key, rowValue, ofLex_toLex] using hv

/-- An earlier pivot valuation forces an earlier row ordinal.
The arithmetic index is the deterministic tie breaker. -/
theorem ordinal_lt_of_valuation_lt (k i : Fin C.rank)
    (hv : C.valuation (C.rowValue k) <
      C.valuation (C.rowValue i)) : k < i := by
  have hk : C.key (C.rowValue k) < C.key (C.rowValue i) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl hv)
  have hord : C.rowIso k < C.rowIso i := by
    change (C.rowIso k).val < (C.rowIso i).val
    rw [← C.key_row k, ← C.key_row i]
    exact hk
  exact C.rowIso.lt_iff_lt.mp hord

/-- Equal pivot valuations are ordered by the original row
coordinate. This removes arbitrary choices when valuations tie. -/
theorem ordinal_lt_of_tie (k i : Fin C.rank)
    (hv : C.valuation (C.rowValue k) =
      C.valuation (C.rowValue i))
    (hm : C.rowValue k < C.rowValue i) : k < i := by
  have hk : C.key (C.rowValue k) < C.key (C.rowValue i) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hv, hm⟩)
  have hord : C.rowIso k < C.rowIso i := by
    change (C.rowIso k).val < (C.rowIso i).val
    rw [← C.key_row k, ← C.key_row i]
    exact hk
  exact C.rowIso.lt_iff_lt.mp hord

theorem row_bounds (i : Fin C.rank) :
    C.b ≤ C.rowValue i ∧ C.rowValue i ≤ C.n := by
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp (C.row_mem i)).1

theorem rank_le_length : C.rank ≤ C.length := by
  have hs : C.eligible ⊆ Finset.Icc C.b C.n := by
    intro m hm
    exact (Finset.mem_filter.mp hm).1
  have hc := Finset.card_le_card hs
  simpa only [rank, length, Nat.card_Icc] using hc

/-- The output offset of an eligible row within the full block. -/
noncomputable def rowOffset (i : Fin C.rank) : Fin C.length :=
  ⟨C.rowValue i - C.b, by
    have hb := C.row_bounds i
    dsimp only [length]
    omega⟩

theorem rowOffset_injective : Function.Injective C.rowOffset := by
  intro i k heq
  have hval := congrArg Fin.val heq
  have hboundI := C.row_bounds i
  have hboundK := C.row_bounds k
  apply C.row_injective
  change C.rowValue i - C.b = C.rowValue k - C.b at hval
  omega

theorem rowOffset_value (i : Fin C.rank) :
    C.b + (C.rowOffset i).val = C.rowValue i := by
  have hb := (C.row_bounds i).1
  change C.b + (C.rowValue i - C.b) = C.rowValue i
  omega

/-- Canonical prime-power decomposition and its corresponding pivot.
Eligibility bounds its exponent by d. -/
theorem representation (m : ℕ) (hm : m ∈ C.eligible) :
    0 < C.cofactor m ∧ ¬ C.A.period ∣ C.cofactor m ∧
      m = C.cofactor m * C.A.period ^ C.exponent m ∧
      C.exponent m ≤ C.d ∧
      C.pivot m = C.cofactor m * C.A.rate C.direction.val ^ C.exponent m := by
  have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hmpos : 0 < m := by have := C.b_pos; omega
  let e := C.exponent m
  have hediv : C.A.period ^ e ∣ m := by
    apply (Nat.Prime.pow_dvd_iff_le_factorization
      C.primes.period_prime (Nat.ne_of_gt hmpos)).2
    exact le_rfl
  have hepos : 0 < C.A.period ^ e := pow_pos C.A.period_pos _
  have hrep : m = C.cofactor m * C.A.period ^ e := by
    change m = (m / C.A.period ^ e) * C.A.period ^ e
    exact (Nat.div_mul_cancel hediv).symm
  have hspos : 0 < C.cofactor m := by
    change 0 < m / C.A.period ^ e
    exact Nat.div_pos (Nat.le_of_dvd hmpos hediv) hepos
  have hnot : ¬ C.A.period ∣ C.cofactor m := by
    rintro ⟨v, hv⟩
    have hmore : C.A.period ^ (e + 1) ∣ m := by
      refine ⟨v, ?_⟩
      calc
        m = C.cofactor m * C.A.period ^ e := hrep
        _ = (C.A.period * v) * C.A.period ^ e := by rw [hv]
        _ = C.A.period ^ (e + 1) * v := by rw [pow_succ]; ring
    have hval := (Nat.Prime.pow_dvd_iff_le_factorization
      C.primes.period_prime (Nat.ne_of_gt hmpos)).1 hmore
    change e + 1 ≤ e at hval
    omega
  have heBound :
      C.exponent m ≤ C.d :=
    ((memEligibleBlock_iff_factorization C.A.period C.d C.b C.n m
      C.primes.period_prime C.b_pos).mp hm).2
  refine ⟨hspos, hnot, hrep, heBound, ?_⟩
  rfl

/-- A pivot is positive and a nonmultiple of the larger prime. -/
theorem pivot_free (i : Fin C.rank) :
    0 < C.pivot (C.rowValue i) ∧
      ¬ C.A.period ∣ C.pivot (C.rowValue i) := by
  obtain ⟨hs, hn, _hr, _he, hpivot⟩ :=
    C.representation (C.rowValue i) (C.row_mem i)
  rw [hpivot]
  have hrate : ¬ C.A.period ∣ C.A.rate C.direction.val :=
    Nat.not_dvd_of_pos_of_lt
      (C.A.rate_pos C.direction.val) (C.A.rate_lt C.direction.val)
  have hratepow : ¬ C.A.period ∣
      C.A.rate C.direction.val ^ C.exponent (C.rowValue i) := by
    intro hbad
    exact hrate (C.primes.period_prime.dvd_of_dvd_pow hbad)
  exact ⟨Nat.mul_pos hs
    (pow_pos (C.A.rate_pos C.direction.val) _),
      C.primes.period_prime.not_dvd_mul hn hratepow⟩

/-- Input-stream index of a pivot, as opposed to its arithmetic coordinate. -/
noncomputable def pivotIndex (i : Fin C.rank) : ℕ :=
  freeIndex C.A.period (C.pivot (C.rowValue i))

private theorem freeIndex_inj {p a b : ℕ} (hp : 2 ≤ p)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (heq : freeIndex p a = freeIndex p b) : a = b := by
  have hra : a % p ≠ 0 := by
    intro hz
    exact ha (Nat.dvd_of_mod_eq_zero hz)
  have hrb : b % p ≠ 0 := by
    intro hz
    exact hb (Nat.dvd_of_mod_eq_zero hz)
  have h := congrArg (freePosition p) heq
  rw [freePosition_freeIndex p a hp hra,
    freePosition_freeIndex p b hp hrb] at h
  exact h

theorem pivotIndex_injective : Function.Injective C.pivotIndex := by
  intro i k h
  have hpi := C.pivot_free i
  have hpk := C.pivot_free k
  have hval :
      C.pivot (C.rowValue i) = C.pivot (C.rowValue k) :=
    freeIndex_inj C.primes.period_prime.two_le hpi.2 hpk.2 h
  have hinj := pivotInjectiveOn C.A C.primes.period_prime
    C.direction.val C.b C.n C.d C.b_pos C.separated
  exact C.row_injective (hinj (C.row_mem i) (C.row_mem k) hval)

/-- The hidden source-coordinate set is exactly the committed
pivot finset, reindexed by the positive-nonmultiple enumeration. -/
theorem pivotIndex_iff_finset (k : ℕ) :
    (∃ i : Fin C.rank, C.pivotIndex i = k) ↔
      ∃ r ∈ pivotFinset C.A C.direction.val C.b C.n C.d,
        freeIndex C.A.period r = k := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨C.pivot (C.rowValue i), ?_, rfl⟩
    exact Finset.mem_image.mpr
      ⟨C.rowValue i, C.row_mem i, rfl⟩
  · rintro ⟨r, hr, hrk⟩
    obtain ⟨m, hm, hmr⟩ := Finset.mem_image.mp hr
    obtain ⟨i, hi⟩ := C.row_surjective m hm
    refine ⟨i, ?_⟩
    change freeIndex C.A.period (C.pivot (C.rowValue i)) = k
    rw [hi]
    change freeIndex C.A.period (pivotValue C.A C.direction.val m) = k
    rw [hmr]
    exact hrk

/-- Fill just the pivot source coordinates with the varying M bits.
Every other source bit remains equal to the revealed function. -/
noncomputable def source (u : ℕ → Bool) (bits : Fin C.rank → Bool)
    (k : ℕ) : Bool :=
  if hk : ∃ i : Fin C.rank, C.pivotIndex i = k then
    bits (Classical.choose hk)
  else u k

theorem source_pivot (u : ℕ → Bool) (bits : Fin C.rank → Bool)
    (i : Fin C.rank) :
    C.source u bits (C.pivotIndex i) = bits i := by
  classical
  unfold source
  split_ifs with hk
  · have heq := C.pivotIndex_injective (Classical.choose_spec hk)
    rw [heq]
  · exact False.elim (hk ⟨i, rfl⟩)

theorem source_revealed (u : ℕ → Bool) (bits : Fin C.rank → Bool)
    (k : ℕ) (hk : ∀ i : Fin C.rank, C.pivotIndex i ≠ k) :
    C.source u bits k = u k := by
  classical
  unfold source
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact False.elim (hk i hi)
  · rfl

/-- All source indices outside the enumerated pivot set retain their
revealed values, independently of the M free assignments. -/
theorem source_revealed_finset (u : ℕ → Bool)
    (bits : Fin C.rank → Bool) (k : ℕ)
    (hk : ¬ ∃ r ∈ pivotFinset C.A C.direction.val C.b C.n C.d,
      freeIndex C.A.period r = k) :
    C.source u bits k = u k := by
  apply C.source_revealed u bits k
  intro i hi
  exact hk ((C.pivotIndex_iff_finset k).mp ⟨i, hi⟩)

/-- Two assignments inducing the same full source stream agree on all
hidden bits, even before applying the sequence transform. -/
theorem source_injective (u : ℕ → Bool) :
    Function.Injective (C.source u) := by
  intro x y h
  funext i
  have heq := congrArg (fun R : ℕ → Bool => R (C.pivotIndex i)) h
  rw [C.source_pivot u x i, C.source_pivot u y i] at heq
  exact heq

private theorem source_agree (u : ℕ → Bool)
    (x y : Fin C.rank → Bool) (k : ℕ)
    (h : ∀ i : Fin C.rank, C.pivotIndex i = k → x i = y i) :
    C.source u x k = C.source u y k := by
  classical
  unfold source
  split_ifs with hk
  · exact h (Classical.choose hk) (Classical.choose_spec hk)
  · rfl

/-- An off-diagonal word can only meet a pivot of smaller valuation,
and therefore of smaller ordinal in the lexicographic ordering. -/
theorem offDiagonal_before (i : Fin C.rank)
    (w : Fin (C.exponent (C.rowValue i)) → C.selected)
    (hw : w ≠ (fun _ => C.direction))
    (k : Fin C.rank)
    (hk : C.pivotIndex k =
      freeIndex C.A.period
        (C.cofactor (C.rowValue i) *
          choiceProduct C.A C.selected w)) : k < i := by
  obtain ⟨hs, hn, _hrep, _hbound, hpivot⟩ :=
    C.representation (C.rowValue i) (C.row_mem i)
  have hleaf := expansion_coordinate_free C.A C.selected
    C.primes.period_prime (C.cofactor (C.rowValue i)) hs hn w
  have hcoord :
      C.cofactor (C.rowValue i) *
        choiceProduct C.A C.selected w =
          C.pivot (C.rowValue k) :=
    freeIndex_inj C.primes.period_prime.two_le hleaf.2
      (C.pivot_free k).2 hk.symm
  have hval := otherWord_valuation C.primes C.selected
    C.direction (C.cofactor (C.rowValue i))
    (C.exponent (C.rowValue i)) hs w hw
  rw [allChoice_product C.primes C.selected C.direction
    (C.exponent (C.rowValue i))] at hval
  have hstrict :
      C.valuation (C.rowValue k) <
        C.valuation (C.rowValue i) := by
    change padicValNat (C.A.rate C.direction.val)
        (C.pivot (C.rowValue k)) <
      padicValNat (C.A.rate C.direction.val)
        (C.pivot (C.rowValue i))
    rw [← hcoord, hpivot]
    exact hval
  exact C.ordinal_lt_of_valuation_lt k i hstrict

private theorem source_agree_offDiagonal (u : ℕ → Bool)
    (x y : Fin C.rank → Bool) (i : Fin C.rank)
    (hxy : ∀ k : Fin C.rank, k < i → x k = y k)
    (w : Fin (C.exponent (C.rowValue i)) → C.selected)
    (hw : w ≠ (fun _ => C.direction)) :
    C.source u x
      (freeIndex C.A.period
        (C.cofactor (C.rowValue i) * choiceProduct C.A C.selected w)) =
    C.source u y
      (freeIndex C.A.period
        (C.cofactor (C.rowValue i) * choiceProduct C.A C.selected w)) := by
  apply C.source_agree u x y
  intro k hk
  exact hxy k (C.offDiagonal_before i w hw k hk)

/-- The parity contributed by all ordered words except the unique
all-direction word. Duplicate non-diagonal words may cancel in ZMod 2. -/
noncomputable def correction (u : ℕ → Bool)
    (bits : Fin C.rank → Bool) (i : Fin C.rank) : Bool :=
  bitDecode
    (∑ w ∈
      (Finset.univ :
        Finset (Fin (C.exponent (C.rowValue i)) → C.selected)).erase
          (fun _ => C.direction),
      bitEncode (C.source u bits
        (freeIndex C.A.period
          (C.cofactor (C.rowValue i) *
            choiceProduct C.A C.selected w))))

theorem correction_prefix (u : ℕ → Bool) (i : Fin C.rank)
    (x y : Fin C.rank → Bool)
    (hxy : ∀ k : Fin C.rank, k < i → x k = y k) :
    C.correction u x i = C.correction u y i := by
  unfold correction
  apply congrArg bitDecode
  apply Finset.sum_congr rfl
  intro w hw
  have hne : w ≠ (fun _ => C.direction) :=
    (Finset.mem_erase.mp hw).1
  exact congrArg bitEncode
    (C.source_agree_offDiagonal u x y i hxy w hne)

/-- The entire block output in the natural output-position order. -/
noncomputable def blockOutput (u : ℕ → Bool)
    (bits : Fin C.rank → Bool) (t : Fin C.length) : Bool :=
  F C.A C.selected (C.source u bits) (C.b + t.val)

/-- On an eligible row, the expansion has coefficient one at its
own pivot bit; all remaining terms form the correction. -/
theorem blockOutput_row (u : ℕ → Bool)
    (bits : Fin C.rank → Bool) (i : Fin C.rank) :
    C.blockOutput u bits (C.rowOffset i) =
      Bool.xor (bits i) (C.correction u bits i) := by
  let m := C.rowValue i
  let s := C.cofactor m
  let e := C.exponent m
  obtain ⟨hs, hn, hrep, _he, hpivot⟩ :=
    C.representation m (C.row_mem i)
  change F C.A C.selected (C.source u bits)
      (C.b + (C.rowOffset i).val) =
    Bool.xor (bits i) (C.correction u bits i)
  rw [C.rowOffset_value i]
  change F C.A C.selected (C.source u bits) m =
    Bool.xor (bits i) (C.correction u bits i)
  rw [hrep]
  have hF := F_expansion C.A C.selected
    C.primes.period_prime (C.source u bits) s e hs hn
  rw [hF]
  let f : (Fin e → C.selected) → ZMod 2 :=
    fun w => bitEncode
      (C.source u bits
        (freeIndex C.A.period (s * choiceProduct C.A C.selected w)))
  change bitDecode (∑ w : Fin e → C.selected, f w) =
    Bool.xor (bits i)
      (bitDecode
        (∑ w ∈
          (Finset.univ : Finset (Fin e → C.selected)).erase
            (fun _ => C.direction), f w))
  have hsplit :
      (∑ w : Fin e → C.selected, f w) =
        f (fun _ => C.direction) +
          ∑ w ∈
            (Finset.univ : Finset (Fin e → C.selected)).erase
              (fun _ => C.direction), f w :=
    (Finset.add_sum_erase
      (Finset.univ : Finset (Fin e → C.selected)) f
        (Finset.mem_univ (fun _ => C.direction))).symm
  have hpiv : f (fun _ => C.direction) = bitEncode (bits i) := by
    dsimp [f]
    rw [allChoice_product C.primes C.selected C.direction e]
    rw [← hpivot]
    exact congrArg bitEncode (C.source_pivot u bits i)
  rw [hsplit, bitDecode_add, hpiv, bitDecode_encode]

/-- Family of genuine triangular Boolean fibers, indexed by arbitrary
revealed source data. -/
noncomputable def triangular (u : ℕ → Bool) :
    TriangularBlock C.rank C.length where
  output := C.blockOutput u
  row := C.rowOffset
  row_injective := C.rowOffset_injective
  lower := fun i x => C.correction u x i
  lower_prefix := C.correction_prefix u
  output_row := C.blockOutput_row u

/-- If the row's larger-prime exponent is zero, its output is
directly the varied free source bit, with no correction term. -/
theorem blockOutput_depth_zero (u : ℕ → Bool)
    (bits : Fin C.rank → Bool) (i : Fin C.rank)
    (he : C.exponent (C.rowValue i) = 0) :
    C.blockOutput u bits (C.rowOffset i) = bits i := by
  obtain ⟨_hs, hn, hm, _hed, hpiv⟩ :=
    C.representation (C.rowValue i) (C.row_mem i)
  have hm' : C.rowValue i = C.cofactor (C.rowValue i) := by
    change C.rowValue i =
      C.cofactor (C.rowValue i) *
        C.A.period ^ C.exponent (C.rowValue i) at hm
    rw [he] at hm
    simpa only [pow_zero, mul_one] using hm
  have hpiv' : C.pivot (C.rowValue i) =
      C.cofactor (C.rowValue i) := by
    change C.pivot (C.rowValue i) =
      C.cofactor (C.rowValue i) *
        C.A.rate C.direction.val ^ C.exponent (C.rowValue i) at hpiv
    rw [he] at hpiv
    simpa only [pow_zero, mul_one] using hpiv
  change F C.A C.selected (C.source u bits)
      (C.b + (C.rowOffset i).val) = bits i
  rw [C.rowOffset_value i, hm']
  rw [F_expansion_zero C.A C.selected
    (C.source u bits) (C.cofactor (C.rowValue i)) hn]
  rw [← hpiv']
  exact C.source_pivot u bits i

/-- The distinguished pivot source index is represented by exactly
the constant word selecting the chosen prime at every step. -/
theorem pivot_word_unique (i : Fin C.rank)
    (w : Fin (C.exponent (C.rowValue i)) → C.selected)
    (heq : freeIndex C.A.period
      (C.cofactor (C.rowValue i) *
        choiceProduct C.A C.selected w) = C.pivotIndex i) :
    w = fun _ => C.direction := by
  obtain ⟨hs, hn, _hrep, _hed, hpiv⟩ :=
    C.representation (C.rowValue i) (C.row_mem i)
  have hleaf := expansion_coordinate_free C.A C.selected
    C.primes.period_prime (C.cofactor (C.rowValue i)) hs hn w
  have hcoord :
      C.cofactor (C.rowValue i) *
        choiceProduct C.A C.selected w =
          C.pivot (C.rowValue i) :=
    freeIndex_inj C.primes.period_prime.two_le
      hleaf.2 (C.pivot_free i).2 heq
  apply MultiheadSequenceMap.pivot_word_unique C.primes
    C.selected C.direction (C.cofactor (C.rowValue i))
      (C.exponent (C.rowValue i)) hs w
  rw [← hpiv]
  exact hcoord

/-- Different assignments of the M hidden source bits yield
different full L-bit output blocks, for every fixed revealed function. -/
theorem block_injective (u : ℕ → Bool) :
    Function.Injective (C.blockOutput u) :=
  (C.triangular u).injective

/-- There are exactly 2^M distinct possible blocks conditional
on any fixed revealed source data. -/
theorem block_image_card (u : ℕ → Bool) :
    ((Finset.univ : Finset (Fin C.rank → Bool)).image
      (C.blockOutput u)).card = 2 ^ C.rank := by
  classical
  rw [Finset.card_image_of_injective _ (C.block_injective u)]
  exact TriangularBlock.card_domain C.rank

/-- An individual full L-bit block has at most one hidden assignment
in its conditional fiber. -/
theorem block_atom_card_le_one (u : ℕ → Bool)
    (w : Fin C.length → Bool) :
    ((Finset.univ : Finset (Fin C.rank → Bool)).filter
      (fun x => C.blockOutput u x = w)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply C.block_injective u
  exact (Finset.mem_filter.mp hx).2.trans
    (Finset.mem_filter.mp hy).2.symm

/-- The finite fair-coin conditional atom bound 2^(-M).
The denominator counts the 2^M equally likely free assignments. -/
theorem block_atom_fraction_le (u : ℕ → Bool)
    (w : Fin C.length → Bool) :
    (((Finset.univ : Finset (Fin C.rank → Bool)).filter
        (fun x => C.blockOutput u x = w)).card : ℝ) /
      (2 : ℝ) ^ C.rank ≤ 1 / (2 : ℝ) ^ C.rank := by
  have hc : (((Finset.univ : Finset (Fin C.rank → Bool)).filter
        (fun x => C.blockOutput u x = w)).card : ℝ) ≤ 1 := by
    exact_mod_cast C.block_atom_card_le_one u w
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- Reuse of the committed triangular weighted-sum estimate:
any nonnegative fair-capital weight summed over the image
of the hidden assignments is bounded by the full 2^L total. -/
theorem block_weighted_sum_le (u : ℕ → Bool)
    (g : (Fin C.length → Bool) → ℝ)
    (hg : ∀ w, 0 ≤ g w)
    (hsum : (∑ w : Fin C.length → Bool, g w) =
      (2 : ℝ) ^ C.length) :
    (∑ x : Fin C.rank → Bool, g (C.blockOutput u x)) ≤
      (2 : ℝ) ^ C.length :=
  (C.triangular u).weighted_sum_le g hg hsum

/-- The same finite weighted inequality is uniform in any family
of revealed data. This is the conditional counting interface for
the subsequent betting module. -/
theorem block_conditional_weighted_sum_le {U : Type*}
    (revealed : U → ℕ → Bool)
    (g : U → (Fin C.length → Bool) → ℝ)
    (hg : ∀ u w, 0 ≤ g u w)
    (hsum : ∀ u, (∑ w : Fin C.length → Bool, g u w) =
      (2 : ℝ) ^ C.length) (u : U) :
    (∑ x : Fin C.rank → Bool,
      g u (C.blockOutput (revealed u) x)) ≤ (2 : ℝ) ^ C.length :=
  conditional_weighted_sum_le
    (fun u => C.triangular (revealed u)) g hg hsum u

end BlockData
end Agafonov.MultiheadHierarchyExpansion

#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.keys_card
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.row_mem
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.row_injective
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.row_surjective
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.ordinal_lt_of_valuation_lt
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.ordinal_lt_of_tie
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.row_bounds
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.rank_le_length
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.rowOffset_injective
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.rowOffset_value
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.representation
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.pivot_free
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.pivotIndex_injective
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.pivotIndex_iff_finset
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.source_pivot
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.source_revealed
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.source_revealed_finset
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.source_injective
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.offDiagonal_before
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.correction_prefix
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.blockOutput_row
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.blockOutput_depth_zero
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.pivot_word_unique
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.block_injective
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.block_image_card
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.block_atom_card_le_one
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.block_atom_fraction_le
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.block_weighted_sum_le
#print axioms Agafonov.MultiheadHierarchyExpansion.BlockData.block_conditional_weighted_sum_le
