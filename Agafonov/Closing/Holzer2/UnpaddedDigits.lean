module
public import Agafonov.Holzer.HeadDigitPrograms
public import Agafonov.Holzer.UnaryMacros
@[expose] public section

/-!
# Radix digits for Monien's unpadding simulation

A physical head on a word of length `n > 0` stores one base-`n` digit at
coordinates `0, …, n - 1`. Two moves to the right expose the maximal digit
at the right endmarker. Monien (1980), Lemma 3, uses these digits to store
the positions of heads on a longer virtual word.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- All digits occupy the base-`n` range. -/
def UnpaddedBound {K d : ℕ} (n : ℕ) (D : HeadReg K d) (c : Fin K → ℕ) : Prop :=
  ∀ j, c (D j) < n

/-- Heads outside the digit register preserve their positions. -/
def UnpaddedFrame {K d : ℕ} (D : HeadReg K d) (c q : Fin K → ℕ) : Prop :=
  ∀ j, j ∉ headRegHeads D → q j = c j

def unpaddedDigits {K d : ℕ} (n : ℕ) (hn : 0 < n)
    (D : HeadReg K d) (c : Fin K → ℕ) : Fin d → Fin n :=
  fun j => ⟨c (D j) % n, Nat.mod_lt _ hn⟩

/-- The positional value of a base-`n` physical digit register. -/
def unpaddedValue {K d : ℕ} (n : ℕ) (hn : 0 < n)
    (D : HeadReg K d) (c : Fin K → ℕ) : ℕ :=
  headRadixValue n (unpaddedDigits n hn D c)

/-- A base-`n` register with `d` digits represents values below `n ^ d`. -/
theorem unpaddedValue_bound {K d n : ℕ} (hn : 0 < n) (D : HeadReg K d)
    (c : Fin K → ℕ) : unpaddedValue n hn D c < n ^ d :=
  headRadixValue_bound hn _

/-- A bounded register is zero exactly when every digit is at the left marker. -/
theorem unpaddedValue_zero_iff {K d n : ℕ} (hn : 0 < n) (D : HeadReg K d)
    (c : Fin K → ℕ) (hc : UnpaddedBound n D c) :
    unpaddedValue n hn D c = 0 ↔ ∀ j, c (D j) = 0 := by
  rw [unpaddedValue, headRadixValue_zero_iff hn]
  constructor
  · intro h j
    have he := h j
    change c (D j) % n = 0 at he
    rwa [Nat.mod_eq_of_lt (hc j)] at he
  · intro h j
    change c (D j) % n = 0
    rw [Nat.mod_eq_of_lt (hc j), h j]

/-- A bounded register is maximal exactly when every digit equals `n - 1`. -/
theorem unpaddedValue_full_iff {K d n : ℕ} (hn : 0 < n) (D : HeadReg K d)
    (c : Fin K → ℕ) (hc : UnpaddedBound n D c) :
    unpaddedValue n hn D c + 1 = n ^ d ↔ ∀ j, c (D j) + 1 = n := by
  rw [unpaddedValue, headRadixValue_full_iff hn]
  constructor
  · intro h j
    have he := h j
    change c (D j) % n + 1 = n at he
    rwa [Nat.mod_eq_of_lt (hc j)] at he
  · intro h j
    change c (D j) % n + 1 = n
    rw [Nat.mod_eq_of_lt (hc j)]
    exact h j

private def unpaddedDigitOrient (up : Bool) (n x : ℕ) : ℕ :=
  if up then x else n - 1 - x

private def unpaddedOrientedValue {K d : ℕ} (up : Bool) (n : ℕ) (hn : 0 < n)
    (D : HeadReg K d) (c : Fin K → ℕ) : ℕ :=
  headRadixValue n (fun j => headRadixOrient up (unpaddedDigits n hn D c j))

private theorem unpaddedDigitOrient_eq {K d n : ℕ} (up : Bool) (hn : 0 < n)
    (D : HeadReg K d) {c : Fin K → ℕ} (hc : UnpaddedBound n D c) (j : Fin d) :
    (headRadixOrient up (unpaddedDigits n hn D c j)).val =
      unpaddedDigitOrient up n (c (D j)) := by
  cases up <;> simp [headRadixOrient, unpaddedDigitOrient, unpaddedDigits, Nat.mod_eq_of_lt (hc j)]

private theorem unpaddedOriented_cons {K d n : ℕ} (up : Bool) (hn : 0 < n)
    (D : HeadReg K (d + 1)) {c : Fin K → ℕ} (hc : UnpaddedBound n D c) :
    unpaddedOrientedValue up n hn D c =
      unpaddedDigitOrient up n (c (D 0)) + n * unpaddedOrientedValue up n hn (headRegTail D) c := by
  calc
    _ = (headRadixOrient up (unpaddedDigits n hn D c 0)).val +
        n * unpaddedOrientedValue up n hn (headRegTail D) c :=
      headRadixValue_cons n _
    _ = _ := by rw [unpaddedDigitOrient_eq up hn D hc 0]

private theorem unpaddedTail_ne {K d : ℕ} (D : HeadReg K (d + 1)) (j : Fin d) :
    D j.succ ≠ D 0 := by
  intro he
  have h := congrArg Fin.val (D.injective he)
  simp only [Fin.val_succ, Fin.val_zero] at h
  omega

private theorem unpaddedTail_frame {K d n : ℕ} (up : Bool) (hn : 0 < n)
    (D : HeadReg K (d + 1)) {c q : Fin K → ℕ}
    (hf : ∀ j, j ≠ D 0 → q j = c j) :
    unpaddedOrientedValue up n hn (headRegTail D) q =
      unpaddedOrientedValue up n hn (headRegTail D) c := by
  unfold unpaddedOrientedValue unpaddedDigits
  apply congrArg (headRadixValue n (d := d))
  funext j
  apply congrArg (headRadixOrient up)
  apply Fin.ext
  change q (D j.succ) % n = c (D j.succ) % n
  rw [hf _ (unpaddedTail_ne D j)]

def unpaddedDigitMax {K : ℕ} (i : Fin K) : HeadProg K Bool :=
  headSeq (incN i 2) <| headBind (.read i) fun a =>
    headSeq (moveLeftSteps i 2) (.ret (decide (a = .rightEnd)))

private theorem ct_unpaddedDigitMax {K : ℕ} {w : List Bool} (i : Fin K)
    (c : Fin K → ℕ) (hc : c i < w.length) :
    CTr w (unpaddedDigitMax i) c (fun f q => q = c ∧ (f = true ↔ c i + 1 = w.length)) := by
  unfold unpaddedDigitMax
  refine ct_seq (ct_incN i 2 c (by omega)) ?_
  rintro v _ ⟨hvi, hvf⟩
  refine ct_bind (ct_read i v) ?_
  rintro a v' _ ⟨hv', _, hr⟩
  subst v'
  refine ct_seq (ct_decN i 2 v (by omega)) ?_
  rintro q _ ⟨hqi, hqf⟩
  refine ct_ret ⟨funext ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      omega
    · rw [hqf j hj, hvf j hj]
  · rw [decide_eq_true_iff, hr]
    omega

def unpaddedDigitEnd {K : ℕ} (up : Bool) (i : Fin K) : HeadProg K Bool :=
  if up then unpaddedDigitMax i else isLeftH i

private theorem unpaddedDigitEnd_det {K : ℕ} (up : Bool) (i : Fin K) :
    HeadDet (unpaddedDigitEnd up i) := by
  cases up with
  | false => exact isLeftH_det i
  | true =>
    exact headSeq_det (incN_det i 2) (HeadDet.bind (HeadDet.read i)
      (fun _ => headSeq_det (decN_det i 2) (HeadDet.ret _)))

private theorem ct_unpaddedDigitEnd {K : ℕ} {w : List Bool} (up : Bool) (i : Fin K)
    (c : Fin K → ℕ) (hc : c i < w.length) :
    CTr w (unpaddedDigitEnd up i) c
      (fun f q => q = c ∧ (f = true ↔ unpaddedDigitOrient up w.length (c i) + 1 = w.length)) := by
  cases up with
  | true => exact ct_unpaddedDigitMax i c hc
  | false =>
    change CTr w (isLeftH i) c _
    refine ct_bind (ct_read i c) ?_
    rintro a v _ ⟨hv, hl, _⟩
    subst v
    refine ct_ret ⟨rfl, ?_⟩
    rw [decide_eq_true_iff, hl]
    change c i = 0 ↔ w.length - 1 - c i + 1 = w.length
    omega

def unpaddedDigitReset {K : ℕ} (up : Bool) (i : Fin K) : HeadProg K Unit :=
  if up then clrH i else headSeq (fillH i) (moveLeftSteps i 2)

private theorem unpaddedDigitReset_det {K : ℕ} (up : Bool) (i : Fin K) :
    HeadDet (unpaddedDigitReset up i) := by
  cases up with
  | false => exact headSeq_det (fillH_det i) (decN_det i 2)
  | true => exact clrH_det i

private theorem ct_unpaddedDigitReset {K : ℕ} {w : List Bool} (hn : 0 < w.length)
    (up : Bool) (i : Fin K) (c : Fin K → ℕ) (hcap : ∀ j, c j ≤ w.length + 1) :
    CTr w (unpaddedDigitReset up i) c
      (fun _ q => q i < w.length ∧ unpaddedDigitOrient up w.length (q i) = 0 ∧
        ∀ j, j ≠ i → q j = c j) := by
  cases up with
  | true =>
    refine ct_weaken (ct_clr i c) ?_
    rintro _ q ⟨hq, hf⟩
    exact ⟨by rwa [hq], hq, hf⟩
  | false =>
    change CTr w (headSeq (fillH i) (moveLeftSteps i 2)) c _
    refine ct_seq (ct_fill i c hcap) ?_
    rintro v _ ⟨hv, hvf⟩
    refine ct_weaken (ct_decN i 2 v (by omega)) ?_
    rintro _ q ⟨hq, hqf⟩
    refine ⟨by omega, ?_, fun j hj => (hqf j hj).trans (hvf j hj)⟩
    change w.length - 1 - q i = 0
    omega

def unpaddedDigitMove {K : ℕ} (up : Bool) (i : Fin K) : HeadProg K Unit :=
  mvH i (if up then .right else .left)

private theorem ct_unpaddedDigitMove {K : ℕ} {w : List Bool} (up : Bool) (i : Fin K)
    (c : Fin K → ℕ) (hc : c i < w.length)
    (he : unpaddedDigitOrient up w.length (c i) + 1 ≠ w.length) :
    CTr w (unpaddedDigitMove up i) c
      (fun _ q => q i < w.length ∧
        unpaddedDigitOrient up w.length (q i) = unpaddedDigitOrient up w.length (c i) + 1 ∧
        ∀ j, j ≠ i → q j = c j) := by
  cases up with
  | true =>
    change c i + 1 ≠ w.length at he
    refine ct_weaken (ct_inc' i c (by omega)) ?_
    rintro _ q ⟨hq, hf⟩
    exact ⟨by omega, hq, hf⟩
  | false =>
    change w.length - 1 - c i + 1 ≠ w.length at he
    refine ct_weaken (ct_dec' i c (by omega)) ?_
    rintro _ q ⟨hq, hf⟩
    refine ⟨by omega, ?_, hf⟩
    change w.length - 1 - q i = w.length - 1 - c i + 1
    omega

/-- Increment in the chosen orientation. The result flags carry or borrow past
the last digit. -/
def unpaddedCarry {K : ℕ} (up : Bool) : (d : ℕ) → HeadReg K d → HeadProg K Bool
  | 0, _ => .ret true
  | d + 1, D => headBind (unpaddedDigitEnd up (D 0)) fun f =>
      if f then
        headSeq (unpaddedDigitReset up (D 0)) (unpaddedCarry up d (headRegTail D))
      else
        headSeq (unpaddedDigitMove up (D 0)) (.ret false)

/-- The digit update uses deterministic finite control. -/
theorem unpaddedCarry_det {K : ℕ} (up : Bool) (d : ℕ) (D : HeadReg K d) :
    HeadDet (unpaddedCarry up d D) := by
  induction d with
  | zero => exact HeadDet.ret true
  | succ d ih =>
    rw [unpaddedCarry]
    refine HeadDet.bind (unpaddedDigitEnd_det up (D 0)) ?_
    intro f
    split
    · exact headSeq_det (unpaddedDigitReset_det up (D 0)) (ih (headRegTail D))
    · exact headSeq_det (det_mvH _ _) (HeadDet.ret false)

private theorem unpaddedBound_cons {K d n : ℕ} (D : HeadReg K (d + 1)) {c : Fin K → ℕ}
    (hl : c (D 0) < n) (ht : UnpaddedBound n (headRegTail D) c) : UnpaddedBound n D c := by
  intro j
  exact Fin.cases hl ht j

private theorem unpaddedBalance_lift {n U x y a : ℕ} (f : Bool)
    (ha : a + 1 = n) (h : y + (if f then U else 0) = x + 1) :
    n * y + (if f then n * U else 0) = a + n * x + 1 := by
  have he := congrArg (fun z : ℕ => n * z) h
  simp only [Nat.mul_add, Nat.mul_one] at he
  cases f with
  | false =>
    change n * y + n * 0 = n * x + n at he
    rw [Nat.mul_zero] at he
    change n * y + 0 = a + n * x + 1
    omega
  | true =>
    change n * y + n * U = n * x + n at he
    change n * y + n * U = a + n * x + 1
    omega

private theorem ct_unpaddedCarryBalance {K : ℕ} {w : List Bool} (hn : 0 < w.length)
    (up : Bool) (d : ℕ) (D : HeadReg K d) (c : Fin K → ℕ)
    (hc : UnpaddedBound w.length D c) :
    CTr w (unpaddedCarry up d D) c (fun f q =>
      UnpaddedBound w.length D q ∧ UnpaddedFrame D c q ∧
      unpaddedOrientedValue up w.length hn D q + (if f then w.length ^ d else 0) =
        unpaddedOrientedValue up w.length hn D c + 1) := by
  induction d generalizing c with
  | zero =>
    exact ct_ret ⟨hc, fun _ _ => rfl, by
      simp [unpaddedOrientedValue, headRadixValue_nil]⟩
  | succ d ih =>
    rw [unpaddedCarry]
    refine ct_bind (ct_unpaddedDigitEnd up (D 0) c (hc 0)) ?_
    rintro f v hcap ⟨hv, hmax⟩
    subst v
    by_cases hf : f = true
    · rw [ite_eq_left hf]
      refine ct_seq (ct_unpaddedDigitReset hn up (D 0) c hcap) ?_
      rintro v _ ⟨hvlow, hvzero, hvframe⟩
      have hvtail : UnpaddedBound w.length (headRegTail D) v := by
        intro j
        change v (D j.succ) < w.length
        rw [hvframe _ (unpaddedTail_ne D j)]
        exact hc j.succ
      refine ct_weaken (ih (headRegTail D) v hvtail) ?_
      rintro g q ⟨hqtail, hqframe, hbal⟩
      have hqlow : q (D 0) = v (D 0) :=
        hqframe _ (fun ⟨j, hj⟩ => unpaddedTail_ne D j hj)
      have hq := unpaddedBound_cons D (by rwa [hqlow]) hqtail
      refine ⟨hq, fun j hj => ?_, ?_⟩
      · exact (hqframe j (fun ⟨a, ha⟩ => hj ⟨a.succ, ha⟩)).trans
          (hvframe j (fun he => hj ⟨0, he.symm⟩))
      · rw [unpaddedOriented_cons up hn D hq, unpaddedOriented_cons up hn D hc,
          hqlow, hvzero, Nat.zero_add, pow_succ']
        rw [unpaddedTail_frame up hn D hvframe] at hbal
        exact unpaddedBalance_lift g (hmax.mp hf) hbal
    · rw [ite_eq_right hf]
      refine ct_seq (ct_unpaddedDigitMove up (D 0) c (hc 0) (fun he => hf (hmax.mpr he))) ?_
      rintro q _ ⟨hqlow, hqstep, hqframe⟩
      have hqtail : UnpaddedBound w.length (headRegTail D) q := by
        intro j
        change q (D j.succ) < w.length
        rw [hqframe _ (unpaddedTail_ne D j)]
        exact hc j.succ
      have hq := unpaddedBound_cons D hqlow hqtail
      refine ct_ret ⟨hq, fun j hj => hqframe j (fun he => hj ⟨0, he.symm⟩), ?_⟩
      rw [unpaddedOriented_cons up hn D hq, unpaddedOriented_cons up hn D hc,
        unpaddedTail_frame up hn D hqframe, hqstep]
      change _ + 0 = _
      omega

/-- Advance modulo the register capacity, preserving the other heads. -/
theorem ct_unpaddedInc {K d : ℕ} {w : List Bool} (hn : 0 < w.length)
    (D : HeadReg K d) (c : Fin K → ℕ) (hc : UnpaddedBound w.length D c) :
    CTr w (unpaddedCarry true d D) c (fun f q =>
      UnpaddedBound w.length D q ∧ UnpaddedFrame D c q ∧
      f = decide (unpaddedValue w.length hn D c + 1 = w.length ^ d) ∧
      unpaddedValue w.length hn D q = (unpaddedValue w.length hn D c + 1) % (w.length ^ d)) := by
  refine ct_weaken (ct_unpaddedCarryBalance hn true d D c hc) ?_
  rintro f q ⟨hq, hf, hbal⟩
  exact ⟨hq, hf, headRadix_inc_balance (unpaddedValue_bound hn D c)
    (unpaddedValue_bound hn D q) hbal⟩

/-- Retreat modulo the register capacity, preserving the other heads. -/
theorem ct_unpaddedDec {K d : ℕ} {w : List Bool} (hn : 0 < w.length)
    (D : HeadReg K d) (c : Fin K → ℕ) (hc : UnpaddedBound w.length D c) :
    CTr w (unpaddedCarry false d D) c (fun f q =>
      UnpaddedBound w.length D q ∧ UnpaddedFrame D c q ∧
      f = decide (unpaddedValue w.length hn D c = 0) ∧
      unpaddedValue w.length hn D q =
        (unpaddedValue w.length hn D c + (w.length ^ d - 1)) % (w.length ^ d)) := by
  refine ct_weaken (ct_unpaddedCarryBalance hn false d D c hc) ?_
  rintro f q ⟨hq, hf, hbal⟩
  have hc' : unpaddedOrientedValue false w.length hn D c + unpaddedValue w.length hn D c + 1 =
      w.length ^ d := headRadixValue_reflect hn _
  have hq' : unpaddedOrientedValue false w.length hn D q + unpaddedValue w.length hn D q + 1 =
      w.length ^ d := headRadixValue_reflect hn _
  refine ⟨hq, hf, headRadix_dec_balance (unpaddedValue_bound hn D c)
    (unpaddedValue_bound hn D q) ?_⟩
  omega

/-- Test every digit for the indicated endpoint and restore all positions. -/
def unpaddedEndTest {K : ℕ} (up : Bool) : (d : ℕ) → HeadReg K d → HeadProg K Bool
  | 0, _ => .ret true
  | d + 1, D => headBind (unpaddedDigitEnd up (D 0)) fun b =>
      if b then unpaddedEndTest up d (headRegTail D) else .ret false

/-- The endpoint test uses deterministic finite control. -/
theorem unpaddedEndTest_det {K : ℕ} (up : Bool) (d : ℕ) (D : HeadReg K d) :
    HeadDet (unpaddedEndTest up d D) := by
  induction d with
  | zero => exact HeadDet.ret true
  | succ d ih =>
    rw [unpaddedEndTest]
    refine HeadDet.bind (unpaddedDigitEnd_det up (D 0)) ?_
    intro f
    split
    · exact ih (headRegTail D)
    · exact HeadDet.ret false

private theorem ct_unpaddedEndDigits {K : ℕ} {w : List Bool} (up : Bool)
    (d : ℕ) (D : HeadReg K d) (c : Fin K → ℕ) (hc : UnpaddedBound w.length D c) :
    CTr w (unpaddedEndTest up d D) c (fun f q => q = c ∧
      (f = true ↔ ∀ j, unpaddedDigitOrient up w.length (c (D j)) + 1 = w.length)) := by
  induction d with
  | zero =>
    exact ct_ret ⟨rfl, ⟨fun _ j => Fin.elim0 j, fun _ => rfl⟩⟩
  | succ d ih =>
    rw [unpaddedEndTest]
    refine ct_bind (ct_unpaddedDigitEnd up (D 0) c (hc 0)) ?_
    rintro f v _ ⟨hv, hf⟩
    subst v
    by_cases ht : f = true
    · rw [ite_eq_left ht]
      refine ct_weaken (ih (headRegTail D) (fun j => hc j.succ)) ?_
      rintro g q ⟨hq, hg⟩
      refine ⟨hq, ⟨fun he j => Fin.cases (hf.mp ht) (hg.mp he) j, ?_⟩⟩
      intro he
      exact hg.mpr (fun j => he j.succ)
    · rw [ite_eq_right ht]
      refine ct_ret ⟨rfl, ⟨fun h => (Bool.false_ne_true h).elim, fun h => ?_⟩⟩
      exact (ht (hf.mpr (h 0))).elim

/-- Test for the maximal register value, preserving every head. -/
theorem ct_unpaddedMax {K d : ℕ} {w : List Bool} (hn : 0 < w.length)
    (D : HeadReg K d) (c : Fin K → ℕ) (hc : UnpaddedBound w.length D c) :
    CTr w (unpaddedEndTest true d D) c (fun f q => q = c ∧
      (f = true ↔ unpaddedValue w.length hn D c + 1 = w.length ^ d)) := by
  refine ct_weaken (ct_unpaddedEndDigits true d D c hc) ?_
  rintro f q ⟨hq, hf⟩
  exact ⟨hq, hf.trans (unpaddedValue_full_iff hn D c hc).symm⟩

/-- Test for zero, preserving every head. -/
theorem ct_unpaddedZero {K d : ℕ} {w : List Bool} (hn : 0 < w.length)
    (D : HeadReg K d) (c : Fin K → ℕ) (hc : UnpaddedBound w.length D c) :
    CTr w (unpaddedEndTest false d D) c
      (fun f q => q = c ∧ (f = true ↔ unpaddedValue w.length hn D c = 0)) := by
  refine ct_weaken (ct_unpaddedEndDigits false d D c hc) ?_
  rintro f q ⟨hq, hf⟩
  refine ⟨hq, hf.trans ((?_ : _ ↔ ∀ j, c (D j) = 0).trans ?_)⟩
  · constructor
    · intro h j
      have he := h j
      have hj := hc j
      change w.length - 1 - c (D j) + 1 = w.length at he
      omega
    · intro h j
      rw [h j]
      change w.length - 1 - 0 + 1 = w.length
      omega
  · exact (unpaddedValue_zero_iff hn D c hc).symm


end Agafonov.Closing.Holzer2
