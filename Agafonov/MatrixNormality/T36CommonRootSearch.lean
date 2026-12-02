import Agafonov.MatrixNormality.T36CommonRootPacket
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Defs

/-!
# Certified finite common-root search for Theorem 36

Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36,
arXiv:2604.12457v1.

This module enumerates constant-first rational polynomial syntax,
enumerates every finite coordinate assignment, checks the committed
Boolean certificate, and proves that the first successful checked
candidate can be returned by well-founded recursion.

The search requires a proof that a valid certificate exists. That
existence statement is a separate algebraic obligation: adjoining
finitely many algebraic real entries, choosing a primitive element,
and refining an isolating bracket. The search itself never chooses
a certificate from that proof.
-/

namespace Agafonov.T36Exact

open T36RationalPolynomialArray

/-- Rational syntax with integral numerator in [-H,H] and
a positive denominator at most max(1,H). -/
def integersAtHeight (H : ℕ) : List ℤ :=
  (List.range (2 * H + 1)).map
    (fun k : ℕ => (k : ℤ) - (H : ℤ))

/-- The positive denominators from one through max(1,H). -/
def denominatorsAtHeight (H : ℕ) : List ℕ :=
  (List.range (max 1 H)).map Nat.succ

/-- All rational syntax with bounded numerator and denominator. -/
def rationalsAtHeight (H : ℕ) : List ℚ :=
  (integersAtHeight H).flatMap
    (fun z : ℤ => (denominatorsAtHeight H).map
      (fun d : ℕ => (z : ℚ) / (d : ℚ)))

private theorem integersAtHeight_mem (z : ℤ) (H : ℕ)
    (hz : -(H : ℤ) ≤ z ∧ z ≤ (H : ℤ)) :
    z ∈ integersAtHeight H := by
  let k : ℕ := (z + (H : ℤ)).toNat
  have hpos : 0 ≤ z + (H : ℤ) := by omega
  have hbound : z + (H : ℤ) < (2 * H + 1 : ℕ) := by omega
  have hk : k < 2 * H + 1 := by
    dsimp [k]
    omega
  have hzval : (k : ℤ) - (H : ℤ) = z := by
    dsimp [k]
    omega
  simp only [integersAtHeight, List.mem_map, List.mem_range]
  exact ⟨k, hk, hzval⟩

private theorem denominatorsAtHeight_mem (d H : ℕ)
    (hdpos : 0 < d) (hd : d ≤ H) :
    d ∈ denominatorsAtHeight H := by
  have hmax : d ≤ max 1 H := hd.trans (le_max_right 1 H)
  unfold denominatorsAtHeight
  apply List.mem_map.mpr
  refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
  omega

private theorem rational_mem_of_bounds (r : ℚ) (H : ℕ)
    (hnum : r.num.natAbs ≤ H)
    (hden : r.den ≤ H) :
    r ∈ rationalsAtHeight H := by
  have hbounds : -(H : ℤ) ≤ r.num ∧ r.num ≤ (H : ℤ) := by
    omega
  simp only [rationalsAtHeight, List.mem_flatMap, List.mem_map]
  exact ⟨r.num, integersAtHeight_mem r.num H hbounds, r.den,
    denominatorsAtHeight_mem r.den H (Rat.pos r) hden,
    Rat.num_div_den r⟩

/-- Any fixed rational appears at every sufficiently large height. -/
theorem rationalsAtHeight_covers (r : ℚ) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H →
      r ∈ rationalsAtHeight H := by
  refine ⟨max r.num.natAbs r.den, ?_⟩
  intro H hH
  apply rational_mem_of_bounds r H
  · exact (le_max_left _ _).trans hH
  · exact (le_max_right _ _).trans hH

/-- Enumerate all words of exactly n entries over a finite alphabet. -/
def wordsOfLength {α : Type*} (A : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 =>
      A.flatMap (fun x =>
        (wordsOfLength A n).map (fun w => x :: w))

private theorem wordsOfLength_complete {α : Type*}
    (A : List α) :
    ∀ w : List α, (∀ x ∈ w, x ∈ A) →
      w ∈ wordsOfLength A w.length := by
  intro w
  induction w with
  | nil =>
      intro _h
      simp [wordsOfLength]
  | cons x xs ih =>
      intro h
      have hx : x ∈ A := h x (by simp)
      have hxs : ∀ y ∈ xs, y ∈ A := by
        intro y hy
        exact h y (by simp [hy])
      have htail := ih hxs
      change x :: xs ∈ A.flatMap
        (fun y => (wordsOfLength A xs.length).map
          (fun w => y :: w))
      exact List.mem_flatMap.mpr
        ⟨x, hx, List.mem_map.mpr ⟨xs, htail, rfl⟩⟩

/-- All rational coefficient lists of length at most H.
Trailing zeroes are retained so that raw packet coverage is exact. -/
def polynomialsAtHeight (H : ℕ) : List RatPolyArray :=
  (List.range (H + 1)).flatMap
    (fun n => wordsOfLength (rationalsAtHeight H) n)

private theorem polynomial_mem_of_bounds
    (p : RatPolyArray) (H : ℕ)
    (hlen : p.length ≤ H)
    (hcoef : ∀ r ∈ p, r ∈ rationalsAtHeight H) :
    p ∈ polynomialsAtHeight H := by
  unfold polynomialsAtHeight
  apply List.mem_flatMap.mpr
  refine ⟨p.length, ?_, ?_⟩
  · exact List.mem_range.mpr (Nat.lt_succ_of_le hlen)
  · exact wordsOfLength_complete (rationalsAtHeight H) p hcoef

private theorem rationalFamily_covers (rs : List ℚ) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H →
      ∀ r ∈ rs, r ∈ rationalsAtHeight H := by
  induction rs with
  | nil =>
      refine ⟨0, ?_⟩
      intro H _ r hr
      cases hr
  | cons r rs ih =>
      obtain ⟨Hr, hr⟩ := rationalsAtHeight_covers r
      obtain ⟨Hs, hs⟩ := ih
      refine ⟨max Hr Hs, ?_⟩
      intro H hH t ht
      rcases List.mem_cons.mp ht with heq | ht
      · subst t
        exact hr H (by omega)
      · exact hs H (by omega) t ht

/-- Any raw rational polynomial appears at all sufficiently
large heights, including one with trailing zero coefficients. -/
theorem polynomialsAtHeight_covers (p : RatPolyArray) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H →
      p ∈ polynomialsAtHeight H := by
  obtain ⟨Hr, hr⟩ := rationalFamily_covers p
  refine ⟨max p.length Hr, ?_⟩
  intro H hH
  apply polynomial_mem_of_bounds p H
  · omega
  · intro r hmem
    exact hr H (by omega) r hmem

private theorem polynomialFamily_covers
    (ps : List RatPolyArray) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H →
      ∀ p ∈ ps, p ∈ polynomialsAtHeight H := by
  induction ps with
  | nil =>
      refine ⟨0, ?_⟩
      intro H _ p hp
      cases hp
  | cons p ps ih =>
      obtain ⟨Hp, hp⟩ := polynomialsAtHeight_covers p
      obtain ⟨Hs, hs⟩ := ih
      refine ⟨max Hp Hs, ?_⟩
      intro H hH t ht
      rcases List.mem_cons.mp ht with heq | ht
      · subst t
        exact hp H (by omega)
      · exact hs H (by omega) t ht

/-- All functions on Fin n with values drawn from a finite list.
The recursion is computable even when the alphabet contains duplicates. -/
def finFunctions {α : Type*} (A : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 =>
      A.flatMap (fun x =>
        (finFunctions A n).map (fun f => Fin.cons x f))

private theorem finFunctions_complete {α : Type*} (A : List α) :
    ∀ (n : ℕ) (f : Fin n → α),
      (∀ i, f i ∈ A) → f ∈ finFunctions A n := by
  intro n
  induction n with
  | zero =>
      intro f _hf
      have hzero : f = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      rw [hzero]
      simp [finFunctions]
  | succ n ih =>
      intro f hf
      apply List.mem_flatMap.mpr
      refine ⟨f 0, hf 0, ?_⟩
      apply List.mem_map.mpr
      refine ⟨Fin.tail f, ?_, ?_⟩
      · apply ih
        intro i
        exact hf i.succ
      · exact Fin.cons_self_tail f

/-- Enumerate every q-by-m-by-m coordinate function with entries
in the given list. Each layer is an explicit finite tuple list. -/
def coordinateSelections (q m : ℕ) (A : List RatPolyArray) :
    List (Fin q → Fin m → Fin m → RatPolyArray) :=
  finFunctions (finFunctions (finFunctions A m) m) q

private theorem coordinateSelections_complete
    {q m : ℕ} (A : List RatPolyArray)
    (f : Fin q → Fin m → Fin m → RatPolyArray)
    (hf : ∀ a i j, f a i j ∈ A) :
    f ∈ coordinateSelections q m A := by
  exact finFunctions_complete
    (finFunctions (finFunctions A m) m) q f
    (fun a => finFunctions_complete (finFunctions A m) m (f a)
      (fun i => finFunctions_complete A m (f a i)
        (fun j => hf a i j)))

/-- All polynomial occurrences in a packet, including its
complete q-by-m-by-m coordinate family in finite index order. -/
def packetPolynomials {q m : ℕ}
    (P : CommonRootPacket q m) : List RatPolyArray :=
  P.f :: (List.finRange q).flatMap
    (fun a =>
      (List.finRange m).flatMap
        (fun i =>
          (List.finRange m).map (fun j => P.coord a i j)))

private theorem coordinate_mem_packetPolynomials
    {q m : ℕ} (P : CommonRootPacket q m)
    (a : Fin q) (i j : Fin m) :
    P.coord a i j ∈ packetPolynomials P := by
  unfold packetPolynomials
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨a, by simp, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, ?_⟩
  apply List.mem_map.mpr
  exact ⟨j, by simp, rfl⟩

/-- Exhaustive packets at height H. Every raw certificate is
enumerated, and a trimmed version of each candidate is also
assembled for the normal-form certificate search. -/
def packetsAtHeight (q m H : ℕ) : List (CommonRootPacket q m) :=
  let A := polynomialsAtHeight H
  let R := rationalsAtHeight H
  A.flatMap (fun f =>
    R.flatMap (fun lo =>
      R.flatMap (fun hi =>
        (coordinateSelections q m A).flatMap (fun coord =>
          let raw : CommonRootPacket q m :=
            ⟨f, ⟨lo, hi⟩, coord⟩
          let canonical : CommonRootPacket q m :=
            ⟨trim f, ⟨lo, hi⟩,
              (fun a i j => trim (coord a i j))⟩
          [raw, canonical]))))

/-- Raw packets are present whenever all constituent syntax
appears in the finite rational and polynomial alphabets. -/
private theorem packetsAtHeight_mem_of_parts
    {q m H : ℕ} (P : CommonRootPacket q m)
    (hf : P.f ∈ polynomialsAtHeight H)
    (hlo : P.bracket.lo ∈ rationalsAtHeight H)
    (hhi : P.bracket.hi ∈ rationalsAtHeight H)
    (hcoord : P.coord ∈
      coordinateSelections q m (polynomialsAtHeight H)) :
    P ∈ packetsAtHeight q m H := by
  unfold packetsAtHeight
  apply List.mem_flatMap.mpr
  refine ⟨P.f, hf, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨P.bracket.lo, hlo, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨P.bracket.hi, hhi, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨P.coord, hcoord, ?_⟩
  change P ∈
    [⟨P.f, ⟨P.bracket.lo, P.bracket.hi⟩, P.coord⟩,
      ⟨trim P.f, ⟨P.bracket.lo, P.bracket.hi⟩,
        (fun a i j => trim (P.coord a i j))⟩]
  have hraw :
      (⟨P.f, ⟨P.bracket.lo, P.bracket.hi⟩, P.coord⟩ :
        CommonRootPacket q m) = P := by
    cases P with
    | mk f bracket coord =>
        cases bracket
        rfl
  exact List.mem_cons.mpr (Or.inl hraw.symm)

/-- Every raw packet occurs at every sufficiently high
finite enumeration budget. The bound is purely syntactic. -/
theorem packetsAtHeight_covers {q m : ℕ}
    (P : CommonRootPacket q m) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H →
      P ∈ packetsAtHeight q m H := by
  obtain ⟨Hp, hp⟩ :=
    polynomialFamily_covers (packetPolynomials P)
  obtain ⟨Hl, hl⟩ := rationalsAtHeight_covers P.bracket.lo
  obtain ⟨Hu, hu⟩ := rationalsAtHeight_covers P.bracket.hi
  refine ⟨max Hp (max Hl Hu), ?_⟩
  intro H hH
  have hpoly : ∀ p ∈ packetPolynomials P,
      p ∈ polynomialsAtHeight H :=
    hp H (by omega)
  apply packetsAtHeight_mem_of_parts P
  · exact hpoly P.f (by simp [packetPolynomials])
  · exact hl H (by omega)
  · exact hu H (by omega)
  · apply coordinateSelections_complete
    intro a i j
    exact hpoly (P.coord a i j)
      (coordinate_mem_packetPolynomials P a i j)

/-- Return the first candidate with a Boolean certificate,
retaining its exact equality receipt in a dependent subtype. -/
def firstChecked {q m : ℕ} (I : T36InputCode q m) :
    List (CommonRootPacket q m) → Option (ValidPacket I)
  | [] => none
  | P :: ps =>
      if h : checkCommonRoot I P = true then
        some ⟨P, h⟩
      else
        firstChecked I ps

/-- Check the exhaustive finite packet list at a fixed height. -/
def checkedAtHeight {q m : ℕ}
    (I : T36InputCode q m) (H : ℕ) :
    Option (ValidPacket I) :=
  firstChecked I (packetsAtHeight q m H)

private theorem firstChecked_complete
    {q m : ℕ} (I : T36InputCode q m)
    (P : ValidPacket I) :
    ∀ ps : List (CommonRootPacket q m),
      P.val ∈ ps → (firstChecked I ps).isSome = true := by
  intro ps
  induction ps with
  | nil =>
      intro hmem
      cases hmem
  | cons x xs ih =>
      intro hmem
      by_cases hx : checkCommonRoot I x = true
      · simp [firstChecked, hx]
      · have htail : P.val ∈ xs := by
          rcases List.mem_cons.mp hmem with heq | hxs
          · have hcontr : checkCommonRoot I x = true := by
              rw [← heq]
              exact P.property
            exact (hx hcontr).elim
          · exact hxs
        simpa [firstChecked, hx] using ih htail

/-- If a valid candidate is present, finite checking succeeds. -/
theorem checkedAtHeight_complete {q m : ℕ}
    (I : T36InputCode q m) (H : ℕ)
    (P : ValidPacket I)
    (hP : P.val ∈ packetsAtHeight q m H) :
    (checkedAtHeight I H).isSome = true :=
  firstChecked_complete I P _ hP

/-- A semantic existence proof gives a successful finite search
height at or after any requested starting height. -/
theorem checkedAtHeight_eventually_of_exists {q m : ℕ}
    (I : T36InputCode q m)
    (hex : Nonempty (ValidPacket I))
    (H : ℕ) :
    ∃ d : ℕ, (checkedAtHeight I (H + d)).isSome = true := by
  obtain ⟨P⟩ := hex
  obtain ⟨H0, hcover⟩ := packetsAtHeight_covers P.val
  refine ⟨H0, ?_⟩
  apply checkedAtHeight_complete I (H + H0) P
  exact hcover (H + H0) (by omega)

/-- The only permitted recursive move advances the budget by one
and is available precisely when the present budget fails. -/
def nextHeight {q m : ℕ} (I : T36InputCode q m)
    (j h : ℕ) : Prop :=
  j = h + 1 ∧ checkedAtHeight I h = none

/-- Eventual success makes advancement-while-failing
well-founded, even though the budget is unbounded a priori. -/
theorem nextHeight_wf_of_exists {q m : ℕ}
    (I : T36InputCode q m)
    (hex : Nonempty (ValidPacket I)) :
    WellFounded (nextHeight I) := by
  have hAcc :
      ∀ (H d : ℕ),
        (checkedAtHeight I (H + d)).isSome = true →
          Acc (nextHeight I) H := by
    intro H d
    induction d generalizing H with
    | zero =>
        intro hsuccess
        apply Acc.intro H
        intro j hj
        have hnone : checkedAtHeight I H = none := hj.2
        have hsome : (checkedAtHeight I H).isSome = true := by
          simpa using hsuccess
        simp [hnone] at hsome
    | succ d ih =>
        intro hsuccess
        apply Acc.intro H
        intro j hj
        rcases hj with ⟨rfl, _hfail⟩
        apply ih (H + 1)
        have hidx : (H + 1) + d = H + (d + 1) := by
          omega
        rw [hidx]
        exact hsuccess
  refine ⟨?_⟩
  intro H
  obtain ⟨d, hd⟩ :=
    checkedAtHeight_eventually_of_exists I hex H
  exact hAcc H d hd

/-- The executable search is a well-founded recursion over
successive checked budgets. The semantic existence proof is
used only for termination, not to select the result. -/
def searchFromOfExists {q m : ℕ}
    (I : T36InputCode q m)
    (hex : Nonempty (ValidPacket I))
    (H : ℕ) : ValidPacket I :=
  (nextHeight_wf_of_exists I hex).fix
    (fun h recur =>
      match hchecked : checkedAtHeight I h with
      | some P => P
      | none => recur (h + 1) ⟨rfl, hchecked⟩) H

/-- Begin the certified search at height zero. -/
def produceCommonRootOfExists {q m : ℕ}
    (I : T36InputCode q m)
    (hex : Nonempty (ValidPacket I)) :
    ValidPacket I :=
  searchFromOfExists I hex 0

/-- Every result of the conditional search carries the
actual Boolean receipt from the committed checker. -/
theorem searchFromOfExists_check {q m : ℕ}
    (I : T36InputCode q m)
    (hex : Nonempty (ValidPacket I)) (H : ℕ) :
    checkCommonRoot I (searchFromOfExists I hex H).val = true :=
  (searchFromOfExists I hex H).property

/-- The height-zero producer returns a verified packet. -/
theorem produceCommonRootOfExists_check {q m : ℕ}
    (I : T36InputCode q m)
    (hex : Nonempty (ValidPacket I)) :
    checkCommonRoot I (produceCommonRootOfExists I hex).val = true :=
  (produceCommonRootOfExists I hex).property

end Agafonov.T36Exact

#print axioms Agafonov.T36Exact.rationalsAtHeight_covers
#print axioms Agafonov.T36Exact.polynomialsAtHeight_covers
#print axioms Agafonov.T36Exact.packetsAtHeight_covers
#print axioms Agafonov.T36Exact.checkedAtHeight_complete
#print axioms Agafonov.T36Exact.checkedAtHeight_eventually_of_exists
#print axioms Agafonov.T36Exact.nextHeight_wf_of_exists
#print axioms Agafonov.T36Exact.searchFromOfExists_check
#print axioms Agafonov.T36Exact.produceCommonRootOfExists_check
