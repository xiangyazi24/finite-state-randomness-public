import Agafonov.Holzer.PackingStatement
import Agafonov.Holzer.HolzerGenLemmaTwelveHolds
import Agafonov.Holzer.GenPackBackward
import Agafonov.Holzer.GenPackForward
import Mathlib.Tactic.Ring

/-!
# Packing and propagation of nonuniform head equalities

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), §5.2,
Lemmas 20–21, Theorem 22 and Corollary 23.

The packed alphabet is the finite type of marked-symbol tuples.
The branching-program packing results apply to the exact image
language, not to a promise of well-formed tuple words. All equalities
below retain the determinism flag and ordinary two-way Nu semantics.
-/

namespace Agafonov.Holzer

/-- The tuple alphabet in §5.2 is finite: the marked alphabet has
two extra symbols and there are finitely many tuple coordinates. -/
@[reducible] private noncomputable def holzerPackTupleFintype (α : Type) [Fintype α]
    (k : ℕ) : Fintype (HolzerTupleAlphabet α k) := by
  letI : Fintype (HolzerTapeSym α) := holzerPackTapeFintype α
  change Fintype (Fin k → HolzerTapeSym α)
  infer_instance

/-- The all-Left tuple witnesses nonemptiness of the tuple alphabet. -/
private theorem holzerPackTupleNonempty (α : Type) (k : ℕ) :
    Nonempty (HolzerTupleAlphabet α k) :=
  ⟨fun _ => HolzerTapeSym.left⟩

/-- Holzer, Lemma 20: packing trades a positive factor in the
head count for the tuple alphabet. Both directions follow from
the general-alphabet version of Lemma 12 and exact BP packing. -/
theorem HolzerLemmaTwentyStatement_holds : HolzerLemmaTwentyStatement := by
  intro α hα hn k l hk hl det L
  letI : Fintype α := hα
  letI : Nonempty α := hn
  letI : Fintype (HolzerTupleAlphabet α k) := holzerPackTupleFintype α k
  letI : Nonempty (HolzerTupleAlphabet α k) := holzerPackTupleNonempty α k
  have horig : HolzerNuClass α (k*l) det false =
      HolzerGenBPClass α (k*l) det :=
    HolzerGenLemmaTwelveStatement_holds α (k*l) (Nat.mul_pos hk hl) det
  have htuple : HolzerNuClass (HolzerTupleAlphabet α k) l det false =
      HolzerGenBPClass (HolzerTupleAlphabet α k) l det :=
    HolzerGenLemmaTwelveStatement_holds (HolzerTupleAlphabet α k) l hl det
  rw [horig, htuple]
  have hp : HolzerGenPackingStatement :=
    HolzerGenPackingStatement_of_forward holzerGenPacking_forward
  exact hp α k l hk hl det L

/-- Holzer, Lemma 21: packing the additional head needs at most
one additional head over the packed alphabet. -/
theorem HolzerLemmaTwentyOneStatement_holds : HolzerLemmaTwentyOneStatement := by
  intro α hα hn k l hk hl det L
  letI : Fintype α := hα
  letI : Nonempty α := hn
  letI : Fintype (HolzerTupleAlphabet α k) := holzerPackTupleFintype α k
  letI : Nonempty (HolzerTupleAlphabet α k) := holzerPackTupleNonempty α k
  have horig : HolzerNuClass α (k*l+1) det false =
      HolzerGenBPClass α (k*l+1) det :=
    HolzerGenLemmaTwelveStatement_holds α (k*l+1) (Nat.succ_pos (k*l)) det
  have htuple : HolzerNuClass (HolzerTupleAlphabet α k) (l+1) det false =
      HolzerGenBPClass (HolzerTupleAlphabet α k) (l+1) det :=
    HolzerGenLemmaTwelveStatement_holds (HolzerTupleAlphabet α k) (l+1)
      (Nat.succ_pos l) det
  rw [horig, htuple]
  exact holzerGenPackingPlus_holds α k l hk hl det L

/-- Holzer, Theorem 22: an equality over every finite nonempty
alphabet scales by a positive factor. Apply the equality to the
tuple alphabet between the two applications of Lemma 20. -/
theorem HolzerTheoremTwentyTwoStatement_holds : HolzerTheoremTwentyTwoStatement := by
  intro k l r hk hl hr det he α hα hn
  letI : Fintype α := hα
  letI : Fintype (HolzerTupleAlphabet α k) := holzerPackTupleFintype α k
  letI : Nonempty (HolzerTupleAlphabet α k) := holzerPackTupleNonempty α k
  have hpacked : HolzerNuClass (HolzerTupleAlphabet α k) l det false =
      HolzerNuClass (HolzerTupleAlphabet α k) r det false :=
    he (HolzerTupleAlphabet α k) inferInstance inferInstance
  apply Set.ext
  intro L
  calc
    L ∈ HolzerNuClass α (k*l) det false ↔
        HolzerPackLanguage k L ∈ HolzerNuClass (HolzerTupleAlphabet α k) l det false :=
      HolzerLemmaTwentyStatement_holds α hα hn k l hk hl det L
    _ ↔ HolzerPackLanguage k L ∈ HolzerNuClass (HolzerTupleAlphabet α k) r det false := by
      rw [hpacked]
    _ ↔ L ∈ HolzerNuClass α (k*r) det false :=
      (HolzerLemmaTwentyStatement_holds α hα hn k r hk hr det L).symm

/-- Head padding for ordinary two-way Nu classes, used in
Holzer, Corollary 23. By Lemma 12 it is monotonicity of the width
exponent, with the depth and determinism bounds unchanged. -/
theorem holzerPackNuClass_mono (α : Type) [Finite α] [Nonempty α]
    (l r : ℕ) (hl : 0 < l) (hlr : l ≤ r) (det : Bool) :
    HolzerNuClass α l det false ⊆ HolzerNuClass α r det false := by
  have hr : 0 < r := lt_of_lt_of_le hl hlr
  rw [HolzerGenLemmaTwelveStatement_holds α l hl det,
    HolzerGenLemmaTwelveStatement_holds α r hr det]
  exact holzerGenBPClass_mono hlr

/-- In particular one additional head preserves every recognized
language (Holzer, Corollary 23). -/
theorem holzerPackNuClass_succ (α : Type) [Finite α] [Nonempty α]
    (l : ℕ) (hl : 0 < l) (det : Bool) :
    HolzerNuClass α l det false ⊆ HolzerNuClass α (l+1) det false :=
  holzerPackNuClass_mono α l (l+1) hl (Nat.le_succ l) det

/-- The dyadic levels obtained by repeatedly scaling the original
all-alphabet equality (Holzer, Corollary 23). -/
private theorem holzerPackDyadicEquality (k : ℕ) (hk : 0 < k) (det : Bool)
    (he : HolzerNuAlphabetEquality k (2*k) det) (m : ℕ) :
    HolzerNuAlphabetEquality k (2^m*k) det := by
  induction m with
  | zero =>
      intro α _ _
      simp only [pow_zero, Nat.one_mul]
  | succ m ih =>
      have hp : 0 < (2 : ℕ)^m := Nat.pow_pos (by decide)
      have hdouble : 0 < 2*k := Nat.mul_pos (by decide) hk
      have hs : HolzerNuAlphabetEquality (2^m*k) (2^m*(2*k)) det :=
        HolzerTheoremTwentyTwoStatement_holds (2^m) k (2*k) hp hk hdouble det he
      have hindex : (2 : ℕ)^m*(2*k) = 2^(m+1)*k := by
        rw [pow_succ, Nat.mul_assoc]
      intro α hα hn
      calc
        HolzerNuClass α k det false = HolzerNuClass α (2^m*k) det false :=
          ih α hα hn
        _ = HolzerNuClass α (2^m*(2*k)) det false := hs α hα hn
        _ = HolzerNuClass α (2^(m+1)*k) det false :=
          congrArg (fun t : ℕ => HolzerNuClass α t det false) hindex

/-- Every head count is bounded by an explicit dyadic multiple of
a positive level, as needed in Corollary 23. -/
private theorem holzerPackDyadicBound (k : ℕ) (hk : 0 < k) (j : ℕ) :
    j ≤ (2 : ℕ)^j*k := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
      have hp : 0 < (2 : ℕ)^j*k := Nat.mul_pos (Nat.pow_pos (by decide)) hk
      calc
        j+1 ≤ 2^j*k + 2^j*k := by omega
        _ = 2^(j+1)*k := by rw [pow_succ]; ring

/-- Holzer, Corollary 23: equality at a positive head level and its
double implies equality at every greater level, for the same flag
and over every finite nonempty alphabet. Sandwich a given level
between the original level and an equal dyadic multiple. -/
theorem HolzerCorollaryTwentyThreeStatement_holds : HolzerCorollaryTwentyThreeStatement := by
  intro k hk det he j hkj α hα hn
  letI : Fintype α := hα
  letI : Nonempty α := hn
  have hj : 0 < j := lt_of_lt_of_le hk hkj
  have hbound : j ≤ (2 : ℕ)^j*k := holzerPackDyadicBound k hk j
  have hdyadic : HolzerNuClass α k det false =
      HolzerNuClass α (2^j*k) det false :=
    holzerPackDyadicEquality k hk det he j α hα hn
  have hupper : HolzerNuClass α j det false ⊆ HolzerNuClass α (2^j*k) det false :=
    holzerPackNuClass_mono α j (2^j*k) hj hbound det
  rw [← hdyadic] at hupper
  exact Set.Subset.antisymm hupper (holzerPackNuClass_mono α k j hk hkj det)

end Agafonov.Holzer

#print axioms Agafonov.Holzer.HolzerLemmaTwentyStatement_holds
#print axioms Agafonov.Holzer.HolzerLemmaTwentyOneStatement_holds
#print axioms Agafonov.Holzer.HolzerTheoremTwentyTwoStatement_holds
#print axioms Agafonov.Holzer.holzerPackNuClass_mono
#print axioms Agafonov.Holzer.holzerPackNuClass_succ
#print axioms Agafonov.Holzer.HolzerCorollaryTwentyThreeStatement_holds
