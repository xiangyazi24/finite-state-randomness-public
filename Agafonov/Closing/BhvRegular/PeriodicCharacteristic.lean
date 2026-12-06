module
public import Agafonov.FSD.BHVApplications
public import Agafonov.FSD.SetDimension
@[expose] public section

/-!
# Ultimately periodic characteristic sequences

Bourke, Hitchcock and Vinodchandran (2005), Theorem 6.3. A readout of a
shortlex word updates the index in a finite quotient that keeps the
transient indices and the residue classes above the threshold.
-/

namespace Agafonov.Closing.BhvRegular

open FSD FSD.BHV

private theorem binaryWordValue_snoc (w : Word) (b : Bool) :
    binaryWordValue (w ++ [b]) = 2 * binaryWordValue w + b.toNat := by
  induction w with
  | nil => cases b <;> rfl
  | cons a w ih =>
    cases a <;>
      simp only [List.cons_append, binaryWordValue, Bool.false_eq_true, ite_false, ite_true,
        List.length_append, List.length_cons, List.length_nil, pow_succ, ih] <;> omega

/-- A new bit updates the zero-based shortlex index by doubling and adding its digit plus
one (BHV §6.2). -/
theorem lengthLexIndex_snoc (w : Word) (b : Bool) :
    lengthLexIndex (w ++ [b]) = 2 * lengthLexIndex w + 1 + b.toNat := by
  have hp : 0 < 2 ^ w.length := Nat.two_pow_pos _
  unfold lengthLexIndex
  rw [binaryWordValue_snoc]
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add, pow_succ]
  omega

private def periodIndex (m p n : ℕ) : ℕ :=
  if n < m then n else m + (n - m) % p

private theorem periodIndex_lt (m p n : ℕ) (hp : 0 < p) :
    periodIndex m p n < m + p := by
  unfold periodIndex
  split
  · omega
  · have h := Nat.mod_lt (n - m) hp
    omega

private theorem periodIndex_add_periods (m p n t : ℕ) (hn : m ≤ n) :
    periodIndex m p (n + p * t) = periodIndex m p n := by
  unfold periodIndex
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show n + p * t - m = (n - m) + p * t by omega, Nat.add_mul_mod_self_left]

private theorem periodIndex_decompose (m p n : ℕ) (hn : m ≤ n) :
    periodIndex m p n + p * ((n - m) / p) = n := by
  unfold periodIndex
  rw [ite_eq_right (by omega), Nat.add_assoc, Nat.mod_add_div]
  omega

private theorem periodIndex_step (m p n : ℕ) (b : Bool) :
    periodIndex m p (2 * periodIndex m p n + 1 + b.toNat) =
      periodIndex m p (2 * n + 1 + b.toNat) := by
  by_cases hn : n < m
  · rw [show periodIndex m p n = n from ite_eq_left hn]
  · have hmn : m ≤ n := by omega
    have hq : m ≤ periodIndex m p n := by simp [periodIndex, hn]
    have hd := periodIndex_decompose m p n hmn
    have hcard : 2 * n + 1 + b.toNat =
        (2 * periodIndex m p n + 1 + b.toNat) + p * (2 * ((n - m) / p)) := by
      calc
        _ = 2 * (periodIndex m p n + p * ((n - m) / p)) + 1 + b.toNat := by rw [hd]
        _ = _ := by ring
    rw [hcard, periodIndex_add_periods _ _ _ _ (by omega)]

private theorem bit_at_periodIndex {S : Sequence} {m p : ℕ}
    (hS : ∀ n, m ≤ n → S (n + p) = S n) (n : ℕ) :
    S (periodIndex m p n) = S n := by
  by_cases hn : n < m
  · rw [show periodIndex m p n = n from ite_eq_left hn]
  · have hmn : m ≤ n := by omega
    have hq : m ≤ periodIndex m p n := by simp [periodIndex, hn]
    have h (t : ℕ) : S (periodIndex m p n + p * t) = S (periodIndex m p n) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hS _ (by omega), ih]
    exact (h ((n - m) / p)).symm.trans (congrArg S (periodIndex_decompose m p n hmn))

/-- Every ultimately periodic sequence is the characteristic sequence of a regular
language (BHV Theorem 6.3). -/
theorem regularCharacteristic_of_periodic {S : Sequence} (hS : S ∈ RationalSequences) :
    IsRegularCharacteristic S := by
  obtain ⟨p, hp, m, hm⟩ := hS
  let step (q : Fin (m + p)) (b : Bool) : Fin (m + p) :=
    ⟨periodIndex m p (2 * q.val + 1 + b.toNat), periodIndex_lt m p _ hp⟩
  let start : Fin (m + p) := ⟨periodIndex m p 0, periodIndex_lt m p _ hp⟩
  let M : Readout Bool Bool := ⟨m + p, start, step, fun q => S q.val⟩
  have h (w : Word) : (w.foldl step start).val = periodIndex m p (lengthLexIndex w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, lengthLexIndex_snoc]
      change periodIndex m p (2 * (w.foldl step start).val + 1 + b.toNat) = _
      rw [ih, periodIndex_step]
  refine ⟨M, fun w => ?_⟩
  change S (lengthLexIndex w) = true ↔ S (w.foldl step start).val = true
  rw [h, bit_at_periodIndex hm]


end Agafonov.Closing.BhvRegular

namespace Agafonov.FSD.BHV

open Agafonov.Closing.BhvRegular

/-- The class of regular characteristic sequences has dimension one (BHV Theorem 6.3). -/
theorem regularClassDimension_holds : regularClassDimensionStatement := by
  change dimension {S | IsRegularCharacteristic S} = 1
  rw [logLossDimension_holds]
  apply le_antisymm (paperDim_le_one _)
  have h := periodicClassDimension_holds
  change dimension RationalSequences = 1 at h
  rw [logLossDimension_holds] at h
  rw [← h]
  exact paperDim_mono fun _ hS => regularCharacteristic_of_periodic hS


end Agafonov.FSD.BHV
