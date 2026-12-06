module
public import Agafonov.FSD.RegularEntropy.AutomaticFactors
public import Agafonov.FSD.RegularEntropy.FactorDimension
public import Agafonov.FSD.RegularEntropy.PeriodicCharacteristic
@[expose] public section

/-!
# Factor complexity of regular characteristic sequences

Bourke, Hitchcock and Vinodchandran (2005), Theorem 6.7. Dropping the
leading one from the canonical representation of a positive index
gives the associated shortlex word. This realizes the characteristic
sequence as the tail of an automatic sequence.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV

noncomputable section

private def shortlexWord (n : ℕ) : Word :=
  ((Nat.digits 2 n).reverse.drop 1).map (fun d => decide (d = 1))

private theorem shortlexWord_snoc {n : ℕ} (hn : 2 ≤ n) :
    shortlexWord n = shortlexWord (n / 2) ++ [decide (n % 2 = 1)] := by
  have hq : n / 2 ≠ 0 := by omega
  have hne : (Nat.digits 2 (n / 2)).reverse ≠ [] := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr hq
  have hlen : 1 ≤ (Nat.digits 2 (n / 2)).reverse.length := by
    cases h : (Nat.digits 2 (n / 2)).reverse with
    | nil => exact (hne h).elim
    | cons a w => simp
  unfold shortlexWord
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ≠ 0), List.reverse_cons,
    List.drop_append_of_le_length hlen, List.map_append]
  rfl

private theorem lengthLexIndex_shortlexWord (n : ℕ) (hn : 0 < n) :
    lengthLexIndex (shortlexWord n) + 1 = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      simp [shortlexWord, lengthLexIndex, binaryWordValue]
    · have h2 : 2 ≤ n := by omega
      rw [shortlexWord_snoc h2, lengthLexIndex_snoc]
      have hi := ih (n / 2) (by omega) (by omega)
      by_cases hodd : n % 2 = 1 <;> simp [hodd] <;> omega

private theorem fold_discard_leading (M : Readout Bool Bool) (w : List ℕ) :
    ((1 :: w).foldl
      (fun (q : Option (Fin M.states)) d => some
        (q.elim M.start (fun r => M.step r (decide (d = 1))))) none) =
      some ((w.map fun d => decide (d = 1)).foldl M.step M.start) := by
  let step (q : Option (Fin M.states)) (d : ℕ) : Option (Fin M.states) :=
    some (q.elim M.start (fun r => M.step r (decide (d = 1))))
  have h (r : Fin M.states) :
      w.foldl step (some r) = some ((w.map fun d => decide (d = 1)).foldl M.step r) := by
    induction w generalizing r with
    | nil => rfl
    | cons d w ih => exact ih (M.step r (decide (d = 1)))
  exact h M.start

private theorem reverse_digits_head (n : ℕ) (hn : 0 < n) :
    ∃ w : List ℕ, (Nat.digits 2 n).reverse = 1 :: w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨[], by rw [Nat.digits_of_lt 2 1 (by decide) (by decide)]; rfl⟩
    · obtain ⟨w, hw⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨w ++ [n % 2], ?_⟩
      rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ≠ 0),
        List.reverse_cons, hw]
      rfl

/-- A regular characteristic sequence is the one-letter tail of an automatic sequence
(BHV Theorem 6.7). -/
theorem regularCharacteristic_exists_automatic_tail {S : Sequence}
    (hS : IsRegularCharacteristic S) :
    ∃ T : Sequence, IsAutomatic T ∧ ∀ n : ℕ, S n = T (n + 1) := by
  obtain ⟨M, hM⟩ := hS
  let step (q : Option (Fin M.states)) (d : ℕ) : Option (Fin M.states) :=
    some (q.elim M.start (fun r => M.step r (decide (d = 1))))
  let out (q : Option (Fin M.states)) := q.elim false M.label
  let A := numberedReadout none step out
  let T (n : ℕ) := A.eval (if n = 0 then [0] else (Nat.digits 2 n).reverse)
  refine ⟨T, ⟨2, A, le_rfl, fun _ => rfl⟩, ?_⟩
  intro n
  obtain ⟨w, hw⟩ := reverse_digits_head (n + 1) (Nat.succ_pos n)
  have hd : shortlexWord (n + 1) = w.map (fun d => decide (d = 1)) := by
    simp only [shortlexWord, hw, List.drop_succ_cons, List.drop_zero]
  have hi : lengthLexIndex (shortlexWord (n + 1)) = n := by
    have he := lengthLexIndex_shortlexWord (n + 1) (Nat.succ_pos n)
    omega
  have he : T (n + 1) = M.eval (shortlexWord (n + 1)) := by
    have hrun : (1 :: w).foldl step none =
        some ((w.map fun d => decide (d = 1)).foldl M.step M.start) :=
      fold_discard_leading M w
    calc
      T (n + 1) = A.eval (1 :: w) := by
        change A.eval (if n + 1 = 0 then [0] else (Nat.digits 2 (n + 1)).reverse) = _
        rw [ite_eq_right (Nat.succ_ne_zero n), hw]
      _ = out ((1 :: w).foldl step none) := numberedReadout_eval none step out (1 :: w)
      _ = M.eval (shortlexWord (n + 1)) := by
        rw [hrun, hd]
        rfl
  calc
    S n = S (lengthLexIndex (shortlexWord (n + 1))) := congrArg S hi.symm
    _ = M.eval (shortlexWord (n + 1)) := by
      cases hs : S (lengthLexIndex (shortlexWord (n + 1))) <;>
        cases hm : M.eval (shortlexWord (n + 1)) <;>
        first | rfl | have t := hM (shortlexWord (n + 1)); simp [sequenceLanguage, hs, hm] at t
    _ = T (n + 1) := he.symm

/-- Taking a one-letter tail cannot increase factor complexity (BHV §6.2). -/
theorem factorCount_le_of_tail {S T : Sequence} (h : ∀ n, S n = T (n + 1)) (l : ℕ) :
    factorCount S l ≤ factorCount T l := by
  classical
  unfold factorCount
  apply Finset.card_le_card
  intro w hw
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hw).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i + 1, ?_⟩
  rw [← hi]
  simp only [window, h, Nat.add_right_comm i 1]


end
end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- A regular characteristic sequence has dimension and regular entropy zero (BHV Theorem 6.7). -/
theorem regularSequenceDimension_holds : regularSequenceDimensionStatement := by
  intro S hS
  obtain ⟨T, hT, h⟩ := regularCharacteristic_exists_automatic_tail hS
  obtain ⟨c, hc⟩ := (automaticFactorBound_holds T hT).1
  have hp : FactorPolynomialBound S 1 :=
    ⟨c, fun l hl => (factorCount_le_of_tail h l).trans (hc l hl)⟩
  exact subexponentialFactorsDimension_holds S (factorExponent_tendsto_zero_of_polynomial hp)


end Agafonov.FSD.BHV
