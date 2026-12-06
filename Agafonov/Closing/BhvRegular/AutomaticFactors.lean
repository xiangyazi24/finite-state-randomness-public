module
public import Agafonov.Closing.BhvRegular.FactorWords
public import Mathlib.Data.Nat.Digits.Lemmas
@[expose] public section

/-!
# Factor complexity of automatic sequences

Cobham's bound as cited by Bourke, Hitchcock and Vinodchandran (2005),
Theorem 6.6. At a power of the base each aligned block depends only on
the state after reading high digits. Adjacent blocks and an offset
then determine each factor.
-/

namespace Agafonov.Closing.BhvRegular

open FSD FSD.BHV

private def lowDigits (b k r : ℕ) : List ℕ :=
  Nat.digits b r ++ List.replicate (k - (Nat.digits b r).length) 0

private theorem digits_high_low {b q : ℕ} (hb : 1 < b) (hq : 0 < q) (k r : ℕ)
    (hr : r < b ^ k) :
    Nat.digits b (q * b ^ k + r) = lowDigits b k r ++ Nat.digits b q := by
  have hl := (Nat.digits_length_le_iff (k := k) hb r).mpr hr
  have he := (Nat.digits_append_zeroes_append_digits (b := b)
    (k := k - (Nat.digits b r).length) (m := q) (n := r) hb hq).symm
  rw [Nat.add_sub_cancel' hl] at he
  simpa only [lowDigits, Nat.add_comm, Nat.mul_comm] using he

/-- A finite family of aligned blocks gives a bound using adjacent blocks and an offset
(BHV Theorem 6.6). -/
theorem factorCount_le_aligned {Q : Type} [Fintype Q] (S : Sequence)
    {B l : ℕ} (hB : 0 < B) (hl : l ≤ B) (typeOf : ℕ → Q) (read : Q → ℕ → Bool)
    (h : ∀ q r, r < B → S (B * q + r) = read (typeOf q) r) :
    factorCount S l ≤ Fintype.card Q ^ 2 * B := by
  let candidates (x : (Q × Q) × Fin B) : Word :=
    List.ofFn fun j : Fin l =>
      if x.2.val + j.val < B then read x.1.1 (x.2.val + j.val)
      else read x.1.2 (x.2.val + j.val - B)
  have hc := factorCount_le_of_family S l candidates (by
    intro i
    have hr := Nat.mod_lt i hB
    let q := i / B
    let r := i % B
    have hi : B * q + r = i := Nat.div_add_mod i B
    refine ⟨((typeOf q, typeOf (q + 1)), ⟨r, hr⟩), ?_⟩
    apply congrArg List.ofFn
    funext j
    change S (i + j.val) = if r + j.val < B then read (typeOf q) (r + j.val)
      else read (typeOf (q + 1)) (r + j.val - B)
    split
    · rename_i hj
      simpa only [← Nat.add_assoc, hi] using h q (r + j.val) hj
    · rename_i hj
      have hlt : r + j.val - B < B := by omega
      have he : B * (q + 1) + (r + j.val - B) = i + j.val := by
        rw [Nat.mul_succ]
        omega
      simpa only [he] using h (q + 1) (r + j.val - B) hlt)
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using hc

/-- The automatic sequence associated with a base readout has linear factor complexity
(BHV Theorem 6.6). -/
theorem factorPolynomial_of_automatic {S : Sequence} (hS : IsAutomatic S) :
    FactorPolynomialBound S 1 := by
  obtain ⟨b, M, hb, hM⟩ := hS
  have hb1 : 1 < b := hb
  refine ⟨(M.states + 1) ^ 2 * b, fun l hl => ?_⟩
  let k := Nat.clog b l
  have hk : l ≤ b ^ k := Nat.le_pow_clog hb1 l
  have hpow : b ^ k ≤ b * l := by
    by_cases hl1 : l = 1
    · simpa [k, hl1] using (show 1 ≤ b by omega)
    · have hlt : b ^ (k - 1) < l := Nat.pow_pred_clog_lt_self hb1 (by omega)
      have hkpos : 0 < k := by
        by_contra! h
        have hz : k = 0 := by omega
        rw [hz, pow_zero] at hk
        omega
      calc
        _ = b ^ (k - 1) * b := by
          rw [← pow_succ, Nat.sub_add_cancel hkpos]
        _ ≤ _ := by rw [Nat.mul_comm b l]; exact Nat.mul_le_mul_right _ hlt.le
  let typeOf (q : ℕ) : Option (Fin M.states) :=
    if q = 0 then none else some ((Nat.digits b q).reverse.foldl M.step M.start)
  let read (q : Option (Fin M.states)) (r : ℕ) : Bool :=
    match q with
    | none => S r
    | some x => M.label ((lowDigits b k r).reverse.foldl M.step x)
  have hblk : ∀ q r, r < b ^ k → S (b ^ k * q + r) = read (typeOf q) r := by
    intro q r hr
    by_cases hq : q = 0
    · simp [hq, typeOf, read]
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      have hne : b ^ k * q + r ≠ 0 := by positivity
      rw [hM (b ^ k * q + r), ite_eq_right hne, Nat.mul_comm (b ^ k) q,
        digits_high_low hb1 hqpos k r hr]
      simp only [Readout.eval, List.reverse_append, List.foldl_append, typeOf, ite_eq_right hq, read]
  have hcount := factorCount_le_aligned S (by positivity : 0 < b ^ k) hk typeOf read hblk
  simp only [Fintype.card_option, Fintype.card_fin] at hcount
  exact hcount.trans (by
    simpa only [pow_one, Nat.mul_assoc] using (Nat.mul_le_mul_left ((M.states + 1) ^ 2) hpow))


end Agafonov.Closing.BhvRegular

namespace Agafonov.FSD.BHV

open Agafonov.Closing.BhvRegular

/-- Automatic sequences have linear factor complexity and zero factor entropy (BHV Theorem 6.6). -/
theorem automaticFactorBound_holds : automaticFactorBoundStatement := by
  intro S hS
  have h := factorPolynomial_of_automatic hS
  exact ⟨h, (factorExponent_tendsto_zero_of_polynomial h).limsup_eq⟩


end Agafonov.FSD.BHV
