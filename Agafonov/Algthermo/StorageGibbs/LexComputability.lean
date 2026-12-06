module
public import Agafonov.Algthermo.NormalMirror
public import Mathlib.Computability.Partrec
@[expose] public section

/-!
# Computability of the lexicographic normal tape

The normal witness used for Proposition 7.4 of the half-barrier paper
is the tape of finite lexicographic stages.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

private theorem twoPower_primrec : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (a : ℕ) => a * 2) :=
    (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂
  refine (Primrec.nat_rec₁ 1 hstep).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ]; exact congrArg (· * 2) ih

private theorem testBit_primrec : Primrec₂ Nat.testBit := by
  refine (Primrec.beq.comp
    (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst (twoPower_primrec.comp Primrec.snd))
      (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq ?_
  intro m i
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : m / 2^i % 2 = 1 <;> simp [h]

private theorem lexDigits_primrec :
    Primrec₂ (fun j m : ℕ => List.ofFn fun i : Fin j =>
      (if m.testBit (j-1-i.val) then 1 else 0 : Bit)) := by
  have hp : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2.testBit (p.1.1 - 1 - p.2)) :=
    testBit_primrec.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.const 1)) Primrec.snd)
  have hb : Primrec (fun p : (ℕ × ℕ) × ℕ => if p.1.2.testBit (p.1.1 - 1 - p.2)
      then (1 : Bit) else 0) :=
    (Primrec.cond hp (Primrec.const (1 : Bit)) (Primrec.const 0)).of_eq fun p => by
      cases p.1.2.testBit (p.1.1 - 1 - p.2) <;> rfl
  refine (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hb.to₂).to₂.of_eq ?_
  intro j m
  rw [List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

private theorem lexStage_primrec : Primrec lexStage :=
  Primrec.list_flatMap (Primrec.list_range.comp twoPower_primrec) lexDigits_primrec

/-- The lexicographic normal tape has a computable digit function in the
precise natural-valued representation of the two-counter proposition. -/
theorem lexTape_computable : Computable (fun n => (lexTape n).val) := by
  have hp : Primrec (fun n : ℕ => (List.range (n+1)).flatMap fun j => lexStage (j+1)) :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
      ((lexStage_primrec.comp (Primrec.succ.comp Primrec.snd)).to₂)
  have hl : Primrec lexTape := by
    change Primrec (fun n => ((List.range (n+1)).flatMap fun j => lexStage (j+1))[n]?.getD 0)
    simpa only [List.getD_eq_getElem?_getD, id_eq] using
      (Primrec.list_getD (0 : Bit)).comp hp Primrec.id
  exact (Primrec.fin_val.comp hl).to_comp

end Agafonov.Algthermo.StorageGibbs
