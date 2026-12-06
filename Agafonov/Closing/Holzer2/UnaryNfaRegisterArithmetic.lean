module
public import Agafonov.Holzer.UniformCursorIter
public import Mathlib.Data.Nat.Pairing
@[expose] public section

/-!
# Register arithmetic for unary NFA codes

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 1.
A bit lookup divides the mask by two once per index position, then
takes parity. Unpairing searches for the first integer whose
successor's square exceeds the code.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private theorem unaryNfaHalving_iter (x i : ℕ) :
    (fun z : ℕ => z / 2)^[i] x = x / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]

private theorem regComp_unaryNfaShiftRightTwo :
    RegComp 2 (fun a => a 0 / 2 ^ a 1) := by
  let step (_ : Fin 1 → ℕ) (x : ℕ) := x / 2
  have hstep : RegComp 2 (fun a => step (Fin.init a) (a (Fin.last 1))) :=
    RegComp.div (RegComp.coord 2 (Fin.last 1)) (RegComp.const 2 2)
  have hiter : RegComp 2 (fun a => (step (Fin.init a))^[a (Fin.last 1)] ((Fin.init a) 0)) := by
    refine RegComp.iter (step := step) hstep (RegComp.coord 1 0) 1 le_rfl ?_
    intro a t i _
    rw [pow_one, rBase_snoc]
    have hbase := lt_rBase a 0
    exact ((unaryNfaHalving_iter (a 0) i).le.trans (Nat.div_le_self _ _)).trans_lt (by omega)
  refine RegComp.of_eq (fun a => ?_) hiter
  change (fun x : ℕ => x / 2)^[a 1] (a 0) = a 0 / 2 ^ a 1
  exact unaryNfaHalving_iter _ _

/-- Shifting right by a variable index uses only bounded quotients. -/
theorem regComp_unaryNfaShiftRight {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => f a / 2 ^ g a) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 regComp_unaryNfaShiftRightTwo hf hg)

/-- A variable bit lookup uses only bounded quotients and parity. -/
theorem regComp_unaryNfaBit {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => f a / 2 ^ g a % 2) :=
  RegComp.mod (regComp_unaryNfaShiftRight hf hg) (RegComp.const r 2)

/-- The arithmetic bit also realizes a Boolean indicator for the mask test. -/
theorem regComp_unaryNfaBitIsOne {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => if f a / 2 ^ g a % 2 = 1 then 1 else 0) :=
  RegComp.indEq (regComp_unaryNfaBit hf hg) (RegComp.const r 1)

/-- Mathlib's pairing function is a piecewise polynomial. -/
theorem regComp_unaryNfaPair {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun a => Nat.pair (f a) (g a)) := by
  unfold Nat.pair
  exact RegComp.ite (RegComp.indLt hf hg)
    (RegComp.add (RegComp.mul hg hg) hf)
    (RegComp.add (RegComp.add (RegComp.mul hf hf) hf) hg)

private def unaryNfaSqrtTest (a : Fin 2 → ℕ) : ℕ :=
  if a 0 < (a 1 + 1) * (a 1 + 1) then 1 else 0

private theorem unaryNfaSqrtTest_snoc (a : Fin 1 → ℕ) (j : ℕ) :
    unaryNfaSqrtTest (Fin.snoc a j) = (if a 0 < (j + 1) * (j + 1) then 1 else 0) := by
  unfold unaryNfaSqrtTest
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

private theorem unaryNfaSqrt_search (a : Fin 1 → ℕ) :
    holzerIndexSearch (fun a => a 0) unaryNfaSqrtTest a = Nat.sqrt (a 0) := by
  classical
  let s := Nat.sqrt (a 0)
  have hle : s ≤ a 0 := Nat.sqrt_le_self _
  have htest : unaryNfaSqrtTest (Fin.snoc a s) ≠ 0 := by
    rw [unaryNfaSqrtTest_snoc, ite_eq_left (Nat.lt_succ_sqrt (a 0))]
    exact one_ne_zero
  have hfind : ∃ j, j ≤ a 0 ∧ unaryNfaSqrtTest (Fin.snoc a j) ≠ 0 := ⟨s, hle, htest⟩
  unfold holzerIndexSearch
  rw [dite_eq_left hfind, Nat.find_eq_iff]
  refine ⟨⟨hle, htest⟩, ?_⟩
  intro j hj h
  have hjle : j + 1 ≤ Nat.sqrt (a 0) := Nat.succ_le_of_lt hj
  have hsq : (j + 1) * (j + 1) ≤ a 0 := Nat.le_sqrt.mp hjle
  exact h.2 (by rw [unaryNfaSqrtTest_snoc, ite_eq_right (Nat.not_lt_of_ge hsq)])

private theorem regComp_unaryNfaSqrtOne : RegComp 1 (fun a => Nat.sqrt (a 0)) := by
  have hstep := RegComp.add (RegComp.coord 2 1) (RegComp.const 2 1)
  have htest : RegComp 2 unaryNfaSqrtTest :=
    RegComp.indLt (RegComp.coord 2 0) (RegComp.mul hstep hstep)
  exact RegComp.of_eq unaryNfaSqrt_search (RegComp.search (RegComp.coord 1 0) htest)

/-- Integer square root is a bounded search for the end of the square interval. -/
theorem regComp_unaryNfaSqrt {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp r (fun a => Nat.sqrt (f a)) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp regComp_unaryNfaSqrtOne (fun _ => hf))

/-- First coordinate of the natural-number unpairing function. -/
theorem regComp_unaryNfaUnpairLeft {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp r (fun a => (Nat.unpair (f a)).1) := by
  have hs := regComp_unaryNfaSqrt hf
  have hd := RegComp.sub hf (RegComp.mul hs hs)
  refine RegComp.of_eq (fun a => ?_) (RegComp.ite (RegComp.indLt hd hs) hd hs)
  by_cases h : f a - Nat.sqrt (f a) * Nat.sqrt (f a) < Nat.sqrt (f a)
  · simp only [Nat.unpair, ite_eq_left h]
  · simp only [Nat.unpair, ite_eq_right h]

/-- Second coordinate of the natural-number unpairing function. -/
theorem regComp_unaryNfaUnpairRight {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp r (fun a => (Nat.unpair (f a)).2) := by
  have hs := regComp_unaryNfaSqrt hf
  have hd := RegComp.sub hf (RegComp.mul hs hs)
  refine RegComp.of_eq (fun a => ?_) (RegComp.ite (RegComp.indLt hd hs) hs (RegComp.sub hd hs))
  by_cases h : f a - Nat.sqrt (f a) * Nat.sqrt (f a) < Nat.sqrt (f a)
  · simp only [Nat.unpair, ite_eq_left h]
  · simp only [Nat.unpair, ite_eq_right h]

/-- The numerical exponent, with zero mapped to zero. -/
theorem regComp_unaryNfaExponent {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp r (fun a => Nat.log 2 (f a)) := by
  have hprev := RegComp.sub hf (RegComp.const r 1)
  refine RegComp.of_eq (fun a => ?_) (RegComp.comp regComp_barringtonLog (fun _ => hprev))
  change Nat.log 2 (f a - 1 + 1) = Nat.log 2 (f a)
  by_cases h : f a = 0
  · simp [h]
  · rw [show f a - 1 + 1 = f a by omega]

/-- The floor power computes the length guard using a bounded register. -/
theorem regComp_unaryNfaDyadic {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp r (fun a => if 2 ^ Nat.log 2 (f a) = f a then 1 else 0) := by
  have hp : RegComp r (fun a => pow2floor (f a)) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp regComp_pow2floor_one (fun _ => hf))
  refine RegComp.of_eq (fun a => ?_) (RegComp.indEq hp hf)
  have he : pow2floor (f a) = 2 ^ Nat.log 2 (f a) := by
    by_cases h : f a = 0
    · simp [h, pow2floor]
    · exact pow2floor_eq (by omega)
  rw [he]

/-- At a supported length, the numerical exponent is its unique power-of-two exponent. -/
theorem unaryNfaExponent_pow (e : ℕ) : Nat.log 2 (2 ^ e) = e :=
  Nat.log_pow (by decide : 1 < (2 : ℕ)) _

/-- The numerical guard holds exactly on the power-of-two lengths. -/
theorem unaryNfaDyadic_iff (n : ℕ) : 2 ^ Nat.log 2 n = n ↔ ∃ e : ℕ, n = 2 ^ e := by
  constructor
  · intro h
    exact ⟨_, h.symm⟩
  · rintro ⟨e, rfl⟩
    rw [unaryNfaExponent_pow]


end Agafonov.Closing.Holzer2
