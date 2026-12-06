module
public import Agafonov.Holzer.LayerGapConfigWord
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
@[expose] public section

/-! # Arithmetic literal projection of configuration words

Holzer (2002), Lemma 7. All dispatch families have cardinalities fixed
by the source machine, independently of the input length. -/

namespace Agafonov.Holzer

noncomputable section

open scoped BigOperators

/-- Length of the rectangular three-bit configuration encoding (Holzer, Lemma 7). -/
def layerGapProjectionLength (k q n : ℕ) : ℕ :=
  3 * layerGapConfigTokenCount k q n

/-- Total numerical selector of the frozen configuration word (Holzer, Lemma 7). -/
def layerGapProjectionCode {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (n j : ℕ) : ℕ :=
  holzerLiteralCode (layerGapConfigLiteral M det n j)

/-- The length bound is independent of the indexability suppliers (Holzer, Lemma 7). -/
theorem layerGapProjectionLength_polynomial (k q : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ ∀ n,
      layerGapProjectionLength k q n ≤ C * (n + 1)^e := by
  let B := 1 + q * 2^k * (2^k * 2)
  let D := 1 + q * 2^k * layerGapMacroLength k q
  let L := 1 + B * (B + 1)
  refine ⟨3 * (D * L + B + 2), k * 3, by omega, ?_⟩
  intro n
  let P := (n + 1)^k
  let b := layerGapConfigWidth k q n
  let d := layerGapConfigDepth k q n
  have hp : 1 ≤ P := Nat.pow_pos (by omega)
  have hb : b ≤ B * P := (layerGapConfig_polynomial k q n).1
  have hd : d ≤ D * P := (layerGapConfig_polynomial k q n).2
  have hpq : 1 ≤ P^2 := Nat.pow_pos (by omega)
  have hpt : P ≤ P^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  have hb' : b + 1 ≤ (B + 1) * P := by
    calc
      b + 1 ≤ B * P + P := Nat.add_le_add hb hp
      _ = _ := by ring
  have hb'' : b + 2 ≤ (B + 2) * P := by
    calc
      b + 2 ≤ B * P + 2 * P := by omega
      _ = _ := by ring
  have hL : layerGapLayerSize b ≤ L * P^2 := by
    unfold layerGapLayerSize
    calc
      1 + b * (b + 1) ≤ P^2 + (B * P) * ((B + 1) * P) :=
        Nat.add_le_add hpq (Nat.mul_le_mul hb hb')
      _ = L * P^2 := by dsimp only [L]; ring
  have ht : b + 2 ≤ (B + 2) * P^3 :=
    hb''.trans (Nat.mul_le_mul_left _ hpt)
  change 3 * (d * layerGapLayerSize b + (b + 2)) ≤
    3 * (D * L + B + 2) * (n + 1)^(k * 3)
  calc
    _ ≤ 3 * ((D * P) * (L * P^2) + (B + 2) * P^3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hd hL) ht)
    _ = _ := by dsimp only [P]; rw [pow_mul]; ring

/-- Every selector value is a valid literal code, even outside the range (Holzer, Lemma 7). -/
theorem layerGapProjectionCode_valid {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (n j : ℕ) :
    holzerDecodeLiteral n (layerGapProjectionCode M det n j) =
      some (layerGapConfigLiteral M det n j) :=
  holzerDecodeLiteral_code _

/-- Out-of-range output addresses select the constant zero (Holzer, Lemma 7). -/
theorem layerGapProjectionCode_outside {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (n j : ℕ) (hj : layerGapProjectionLength k q n ≤ j) :
    layerGapProjectionCode M det n j = 0 := by
  rw [layerGapProjectionCode, layerGapConfigLiteral_outside M det n j hj]
  rfl

/-- Constant numerical functions are L-indexed (Holzer, Lemma 7). -/
theorem ixConst (h : HolzerIndexedArithmeticStatement) {r c : ℕ} :
    LIndexed r (fun _ => c) :=
  h.1.1 r c

/-- Coordinate projections are L-indexed (Holzer, Lemma 7). -/
theorem ixCoord (h : HolzerIndexedArithmeticStatement) {r : ℕ} (i : Fin r) :
    LIndexed r (fun a => a i) :=
  h.1.2 r i

/-- Addition preserves L-indexability (Holzer, Lemma 7). -/
theorem ixAdd (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {f g : (Fin r → ℕ) → ℕ}
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun a => f a + g a) :=
  (h.2.1 r f g hf hg).1

/-- Multiplication preserves L-indexability (Holzer, Lemma 7). -/
theorem ixMul (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {f g : (Fin r → ℕ) → ℕ}
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun a => f a * g a) :=
  (h.2.1 r f g hf hg).2.1

/-- Truncated subtraction preserves L-indexability (Holzer, Lemma 7). -/
theorem ixSub (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {f g : (Fin r → ℕ) → ℕ}
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun a => f a - g a) :=
  (h.2.1 r f g hf hg).2.2.1

/-- Natural division preserves L-indexability (Holzer, Lemma 7). -/
theorem ixDiv (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {f g : (Fin r → ℕ) → ℕ}
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun a => f a / g a) :=
  (h.2.1 r f g hf hg).2.2.2.1

/-- Natural remainder preserves L-indexability (Holzer, Lemma 7). -/
theorem ixMod (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {f g : (Fin r → ℕ) → ℕ}
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun a => f a % g a) :=
  (h.2.1 r f g hf hg).2.2.2.2.1

/-- A decidable indexed test selects between two indexed functions (Holzer, Lemma 7). -/
theorem ixIf (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    (p : (Fin r → ℕ) → Prop) [DecidablePred p]
    (hp : LIndexed r (fun a => if p a then 1 else 0))
    {f g : (Fin r → ℕ) → ℕ}
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun a => if p a then f a else g a) := by
  have hi := h.2.2.2.1 r 1 (fun a => if p a then 1 else 0)
    (fun _ => g) f hp (fun _ => hg) hf
  have he :
      holzerIndexDispatch (s := 1) (fun a => if p a then 1 else 0)
        (fun _ => g) f =
      (fun a => if p a then f a else g a) := by
    funext a
    by_cases ha : p a <;> simp [holzerIndexDispatch, ha]
  rw [he] at hi
  exact hi

/-- Indexed comparison by strict inequality (Holzer, Lemma 7). -/
theorem ixLt (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {a b f g : (Fin r → ℕ) → ℕ}
    (ha : LIndexed r a) (hb : LIndexed r b)
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun x => if a x < b x then f x else g x) :=
  ixIf h _ (h.2.1 r a b ha hb).2.2.2.2.2.1 hf hg

/-- Indexed comparison by equality (Holzer, Lemma 7). -/
theorem ixEq (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {a b f g : (Fin r → ℕ) → ℕ}
    (ha : LIndexed r a) (hb : LIndexed r b)
    (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun x => if a x = b x then f x else g x) :=
  ixIf h _ (h.2.1 r a b ha hb).2.2.2.2.2.2 hf hg

/-- Fixed natural powers preserve L-indexability (Holzer, Lemma 7). -/
theorem ixPow (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {f : (Fin r → ℕ) → ℕ} (hf : LIndexed r f) (e : ℕ) :
    LIndexed r (fun a => f a^e) := by
  induction e with
  | zero =>
      have he : (fun a => f a^0) = (fun _ => 1) := by
        funext a
        exact pow_zero _
      rw [he]
      exact ixConst h
  | succ e ih =>
      have he : (fun a => f a^(e + 1)) = (fun a => f a^e * f a) := by
        funext a
        exact pow_succ _ _
      rw [he]
      exact ixMul h ih hf

/-- Finite sums of indexed functions are L-indexed (Holzer, Lemma 7). -/
theorem ixSum (h : HolzerIndexedArithmeticStatement) {r s : ℕ}
    (f : Fin s → (Fin r → ℕ) → ℕ)
    (hf : ∀ i, LIndexed r (f i)) :
    LIndexed r (fun a => ∑ i, f i a) := by
  induction s with
  | zero =>
      have he : (fun a => ∑ i : Fin 0, f i a) = (fun _ => 0) := by
        funext a
        simp
      rw [he]
      exact ixConst h
  | succ s ih =>
      have he : (fun a => ∑ i : Fin (s+1), f i a) =
          (fun a => f 0 a + ∑ i : Fin s, f i.succ a) := by
        funext a
        rw [Fin.sum_univ_succ]
      rw [he]
      exact ixAdd h (hf 0)
        (ih (fun i => f i.succ) (fun i => hf i.succ))

/-- The arithmetic tactic repeatedly applies only the explicit closure rules above. -/
macro "gap_arith" h:ident : tactic =>
  `(tactic| repeat' (first
    | assumption
    | apply ixEq $h
    | apply ixLt $h
    | apply ixAdd $h
    | apply ixMul $h
    | apply ixSub $h
    | apply ixDiv $h
    | apply ixMod $h
    | apply ixPow $h
    | apply ixCoord $h
    | apply ixConst $h))

/-- A little-endian radix numeral built from indexed digits (Holzer, Lemma 7). -/
def digitSum {k : ℕ} (b : ℕ) (v : Fin k → ℕ) : ℕ :=
  ∑ i, (v i * b^i.val)

/-- Digit sums preserve L-indexability when the base and digits do (Holzer, Lemma 7). -/
theorem ixDigits (h : HolzerIndexedArithmeticStatement) {r k : ℕ}
    {b : (Fin r → ℕ) → ℕ}
    {v : Fin k → (Fin r → ℕ) → ℕ}
    (hb : LIndexed r b) (hv : ∀ i, LIndexed r (v i)) :
    LIndexed r (fun a => digitSum (b a) (fun i => v i a)) := by
  unfold digitSum
  apply ixSum h
  intro i
  exact ixMul h (hv i) (ixPow h hb i.val)

end
end Agafonov.Holzer

