module
public import Agafonov.Closing.Holzer3.PrunedConfigurations
public import Agafonov.Holzer.ComplexityStatement
@[expose] public section

/-!
# Balanced midpoint formulas for actual-input reachability

Holzer (2002), Theorem 8. For polynomially many configuration slots, balanced
binary disjunction across the midpoints costs the logarithm of the width at
each doubling of time. The formula below records this cost on both sides.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

/-- A full binary disjunction over an interval of consecutive leaf indices. -/
def midpointOr {n : ℕ} (f : ℕ → HolzerFormula n) : ℕ → ℕ → HolzerFormula n
  | 0, a => f a
  | b+1, a => .disj (midpointOr f b a) (midpointOr f b (a + 2^b))

private theorem midpointOr_eval {n : ℕ} (f : ℕ → HolzerFormula n) (x : Fin n → Bool)
    (b a : ℕ) : (midpointOr f b a).eval x = true ↔
      ∃ j, a ≤ j ∧ j < a + 2^b ∧ (f j).eval x = true := by
  induction b generalizing a with
  | zero =>
    simp only [midpointOr, pow_zero]
    constructor
    · exact fun h => ⟨a, le_rfl, by omega, h⟩
    · rintro ⟨j, hl, hr, he⟩
      rwa [show j = a by omega] at he
  | succ b ih =>
    simp only [midpointOr, HolzerFormula.eval, Bool.or_eq_true_iff, ih, pow_succ]
    constructor
    · rintro (⟨j, hl, hr, he⟩ | ⟨j, hl, hr, he⟩) <;> exact ⟨j, by omega, by omega, he⟩
    · rintro ⟨j, hl, hr, he⟩
      by_cases hj : j < a + 2^b
      · exact Or.inl ⟨j, hl, hj, he⟩
      · exact Or.inr ⟨j, by omega, by omega, he⟩

private theorem midpointOr_depth {n : ℕ} (f : ℕ → HolzerFormula n) {L U : ℕ}
    (hb : ∀ i, L ≤ (f i).depth ∧ (f i).depth ≤ U) (b a : ℕ) :
    L+b ≤ (midpointOr f b a).depth ∧ (midpointOr f b a).depth ≤ U+b := by
  induction b generalizing a with
  | zero => exact hb a
  | succ b ih =>
    obtain ⟨h₁, h₂⟩ := ih a
    obtain ⟨_, h₃⟩ := ih (a+2^b)
    change _ ≤ max _ _ + 1 ∧ max _ _ + 1 ≤ _
    omega

/-- Midpoint composition through exactly 2^h transitions of a graph with
formula-labeled edges. The first 2^b indices enumerate all possible slots. -/
def balancedMidpoint {σ : Type} {n : ℕ} (slot : ℕ → σ) (b : ℕ)
    (E : σ → σ → HolzerFormula n) : ℕ → σ → σ → HolzerFormula n
  | 0, s, r => E s r
  | h+1, s, r => midpointOr (fun j =>
    .conj (balancedMidpoint slot b E h s (slot j)) (balancedMidpoint slot b E h (slot j) r)) b 0

private theorem midpointPath_append {σ : Type} (E : σ → σ → Prop)
    (a b : ℕ) (s r : σ) :
    pruningPath E (a+b) s r ↔ ∃ u, pruningPath E a s u ∧ pruningPath E b u r := by
  induction b generalizing r with
  | zero =>
    constructor
    · exact fun h => ⟨r, h, rfl⟩
    · rintro ⟨u, h, hr⟩
      change r = u at hr
      exact hr.symm ▸ h
  | succ b ih =>
    constructor
    · rintro ⟨v, hv, hr⟩
      obtain ⟨u, hu, huv⟩ := (ih v).mp hv
      exact ⟨u, hu, v, huv, hr⟩
    · rintro ⟨u, hu, v, huv, hr⟩
      exact ⟨v, (ih v).mpr ⟨u, hu, huv⟩, hr⟩

/-- On a fixed assignment the midpoint formula is exactly graph reachability
for the indicated time. Repeated indices in the enumeration are permitted. -/
theorem balancedMidpoint_eval {σ : Type} {n : ℕ} (slot : ℕ → σ) (b : ℕ)
    (hs : ∀ u, ∃ j < 2^b, slot j = u) (E : σ → σ → HolzerFormula n)
    (x : Fin n → Bool) (h : ℕ) (s r : σ) :
    (balancedMidpoint slot b E h s r).eval x = true ↔
      pruningPath (fun u v => (E u v).eval x = true) (2^h) s r := by
  induction h generalizing s r with
  | zero =>
    constructor
    · exact fun he => ⟨s, rfl, he⟩
    · rintro ⟨u, hu, he⟩
      change u = s at hu
      exact hu ▸ he
  | succ h ih =>
    rw [balancedMidpoint, midpointOr_eval, pow_succ, Nat.mul_two, midpointPath_append]
    simp only [Nat.zero_add, Nat.zero_le, true_and, HolzerFormula.eval, Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨j, _, hj⟩
      exact ⟨slot j, hj⟩
    · rintro ⟨u, hu⟩
      obtain ⟨j, hj, rfl⟩ := hs u
      exact ⟨j, hj, hu⟩

/-- Each time doubling contributes exactly b disjunctions and one conjunction
along a longest path, up to the depth of the edge formulas. -/
theorem balancedMidpoint_depth {σ : Type} {n : ℕ} (slot : ℕ → σ) (b : ℕ)
    (E : σ → σ → HolzerFormula n) (D : ℕ) (he : ∀ u v, (E u v).depth ≤ D)
    (h : ℕ) (s r : σ) :
    (b+1)*h ≤ (balancedMidpoint slot b E h s r).depth ∧
      (balancedMidpoint slot b E h s r).depth ≤ D + (b+1)*h := by
  induction h generalizing s r with
  | zero => exact ⟨Nat.zero_le _, by simpa only [balancedMidpoint, Nat.mul_zero, Nat.add_zero] using he s r⟩
  | succ h ih =>
    let d := (b+1)*h
    have H (j : ℕ) :
        d+1 ≤ (HolzerFormula.conj (balancedMidpoint slot b E h s (slot j))
          (balancedMidpoint slot b E h (slot j) r)).depth ∧
        (HolzerFormula.conj (balancedMidpoint slot b E h s (slot j))
          (balancedMidpoint slot b E h (slot j) r)).depth ≤ D+d+1 := by
      obtain ⟨hl, hu⟩ := ih s (slot j)
      obtain ⟨_, hv⟩ := ih (slot j) r
      simp only [HolzerFormula.depth, d]
      omega
    have hh := midpointOr_depth _ H b 0
    rw [balancedMidpoint, Nat.mul_succ]
    dsimp only [d] at hh
    omega

end Agafonov.Closing.Holzer3
