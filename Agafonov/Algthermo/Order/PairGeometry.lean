module
public import Agafonov.Algthermo.SelectionOrder
public import Agafonov.Kamae1973.SelectorCounting
@[expose] public section

/-!
# Geometry of the pair selector

For item 7, Theorem 4, the selector takes one cell from each adjacent pair.
The two selection bits at ranks t and qt determine the intercept in the
scaled-rank equation. The odd cell of each pair recovers its selection bit.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter

private theorem pairEnumerator_bounds (f : ℕ → Fin 2) (n : ℕ) :
    2 * n ≤ pairEnumerator f n ∧ pairEnumerator f n ≤ 2 * n + 1 := by
  have hbit := (f n).isLt
  unfold pairEnumerator
  omega

/-- The selected cell of each pair precedes every selected cell of a later pair. -/
theorem pairEnumerator_strictMono (f : ℕ → Fin 2) :
    StrictMono (pairEnumerator f) := by
  intro m n hmn
  have hm := (pairEnumerator_bounds f m).2
  have hn := (pairEnumerator_bounds f n).1
  omega

/-- The pair selector is eventually bounded by three times its rank. -/
theorem pairEnumerator_linearGrowth (f : ℕ → Fin 2) :
    HasLinearGrowth (pairEnumerator f) := by
  refine ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hbound := (pairEnumerator_bounds f n).2
  have h : pairEnumerator f n ≤ 3 * n := by omega
  exact_mod_cast h

/-- Four affine equations cover all ranks at each fixed dilation. -/
theorem pairEnumerator_comparableRanks (f : ℕ → Fin 2) :
    ComparableRanks (pairEnumerator f) := by
  classical
  intro q hq ε hε
  let equation (bits : Fin 2 × Fin 2) : ℕ × ℕ × ℤ :=
    (1, q, (bits.1.val : ℤ) - (q : ℤ) * (bits.2.val : ℤ))
  let F : Finset (ℕ × ℕ × ℤ) := Finset.univ.image equation
  let bad (t : ℕ) : Prop := ∀ v ∈ F,
    (v.1 : ℤ) * (pairEnumerator f (q * t) : ℤ) -
      (v.2.1 : ℤ) * (pairEnumerator f t : ℤ) ≠ v.2.2
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    change v ∈ Finset.univ.image equation at hv
    obtain ⟨bits, _, rfl⟩ := Finset.mem_image.mp hv
    change 0 < (1 : ℕ) ∧ 0 < q
    exact ⟨Nat.zero_lt_one, by omega⟩
  · change limsup (frequency bad) atTop < ε
    have hbad (t : ℕ) : ¬ bad t := by
      intro ht
      let bits : Fin 2 × Fin 2 := (f (q * t), f t)
      have hv : equation bits ∈ F :=
        Finset.mem_image.mpr ⟨bits, Finset.mem_univ _, rfl⟩
      have hne := ht (equation bits) hv
      apply hne
      change (1 : ℤ) * (pairEnumerator f (q * t) : ℤ) -
        (q : ℤ) * (pairEnumerator f t : ℤ) =
          ((f (q * t)).val : ℤ) - (q : ℤ) * ((f t).val : ℤ)
      simp only [pairEnumerator, Nat.cast_add, Nat.cast_mul]
      ring
    have hfalse : bad = (fun _ => False) := by
      funext t
      exact propext ⟨hbad t, False.elim⟩
    have hfreq : frequency bad = (fun _ => (0 : ℝ)) := by
      rw [hfalse]
      funext N
      simp [frequency]
    rw [hfreq, limsup_const]
    exact hε

/-- The odd cell of a pair recovers that pair's selection bit. -/
theorem rangeIndicator_pairEnumerator_odd_iff (f : ℕ → Fin 2) (n : ℕ) :
    rangeIndicator (pairEnumerator f) (2 * n + 1) = true ↔ f n = 1 := by
  rw [rangeIndicator_eq_true_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hlo, hhi⟩ := pairEnumerator_bounds f m
    have hmn : m = n := by omega
    subst m
    change 2 * n + (f n).val = 2 * n + 1 at hm
    apply Fin.ext
    change (f n).val = 1
    omega
  · intro h
    exact ⟨n, congrArg (fun bit : Fin 2 => 2 * n + bit.val) h⟩

end Agafonov.Algthermo.Order
