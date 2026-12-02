import Agafonov.MultiheadUnionMachine
import Agafonov.MultiheadUnionRounding
import Mathlib.Tactic.Ring

/-!
# Normalized capital of the finite-state union machine

Theorem 7.1 of *Multi-Head Finite-State Dimension*
(arXiv:2509.22912v2), Appendix C. The union's betting
control stores two expert controls and a rational allocation
index. Its normalized capital satisfies the exact mixture-factor
recurrence. The two separately allocated capital budgets
remain valid even when a wager or an entire capital is zero.
-/

namespace Agafonov
namespace MultiheadGambler

universe u v₁ v₂ w₁ w₂

variable {α : Type u} {T₁ : Type v₁} {T₂ : Type v₂}
variable {Q₁ : Type w₁} {Q₂ : Type w₂}
variable {m₁ m₂ : ℕ}
variable [Fintype α] [Fintype T₁] [Fintype T₂]
variable [Fintype Q₁] [Fintype Q₂]

/-- Real allocation represented by one point on a rational grid. -/
noncomputable def allocWeight (D : ℕ) (j : Fin (D + 1)) : ℝ :=
  (j.val : ℝ) / (D : ℝ)

private theorem allocWeight_bounds (D : ℕ) (hD : 0 < D)
    (j : Fin (D + 1)) :
    0 ≤ allocWeight D j ∧ allocWeight D j ≤ 1 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hj : (j.val : ℝ) ≤ D := by
    exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hd.le
  · apply (div_le_iff₀ hd).2
    simpa only [one_mul] using hj

/-- The product's current factor is precisely the weighted sum of
the experts' current factors at their *pre-read* betting states. -/
private theorem union_factor
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ j : Fin (D + 1)) (q₁ : Q₁) (q₂ : Q₂) (c : α) :
    (unionMachine G₁ G₂ D hD upd j₀).factor (q₁, q₂, j) c =
      allocWeight D j * G₁.factor q₁ c +
        (1 - allocWeight D j) * G₂.factor q₂ c := by
  unfold MultiheadGambler.factor allocWeight
  change (Fintype.card α : ℝ) *
      (((((j.val : ℚ) / (D : ℚ)) * G₁.bet q₁ c) +
        (1 - (j.val : ℚ) / (D : ℚ)) * G₂.bet q₂ c : ℚ) : ℝ) =
      ((j.val : ℝ) / (D : ℝ)) *
        ((Fintype.card α : ℝ) * (G₁.bet q₁ c : ℝ)) +
      (1 - (j.val : ℝ) / (D : ℝ)) *
        ((Fintype.card α : ℝ) * (G₂.bet q₂ c : ℝ))
  push_cast; ring

variable (G₁ : MultiheadGambler α T₁ Q₁ m₁)
  (G₂ : MultiheadGambler α T₂ Q₂ m₂)
  (D : ℕ) (hD : 0 < D)
  (upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
  (j₀ : Fin (D + 1))


/-- The exact stream capital recurrence uses the current convex
combination; it is not an average of past expert capitals. -/
theorem union_normalizedCapital_step (x : ℕ → α) (n : ℕ) :
    let a := allocWeight D (unionWeightIndex G₁ G₂ upd j₀ x n)
    (unionMachine G₁ G₂ D hD upd j₀).normalizedCapital x (n + 1) =
      (unionMachine G₁ G₂ D hD upd j₀).normalizedCapital x n *
        (a * G₁.factor (G₁.betState x n) (x n) +
          (1 - a) * G₂.factor (G₂.betState x n) (x n)) := by
  dsimp only
  change (unionMachine G₁ G₂ D hD upd j₀).normalizedCapital x n *
      (unionMachine G₁ G₂ D hD upd j₀).factor ((unionMachine G₁ G₂ D hD upd j₀).betState x n) (x n) = _
  rw [union_betState G₁ G₂ D hD upd j₀ x n,
    union_factor G₁ G₂ D hD upd j₀]

/-- The same exact recurrence for a finite word with a new letter. -/
theorem union_finiteNormalizedCapital_snoc (w : List α) (c : α) :
    let a := allocWeight D (unionFiniteWeightIndex G₁ G₂ upd j₀ w)
    (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital (w ++ [c]) =
      (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w *
        (a * G₁.factor (G₁.finiteBetState w) c +
          (1 - a) * G₂.factor (G₂.finiteBetState w) c) := by
  dsimp only
  rw [(unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital_snoc,
    union_finiteBetState G₁ G₂ D hD upd j₀ w,
    union_factor G₁ G₂ D hD upd j₀]

/-- Stream and finite-word allocation indices coincide at a prefix. -/
theorem unionFiniteWeightIndex_prefix (x : ℕ → α) (n : ℕ) :
    unionFiniteWeightIndex G₁ G₂ upd j₀ (prefixList x n) =
      unionWeightIndex G₁ G₂ upd j₀ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hp : prefixList x (n + 1) = prefixList x n ++ [x n] := by
        rw [prefix_add]
        simp [prefixList]
      rw [hp, unionFiniteWeightIndex_snoc, ih,
        G₁.finiteBetState_prefix, G₂.finiteBetState_prefix]
      rfl

/-- The union has unit stored initial capital; finiteCapital at one
equals its committed stream capital at the corresponding prefix. -/
theorem union_capital_prefix (x : ℕ → α) (n : ℕ) :
    (unionMachine G₁ G₂ D hD upd j₀).finiteCapital 1 (prefixList x n) = (unionMachine G₁ G₂ D hD upd j₀).capital x n := by
  exact (unionMachine G₁ G₂ D hD upd j₀).finiteCapital_prefix x n

/-- A nonnegative update budget for each of the two allocated masses.
Cross multiplication remains meaningful when the mixture wager is zero. -/
def UnionBudgetStep (D : ℕ)
    (upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1)) (ell : ℝ) : Prop :=
  0 ≤ ell ∧
    ∀ (j : Fin (D + 1)) (p₁ p₂ : ℚ), 0 ≤ p₁ → 0 ≤ p₂ →
      let a := allocWeight D j
      let a' := allocWeight D (upd j p₁ p₂)
      let b := a * (p₁ : ℝ) + (1 - a) * (p₂ : ℝ)
      ell * (a * (p₁ : ℝ)) ≤ a' * b ∧
        ell * ((1 - a) * (p₂ : ℝ)) ≤ (1 - a') * b

/-- Scale both budget-step inequalities by the common alphabet size.
Neither this statement nor the proof divides by expert wagers. -/
private theorem union_factor_budgets (ell : ℝ)
    (he : UnionBudgetStep D upd ell)
    (q₁ : Q₁) (q₂ : Q₂) (j : Fin (D + 1)) (c : α) :
    let a := allocWeight D j
    let a' := allocWeight D (upd j (G₁.bet q₁ c) (G₂.bet q₂ c))
    let f := (unionMachine G₁ G₂ D hD upd j₀).factor (q₁, q₂, j) c
    ell * a * G₁.factor q₁ c ≤ a' * f ∧
      ell * (1 - a) * G₂.factor q₂ c ≤ (1 - a') * f := by
  dsimp only
  let a := allocWeight D j
  let a' := allocWeight D (upd j (G₁.bet q₁ c) (G₂.bet q₂ c))
  let b := a * (G₁.bet q₁ c : ℝ) + (1 - a) * (G₂.bet q₂ c : ℝ)
  have hbudget := he.2 j (G₁.bet q₁ c) (G₂.bet q₂ c)
    (G₁.bet_nonneg q₁ c) (G₂.bet_nonneg q₂ c)
  have hleft : ell * (a * (G₁.bet q₁ c : ℝ)) ≤ a' * b := hbudget.1
  have hright : ell * ((1 - a) * (G₂.bet q₂ c : ℝ)) ≤
      (1 - a') * b := hbudget.2
  have hfactor : (unionMachine G₁ G₂ D hD upd j₀).factor (q₁, q₂, j) c =
      (Fintype.card α : ℝ) * b := by
    rw [union_factor G₁ G₂ D hD upd j₀]
    dsimp only [a, b]
    simp only [MultiheadGambler.factor]
    ring
  rw [hfactor]
  constructor
  · change ell * a * ((Fintype.card α : ℝ) * (G₁.bet q₁ c : ℝ)) ≤
      a' * ((Fintype.card α : ℝ) * b)
    calc
      _ = (Fintype.card α : ℝ) * (ell * (a * (G₁.bet q₁ c : ℝ))) :=
        by ring
      _ ≤ (Fintype.card α : ℝ) * (a' * b) :=
        mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg _)
      _ = a' * ((Fintype.card α : ℝ) * b) := by ring
  · change ell * (1 - a) *
        ((Fintype.card α : ℝ) * (G₂.bet q₂ c : ℝ)) ≤
      (1 - a') * ((Fintype.card α : ℝ) * b)
    calc
      _ = (Fintype.card α : ℝ) *
          (ell * ((1 - a) * (G₂.bet q₂ c : ℝ))) := by ring
      _ ≤ (Fintype.card α : ℝ) * ((1 - a') * b) :=
        mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg _)
      _ = (1 - a') * ((Fintype.card α : ℝ) * b) := by ring

/-- The separate allocated budgets are preserved by each new letter.
Both invariants are proved in one snoc induction, with zero capital
and zero individual wagers allowed. -/
theorem union_finiteBudget_ge (ell : ℝ)
    (he : UnionBudgetStep D upd ell)
    (hhalf : allocWeight D j₀ = 1 / 2) (w : List α) :
    let a := allocWeight D (unionFiniteWeightIndex G₁ G₂ upd j₀ w)
    ((ell ^ w.length / 2) * G₁.finiteNormalizedCapital w ≤
      (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * a) ∧
    ((ell ^ w.length / 2) * G₂.finiteNormalizedCapital w ≤
      (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * (1 - a)) := by
  induction w using List.reverseRecOn with
  | nil =>
      dsimp only
      rw [unionFiniteWeightIndex_nil G₁ G₂ upd j₀, hhalf]
      simp only [List.length_nil, pow_zero, G₁.finiteNormalizedCapital_nil,
        G₂.finiteNormalizedCapital_nil, (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital_nil]
      constructor <;> norm_num
  | append_singleton w c ih =>
      let j := unionFiniteWeightIndex G₁ G₂ upd j₀ w
      let a := allocWeight D j
      let q₁ := G₁.finiteBetState w
      let q₂ := G₂.finiteBetState w
      let a' := allocWeight D (upd j (G₁.bet q₁ c) (G₂.bet q₂ c))
      have hl : (ell ^ w.length / 2) * G₁.finiteNormalizedCapital w ≤
          (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * a := ih.1
      have hr : (ell ^ w.length / 2) * G₂.finiteNormalizedCapital w ≤
          (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * (1 - a) := ih.2
      have hd : 0 ≤ (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w :=
        (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital_nonneg w
      have hfl : 0 ≤ ell * G₁.factor q₁ c :=
        mul_nonneg he.1 (G₁.factor_nonneg q₁ c)
      have hfr : 0 ≤ ell * G₂.factor q₂ c :=
        mul_nonneg he.1 (G₂.factor_nonneg q₂ c)
      have hbudget := union_factor_budgets G₁ G₂ D hD upd j₀
        ell he q₁ q₂ j c
      have hbl : ell * a * G₁.factor q₁ c ≤
          a' * (unionMachine G₁ G₂ D hD upd j₀).factor (q₁, q₂, j) c := hbudget.1
      have hbr : ell * (1 - a) * G₂.factor q₂ c ≤
          (1 - a') * (unionMachine G₁ G₂ D hD upd j₀).factor (q₁, q₂, j) c := hbudget.2
      dsimp only
      rw [unionFiniteWeightIndex_snoc G₁ G₂ upd j₀ w c]
      change
        ((ell ^ (w ++ [c]).length / 2) *
          G₁.finiteNormalizedCapital (w ++ [c]) ≤
            (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital (w ++ [c]) * a') ∧
        ((ell ^ (w ++ [c]).length / 2) *
          G₂.finiteNormalizedCapital (w ++ [c]) ≤
            (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital (w ++ [c]) * (1 - a'))
      constructor
      · calc
          (ell ^ (w ++ [c]).length / 2) *
                G₁.finiteNormalizedCapital (w ++ [c]) =
              (ell * G₁.factor q₁ c) *
                ((ell ^ w.length / 2) * G₁.finiteNormalizedCapital w) := by
                  rw [G₁.finiteNormalizedCapital_snoc]
                  simp only [List.length_append, List.length_singleton,
                    pow_succ]
                  dsimp only [q₁]
                  ring
          _ ≤ (ell * G₁.factor q₁ c) *
                ((unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * a) :=
              mul_le_mul_of_nonneg_left hl hfl
          _ = (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w *
                (ell * a * G₁.factor q₁ c) := by ring
          _ ≤ (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w *
                (a' * (unionMachine G₁ G₂ D hD upd j₀).factor (q₁, q₂, j) c) :=
              mul_le_mul_of_nonneg_left hbl hd
          _ = (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital (w ++ [c]) * a' := by
              rw [(unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital_snoc,
                union_finiteBetState G₁ G₂ D hD upd j₀ w]
              dsimp only [j, q₁, q₂]
              ring
      · calc
          (ell ^ (w ++ [c]).length / 2) *
                G₂.finiteNormalizedCapital (w ++ [c]) =
              (ell * G₂.factor q₂ c) *
                ((ell ^ w.length / 2) * G₂.finiteNormalizedCapital w) := by
                  rw [G₂.finiteNormalizedCapital_snoc]
                  simp only [List.length_append, List.length_singleton,
                    pow_succ]
                  dsimp only [q₂]
                  ring
          _ ≤ (ell * G₂.factor q₂ c) *
                ((unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * (1 - a)) :=
              mul_le_mul_of_nonneg_left hr hfr
          _ = (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w *
                (ell * (1 - a) * G₂.factor q₂ c) := by ring
          _ ≤ (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w *
                ((1 - a') * (unionMachine G₁ G₂ D hD upd j₀).factor (q₁, q₂, j) c) :=
              mul_le_mul_of_nonneg_left hbr hd
          _ = (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital (w ++ [c]) * (1 - a') := by
              rw [(unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital_snoc,
                union_finiteBetState G₁ G₂ D hD upd j₀ w]
              dsimp only [j, q₁, q₂]
              ring

/-- Summing the two allocated budgets yields discounted
domination of the sum of unit-start expert capitals. -/
theorem union_finiteNormalizedCapital_ge (ell : ℝ)
    (he : UnionBudgetStep D upd ell)
    (hhalf : allocWeight D j₀ = 1 / 2) (w : List α) :
    (ell ^ w.length / 2) *
      (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w) ≤
        (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w := by
  let a := allocWeight D (unionFiniteWeightIndex G₁ G₂ upd j₀ w)
  have hb := union_finiteBudget_ge G₁ G₂ D hD upd j₀ ell he hhalf w
  have hsum := add_le_add hb.1 hb.2
  calc
    (ell ^ w.length / 2) *
        (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w) =
      (ell ^ w.length / 2) * G₁.finiteNormalizedCapital w +
        (ell ^ w.length / 2) * G₂.finiteNormalizedCapital w := by ring
    _ ≤ (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * a +
        (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w * (1 - a) := hsum
    _ = (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w := by ring

/-- The finite inequality becomes the stream inequality by
the three committed prefix-capital identities. -/
theorem union_normalizedCapital_ge (ell : ℝ)
    (he : UnionBudgetStep D upd ell)
    (hhalf : allocWeight D j₀ = 1 / 2)
    (x : ℕ → α) (n : ℕ) :
    (ell ^ n / 2) *
      (G₁.normalizedCapital x n + G₂.normalizedCapital x n) ≤
        (unionMachine G₁ G₂ D hD upd j₀).normalizedCapital x n := by
  have h := union_finiteNormalizedCapital_ge
    G₁ G₂ D hD upd j₀ ell he hhalf (prefixList x n)
  simpa only [prefix_length, G₁.finiteNormalizedCapital_prefix,
    G₂.finiteNormalizedCapital_prefix, (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital_prefix] using h

/-- Rational quotients of natural numbers commute with the real cast. -/
private theorem union_nat_div_cast (n d : ℕ) :
    (n : ℝ) / (d : ℝ) = (((n : ℚ) / (d : ℚ)) : ℝ) := by
  simp

/-- The finite, executable posterior-and-rounding update of Appendix C.
Its posterior has a one-half fallback when the mixed wager vanishes. -/
def roundedUpdate (r : ℕ) :
    Fin (MultiheadUnionRounding.D r + 1) → ℚ → ℚ →
      Fin (MultiheadUnionRounding.D r + 1) :=
  fun j p₁ p₂ =>
    MultiheadUnionRounding.roundIndex r
      (MultiheadUnionRounding.post
        ((j.val : ℚ) / (MultiheadUnionRounding.D r : ℚ)) p₁ p₂)

/-- The dyadic grid's central allocation index. -/
def roundedStart (r : ℕ) : Fin (MultiheadUnionRounding.D r + 1) :=
  ⟨MultiheadUnionRounding.D r / 2, by
    exact Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩

/-- The central dyadic index is exactly one-half for r at least two. -/
theorem roundedStart_half (r : ℕ) (hr : 2 ≤ r) :
    allocWeight (MultiheadUnionRounding.D r) (roundedStart r) = 1 / 2 := by
  have hhalf : 2 * (MultiheadUnionRounding.D r / 2) =
      MultiheadUnionRounding.D r := by
    rw [MultiheadUnionRounding.D_half r (by omega)]
    omega
  have hd : (0 : ℝ) < (MultiheadUnionRounding.D r : ℝ) := by
    exact_mod_cast MultiheadUnionRounding.D_pos r
  have hcast : (2 : ℝ) *
      ((MultiheadUnionRounding.D r / 2 : ℕ) : ℝ) =
        (MultiheadUnionRounding.D r : ℝ) := by
    exact_mod_cast hhalf
  change (((MultiheadUnionRounding.D r / 2 : ℕ) : ℝ) /
    (MultiheadUnionRounding.D r : ℝ)) = 1 / 2
  apply (div_eq_iff (ne_of_gt hd)).2
  linarith

/-- The exact rational posterior equations plus dyadic rounding
give the signed two-sided budget inequality, including zero mixed
wagers and endpoint posterior weights. -/
theorem roundedUpdate_budget (r : ℕ) (hr : 2 ≤ r) :
    UnionBudgetStep (MultiheadUnionRounding.D r)
      (roundedUpdate r) (MultiheadUnionRounding.lossFactorReal r) := by
  constructor
  · exact MultiheadUnionRounding.lambdaReal_nonneg r hr
  · intro j p₁ p₂ hp₁ hp₂
    let a : ℚ := (j.val : ℚ) / (MultiheadUnionRounding.D r : ℚ)
    let b : ℚ := a * p₁ + (1 - a) * p₂
    let u : ℚ := MultiheadUnionRounding.post a p₁ p₂
    have hd : (0 : ℚ) < (MultiheadUnionRounding.D r : ℚ) := by
      exact_mod_cast MultiheadUnionRounding.D_pos r
    have hj : (j.val : ℚ) ≤ (MultiheadUnionRounding.D r : ℚ) := by
      exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have ha₀ : 0 ≤ a :=
      div_nonneg (Nat.cast_nonneg _) hd.le
    have ha₁ : a ≤ 1 :=
      (div_le_iff₀ hd).2 (by simpa only [one_mul] using hj)
    have hb : 0 ≤ b :=
      add_nonneg (mul_nonneg ha₀ hp₁)
        (mul_nonneg (sub_nonneg.mpr ha₁) hp₂)
    obtain ⟨hu₀, hu₁⟩ :=
      MultiheadUnionRounding.post_bounds a p₁ p₂ ha₀ ha₁ hp₁ hp₂
    obtain ⟨_, _, hroundL, hroundR⟩ :=
      MultiheadUnionRounding.roundWeight_bounds r u hu₀ hu₁
    obtain ⟨hpostL, hpostR⟩ :=
      MultiheadUnionRounding.post_mul a p₁ p₂ ha₀ ha₁ hp₁ hp₂
    have hpostLeft : u * b = a * p₁ := hpostL
    have hpostRight : (1 - u) * b = (1 - a) * p₂ := hpostR
    have hbudgetL : MultiheadUnionRounding.lossFactor r * (a * p₁) ≤
        MultiheadUnionRounding.roundWeight r u * b := by
      calc
        _ = MultiheadUnionRounding.lossFactor r * (u * b) := by
          rw [hpostLeft]
        _ = (MultiheadUnionRounding.lossFactor r * u) * b := by ring
        _ ≤ MultiheadUnionRounding.roundWeight r u * b :=
          mul_le_mul_of_nonneg_right hroundL hb
    have hbudgetR : MultiheadUnionRounding.lossFactor r *
        ((1 - a) * p₂) ≤ (1 - MultiheadUnionRounding.roundWeight r u) * b := by
      calc
        _ = MultiheadUnionRounding.lossFactor r * ((1 - u) * b) := by
          rw [hpostRight]
        _ = (MultiheadUnionRounding.lossFactor r * (1 - u)) * b := by ring
        _ ≤ (1 - MultiheadUnionRounding.roundWeight r u) * b :=
          mul_le_mul_of_nonneg_right hroundR hb
    have hrealL :
        MultiheadUnionRounding.lossFactorReal r *
          ((a : ℝ) * (p₁ : ℝ)) ≤
          (MultiheadUnionRounding.roundWeight r u : ℝ) * (b : ℝ) := by
      rw [← MultiheadUnionRounding.lossFactor_cast r]
      exact_mod_cast hbudgetL
    have hrealR :
        MultiheadUnionRounding.lossFactorReal r *
          ((1 - (a : ℝ)) * (p₂ : ℝ)) ≤
          (1 - (MultiheadUnionRounding.roundWeight r u : ℝ)) * (b : ℝ) := by
      rw [← MultiheadUnionRounding.lossFactor_cast r]
      exact_mod_cast hbudgetR
    have haReal : allocWeight (MultiheadUnionRounding.D r) j =
        (a : ℝ) := by
      change ((j.val : ℝ) / (MultiheadUnionRounding.D r : ℝ)) =
        (a : ℝ)
      simp [a]
    have huReal :
        allocWeight (MultiheadUnionRounding.D r)
          (roundedUpdate r j p₁ p₂) =
            (MultiheadUnionRounding.roundWeight r u : ℝ) := by
      change ((MultiheadUnionRounding.roundIndex r u).val : ℝ) /
        (MultiheadUnionRounding.D r : ℝ) =
          (MultiheadUnionRounding.roundWeight r u : ℝ)
      have h := congrArg (fun z : ℚ => (z : ℝ))
        (MultiheadUnionRounding.roundIndex_value r u)
      push_cast at h
      exact h
    have hbReal : (b : ℝ) =
        (a : ℝ) * (p₁ : ℝ) + (1 - (a : ℝ)) * (p₂ : ℝ) := by
      dsimp only [b]
      push_cast
      ring
    dsimp only
    rw [haReal, huReal, ← hbReal]
    exact ⟨hrealL, hrealR⟩

end MultiheadGambler
end Agafonov

#print axioms Agafonov.MultiheadGambler.union_normalizedCapital_step
#print axioms Agafonov.MultiheadGambler.union_finiteNormalizedCapital_snoc
#print axioms Agafonov.MultiheadGambler.unionFiniteWeightIndex_prefix
#print axioms Agafonov.MultiheadGambler.union_capital_prefix
#print axioms Agafonov.MultiheadGambler.union_finiteBudget_ge
#print axioms Agafonov.MultiheadGambler.union_finiteNormalizedCapital_ge
#print axioms Agafonov.MultiheadGambler.union_normalizedCapital_ge
#print axioms Agafonov.MultiheadGambler.roundedStart_half
#print axioms Agafonov.MultiheadGambler.roundedUpdate_budget
