import Agafonov.MatrixNormality.UniformWordConcentration
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Concentration for lower-extended word supermartingales

Repaired Proposition 16 of Bienvenu–Cifuentes–Gimbert,
*Characterizing normality via automata and random matrix products*,
arXiv:2604.12457v1, pp. 14–15.

The all-parent upper-increment condition enforces absorption at bottom.
Clipping the negative increments produces a bounded-increment
real supermartingale, to which the finite-word Azuma bound applies.
-/

namespace Agafonov

open scoped BigOperators

/-- The child sum, with bottom absorbing addition, has at most the
mass of the constant family of parent values. This is the
lower-extended uniform-letter supermartingale property. -/
def LowerWordSupermartingale {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) : Prop :=
  ∀ w : List (Fin b),
    (∑ a : Fin b, D (w ++ [a])) ≤
      ∑ _a : Fin b, D w

/-- No continuation of a bottom-valued prefix can resurrect its value. -/
def AbsorbsBottom {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) : Prop :=
  ∀ w : List (Fin b), ∀ a : Fin b,
    D w = ⊥ → D (w ++ [a]) = ⊥

/-- Common clipping scale for the alphabet and the upper increment. -/
private noncomputable def clipSize (b : ℕ) (c₀ : ℝ) : ℝ :=
  (b : ℝ) * max 1 c₀

private theorem clipSize_pos (b : ℕ) (hb : 0 < b) (c₀ : ℝ) :
    0 < clipSize b c₀ := by
  have hbReal : (0 : ℝ) < b := by exact_mod_cast hb
  have hC : (0 : ℝ) < max 1 c₀ :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact mul_pos hbReal hC

private theorem clipSize_ge_cap (b : ℕ) (hb : 0 < b) (c₀ : ℝ) :
    max 1 c₀ ≤ clipSize b c₀ := by
  have hbOne : 1 ≤ b := hb
  have hbReal : (1 : ℝ) ≤ b := by exact_mod_cast hbOne
  have hC : (0 : ℝ) ≤ max 1 c₀ :=
    le_trans (by norm_num) (le_max_left _ _)
  dsimp [clipSize]
  nlinarith [mul_nonneg (sub_nonneg.mpr hbReal) hC]

/-- The one-step clipped increment: zero after death, `-B` on
a newly dead edge, and `max (child - parent) (-B)` when both
values are finite. The pattern match never subtracts bottom. -/
private noncomputable def clipIncrement {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (w : List (Fin b)) (a : Fin b) : ℝ :=
  match D w, D (w ++ [a]) with
  | none, _ => 0
  | some _, none => -clipSize b c₀
  | some x, some y => max (y - x) (-clipSize b c₀)

/-- Recursion on the reversed input gives the parent recurrence
without choosing a prefix of a function-coded word. -/
private noncomputable def clipOnReverse {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (r c₀ : ℝ) :
    List (Fin b) → ℝ
  | [] => r
  | a :: t =>
      clipOnReverse D r c₀ t + clipIncrement D c₀ t.reverse a

/-- Real-valued clipped process with root `r`, accumulating the
clipped increments along successive prefixes. -/
noncomputable def clippedWordProcess {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (r c₀ : ℝ) :
    List (Fin b) → ℝ :=
  fun w => clipOnReverse D r c₀ w.reverse

private theorem clippedWordProcess_nil {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (r c₀ : ℝ) :
    clippedWordProcess D r c₀ [] = r := rfl

private theorem clippedWordProcess_snoc {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (r c₀ : ℝ)
    (w : List (Fin b)) (a : Fin b) :
    clippedWordProcess D r c₀ (w ++ [a]) =
      clippedWordProcess D r c₀ w + clipIncrement D c₀ w a := by
  simp [clippedWordProcess, clipOnReverse, List.reverse_append]

private theorem clipIncrement_dead {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (w : List (Fin b)) (a : Fin b) (hw : D w = ⊥) :
    clipIncrement D c₀ w a = 0 := by
  simp [clipIncrement, hw]

private theorem clipIncrement_newly_dead {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (w : List (Fin b)) (a : Fin b)
    (hw : D w ≠ ⊥) (ha : D (w ++ [a]) = ⊥) :
    clipIncrement D c₀ w a = -clipSize b c₀ := by
  cases hp : D w with
  | bot => exact (hw hp).elim
  | coe x => simp [clipIncrement, hp, ha]

private theorem clipIncrement_finite {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (w : List (Fin b)) (a : Fin b)
    (x y : ℝ)
    (hw : D w = (x : WithBot ℝ))
    (ha : D (w ++ [a]) = (y : WithBot ℝ)) :
    clipIncrement D c₀ w a = max (y - x) (-clipSize b c₀) := by
  simp [clipIncrement, hw, ha]

/-- Under the upper increment hypothesis, a finite-to-finite
edge increases by at most the same real constant. -/
private theorem finite_delta_le {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (hfinite : ∀ w a, D w ≠ ⊥ →
      D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ))
    (w : List (Fin b)) (a : Fin b) (x y : ℝ)
    (hw : D w = (x : WithBot ℝ))
    (ha : D (w ++ [a]) = (y : WithBot ℝ)) :
    y - x ≤ c₀ := by
  have hp : D w ≠ ⊥ := by rw [hw]; exact WithBot.coe_ne_bot
  have h := hfinite w a hp
  rw [hw, ha] at h
  have hxy : y ≤ x + c₀ :=
    WithBot.coe_le_coe.mp (by
      simpa only [WithBot.coe_add] using h :
        (y : WithBot ℝ) ≤ ((x + c₀ : ℝ) : WithBot ℝ))
  linarith

/-- Every clipped increment belongs to the symmetric interval
`[-B,B]`, where `B=b*max(1,c₀)`. -/
private theorem clipIncrement_abs_le {b : ℕ}
    (hb : 0 < b) (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (hfinite : ∀ w a, D w ≠ ⊥ →
      D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ))
    (w : List (Fin b)) (a : Fin b) :
    |clipIncrement D c₀ w a| ≤ clipSize b c₀ := by
  have hB : 0 < clipSize b c₀ := clipSize_pos b hb c₀
  have hC : max 1 c₀ ≤ clipSize b c₀ := clipSize_ge_cap b hb c₀
  apply abs_le.mpr
  constructor
  · cases hw : D w with
    | bot =>
        rw [clipIncrement_dead D c₀ w a hw]
        linarith
    | coe x =>
        cases ha : D (w ++ [a]) with
        | bot =>
            rw [clipIncrement_newly_dead D c₀ w a (by simp [hw]) ha]
        | coe y =>
            rw [clipIncrement_finite D c₀ w a x y hw ha]
            exact le_max_right _ _
  · cases hw : D w with
    | bot =>
        rw [clipIncrement_dead D c₀ w a hw]
        linarith
    | coe x =>
        cases ha : D (w ++ [a]) with
        | bot =>
            rw [clipIncrement_newly_dead D c₀ w a (by simp [hw]) ha]
            linarith
        | coe y =>
            rw [clipIncrement_finite D c₀ w a x y hw ha]
            have hδ := finite_delta_le D c₀ hfinite w a x y hw ha
            exact max_le (hδ.trans ((le_max_right 1 c₀).trans hC)) (by linarith)

/-- Finite sums commute with the canonical embedding from reals
to the bottom-extended additive monoid. -/
private theorem sumWithBotCoe {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : WithBot ℝ)) =
      ((∑ i ∈ s, f i : ℝ) : WithBot ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his, ih, WithBot.coe_add]

/-- A newly clipped edge consumes at least the total alphabet
increment budget. The other edges contribute at most the cap. -/
private theorem clipped_sum_of_edge {b : ℕ}
    (hb : 0 < b) (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (hfinite : ∀ w a, D w ≠ ⊥ →
      D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ))
    (w : List (Fin b)) (a₀ : Fin b)
    (hclip : clipIncrement D c₀ w a₀ = -clipSize b c₀) :
    (∑ a : Fin b, clipIncrement D c₀ w a) ≤ 0 := by
  classical
  let C := max 1 c₀
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hUpper (a : Fin b) : clipIncrement D c₀ w a ≤ C := by
    cases hw : D w with
    | bot =>
        rw [clipIncrement_dead D c₀ w a hw]
        exact hC
    | coe x =>
        cases ha : D (w ++ [a]) with
        | bot =>
            rw [clipIncrement_newly_dead D c₀ w a (by simp [hw]) ha]
            have hposB : 0 < clipSize b c₀ := clipSize_pos b hb c₀
            linarith
        | coe y =>
            rw [clipIncrement_finite D c₀ w a x y hw ha]
            have hd := finite_delta_le D c₀ hfinite w a x y hw ha
            have hposB : 0 < clipSize b c₀ := clipSize_pos b hb c₀
            exact max_le (hd.trans (le_max_right _ _))
              (by linarith)
  have hrest :
      (∑ a ∈ (Finset.univ : Finset (Fin b)).erase a₀,
        clipIncrement D c₀ w a) ≤ ((b : ℝ) - 1) * C := by
    calc
      _ ≤ ∑ _a ∈ (Finset.univ : Finset (Fin b)).erase a₀, C :=
        Finset.sum_le_sum (fun a _ => hUpper a)
      _ = ((b : ℝ) - 1) * C := by
        have hbOne : 1 ≤ b := hb
        simp [Finset.card_erase_of_mem (Finset.mem_univ a₀),
          Nat.cast_sub hbOne, C, nsmul_eq_mul]
  have hsplit :
      (∑ a : Fin b, clipIncrement D c₀ w a) =
        (∑ a ∈ (Finset.univ : Finset (Fin b)).erase a₀,
          clipIncrement D c₀ w a) +
          clipIncrement D c₀ w a₀ :=
    (Finset.sum_erase_add (Finset.univ : Finset (Fin b))
      (fun a => clipIncrement D c₀ w a)
      (Finset.mem_univ a₀)).symm
  rw [hsplit, hclip]
  dsimp only [clipSize] at *
  nlinarith [hrest]

/-- If no edge was clipped, all children of a finite parent have
finite values and their real increments have the original
extended-supermartingale bound. -/
private theorem unclipped_sum {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (hsm : LowerWordSupermartingale D)
    (w : List (Fin b)) (x : ℝ)
    (hw : D w = (x : WithBot ℝ))
    (hno : ∀ a : Fin b,
      clipIncrement D c₀ w a ≠ -clipSize b c₀) :
    (∑ a : Fin b, clipIncrement D c₀ w a) ≤ 0 := by
  classical
  let B := clipSize b c₀
  let f : Fin b → ℝ :=
    fun a => WithBot.unbotD 0 (D (w ++ [a]))
  have hchild (a : Fin b) : D (w ++ [a]) ≠ ⊥ := by
    intro ha
    exact hno a
      (clipIncrement_newly_dead D c₀ w a (by simp [hw]) ha)
  have hchildEq (a : Fin b) :
      D (w ++ [a]) = (f a : WithBot ℝ) := by
    cases ha : D (w ++ [a]) with
    | bot => exact (hchild a ha).elim
    | coe y => simp [f, ha]
  have hinc (a : Fin b) :
      clipIncrement D c₀ w a = f a - x := by
    cases ha : D (w ++ [a]) with
    | bot => exact (hchild a ha).elim
    | coe y =>
        have hlt : -B < y - x := by
          by_contra hn
          have hy : y - x ≤ -B := le_of_not_gt hn
          have heq : clipIncrement D c₀ w a = -B := by
            rw [clipIncrement_finite D c₀ w a x y hw ha,
              max_eq_right hy]
          exact hno a heq
        rw [clipIncrement_finite D c₀ w a x y hw ha,
          max_eq_left hlt.le]
        simp [f, ha]
  have hsmReal : (∑ a : Fin b, f a) ≤ (b : ℝ) * x := by
    have h := hsm w
    have hleft :
        (∑ a : Fin b, D (w ++ [a])) =
          ((∑ a : Fin b, f a : ℝ) : WithBot ℝ) := by
      calc
        _ = ∑ a : Fin b, (f a : WithBot ℝ) :=
          Finset.sum_congr rfl (fun a _ => hchildEq a)
        _ = _ := sumWithBotCoe (Finset.univ : Finset (Fin b)) f
    have hright :
        (∑ _a : Fin b, D w) =
          (((b : ℝ) * x : ℝ) : WithBot ℝ) := by
      calc
        _ = ∑ _a : Fin b, (x : WithBot ℝ) := by
          apply Finset.sum_congr rfl
          intro _ _
          exact hw
        _ = ((∑ _a : Fin b, x : ℝ) : WithBot ℝ) :=
          sumWithBotCoe (Finset.univ : Finset (Fin b)) (fun _ => x)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hleft, hright] at h
    exact WithBot.coe_le_coe.mp h
  have hsum :
      (∑ a : Fin b, clipIncrement D c₀ w a) =
        (∑ a : Fin b, f a) - (b : ℝ) * x := by
    simp_rw [hinc]
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  rw [hsum]
  linarith

/-- The clipped real process is a supermartingale under the uniform
letter law; bottom parents have zero outgoing increments. -/
private theorem clippedWordProcess_supermartingale {b : ℕ}
    (hb : 0 < b)
    (D : List (Fin b) → WithBot ℝ)
    (hsm : LowerWordSupermartingale D) (r c₀ : ℝ)
    (hfinite : ∀ w a, D w ≠ ⊥ →
      D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ)) :
    IsWordSupermartingale (clippedWordProcess D r c₀) := by
  intro w
  have hsum :
      (∑ a : Fin b, clipIncrement D c₀ w a) ≤ 0 := by
    cases hw : D w with
    | bot =>
        have hz : ∀ a : Fin b, clipIncrement D c₀ w a = 0 :=
          fun a => clipIncrement_dead D c₀ w a hw
        simp [hz]
    | coe x =>
        by_cases hc : ∃ a : Fin b,
            clipIncrement D c₀ w a = -clipSize b c₀
        · obtain ⟨a, ha⟩ := hc
          exact clipped_sum_of_edge hb D c₀ hfinite w a ha
        · exact unclipped_sum D c₀ hsm w x hw
            (fun a ha => hc ⟨a, ha⟩)
  calc
    (∑ a : Fin b, clippedWordProcess D r c₀ (w ++ [a])) =
        ∑ a : Fin b,
          (clippedWordProcess D r c₀ w + clipIncrement D c₀ w a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [clippedWordProcess_snoc]
    _ = (b : ℝ) * clippedWordProcess D r c₀ w +
          ∑ a : Fin b, clipIncrement D c₀ w a := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul]
    _ ≤ (b : ℝ) * clippedWordProcess D r c₀ w := by linarith

/-- Under the finite-parent bound, the all-parent bound holds
exactly when bottom is absorbing; no initial-value hypothesis is
needed. This is the absorbing repair for Proposition 16. -/
theorem allParentBound_iff_absorbsBottom {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (c₀ : ℝ)
    (hfinite : ∀ w a, D w ≠ ⊥ →
      D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ)) :
    (∀ w a, D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ)) ↔
      AbsorbsBottom D := by
  constructor
  · intro hall w a hw
    have h := hall w a
    rw [hw] at h
    simp only [WithBot.bot_add] at h
    exact le_bot_iff.mp h
  · intro habs w a
    by_cases hw : D w = ⊥
    · rw [hw, habs w a hw]
      simp
    · exact hfinite w a hw

/-- Along every finite or absorbing-bottom path, the clipped real
capital dominates the lower-extended capital. -/
theorem clippedWordProcess_dominates {b : ℕ}
    (D : List (Fin b) → WithBot ℝ) (r c₀ : ℝ)
    (hroot : D [] = (r : WithBot ℝ))
    (habsorb : AbsorbsBottom D) :
    ∀ w, D w ≤ (clippedWordProcess D r c₀ w : WithBot ℝ) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      rw [hroot, clippedWordProcess_nil]
  | append_singleton w a ih =>
      cases hp : D w with
      | bot =>
          have hc := habsorb w a hp
          rw [hc]
          exact bot_le
      | coe x =>
          cases hc : D (w ++ [a]) with
          | bot =>
              exact bot_le
          | coe y =>
              have hparent : x ≤ clippedWordProcess D r c₀ w :=
                WithBot.coe_le_coe.mp (by simpa [hp] using ih)
              have hδ : y - x ≤ clipIncrement D c₀ w a := by
                rw [clipIncrement_finite D c₀ w a x y hp hc]
                exact le_max_left _ _
              rw [clippedWordProcess_snoc]
              exact WithBot.coe_le_coe.mpr (by linarith)

/-- Every clipped one-letter increment has absolute value at most
the positive uniform clipping scale. -/
private theorem clippedWordProcess_increments {b : ℕ}
    (hb : 0 < b)
    (D : List (Fin b) → WithBot ℝ) (r c₀ : ℝ)
    (hfinite : ∀ w a, D w ≠ ⊥ →
      D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ))
    (w : List (Fin b)) (a : Fin b) :
    |clippedWordProcess D r c₀ (w ++ [a]) -
      clippedWordProcess D r c₀ w| ≤ clipSize b c₀ := by
  rw [clippedWordProcess_snoc]
  simpa only [add_sub_cancel_left] using
    clipIncrement_abs_le hb D c₀ hfinite w a

private theorem wordProb_le_of_imp {b N : ℕ}
    (P Q : (Fin N → Fin b) → Prop)
    (hPQ : ∀ w, P w → Q w) :
    wordProb N P ≤ wordProb N Q := by
  classical
  have hsubset :
      (Finset.univ.filter P : Finset (Fin N → Fin b)) ⊆
        Finset.univ.filter Q := by
    intro w hw
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, hPQ w (Finset.mem_filter.mp hw).2⟩
  have hcard :
      ((Finset.univ.filter P : Finset (Fin N → Fin b)).card : ℝ) ≤
        ((Finset.univ.filter Q : Finset (Fin N → Fin b)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hbReal : (0 : ℝ) ≤ b := by positivity
  unfold wordProb
  exact div_le_div_of_nonneg_right hcard (pow_nonneg hbReal N)

/-- Repaired Proposition 16 of Bienvenu–Cifuentes–Gimbert, pp. 14–15:
an absorbing lower-extended supermartingale with uniformly bounded
positive increments has a Gaussian upper tail under uniform words. -/
theorem propositionSixteen_absorbing {b N : ℕ} (hb : 0 < b)
    (D : List (Fin b) → WithBot ℝ)
    (hsm : LowerWordSupermartingale D)
    (r c₀ θ : ℝ) (hroot : D [] = (r : WithBot ℝ))
    (hup : ∀ w a, D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ))
    (hN : 0 < N) (hθ : 0 < θ) :
    wordProb N
      (fun w => ((r + θ : ℝ) : WithBot ℝ) < D (List.ofFn w)) ≤
      Real.exp (-θ ^ 2 /
        (2 * (b : ℝ) ^ 2 * (max 1 c₀) ^ 2 * (N : ℝ))) := by
  classical
  let T := clippedWordProcess D r c₀
  let B := clipSize b c₀
  have hB : 0 < B := clipSize_pos b hb c₀
  have hfinite : ∀ w a, D w ≠ ⊥ →
      D (w ++ [a]) ≤ D w + (c₀ : WithBot ℝ) :=
    fun w a _ => hup w a
  have habsorb : AbsorbsBottom D :=
    (allParentBound_iff_absorbsBottom D c₀ hfinite).mp hup
  have hdom : ∀ w, D w ≤ (T w : WithBot ℝ) :=
    clippedWordProcess_dominates D r c₀ hroot habsorb
  have hTsm : IsWordSupermartingale T :=
    clippedWordProcess_supermartingale hb D hsm r c₀ hfinite
  have hTinc : ∀ w : List (Fin b), ∀ a : Fin b,
      |T (w ++ [a]) - T w| ≤ B :=
    clippedWordProcess_increments hb D r c₀ hfinite
  let P : (Fin N → Fin b) → Prop :=
    fun w => ((r + θ : ℝ) : WithBot ℝ) < D (List.ofFn w)
  let Q : (Fin N → Fin b) → Prop :=
    fun w => θ < T (List.ofFn w) - T []
  have hTroot : T [] = r := clippedWordProcess_nil D r c₀
  have hPQ : ∀ w, P w → Q w := by
    intro w hp
    have hext : ((r + θ : ℝ) : WithBot ℝ) <
        (T (List.ofFn w) : WithBot ℝ) :=
      lt_of_lt_of_le hp (hdom _)
    have hreal : r + θ < T (List.ofFn w) :=
      WithBot.coe_lt_coe.mp hext
    dsimp [Q]
    rw [hTroot]
    linarith
  have hmono :
      wordProb N P ≤ wordProb N Q :=
    wordProb_le_of_imp P Q hPQ
  have hAzuma :
      wordProb N Q ≤
        Real.exp (-θ ^ 2 / (2 * ∑ k ∈ Finset.range N, (B ^ 2))) := by
    exact wordSupermartingale_azuma hb T hTsm
      (fun _ : ℕ => B) (fun _ => hB)
      (by intro w a; exact hTinc w a)
      N hN θ hθ
  have hsum :
      (∑ k ∈ Finset.range N, (B ^ 2)) = (N : ℝ) * B ^ 2 := by
    simp [nsmul_eq_mul]
  have hden :
      2 * ((N : ℝ) * B ^ 2) =
        2 * (b : ℝ) ^ 2 * (max 1 c₀) ^ 2 * (N : ℝ) := by
    dsimp [B, clipSize]
    ring
  have hfinal := hmono.trans hAzuma
  change wordProb N P ≤ _ 
  rw [hsum, hden] at hfinal
  exact hfinal

end Agafonov

#print axioms Agafonov.allParentBound_iff_absorbsBottom
#print axioms Agafonov.clippedWordProcess_dominates
#print axioms Agafonov.propositionSixteen_absorbing
