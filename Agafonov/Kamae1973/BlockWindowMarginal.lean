import Agafonov.Kamae1973.BlockFamilyDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Marginals of finite block windows

A consistent, shift-invariant family of finite block laws assigns the same
probability to a cylinder when it is computed inside any longer block. The
prefix identity follows by summing over the final letter and using right
consistency. The window identity follows by summing over the initial letters
and using shift invariance. These are the finite-cylinder conventions in
Kamae (1973), §1.1.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

namespace BlockFamily

/-- Summing over a final letter leaves the law of a prefix unchanged.
This is the finite-prefix cylinder identity in Kamae (1973), §1.1. -/
theorem sum_law_mul_prefix {C : Type*} [Fintype C]
    (μ : BlockFamily C) {M L : ℕ} (h : M ≤ L)
    (f : (Fin M → C) → ℝ) :
    (∑ w : Fin L → C,
      μ.law L w * f (fun j => w (Fin.castLE h j))) =
      ∑ v : Fin M → C, μ.law M v * f v := by
  classical
  induction L generalizing M f with
  | zero =>
      have hM : M = 0 := by omega
      subst M
      have hcast (w : Fin 0 → C) :
          (fun j : Fin 0 => w (Fin.castLE h j)) = w := by
        funext j
        exact Fin.elim0 j
      rw [Fintype.sum_unique, Fintype.sum_unique, hcast]
  | succ L ih =>
      by_cases hML : M ≤ L
      · have hprefix (w : Fin L → C) (c : C) :
            (fun j : Fin M =>
              Fin.snoc (α := fun _ => C) w c (Fin.castLE h j)) =
              (fun j : Fin M => w (Fin.castLE hML j)) := by
          funext j
          have hidx :
              Fin.castLE h j = (Fin.castLE hML j).castSucc := Fin.ext rfl
          rw [hidx, Fin.snoc_castSucc]
        have hsnoc (w : Fin L → C) (c : C) :
            Fin.snocEquiv (fun _ : Fin (L + 1) => C) (c, w) =
              Fin.snoc (α := fun _ => C) w c := by
          funext j
          simp only [Fin.snocEquiv_apply]
        calc
          (∑ w : Fin (L + 1) → C,
              μ.law (L + 1) w * f (fun j => w (Fin.castLE h j))) =
            ∑ cw : C × (Fin L → C),
              μ.law (L + 1)
                (Fin.snocEquiv (fun _ : Fin (L + 1) => C) cw) *
                f (fun j =>
                  (Fin.snocEquiv (fun _ : Fin (L + 1) => C) cw)
                    (Fin.castLE h j)) := by
                  exact ((Fin.snocEquiv (fun _ : Fin (L + 1) => C)).sum_comp
                    (fun w => μ.law (L + 1) w *
                      f (fun j => w (Fin.castLE h j)))).symm
          _ = ∑ w : Fin L → C, ∑ c : C,
                μ.law (L + 1) (Fin.snoc (α := fun _ => C) w c) *
                  f (fun j =>
                    Fin.snoc (α := fun _ => C) w c (Fin.castLE h j)) := by
                  rw [Fintype.sum_prod_type, Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro w _
                  apply Finset.sum_congr rfl
                  intro c _
                  rw [hsnoc w c]
          _ = ∑ w : Fin L → C, ∑ c : C,
                μ.law (L + 1) (Fin.snoc (α := fun _ => C) w c) *
                  f (fun j => w (Fin.castLE hML j)) := by
                  apply Finset.sum_congr rfl
                  intro w _
                  apply Finset.sum_congr rfl
                  intro c _
                  rw [hprefix w c]
          _ = ∑ w : Fin L → C,
                μ.law L w * f (fun j => w (Fin.castLE hML j)) := by
                  apply Finset.sum_congr rfl
                  intro w _
                  calc
                    (∑ c : C,
                        μ.law (L + 1) (Fin.snoc (α := fun _ => C) w c) *
                          f (fun j => w (Fin.castLE hML j))) =
                        (∑ c : C,
                          μ.law (L + 1) (Fin.snoc (α := fun _ => C) w c)) *
                          f (fun j => w (Fin.castLE hML j)) := by
                            rw [← Finset.sum_mul]
                    _ = μ.law L w *
                          f (fun j => w (Fin.castLE hML j)) := by
                            rw [μ.prefix_consistent L w]
          _ = ∑ v : Fin M → C, μ.law M v * f v :=
                ih hML f
      · have hEq : M = L + 1 := by omega
        subst M
        have hcast (w : Fin (L + 1) → C) :
            (fun j : Fin (L + 1) => w (Fin.castLE h j)) = w := by
          funext j
          exact congrArg w (Fin.ext rfl)
        simp only [hcast]

/-- Summing over an initial block leaves the law of a following window
unchanged. The proof first removes the initial letter by shift invariance,
then iterates and applies the prefix identity. Kamae (1973), §1.1. -/
private theorem sum_law_mul_window_exact {C : Type*} [Fintype C]
    (μ : BlockFamily C) (M i : ℕ) (f : (Fin M → C) → ℝ) :
    (∑ w : Fin (M + i) → C,
      μ.law (M + i) w *
        f (fun j => w ⟨i + j.val, by omega⟩)) =
      ∑ v : Fin M → C, μ.law M v * f v := by
  classical
  induction i with
  | zero =>
      change
        (∑ w : Fin M → C,
          μ.law M w * f (fun j : Fin M => w ⟨0 + j.val, by omega⟩)) =
          ∑ v : Fin M → C, μ.law M v * f v
      have hwindow (w : Fin M → C) :
          (fun j : Fin M => w ⟨0 + j.val, by omega⟩) = w := by
        funext j
        exact congrArg w (Fin.ext (Nat.zero_add _))
      calc
        (∑ w : Fin M → C,
            μ.law M w * f (fun j : Fin M => w ⟨0 + j.val, by omega⟩)) =
          ∑ w : Fin M → C, μ.law M w * f w := by
            apply Finset.sum_congr rfl
            intro w _
            rw [hwindow w]
        _ = ∑ v : Fin M → C, μ.law M v * f v := rfl
  | succ i ih =>
      have hleft (j : Fin M) : i + 1 + j.val < (M + i) + 1 := by
        calc
          i + 1 + j.val < i + 1 + M :=
            Nat.add_lt_add_left j.isLt (i + 1)
          _ = (M + i) + 1 := by omega
      have hright (j : Fin M) : i + j.val < M + i := by
        calc
          i + j.val < i + M := Nat.add_lt_add_left j.isLt i
          _ = M + i := Nat.add_comm _ _
      change
        (∑ w : Fin ((M + i) + 1) → C,
          μ.law ((M + i) + 1) w *
            f (fun j : Fin M => w ⟨i + 1 + j.val, hleft j⟩)) =
          ∑ v : Fin M → C, μ.law M v * f v
      have hwindow (c : C) (w : Fin (M + i) → C) :
          (fun j : Fin M =>
            Fin.cons (α := fun _ => C) c w ⟨i + 1 + j.val, hleft j⟩) =
          (fun j : Fin M => w ⟨i + j.val, hright j⟩) := by
        funext j
        have hidx :
            (⟨i + 1 + j.val, hleft j⟩ : Fin ((M + i) + 1)) =
              (⟨i + j.val, hright j⟩ : Fin (M + i)).succ := by
          apply Fin.ext
          change i + 1 + j.val = i + j.val + 1
          omega
        rw [hidx, Fin.cons_succ]
      have hcons (c : C) (w : Fin (M + i) → C) :
          Fin.consEquiv (fun _ : Fin ((M + i) + 1) => C) (c, w) =
            Fin.cons (α := fun _ => C) c w := by
        funext j
        simp only [Fin.consEquiv_apply]
      calc
        (∑ w : Fin ((M + i) + 1) → C,
            μ.law ((M + i) + 1) w *
              f (fun j : Fin M => w ⟨i + 1 + j.val, hleft j⟩)) =
          ∑ cw : C × (Fin (M + i) → C),
            μ.law ((M + i) + 1)
              (Fin.consEquiv (fun _ : Fin ((M + i) + 1) => C) cw) *
              f (fun j : Fin M =>
                (Fin.consEquiv (fun _ : Fin ((M + i) + 1) => C) cw)
                  ⟨i + 1 + j.val, hleft j⟩) := by
                    exact ((Fin.consEquiv
                      (fun _ : Fin ((M + i) + 1) => C)).sum_comp
                      (fun w => μ.law ((M + i) + 1) w *
                        f (fun j : Fin M => w ⟨i + 1 + j.val, hleft j⟩))).symm
        _ = ∑ w : Fin (M + i) → C, ∑ c : C,
              μ.law ((M + i) + 1)
                (Fin.cons (α := fun _ => C) c w) *
                f (fun j : Fin M =>
                  Fin.cons (α := fun _ => C) c w ⟨i + 1 + j.val, hleft j⟩) := by
                    rw [Fintype.sum_prod_type, Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro w _
                    apply Finset.sum_congr rfl
                    intro c _
                    rw [hcons c w]
        _ = ∑ w : Fin (M + i) → C, ∑ c : C,
              μ.law ((M + i) + 1) (Fin.cons (α := fun _ => C) c w) *
                f (fun j : Fin M => w ⟨i + j.val, hright j⟩) := by
                    apply Finset.sum_congr rfl
                    intro w _
                    apply Finset.sum_congr rfl
                    intro c _
                    rw [hwindow c w]
        _ = ∑ w : Fin (M + i) → C,
              (∑ c : C,
                μ.law ((M + i) + 1) (Fin.cons (α := fun _ => C) c w)) *
                f (fun j : Fin M => w ⟨i + j.val, hright j⟩) := by
                    apply Finset.sum_congr rfl
                    intro w _
                    rw [← Finset.sum_mul]
        _ = ∑ w : Fin (M + i) → C,
              μ.law (M + i) w *
                f (fun j : Fin M => w ⟨i + j.val, hright j⟩) := by
                    apply Finset.sum_congr rfl
                    intro w _
                    rw [μ.shift_invariant (M + i) w]
        _ = ∑ v : Fin M → C, μ.law M v * f v := ih

/-- A cylinder probability computed from a longer block law agrees with
its probability in the shorter prefix law. This is the finite-prefix
marginal identity in Kamae (1973), §1.1. -/
theorem sum_law_mul_window {C : Type*} [Fintype C]
    (μ : BlockFamily C) {i M L : ℕ} (h : i + M ≤ L)
    (f : (Fin M → C) → ℝ) :
    (∑ w : Fin L → C,
      μ.law L w * f (fun j => w ⟨i + j.val, by omega⟩)) =
      ∑ v : Fin M → C, μ.law M v * f v := by
  classical
  have hprefix : M + i ≤ L := by omega
  have hwindowBound (j : Fin M) : i + j.val < M + i := by
    calc
      i + j.val < i + M := Nat.add_lt_add_left j.isLt i
      _ = M + i := Nat.add_comm _ _
  let g : (Fin (M + i) → C) → ℝ :=
    fun u => f (fun j => u ⟨i + j.val, hwindowBound j⟩)
  have hwindow (w : Fin L → C) :
      g (fun j : Fin (M + i) => w (Fin.castLE hprefix j)) =
        f (fun j : Fin M => w ⟨i + j.val, by omega⟩) := by
    dsimp only [g]
    apply congrArg f
    funext j
    exact congrArg w (Fin.ext rfl)
  calc
    (∑ w : Fin L → C,
        μ.law L w * f (fun j => w ⟨i + j.val, by omega⟩)) =
      ∑ w : Fin L → C,
        μ.law L w * g (fun j => w (Fin.castLE hprefix j)) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [hwindow w]
    _ = ∑ u : Fin (M + i) → C, μ.law (M + i) u * g u :=
      BlockFamily.sum_law_mul_prefix μ hprefix g
    _ = ∑ v : Fin M → C, μ.law M v * f v :=
      sum_law_mul_window_exact μ M i f

end BlockFamily
end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.BlockFamily.sum_law_mul_prefix
#print axioms Agafonov.Kamae1973.BlockFamily.sum_law_mul_window
