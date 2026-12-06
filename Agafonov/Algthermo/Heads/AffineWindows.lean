module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Separated affine coordinates

In the head-product sharpness construction (Selection-based multi-head
Kamae–Weiss, §3.10.1), the coordinates of one parity constraint have
separations linear in the group index. Each short read window therefore
sees at most one of its coordinates.
-/

namespace Agafonov.Algthermo.Heads

/-- Distinct offsets below the common translation period separate the
roles, and a positive slope separates the groups of each role. -/
theorem affineGroup_injective {d M : ℕ} (a b : Fin d → ℕ)
    (hM : 0 < M) (ha : ∀ i, 0 < a i) (hb : ∀ i, b i < M)
    (hbInj : Function.Injective b) :
    Function.Injective (fun z : ℕ × Fin d => M * (a z.2 * z.1) + b z.2) := by
  rintro ⟨m,i⟩ ⟨n,j⟩ he
  change M * (a i * m) + b i = M * (a j * n) + b j at he
  have hres := congrArg (fun x : ℕ => x % M) he
  have hrole : i = j := by
    apply hbInj
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (hb i), Nat.mod_eq_of_lt (hb j)] using hres
  subst j
  have hg : a i * m = a i * n :=
    Nat.mul_left_cancel hM (Nat.add_right_cancel he)
  exact congrArg (fun t : ℕ => (t,i)) (Nat.mul_left_cancel (ha i) hg)

/-- Fewer short windows than coordinates cannot contain an entire affine
constraint: each window contains at most one coordinate of the group. -/
theorem affineGroup_exists_unseen {d h B m W : ℕ} (a b : Fin d → ℕ)
    (ha : Function.Injective a) (hb : ∀ i, b i ≤ B)
    (hwidth : W + B < m) (hh : h < d) (p : Fin h → ℕ) :
    ∃ i, ∀ j, ¬ (p j ≤ a i * m + b i ∧ a i * m + b i ≤ p j + W) := by
  classical
  have hordered (i j : Fin d) (hij : a i < a j) :
      a i * m + b i + W < a j * m + b j := by
    have hsep := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at hsep
    have hi := hb i
    omega
  by_contra! hcovered
  choose window hwindow using hcovered
  have hinj : Function.Injective window := by
    intro i j hij
    have hi := hwindow i
    have hj := hwindow j
    rw [hij] at hi
    apply ha
    rcases lt_trichotomy (a i) (a j) with hlt | he | hgt
    · have hsep := hordered i j hlt
      omega
    · exact he
    · have hsep := hordered j i hgt
      omega
  have hcard := Fintype.card_le_of_injective window hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- A group visible in the block beginning at `n²` is eventually wider than
any of the block's read windows, even after a fixed offset allowance. -/
theorem affineGroup_square_window (A B : ℕ) {n m : ℕ}
    (hn : 4 * (A + B + 1) ≤ n) (hgroup : n * n ≤ A * m + B) :
    2 * n + 1 + B < m := by
  by_contra! hsmall
  have hm : m ≤ 3 * n := by omega
  have hupper := Nat.mul_le_mul_left A hm
  have hcoef : 3 * A + 1 ≤ n := by omega
  have hmult := Nat.mul_le_mul_right n hcoef
  have hid : A * (3 * n) + n = (3 * A + 1) * n := by ring
  omega

end Agafonov.Algthermo.Heads
