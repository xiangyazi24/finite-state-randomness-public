import Agafonov.Holzer.UnaryAlgInitWidth
import Agafonov.Holzer.UnaryAlgStepA

/-!
# Initial register layout for the unary hierarchy

The decoded width and code are kept in their own registers. The virtual
anchor is one cell from the left marker, and the head map starts as the
identity. These are the entry data for the simulation in Holzer's Theorem 17.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n : ℕ}

/-- Scalar registers during the width and table-header decoder. -/
def headerRegs (n w e q x f : ℕ) : Fin (Rn n) → ℕ := fun r =>
  if r = rWd n then w else if r = rE0 n then e else if r = rQ n then q
  else if r = rX n then x else if r = rV n then f else 0

/-- Only the width is present before reading the header. -/
theorem headerRegs_seed (n w : ℕ) : headerRegs n w 0 0 0 0 = (widthSeed n w).reg := by
  funext r
  by_cases hr : r = rWd n <;> simp [headerRegs, widthSeed, hr]

/-- The header assignments leave the expression temporaries clear. -/
theorem headerRegs_clean (n w e q x f : ℕ) :
    Ex.Clean (envR n) 0 (headerRegs n w e q x f) := by
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := omega) [headerRegs, envR, rg_eq_iff]
  · simp (disch := omega) [headerRegs, envR, rg_eq_iff]
  · intro i _ hi
    change i < 12 at hi
    simp (disch := omega) [headerRegs, envR, rg_eq_iff]
    split_ifs <;> omega

/-- The width coordinate of the header layout. -/
@[simp] theorem headerRegs_width (n w e q x f : ℕ) :
    headerRegs n w e q x f (rWd n) = w := by simp [headerRegs]

/-- The code coordinate of the header layout. -/
@[simp] theorem headerRegs_code (n w e q x f : ℕ) :
    headerRegs n w e q x f (rE0 n) = e := by
  simp (disch := omega) [headerRegs, rg_eq_iff]

/-- The state-count coordinate of the header layout. -/
@[simp] theorem headerRegs_count (n w e q x f : ℕ) :
    headerRegs n w e q x f (rQ n) = q := by
  simp (disch := omega) [headerRegs, rg_eq_iff]

/-- The shifting coordinate of the header layout. -/
@[simp] theorem headerRegs_bits (n w e q x f : ℕ) :
    headerRegs n w e q x f (rX n) = x := by
  simp (disch := omega) [headerRegs, rg_eq_iff]

/-- The loop flag of the header layout. -/
@[simp] theorem headerRegs_flag (n w e q x f : ℕ) :
    headerRegs n w e q x f (rV n) = f := by
  simp (disch := omega) [headerRegs, rg_eq_iff]

/-- Updating the code changes only its coordinate. -/
theorem headerRegs_update_code (n w e q x f v : ℕ) :
    Function.update (headerRegs n w e q x f) (rE0 n) v = headerRegs n w v q x f := by
  funext r
  by_cases h : r = rE0 n
  · subst r; simp
  · simp [headerRegs, h]

/-- Updating the state count changes only its coordinate. -/
theorem headerRegs_update_count (n w e q x f v : ℕ) :
    Function.update (headerRegs n w e q x f) (rQ n) v = headerRegs n w e v x f := by
  funext r
  by_cases h : r = rQ n
  · subst r; simp
  · simp [headerRegs, h]

/-- Updating the shifting coordinate changes only that coordinate. -/
theorem headerRegs_update_bits (n w e q x f v : ℕ) :
    Function.update (headerRegs n w e q x f) (rX n) v = headerRegs n w e q v f := by
  funext r
  by_cases h : r = rX n
  · subst r; simp
  · simp [headerRegs, h]

/-- Updating the loop flag changes only its coordinate. -/
theorem headerRegs_update_flag (n w e q x f v : ℕ) :
    Function.update (headerRegs n w e q x f) (rV n) v = headerRegs n w e q x v := by
  funext r
  by_cases h : r = rV n
  · subst r; simp
  · simp [headerRegs, h]

/-- Write the location-to-head identity in increasing order. -/
def seedHeads (n : ℕ) : ℕ → (Fin (Rn n) → ℕ) → Fin (Rn n) → ℕ
  | 0, ρ => ρ
  | j + 1, ρ => Function.update (seedHeads n j ρ) (rHd n j) j

private theorem seedHeads_read {i j : ℕ} {ρ : Fin (Rn n) → ℕ} (hi : i ≤ n + 1)
    (hj : j ≤ n) :
    seedHeads n i ρ (rHd n j) = if j < i then j else ρ (rHd n j) := by
  induction i with
  | zero => simp [seedHeads]
  | succ i ih =>
    have hi' : i ≤ n := by omega
    by_cases hji : j = i
    · subst j; simp [seedHeads]
    · have hne : rHd n j ≠ rHd n i := rg_ne (by omega) (by omega) (by omega)
      rw [seedHeads, Function.update_of_ne hne, ih (by omega)]
      have hlt : j < i ↔ j < i + 1 := by omega
      simp only [hlt]

private theorem seedHeads_frame {i : ℕ} {ρ : Fin (Rn n) → ℕ} {r : Fin (Rn n)}
    (h : ∀ j < i, r ≠ rHd n j) : seedHeads n i ρ r = ρ r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [seedHeads, Function.update_of_ne (h i (by omega))]
    exact ih (fun j hj => h j (by omega))

/-- The exact register and slot entry for the main loop. -/
def startRM (n w e : ℕ) : RMState (Rn n) n :=
  ⟨seedHeads n (n + 1) (Function.update (headerRegs n w e (codeQ e) 0 0) (rE n) 1),
    fun _ => 1⟩

/-- The initial location-to-head map is the identity. -/
theorem startRM_head (n w e : ℕ) (j : Fin (n + 1)) :
    (startRM n w e).reg (rHd n j.val) = j.val := by
  have hj := j.isLt
  change seedHeads n (n + 1) _ (rHd n j.val) = j.val
  rw [seedHeads_read le_rfl (by omega), if_pos hj]

private theorem startRM_scalar {i : ℕ} (hi : i < 80) (hE : i ≠ 2) (w e : ℕ) :
    (startRM n w e).reg (rg n i) = headerRegs n w e (codeQ e) 0 0 (rg n i) := by
  change seedHeads n (n + 1) _ (rg n i) = _
  have hf : ∀ j < n + 1, rg n i ≠ rHd n j := by
    intro j hj
    exact rg_ne (by omega) (by omega) (by omega)
  rw [seedHeads_frame hf]
  exact Function.update_of_ne (rg_ne (by omega) (by omega) hE) _ _

/-- The initial width is the power exponent. -/
theorem startRM_width (n w e : ℕ) : (startRM n w e).reg (rWd n) = w :=
  (startRM_scalar (by omega) (by omega) w e).trans (headerRegs_width n w e _ 0 0)

/-- The initial code is the odd part of the power exponent. -/
theorem startRM_code (n w e : ℕ) : (startRM n w e).reg (rE0 n) = e :=
  (startRM_scalar (by omega) (by omega) w e).trans (headerRegs_code n w e _ 0 0)

/-- The initial state count is the decoded table header. -/
theorem startRM_count (n w e : ℕ) : (startRM n w e).reg (rQ n) = codeQ e :=
  (startRM_scalar (by omega) (by omega) w e).trans (headerRegs_count n w e _ 0 0)

/-- The simulated control starts at state zero, at phase zero, on the left side. -/
theorem startRM_control (n w e : ℕ) :
    (startRM n w e).reg (rS n) = 0 ∧ (startRM n w e).reg (rM n) = 0 ∧
    (startRM n w e).reg (rAl n) = 0 ∧ (startRM n w e).reg (rE n) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [startRM_scalar (by omega) (by omega)]
    simp (disch := omega) [headerRegs, rg_eq_iff]
  · rw [startRM_scalar (by omega) (by omega)]
    simp (disch := omega) [headerRegs, rg_eq_iff]
  · rw [startRM_scalar (by omega) (by omega)]
    simp (disch := omega) [headerRegs, rg_eq_iff]
  · change seedHeads n (n + 1) _ (rE n) = 1
    have hf : ∀ j < n + 1, rE n ≠ rHd n j := by
      intro j hj
      exact rg_ne (by omega) (by omega) (by omega)
    rw [seedHeads_frame hf]
    exact Function.update_self _ _ _

/-- The main loop returns its Boolean result via this register. -/
abbrev rAccept (n : ℕ) : Fin (Rn n) := rOut n

private theorem ones_le (x : ℕ) : ones x ≤ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [ones]
    by_cases hx : x % 2 = 1
    · rw [dif_pos hx]
      have := ih (x / 2) (by omega)
      omega
    · rw [dif_neg hx]; omega

/-- The decoded state count is bounded by the table code. -/
theorem codeQ_le_code (e : ℕ) : codeQ e ≤ e :=
  (ones_le (e / 2)).trans (Nat.div_le_self _ _)

#print axioms codeQ_le_code
#print axioms headerRegs_seed
#print axioms headerRegs_clean
#print axioms headerRegs_width
#print axioms headerRegs_code
#print axioms headerRegs_count
#print axioms headerRegs_bits
#print axioms headerRegs_flag
#print axioms headerRegs_update_code
#print axioms headerRegs_update_count
#print axioms headerRegs_update_bits
#print axioms headerRegs_update_flag
#print axioms startRM_head
#print axioms startRM_width
#print axioms startRM_code
#print axioms startRM_count
#print axioms startRM_control

end Agafonov.Holzer.Alg
