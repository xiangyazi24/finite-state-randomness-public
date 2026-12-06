module
public import Agafonov.Algthermo.Heads.ClockedQuota
@[expose] public section

/-!
# The power-of-two clock for head-product sharpness

In the selector of *Selection-based multi-head Kamae–Weiss* (§3.10.1),
trailer `i` supplies a flag from address `2^i * j` for block `j`. The
zero-offset candidate is selected exactly when every flag is zero, so a
parity constraint needs only one data cell per block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

def sharpnessPeriod {k : ℕ} (i : Fin k) : ℕ := 2^(k-i.val)

private theorem sharpnessPeriod_mul {k : ℕ} (i : Fin k) :
    sharpnessPeriod i * 2^i.val = 2^k := by
  unfold sharpnessPeriod
  rw [← pow_add, Nat.sub_add_cancel i.isLt.le]

private theorem sharpnessPeriod_lower {k : ℕ} (i : Fin k) : 2 ≤ sharpnessPeriod i := by
  change 2 ≤ 2^(k-i.val)
  have he : 1 ≤ k-i.val := by have := i.isLt; omega
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he

noncomputable def sharpnessAddress {k : ℕ} (flags : Fin k → Fin 2) : Fin (2^k) :=
  ⟨(if ∀ i, flags i = 0 then 0 else 1) % (2^k), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem sharpnessAddress_val {k : ℕ} (flags : Fin k → Fin 2) :
    (sharpnessAddress flags).val = if ∀ i, flags i = 0 then 0 else 1 := by
  unfold sharpnessAddress
  by_cases h : ∀ i, flags i = 0
  · simp [h]
  · have hk : 0 < k := by
      by_contra! hk
      have he : k = 0 := by omega
      subst k
      exact h (fun i => Fin.elim0 i)
    have hL : 1 < 2^k := by
      have ho : 2^1 ≤ (2 : ℕ)^k := Nat.pow_le_pow_right (by decide) hk
      omega
    simp [h, Nat.mod_eq_of_lt hL]

/-- A periodic `k`-trailer selector retaining one cell per block of length
`2^k`, with offset one used only when some trailing flag is one. -/
noncomputable def sharpnessSelector (k : ℕ) : SelectionRule 2 k (Fin ((2^k)*(2^k))) :=
  clockedAddressRule (Nat.two_pow_pos k) sharpnessPeriod sharpnessAddress

/-- Movement is clocked and quota holds uniformly, including `k=0`. -/
theorem sharpnessSelector_quota (k : ℕ) :
    let R := sharpnessSelector k
    R.clocked ∧ ∀ (x : ℕ → Fin 2) (j : ℕ),
      let P := fun n => R.accepts (R.run x n).1 = true
      retained P ((j+1)*2^k) = retained P (j*2^k) + 1 := by
  refine ⟨?_, ?_⟩
  · exact clockedAddressRule_clocked (Nat.two_pow_pos k) sharpnessPeriod
      (fun i => ⟨2^i.val, (sharpnessPeriod_mul i).symm⟩) sharpnessAddress
  · intro x
    exact clockedAddressRule_quota (Nat.two_pow_pos k) sharpnessPeriod sharpnessAddress x

private theorem sharpnessPosition_before_block {k : ℕ} (x : ℕ → Fin 2) (j : ℕ) (i : Fin k) :
    ((sharpnessSelector k).run x ((j+1)*2^k-1)).2 i = 2^i.val * (j+1) := by
  unfold sharpnessSelector
  have hperiod (a : Fin k) : 0 < sharpnessPeriod a ∧ sharpnessPeriod a ∣ 2^k :=
    ⟨(by have := sharpnessPeriod_lower a; omega), 2^a.val, (sharpnessPeriod_mul a).symm⟩
  rw [clockedAddressRule_position _ _ hperiod]
  let d := sharpnessPeriod i
  let m := 2^i.val * (j+1)
  have hd : 2 ≤ d := sharpnessPeriod_lower i
  have hp : 0 < d * m := Nat.mul_pos (by omega) (by dsimp [m]; positivity)
  have hprod : (j+1)*2^k = d * m := by
    rw [← sharpnessPeriod_mul i]
    dsimp [d, m]
    ring
  unfold clockPosition
  rw [hprod, show d * m - 1 + (d - 1) = d - 2 + d * m by omega,
    Nat.add_mul_div_left _ _ (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 2 < d),
    Nat.zero_add]

/-- At the positive output rank `j+1`, the lead bit comes from address
`(j+1)*2^k` if all the prescribed earlier flags are zero and from the
following address otherwise. -/
theorem sharpnessSelector_output_succ (k : ℕ) (x : ℕ → Fin 2) (j : ℕ) :
    let R := sharpnessSelector k
    let P := fun n => R.accepts (R.run x n).1 = true
    output x P (j+1) = x ((j+1)*2^k +
      if ∀ i : Fin k, x (2^i.val * (j+1)) = 0 then 0 else 1) := by
  intro R P
  let hL := Nat.two_pow_pos k
  have hout := clockedAddressRule_output hL sharpnessPeriod sharpnessAddress x (j + 1)
  dsimp only at hout
  change output x P (j+1) = _ at hout
  change output x P (j+1) = _
  have hflags : (∀ i : Fin k, x (((sharpnessSelector k).run x
      ((j + 1) * 2^k - 1)).2 i) = 0) ↔
      (∀ i : Fin k, x (2^i.val * (j + 1)) = 0) := by
    apply forall_congr'
    intro i
    rw [sharpnessPosition_before_block x j i]
  rw [hout, clockedBlockAddress_succ, sharpnessAddress_val]
  exact congrArg (fun u => x ((j + 1) * 2^k + u)) (if_congr hflags rfl rfl)

end Agafonov.Algthermo.Heads
