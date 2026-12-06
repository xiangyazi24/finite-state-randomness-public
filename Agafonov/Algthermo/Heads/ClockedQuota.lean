module
public import Agafonov.Algthermo.QuotaTiming
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-!
# Clocked block selection

The head-product sharpness selector in *Selection-based multi-head
Kamae–Weiss* (§3.10.1) chooses one address per block. Trailing positions
advance periodically and the next address is cached on the last read of
the preceding block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

def blockPhase {L : ℕ} (hL : 0 < L) (n : ℕ) : Fin L :=
  ⟨n % L, Nat.mod_lt _ hL⟩

private theorem blockPhase_succ {L : ℕ} (hL : 0 < L) (n : ℕ) :
    blockPhase hL ((blockPhase hL n).val + 1) = blockPhase hL (n + 1) := by
  apply Fin.ext
  change (n % L + 1) % L = (n + 1) % L
  rw [Nat.add_mod n 1 L, Nat.add_mod (n % L) 1 L, Nat.mod_mod]

/-- The fixed-block selector uses only the phase for moving its tails, and
only the cached address for selecting the pre-read leader letter. -/
def clockedAddressRule {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) : SelectionRule 2 k (Fin (L * L)) where
  start := finProdFinEquiv (blockPhase hL 0, blockPhase hL 0)
  accepts s := decide ((finProdFinEquiv.symm s).1 = (finProdFinEquiv.symm s).2)
  step s v :=
    let old := finProdFinEquiv.symm s
    let next := blockPhase hL (old.1.val + 1)
    (finProdFinEquiv (next, if next.val = 0 then address v.1 else old.2),
      fun i => decide (old.1.val % period i = 0))

private theorem addressRule_virtual_phase {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (w : List (View 2 k)) :
    (finProdFinEquiv.symm ((clockedAddressRule hL period address).virtualState w)).1 =
      blockPhase hL w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [SelectionRule.virtualState, clockedAddressRule]
  | append_singleton w v ih =>
    simp only [SelectionRule.virtualState, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton] at *
    change (finProdFinEquiv.symm (finProdFinEquiv
      (blockPhase hL ((finProdFinEquiv.symm _).1.val + 1), _))).1 = _
    rw [Equiv.symm_apply_apply, ih, blockPhase_succ]

/-- The vector of movements is periodic on every virtual observation history
when each head period divides the block length. -/
theorem clockedAddressRule_clocked {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (hperiod : ∀ i, period i ∣ L) (address : (Fin k → Fin 2) → Fin L) :
    (clockedAddressRule hL period address).clocked := by
  let move : ℕ → Fin k → Bool := fun n i => decide (n % period i = 0)
  refine ⟨move, ⟨0, L, hL, ?_⟩, ?_⟩
  · intro n _
    funext i
    have hmod : (n + L) % period i = n % period i := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hperiod i), Nat.add_zero, Nat.mod_mod]
    simp [move, hmod]
  · intro w v
    funext i
    change decide ((finProdFinEquiv.symm
      ((clockedAddressRule hL period address).virtualState w)).1.val % period i = 0) = _
    rw [addressRule_virtual_phase]
    change decide ((w.length % L) % period i = 0) = _
    rw [Nat.mod_mod_of_dvd _ (hperiod i)]

private theorem addressRule_phase {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) (n : ℕ) :
    (finProdFinEquiv.symm ((clockedAddressRule hL period address).run x n).1).1 =
      blockPhase hL n := by
  induction n with
  | zero => simp [SelectionRule.run, clockedAddressRule]
  | succ n ih =>
    rw [SelectionRule.run]
    change (finProdFinEquiv.symm (finProdFinEquiv
      (blockPhase hL ((finProdFinEquiv.symm _).1.val + 1), _))).1 = _
    rw [Equiv.symm_apply_apply, ih, blockPhase_succ]

/-- The position at physical time `n` for a tail with period `d`.
The first move is made during the read at time zero. -/
def clockPosition (d n : ℕ) : ℕ := (n + (d - 1)) / d

private theorem clockPosition_succ {d : ℕ} (hd : 0 < d) (n : ℕ) :
    clockPosition d (n + 1) = clockPosition d n + if n % d = 0 then 1 else 0 := by
  unfold clockPosition
  rw [show n + 1 + (d - 1) = n + d by omega, Nat.add_div_right _ hd,
    Nat.add_div hd, Nat.div_eq_of_lt (show d - 1 < d by omega), Nat.add_zero,
    Nat.mod_eq_of_lt (show d - 1 < d by omega)]
  have hmod := Nat.mod_lt n hd
  by_cases hzero : n % d = 0
  · simp [hzero, show ¬ d ≤ d - 1 by omega]
  · simp [hzero, show d ≤ n % d + (d - 1) by omega]

/-- A clock with movement at residue zero runs at the ceiling of the
physical time divided by its period. -/
theorem clockedAddressRule_position {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (hperiod : ∀ i, 0 < period i ∧ period i ∣ L) (address : (Fin k → Fin 2) → Fin L)
    (x : ℕ → Fin 2) (n : ℕ) (i : Fin k) :
    ((clockedAddressRule hL period address).run x n).2 i = clockPosition (period i) n := by
  induction n with
  | zero =>
    simp only [SelectionRule.run, clockPosition, Nat.zero_add]
    rw [Nat.div_eq_of_lt (by have := (hperiod i).1; omega)]
  | succ n ih =>
    rw [SelectionRule.run]
    change ((clockedAddressRule hL period address).run x n).2 i +
      (decide ((finProdFinEquiv.symm
        ((clockedAddressRule hL period address).run x n).1).1.val % period i = 0)).toNat = _
    rw [addressRule_phase, ih, clockPosition_succ (hperiod i).1]
    change clockPosition (period i) n + (decide ((n % L) % period i = 0)).toNat = _
    rw [Nat.mod_mod_of_dvd _ (hperiod i).2]
    by_cases h : n % period i = 0 <;> simp [h]

private theorem blockPhase_at {L : ℕ} (hL : 0 < L) (j u : ℕ) (hu : u < L) :
    blockPhase hL (j * L + u) = ⟨u, hu⟩ := by
  apply Fin.ext
  change (j * L + u) % L = u
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu]

/-- The cached address at the start of a block, before any cell in it is read. -/
def clockedBlockAddress {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) (j : ℕ) : Fin L :=
  (finProdFinEquiv.symm ((clockedAddressRule hL period address).run x (j * L)).1).2

/-- The next aligned block uses the tail tuple read at the final step of
the previous block. -/
theorem clockedBlockAddress_succ {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) (j : ℕ) :
    clockedBlockAddress hL period address x (j + 1) =
      address (fun i => x (((clockedAddressRule hL period address).run x
        ((j + 1) * L - 1)).2 i)) := by
  unfold clockedBlockAddress
  have ht : (j + 1) * L - 1 + 1 = (j + 1) * L := by
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos j) hL)
  conv_lhs => rw [← ht]
  rw [SelectionRule.run]
  change (finProdFinEquiv.symm (finProdFinEquiv
    (blockPhase hL ((finProdFinEquiv.symm _).1.val + 1), _))).2 = _
  rw [Equiv.symm_apply_apply, addressRule_phase, blockPhase_succ]
  simp [blockPhase, ht]

private theorem addressRule_address {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) (j u : ℕ) (hu : u < L) :
    (finProdFinEquiv.symm ((clockedAddressRule hL period address).run x (j * L + u)).1).2 =
      clockedBlockAddress hL period address x j := by
  induction u with
  | zero => simp [clockedBlockAddress]
  | succ u ih =>
    change (finProdFinEquiv.symm ((clockedAddressRule hL period address).run x
      ((j * L + u) + 1)).1).2 = _
    rw [SelectionRule.run]
    change (finProdFinEquiv.symm (finProdFinEquiv
      (blockPhase hL ((finProdFinEquiv.symm _).1.val + 1), _))).2 = _
    rw [Equiv.symm_apply_apply, addressRule_phase, blockPhase_succ]
    change (if (blockPhase hL (j * L + (u + 1))).val = 0 then _ else _) = _
    rw [blockPhase_at hL j (u + 1) hu]
    exact (ite_eq_right (Nat.succ_ne_zero u)).trans (ih (Nat.lt_of_succ_lt hu))

private theorem addressRule_keeps_at {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) (j u : ℕ) (hu : u < L) :
    (clockedAddressRule hL period address).accepts
      ((clockedAddressRule hL period address).run x (j * L + u)).1 = true ↔
      u = (clockedBlockAddress hL period address x j).val := by
  simp only [clockedAddressRule, decide_eq_true_eq]
  change (finProdFinEquiv.symm ((clockedAddressRule hL period address).run x (j * L + u)).1).1 =
    (finProdFinEquiv.symm ((clockedAddressRule hL period address).run x (j * L + u)).1).2 ↔ _
  rw [addressRule_phase, blockPhase_at hL j u hu, addressRule_address hL period address x j u hu]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

private theorem addressRule_count {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) (j u : ℕ) (hu : u ≤ L) :
    let R := clockedAddressRule hL period address
    let P := fun n => R.accepts (R.run x n).1 = true
    retained P (j * L + u) = retained P (j * L) +
      if (clockedBlockAddress hL period address x j).val < u then 1 else 0 := by
  let R := clockedAddressRule hL period address
  let P := fun n => R.accepts (R.run x n).1 = true
  let addr := (clockedBlockAddress hL period address x j).val
  change retained P (j * L + u) = retained P (j * L) + (if addr < u then 1 else 0)
  classical
  induction u with
  | zero => simp
  | succ u ih =>
    rw [← Nat.add_assoc, retained_succ, ih (Nat.le_of_succ_le hu)]
    have hkeep : P (j * L + u) ↔ u = addr := addressRule_keeps_at hL period address x j u hu
    rcases lt_trichotomy u addr with hlt | heq | hgt
    · have hn : ¬ u = addr := hlt.ne
      have ha : ¬ addr < u + 1 := by omega
      simp [hkeep, hn, ha, not_lt_of_ge hlt.le]
    · rw [ite_eq_left (hkeep.mpr heq), ite_eq_right (by omega : ¬ addr < u),
        ite_eq_left (by omega : addr < u + 1), Nat.add_zero]
    · have hn : ¬ u = addr := Ne.symm hgt.ne
      have ha : addr < u + 1 := by omega
      simp [hkeep, hn, ha, hgt]

/-- Every input realizes an exact quota of one letter per aligned block. -/
theorem clockedAddressRule_quota {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) :
    let R := clockedAddressRule hL period address
    let P := fun n => R.accepts (R.run x n).1 = true
    ∀ j, retained P ((j + 1) * L) = retained P (j * L) + 1 := by
  intro R P j
  rw [Nat.succ_mul]
  have h := addressRule_count hL period address x j L le_rfl
  dsimp only at h
  rw [ite_eq_left (clockedBlockAddress hL period address x j).isLt] at h
  exact h

/-- The tape at output rank `j` is the letter at the cached address of
physical block `j`, including the initial block. -/
theorem clockedAddressRule_output {k L : ℕ} (hL : 0 < L) (period : Fin k → ℕ)
    (address : (Fin k → Fin 2) → Fin L) (x : ℕ → Fin 2) (j : ℕ) :
    let R := clockedAddressRule hL period address
    let P := fun n => R.accepts (R.run x n).1 = true
    output x P j = x (j * L + (clockedBlockAddress hL period address x j).val) := by
  intro R P
  let a := clockedBlockAddress hL period address x j
  have hquota := clockedAddressRule_quota hL period address x
  have hboundary := quotaBoundaryCount P 0 L 1 (by simpa only [Nat.zero_add] using hquota) j
  have hzero : retained P 0 = 0 := by simp [retained]
  simp only [Nat.zero_add, Nat.mul_one, hzero] at hboundary
  have hcount := addressRule_count hL period address x j a.val a.isLt.le
  change retained P (j * L + a.val) = retained P (j * L) +
    (if a.val < a.val then 1 else 0) at hcount
  rw [ite_eq_right (lt_irrefl _), Nat.add_zero, hboundary] at hcount
  have hcount' : retained P (j * L + a.val) = j := hcount
  have hkeep : P (j * L + a.val) :=
    (addressRule_keeps_at hL period address x j a.val a.isLt).2 rfl
  simpa only [hcount'] using output_at_selected x P (j * L + a.val) hkeep

end Agafonov.Algthermo.Heads
