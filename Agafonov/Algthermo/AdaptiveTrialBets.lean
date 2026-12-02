import Agafonov.Algthermo.AdaptiveCapitalRate

namespace Agafonov.Algthermo

open scoped BigOperators

def trialGoodMass (b M : ℕ) : ℚ :=
  2 * (b : ℚ) ^ M - 1

def trialNodeMass (b M k : ℕ) (matched : Bool) : ℚ :=
  (b : ℚ) ^ k * trialGoodMass b M -
    (if matched then (b : ℚ) ^ M else 0)

def trialLetterBet {b : ℕ} (M k : ℕ) (matched : Bool)
    (e a : Fin b) : ℚ :=
  trialNodeMass b M k (matched && decide (a = e)) /
    trialNodeMass b M (k + 1) matched

private theorem trialPower_ge_one {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (1 : ℚ) ≤ (b : ℚ) ^ k := by
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      calc
        _ ≤ (b : ℚ) ^ k := ih
        _ = (b : ℚ) ^ k * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hb' (zero_le_one.trans ih)

private theorem trialPower_gt_one {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) :
    (1 : ℚ) < (b : ℚ) ^ M := by
  have hb' : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
  cases M with
  | zero => omega
  | succ m =>
      rw [pow_succ]
      calc
        _ < (b : ℚ) := hb'
        _ = 1 * (b : ℚ) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (trialPower_ge_one hb m) (zero_lt_one.trans hb').le

theorem trialGoodMass_pos {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) :
    0 < trialGoodMass b M := by
  have h := trialPower_gt_one hb hM
  unfold trialGoodMass
  apply sub_pos.mpr
  calc
    1 < (b : ℚ) ^ M := h
    _ = 1 * (b : ℚ) ^ M := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (zero_lt_one.trans h).le

theorem trialNodeMass_pos {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (k : ℕ) (matched : Bool) : 0 < trialNodeMass b M k matched := by
  cases matched with
  | false =>
      change 0 < (b : ℚ) ^ k * trialGoodMass b M - 0
      rw [sub_zero]
      exact mul_pos (zero_lt_one.trans_le (trialPower_ge_one hb k))
        (trialGoodMass_pos hb hM)
  | true =>
      change 0 < (b : ℚ) ^ k * trialGoodMass b M - (b : ℚ) ^ M
      calc
        0 < (b : ℚ) ^ M - 1 := sub_pos.mpr (trialPower_gt_one hb hM)
        _ = 1 * trialGoodMass b M - (b : ℚ) ^ M := by
          unfold trialGoodMass
          ring
        _ ≤ _ := sub_le_sub_right
          (mul_le_mul_of_nonneg_right (trialPower_ge_one hb k)
            (trialGoodMass_pos hb hM).le) _

theorem trialNodeMass_children {b : ℕ}
    (M k : ℕ) (matched : Bool) (e : Fin b) :
    (∑ a : Fin b, trialNodeMass b M k (matched && decide (a = e))) =
      trialNodeMass b M (k + 1) matched := by
  classical
  have hformula (a : Fin b) :
      trialNodeMass b M k (matched && decide (a = e)) =
        (b : ℚ) ^ k * trialGoodMass b M -
          (if matched = true ∧ a = e then (b : ℚ) ^ M else 0) := by
    cases matched <;> by_cases ha : a = e <;> simp [trialNodeMass, ha]
  have hpenalty :
      (∑ a : Fin b, if matched = true ∧ a = e then (b : ℚ) ^ M else 0) =
        (if matched then (b : ℚ) ^ M else 0) := by
    cases matched <;> simp
  calc
    _ = ∑ a : Fin b, ((b : ℚ) ^ k * trialGoodMass b M -
        (if matched = true ∧ a = e then (b : ℚ) ^ M else 0)) :=
      Finset.sum_congr rfl (fun a _ => hformula a)
    _ = (b : ℚ) * ((b : ℚ) ^ k * trialGoodMass b M) -
        (if matched then (b : ℚ) ^ M else 0) := by
      rw [Finset.sum_sub_distrib, hpenalty]
      simp
    _ = _ := by
      unfold trialNodeMass
      rw [pow_succ]
      ring

theorem trialLetterBet_pos {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (k : ℕ) (matched : Bool) (e a : Fin b) :
    0 < trialLetterBet M k matched e a :=
  div_pos (trialNodeMass_pos hb hM _ _) (trialNodeMass_pos hb hM _ _)

theorem trialLetterBet_fair {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (k : ℕ) (matched : Bool) (e : Fin b) :
    (∑ a : Fin b, trialLetterBet M k matched e a) = 1 := by
  unfold trialLetterBet
  rw [← Finset.sum_div, trialNodeMass_children]
  exact div_self (trialNodeMass_pos hb hM _ _).ne'

theorem trialNodeMass_root (b M : ℕ) :
    trialNodeMass b M M true =
      2 * (b : ℚ) ^ M * ((b : ℚ) ^ M - 1) := by
  change (b : ℚ) ^ M * (2 * (b : ℚ) ^ M - 1) - (b : ℚ) ^ M = _
  ring

theorem trialNodeMass_leaf_match (b M : ℕ) :
    trialNodeMass b M 0 true = (b : ℚ) ^ M - 1 := by
  change (b : ℚ) ^ 0 * (2 * (b : ℚ) ^ M - 1) - (b : ℚ) ^ M = _
  rw [pow_zero, one_mul]
  ring

theorem trialNodeMass_leaf_mismatch (b M : ℕ) :
    trialNodeMass b M 0 false = trialGoodMass b M := by
  change (b : ℚ) ^ 0 * trialGoodMass b M - 0 = _
  rw [pow_zero, one_mul, sub_zero]

/-- The conditional wagers telescope along an arbitrary physical
trial segment. The initial match flag may be either Boolean value. -/
theorem trialFactor_mass {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (e a : ℕ → Fin b) (f : ℕ → Bool) (m : ℕ) (hm : m ≤ M)
    (hf : ∀ i < m, f (i + 1) = (f i && decide (a i = e i))) :
    (∏ i ∈ Finset.range m,
      (b : ℚ) * trialLetterBet M (M - (i + 1)) (f i) (e i) (a i)) *
        trialNodeMass b M M (f 0) =
      (b : ℚ) ^ m * trialNodeMass b M (M - m) (f m) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hml : m ≤ M := by omega
      have hprev := ih hml (fun i hi => hf i (by omega))
      have hrem : M - (m + 1) + 1 = M - m := by omega
      have hflag := hf m (Nat.lt_succ_self m)
      have hden : trialNodeMass b M (M - m) (f m) ≠ 0 :=
        (trialNodeMass_pos hb hM _ _).ne'
      calc
        _ = ((∏ i ∈ Finset.range m,
            (b : ℚ) * trialLetterBet M (M - (i + 1)) (f i) (e i) (a i)) *
            trialNodeMass b M M (f 0)) *
            ((b : ℚ) * trialLetterBet M (M - (m + 1)) (f m) (e m) (a m)) := by
          rw [Finset.prod_range_succ]
          ring
        _ = ((b : ℚ) ^ m * trialNodeMass b M (M - m) (f m)) *
            ((b : ℚ) * trialLetterBet M (M - (m + 1)) (f m) (e m) (a m)) := by
          rw [hprev]
        _ = _ := by
          unfold trialLetterBet
          rw [hrem, ← hflag, pow_succ]
          field_simp [hden]

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trialGoodMass_pos
#print axioms Agafonov.Algthermo.trialNodeMass_pos
#print axioms Agafonov.Algthermo.trialNodeMass_children
#print axioms Agafonov.Algthermo.trialLetterBet_pos
#print axioms Agafonov.Algthermo.trialLetterBet_fair
#print axioms Agafonov.Algthermo.trialNodeMass_root
#print axioms Agafonov.Algthermo.trialNodeMass_leaf_match
#print axioms Agafonov.Algthermo.trialNodeMass_leaf_mismatch
#print axioms Agafonov.Algthermo.trialFactor_mass
