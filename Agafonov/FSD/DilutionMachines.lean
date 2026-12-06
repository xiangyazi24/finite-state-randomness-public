module
public import Agafonov.FSD.AccountCapital
@[expose] public section

/-!
# Phase-counter gamblers for dilution

Dai, Lathrop, Lutz and Mayordomo (2004), Lemma 6.5.
The padded machine pauses its source state and predicts each inserted zero.
The source machine reading a diluted gambler's data simulates the zero
suffix in its transition after the last data bit.
-/

namespace Agafonov.FSD

open scoped BigOperators

private def phaseState (G : Gambler) (b : ℕ) (q : Fin G.states) (i : Fin b) :
    Fin (G.states * b) := finProdFinEquiv (q, i)

private def nextPhase {b : ℕ} (hb : 0 < b) (i : Fin b) : Fin b :=
  ⟨(i.val + 1) % b, Nat.mod_lt _ hb⟩

private def paddedMachine (G : Gambler) (a b : ℕ) (hb : 0 < b) : Gambler where
  states := G.states * b
  accounts := G.accounts
  positive := G.positive
  start := phaseState G b G.start ⟨0, hb⟩
  step s bit :=
    let (q, i) := (finProdFinEquiv : Fin G.states × Fin b ≃ Fin (G.states * b)).symm s
    phaseState G b (if i.val < a then G.step q bit else q) (nextPhase hb i)
  bet s j :=
    let (q, i) := (finProdFinEquiv : Fin G.states × Fin b ≃ Fin (G.states * b)).symm s
    if i.val < a then G.bet q j else 0
  bet_mem s j := by
    dsimp
    split
    · exact G.bet_mem _ _
    · exact ⟨le_rfl, zero_le_one⟩
  seed := G.seed
  seed_nonneg := G.seed_nonneg

private def compressedMachine (G : Gambler) (a b : ℕ) (ha : 0 < a) : Gambler where
  states := G.states * a
  accounts := G.accounts
  positive := G.positive
  start := phaseState G a G.start ⟨0, ha⟩
  step s bit :=
    let (q, i) := (finProdFinEquiv : Fin G.states × Fin a ≃ Fin (G.states * a)).symm s
    phaseState G a
      (if i.val + 1 = a then G.runFrom (G.step q bit) (List.replicate (b-a) false) else G.step q bit)
      (nextPhase ha i)
  bet s j := G.bet ((finProdFinEquiv : Fin G.states × Fin a ≃ Fin (G.states * a)).symm s).1 j
  bet_mem _ _ := G.bet_mem _ _
  seed := G.seed
  seed_nonneg := G.seed_nonneg

private theorem nextPhase_of_lt {b : ℕ} (hb : 0 < b) (i : Fin b) (hi : i.val + 1 < b) :
    nextPhase hb i = ⟨i.val + 1, hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

private theorem nextPhase_of_eq {b : ℕ} (hb : 0 < b) (i : Fin b) (hi : i.val + 1 = b) :
    nextPhase hb i = ⟨0, hb⟩ := by
  apply Fin.ext
  change (i.val + 1) % b = 0
  rw [hi, Nat.mod_self]

private theorem paddedMachine_step (G : Gambler) (a b : ℕ) (hb : 0 < b)
    (q : Fin G.states) (i : Fin b) (v : Bool) :
    (paddedMachine G a b hb).step (phaseState G b q i) v =
      phaseState G b (if i.val < a then G.step q v else q) (nextPhase hb i) := by
  simp only [paddedMachine, phaseState, Equiv.symm_apply_apply]

private theorem paddedMachine_bet (G : Gambler) (a b : ℕ) (hb : 0 < b)
    (q : Fin G.states) (i : Fin b) (j : Fin G.accounts) :
    (paddedMachine G a b hb).bet (phaseState G b q i) j = if i.val < a then G.bet q j else 0 := by
  simp only [paddedMachine, phaseState, Equiv.symm_apply_apply]

private theorem compressedMachine_step (G : Gambler) (a b : ℕ) (ha : 0 < a)
    (q : Fin G.states) (i : Fin a) (v : Bool) :
    (compressedMachine G a b ha).step (phaseState G a q i) v =
      phaseState G a
        (if i.val + 1 = a then G.runFrom (G.step q v) (List.replicate (b-a) false) else G.step q v)
        (nextPhase ha i) := by
  simp only [compressedMachine, phaseState, Equiv.symm_apply_apply]

private theorem compressedMachine_bet (G : Gambler) (a b : ℕ) (ha : 0 < a)
    (q : Fin G.states) (i : Fin a) (j : Fin G.accounts) :
    (compressedMachine G a b ha).bet (phaseState G a q i) j = G.bet q j := by
  simp only [compressedMachine, phaseState, Equiv.symm_apply_apply]

private theorem runFrom_cons (G : Gambler) (q : Fin G.states) (v : Bool) (w : Word) :
    G.runFrom q (v :: w) = G.runFrom (G.step q v) w := rfl

private theorem dilutionMultiplier_cons (G : Gambler) (j : Fin G.accounts)
    (q : Fin G.states) (v : Bool) (w : Word) :
    G.multiplier j q (v :: w) = 2 * (if v then G.bet q j else 1 - G.bet q j) *
      G.multiplier j (G.step q v) w := rfl

private theorem paddedMachine_data (G : Gambler) (a b : ℕ) (hab : a < b)
    (q : Fin G.states) (i : Fin b) (j : Fin G.accounts) (w : Word)
    (hw : i.val + w.length ≤ a) :
    let H := paddedMachine G a b (by omega)
    (H.runFrom (phaseState G b q i) w =
      phaseState G b (G.runFrom q w) ⟨i.val + w.length, by omega⟩) ∧
    H.multiplier j (phaseState G b q i) w = G.multiplier j q w := by
  dsimp only
  let H := paddedMachine G a b (by omega)
  change H.runFrom _ _ = _ ∧ H.multiplier _ _ _ = _
  induction w generalizing q i with
  | nil => exact ⟨rfl, rfl⟩
  | cons v w ih =>
      have hlt : i.val < a := by simp only [List.length_cons] at hw; omega
      have hin : i.val + 1 < b := by omega
      let i' : Fin b := ⟨i.val + 1, hin⟩
      have hlen : i'.val + w.length ≤ a := by
        dsimp [i']
        simp only [List.length_cons] at hw
        omega
      have hu : H.step (phaseState G b q i) v = phaseState G b (G.step q v) i' := by
        rw [paddedMachine_step, ite_eq_left hlt, nextPhase_of_lt _ _ hin]
      have hbet : H.bet (phaseState G b q i) j = G.bet q j := by
        rw [paddedMachine_bet, ite_eq_left hlt]
      obtain ⟨hstate, hmult⟩ := ih (G.step q v) i' hlen
      constructor
      · erw [runFrom_cons H (phaseState G b q i) v w, hu, hstate, runFrom_cons G q v w]
        congr 1
        apply Fin.ext
        simp only [List.length_cons]
        dsimp [i']
        omega
      · erw [dilutionMultiplier_cons H j (phaseState G b q i) v w, hu, hbet, hmult,
          dilutionMultiplier_cons G j q v w]

private theorem paddedMachine_zeros (G : Gambler) (a b : ℕ) (hb : 0 < b)
    (q : Fin G.states) (i : Fin b) (j : Fin G.accounts) (d : ℕ)
    (ha : a ≤ i.val) (hd : i.val + d = b) :
    let H := paddedMachine G a b hb
    (H.runFrom (phaseState G b q i) (List.replicate d false) = phaseState G b q ⟨0, hb⟩) ∧
    H.multiplier j (phaseState G b q i) (List.replicate d false) = 2 ^ d := by
  dsimp only
  let H := paddedMachine G a b hb
  change H.runFrom _ _ = _ ∧ H.multiplier _ _ _ = _
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
      have hbet : H.bet (phaseState G b q i) j = 0 := by
        rw [paddedMachine_bet, ite_eq_right (not_lt.mpr ha)]
      rw [List.replicate_succ]
      erw [runFrom_cons H (phaseState G b q i) false (List.replicate d false),
        dilutionMultiplier_cons H j (phaseState G b q i) false (List.replicate d false), hbet]
      simp only [Bool.false_eq_true, ite_false, sub_zero, mul_one]
      have hstep : H.step (phaseState G b q i) false = phaseState G b q (nextPhase hb i) := by
        rw [paddedMachine_step, ite_eq_right (not_lt.mpr ha)]
      erw [hstep]
      by_cases hl : i.val + 1 = b
      · have hz : d = 0 := by omega
        erw [hz, nextPhase_of_eq _ _ hl]
        change phaseState G b q ⟨0, hb⟩ = phaseState G b q ⟨0, hb⟩ ∧
          (2 : ℚ) * 1 = 2 ^ (0+1)
        exact ⟨rfl, by norm_num⟩
      · have hin : i.val + 1 < b := by omega
        erw [nextPhase_of_lt _ _ hin]
        obtain ⟨hq, hm⟩ := ih ⟨i.val + 1, hin⟩ (by simpa using Nat.le_succ_of_le ha)
          (by change i.val + 1 + d = b; omega)
        erw [hq, hm, pow_succ, mul_comm 2]
        exact ⟨rfl, rfl⟩

private theorem compressedMachine_data (G : Gambler) (a b : ℕ) (ha : 0 < a)
    (q : Fin G.states) (i : Fin a) (j : Fin G.accounts) (w : Word)
    (hw : i.val + w.length = a) :
    let H := compressedMachine G a b ha
    (H.runFrom (phaseState G a q i) w =
      phaseState G a (G.runFrom q (w ++ List.replicate (b - a) false)) ⟨0, ha⟩) ∧
    H.multiplier j (phaseState G a q i) w = G.multiplier j q w := by
  dsimp only
  let H := compressedMachine G a b ha
  change H.runFrom _ _ = _ ∧ H.multiplier _ _ _ = _
  induction w generalizing q i with
  | nil => simp at hw; omega
  | cons v w ih =>
      have hbet : H.bet (phaseState G a q i) j = G.bet q j :=
        compressedMachine_bet G a b ha q i j
      erw [runFrom_cons H (phaseState G a q i) v w,
        dilutionMultiplier_cons H j (phaseState G a q i) v w, hbet,
        dilutionMultiplier_cons G j q v w, List.cons_append,
        runFrom_cons G q v (w ++ List.replicate (b-a) false)]
      by_cases hl : i.val + 1 = a
      · have hz : w.length = 0 := by simp only [List.length_cons] at hw; omega
        have hm : w = [] := List.length_eq_zero_iff.mp hz
        subst w
        erw [compressedMachine_step G a b ha q i v, ite_eq_left hl, nextPhase_of_eq _ _ hl]
        exact ⟨rfl, rfl⟩
      · have hin : i.val + 1 < a := by omega
        erw [compressedMachine_step G a b ha q i v, ite_eq_right hl, nextPhase_of_lt _ _ hin]
        obtain ⟨hs, hm⟩ := ih (G.step q v) ⟨i.val + 1, hin⟩
          (by change i.val + 1 + w.length = a; simp only [List.length_cons] at hw; omega)
        erw [hs, hm]
        exact ⟨rfl, rfl⟩

private theorem multiplier_le_pow (G : Gambler) (j : Fin G.accounts) (q : Fin G.states)
    (w : Word) : G.multiplier j q w ≤ 2 ^ w.length := by
  induction w generalizing q with
  | nil => simp [Gambler.multiplier]
  | cons b w ih =>
      have hbet : 0 ≤ (if b then G.bet q j else 1 - G.bet q j) ∧
          (if b then G.bet q j else 1 - G.bet q j) ≤ 1 := by
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · exact ⟨sub_nonneg.mpr (G.bet_mem q j).2, sub_le_self _ (G.bet_mem q j).1⟩
        · exact G.bet_mem q j
      rw [Gambler.multiplier, List.length_cons, pow_succ]
      calc
        _ ≤ 2 * (1 : ℚ) * 2 ^ w.length :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbet.2 (by norm_num)) (ih _)
            (G.multiplier_nonneg _ _ _) (by norm_num)
        _ = _ := by ring

private theorem paddedMachine_block (G : Gambler) (a b : ℕ) (hab : a < b)
    (q : Fin G.states) (j : Fin G.accounts) (w : Word) (hw : w.length = a) :
    let H := paddedMachine G a b (by omega)
    (H.runFrom (phaseState G b q ⟨0, by omega⟩) (w ++ List.replicate (b-a) false) =
      phaseState G b (G.runFrom q w) ⟨0, by omega⟩) ∧
    H.multiplier j (phaseState G b q ⟨0, by omega⟩) (w ++ List.replicate (b-a) false) =
      G.multiplier j q w * 2 ^ (b - a) := by
  dsimp only
  obtain ⟨hs, hm⟩ := paddedMachine_data G a b hab q ⟨0, by omega⟩ j w (by simp [hw])
  have hi : a ≤ ((⟨0 + w.length, by omega⟩ : Fin b).val) := by simpa using hw.ge
  have hj : (⟨0 + w.length, by omega⟩ : Fin b).val + (b - a) = b := by
    change 0 + w.length + (b - a) = b
    omega
  obtain ⟨hs', hm'⟩ := paddedMachine_zeros G a b (by omega) (G.runFrom q w)
    ⟨0 + w.length, by omega⟩ j (b - a) hi hj
  let H := paddedMachine G a b (by omega)
  erw [Gambler.runFrom_append H (phaseState G b q ⟨0, by omega⟩) w
      (List.replicate (b-a) false),
    Gambler.multiplier_append H j (phaseState G b q ⟨0, by omega⟩) w
      (List.replicate (b-a) false), hs, hm, hs', hm']
  exact ⟨rfl, rfl⟩

private theorem compressedMachine_block (G : Gambler) (a b : ℕ) (ha : 0 < a)
    (q : Fin G.states) (j : Fin G.accounts) (w : Word) (hw : w.length = a) :
    let H := compressedMachine G a b ha
    (H.runFrom (phaseState G a q ⟨0, ha⟩) w =
      phaseState G a (G.runFrom q (w ++ List.replicate (b-a) false)) ⟨0, ha⟩) ∧
    G.multiplier j q (w ++ List.replicate (b-a) false) ≤
      H.multiplier j (phaseState G a q ⟨0, ha⟩) w * 2 ^ (b - a) := by
  dsimp only
  obtain ⟨hs, hm⟩ := compressedMachine_data G a b ha q ⟨0, ha⟩ j w (by simpa using hw)
  refine ⟨hs, ?_⟩
  rw [Gambler.multiplier_append, hm]
  apply mul_le_mul_of_nonneg_left _ (G.multiplier_nonneg _ _ _)
  simpa only [List.length_replicate] using
    multiplier_le_pow G j (G.runFrom q w) (List.replicate (b - a) false)

/-- The padded machine preserves its source state at the end of a whole block,
and its capital gains the prescribed power of two on that block. -/
theorem exists_paddedMachine (G : Gambler) (a b : ℕ) (hab : a < b) :
    ∃ H : Gambler, ∃ (e : Fin G.states → Fin H.states)
      (f : Fin H.accounts ≃ Fin G.accounts),
      H.start = e G.start ∧ (∀ j, H.seed j = G.seed (f j)) ∧
      ∀ q j (w : Word), w.length = a →
        H.runFrom (e q) (w ++ List.replicate (b - a) false) = e (G.runFrom q w) ∧
        H.multiplier j (e q) (w ++ List.replicate (b - a) false) =
          G.multiplier (f j) q w * 2 ^ (b - a) := by
  exact ⟨paddedMachine G a b (by omega), fun q => phaseState G b q ⟨0, by omega⟩,
    Equiv.refl _, rfl, fun _ => rfl, paddedMachine_block G a b hab⟩

/-- The clone reads each data block and jumps over the zeros in its state.
The dropped zero wagers would have multiplied capital by at most two each. -/
theorem exists_compressedMachine (G : Gambler) (a b : ℕ) (ha : 0 < a) :
    ∃ H : Gambler, ∃ (e : Fin G.states → Fin H.states)
      (f : Fin H.accounts ≃ Fin G.accounts),
      H.start = e G.start ∧ (∀ j, H.seed j = G.seed (f j)) ∧
      ∀ q j (w : Word), w.length = a →
        H.runFrom (e q) w = e (G.runFrom q (w ++ List.replicate (b - a) false)) ∧
        G.multiplier (f j) q (w ++ List.replicate (b - a) false) ≤
          H.multiplier j (e q) w * 2 ^ (b - a) := by
  exact ⟨compressedMachine G a b ha, fun q => phaseState G a q ⟨0, ha⟩,
    Equiv.refl _, rfl, fun _ => rfl, compressedMachine_block G a b ha⟩

end Agafonov.FSD
