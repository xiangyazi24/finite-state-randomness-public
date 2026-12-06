module
public import Agafonov.Holzer.UnaryAlgInitGate
public import Agafonov.Holzer.UnaryAlgLoopPadding
@[expose] public section

/-!
# The padded width gate for the unary hierarchy (Holzer, Theorem 17)

After the original cutoff passes, the gate computes the totalized code length
and checks the second cutoff by dividing a copy of the width. It restores the
original loop entry before invoking the continuation.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n B W M : ℕ}

def paddedStatesE (n : ℕ) : Ex (Rn n) :=
  let q : Ex (Rn n) := .add (.reg (rQ n)) (.const 1)
  .add (.add (.const 3) (.mul (.const 3) q))
    (.mul (.mul (.const 2) q) (.mul q (.const (3 ^ (n + 1)))))

def paddedHalvingsE (n : ℕ) : Ex (Rn n) :=
  let p : Ex (Rn n) := .reg (rP2 n)
  let row : Ex (Rn n) := .add (.add (.const 1) p) (.const (2 * (n + 1)))
  .mul (.const 12)
    (.add (.add p (.const 2)) (.add p (.mul (.mul p (.const (3 ^ (n + 1)))) row)))

def paddedQuotientCmd (n : ℕ) : RMCmd (Rn n) n :=
  .seq (assign (registerEnv n) (rP2 n) (paddedStatesE n)) <|
  .seq (assign (registerEnv n) (rP2 n) (paddedHalvingsE n)) <|
  .seq (shrCmd (registerEnv n) (rWd n) (rP2 n) (rX n) (rC n)) (clearRegister (rP2 n))

/-- On an original loop entry, check the extra cutoff for positive-state codes. -/
def paddedGate (n B : ℕ) (c : RMCmd (Rn n) n) : RMCmd (Rn n) n :=
  .ifZ (rQ n) c <|
    .seq (paddedQuotientCmd n) <|
    .seq (cmpCScan (rX n) .skip (.inc (rAccept n)) (.inc (rAccept n)) (initScale n B ^ 12)) <|
    .ifZ (rAccept n) .skip (.seq (clearRegister (rAccept n)) c)

/-- Decode the input and run the continuation exactly at padded-eligible widths. -/
def paddedInitCmd (n B : ℕ) (c : RMCmd (Rn n) n) : RMCmd (Rn n) n :=
  initCmd n B (paddedGate n B c)

/-- An unused scalar register is clear in the decoded entry state. -/
theorem startScalar_zero (w e i : ℕ) (hi : i < 80)
    (hE : i ≠ 2) (hW : i ≠ 6) (hCode : i ≠ 4) (hCount : i ≠ 5) :
    (startRM n w e).reg (rg n i) = 0 := by
  let base := Function.update (headerRegs n w e (codeQ e) 0 0) (rE n) 1
  have hz : ∀ k ≤ n + 1, seedHeads n k base (rg n i) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hne : rg n i ≠ rE n := rg_ne (by omega) (by omega) hE
      rw [seedHeads]
      change Function.update (headerRegs n w e (codeQ e) 0 0) (rE n) 1 (rg n i) = 0
      rw [Function.update_of_ne hne]
      have hwidth : rg n i ≠ rWd n := rg_ne (by omega) (by omega) hW
      have hcode : rg n i ≠ rE0 n := rg_ne (by omega) (by omega) hCode
      have hcount : rg n i ≠ rQ n := rg_ne (by omega) (by omega) hCount
      rw [headerRegs, ite_eq_right hwidth, ite_eq_right hcode, ite_eq_right hcount]
      split_ifs <;> rfl
    | succ k ih =>
      intro hk
      have hs : rg n i ≠ rHd n k := rg_ne (by omega) (by omega) (by omega)
      rw [seedHeads, Function.update_of_ne hs]
      exact ih (by omega)
  exact hz (n + 1) le_rfl

theorem startClean (n w e : ℕ) : Ex.Clean (registerEnv n) 0 (startRM n w e).reg := by
  refine ⟨?_, ?_, ?_⟩
  · exact startScalar_zero w e 22 (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact startScalar_zero w e 23 (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i _ hi
    change i < 12 at hi
    exact startScalar_zero w e (10 + i) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem paddedStates_ok {ρ : Fin (Rn n) → ℕ} {q : ℕ} (hq : ρ (rQ n) = q)
    (hcap : totalStateCount (n + 1) q ≤ W) : Ex.ok W ρ (paddedStatesE n) := by
  let D := 3 ^ (n + 1)
  have hD : 0 < D := pow_pos (by omega) _
  have hDprod : D ≤ (q + 1) * D := Nat.le_mul_of_pos_left _ (by omega)
  have hProd : (q + 1) * D ≤ 2 * (q + 1) * ((q + 1) * D) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hTwo : 2 * (q + 1) ≤ 2 * (q + 1) * ((q + 1) * D) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hD)
  change 3 + 3 * (q + 1) + 2 * (q + 1) * ((q + 1) * D) ≤ W at hcap
  simp only [paddedStatesE, Ex.ok, Ex.eval, hq]
  dsimp [D] at hD hDprod hProd hTwo hcap
  repeat' apply And.intro
  all_goals omega

private theorem paddedHalvings_ok {ρ : Fin (Rn n) → ℕ} {p : ℕ} (hp : ρ (rP2 n) = p)
    (hpPos : 0 < p) (hcap : 12 * codeBits (n + 1) p ≤ W) :
    Ex.ok W ρ (paddedHalvingsE n) := by
  let D := 3 ^ (n + 1)
  let row := 1 + p + 2 * (n + 1)
  have hD : 0 < D := pow_pos (by omega) _
  have hDprod : D ≤ p * D := Nat.le_mul_of_pos_left _ hpPos
  have hProd : p * D ≤ p * D * row := Nat.le_mul_of_pos_right _ (by dsimp [row]; omega)
  have hRow : row ≤ p * D * row := Nat.le_mul_of_pos_left _ (Nat.mul_pos hpPos hD)
  have hBits : 0 < codeBits (n + 1) p := by
    unfold codeBits
    omega
  change 12 * ((p + 2) + (p + p * D * row)) ≤ W at hcap
  change 0 < (p + 2) + (p + p * D * row) at hBits
  simp only [paddedHalvingsE, Ex.ok, Ex.eval, hp]
  dsimp [D, row] at hDprod hProd hRow hBits hcap
  repeat' apply And.intro
  all_goals omega

private theorem paddedQuotient_run (e : ℕ) (hW : 2 ≤ W) (he : 0 < e)
    (hcut : initCutoff n B e ≤ W) :
    let L := 12 * codeBits (n + 1) (totalStateCount (n + 1) (codeQ e))
    let s := startRM n W e
    RMExec B W M (paddedQuotientCmd n) s (s.setReg (rX n) (W / 2 ^ L)) := by
  let p := totalStateCount (n + 1) (codeQ e)
  let L := 12 * codeBits (n + 1) p
  let s := startRM n W e
  let ρ := s.reg
  let ρp := Function.update ρ (rP2 n) p
  let ρL := Function.update ρ (rP2 n) L
  let ρq := Function.update (Function.update ρL (rX n) (W / 2 ^ L)) (rC n) 0
  change RMExec B W M (paddedQuotientCmd n) s (s.setReg (rX n) (W / 2 ^ L))
  have hL : L ≤ W := (padded_halvings_le_cutoff n B e he).trans hcut
  have hp : p ≤ W := by
    change 12 * ((p + 2) + (p + p * 3 ^ (n + 1) * rowW (n + 1) p)) ≤ W at hL
    omega
  have hpPos : 0 < p := by
    dsimp [p, totalStateCount]
    omega
  have hP : (registerEnv n).Plain (rP2 n) := plain_ge (by omega) (by omega)
  have hX : (registerEnv n).Plain (rX n) := plain_ge (by omega) (by omega)
  have hC : (registerEnv n).Plain (rC n) := plain_ge (by omega) (by omega)
  have hWP : (registerEnv n).Plain (rWd n) := plain_lt (by omega)
  have hclean : Ex.Clean (registerEnv n) 0 ρ := startClean n W e
  have hcount : ρ (rQ n) = codeQ e := startRM_count n W e
  have hregStates : (registerEnv n).RegsOk (paddedStatesE n) := by
    intro r hr
    have h : r = rQ n := by simpa [paddedStatesE, Ex.regs] using hr
    rw [h]
    exact plain_lt (by omega)
  have hregHalvings : (registerEnv n).RegsOk (paddedHalvingsE n) := by
    intro r hr
    have h : r = rP2 n := by simpa [paddedHalvingsE, Ex.regs] using hr
    rw [h]
    exact hP
  have hqp : ρp (rP2 n) = p := Function.update_self _ _ _
  have ha : registerRun B W M (assign (registerEnv n) (rP2 n) (paddedStatesE n) : RMCmd (Rn n) n)
      ρ ρp := by
    have h := assign_run (B := B) (M := M) (S := n) (registerEnv n) (rP2 n) (paddedStatesE n) ρ
      hregStates (paddedStates_ok hcount hp) hclean (by change 6 ≤ 12; omega) hP.1
    simpa only [ρp, paddedStatesE, Ex.eval, hcount, p, totalStateCount] using h
  have hb : registerRun B W M (assign (registerEnv n) (rP2 n) (paddedHalvingsE n) : RMCmd (Rn n) n)
      ρp ρL := by
    have h := assign_run (B := B) (M := M) (S := n) (registerEnv n) (rP2 n) (paddedHalvingsE n) ρp
      hregHalvings (paddedHalvings_ok hqp hpPos hL) (clean_updP hclean hP p)
      (by change 8 ≤ 12; omega) hP.1
    simpa only [ρp, ρL, Function.update_idem, Function.update_self, paddedHalvingsE, Ex.eval,
      L, codeBits, rowW] using h
  have hwidth : ρL (rWd n) = W := by
    rw [show ρL = Function.update ρ (rP2 n) L from rfl,
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    exact startRM_width n W e
  have hlength : ρL (rP2 n) = L := Function.update_self _ _ _
  have hshift : registerRun B W M (shrCmd (registerEnv n) (rWd n) (rP2 n) (rX n) (rC n) : RMCmd (Rn n) n)
      ρL ρq := by
    have h := shr_run (B := B) (M := M) (S := n) (registerEnv n) (rWd n) (rP2 n) (rX n) (rC n)
      hWP hP hX hC
      (rg_ne (by omega) (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega))
      (by change 4 ≤ 12; omega) ρL (clean_updP hclean hP L)
      (by rw [hwidth]) (by rwa [hlength]) hW
    simpa only [ρq, hwidth, hlength] using h
  have hPzero : ρ (rP2 n) = 0 :=
    startScalar_zero W e 27 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hCzero : ρ (rC n) = 0 :=
    startScalar_zero W e 26 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrestore :
      Function.update ρq (rP2 n) 0 = Function.update ρ (rX n) (W / 2 ^ L) := by
    have hPX : rP2 n ≠ rX n := rg_ne (by omega) (by omega) (by omega)
    have hCX : rC n ≠ rX n := rg_ne (by omega) (by omega) (by omega)
    funext r
    by_cases hp' : r = rP2 n
    · subst r
      rw [Function.update_self, Function.update_of_ne hPX, hPzero]
    · rw [Function.update_of_ne hp']
      change Function.update (Function.update ρL (rX n) (W / 2 ^ L)) (rC n) 0 r = _
      by_cases hc' : r = rC n
      · subst r
        rw [Function.update_self, Function.update_of_ne hCX, hCzero]
      · rw [Function.update_of_ne hc']
        by_cases hx' : r = rX n
        · subst r
          simp only [Function.update_self]
        · simp only [ρL, Function.update_of_ne hp', Function.update_of_ne hx']
  have hclear : registerRun B W M (clearRegister (rP2 n) : RMCmd (Rn n) n) ρq
      (Function.update ρ (rX n) (W / 2 ^ L)) :=
    Ex.RunR_of_eq (clrR_run (rP2 n) ρq) hrestore
  exact (registerRun.seq ha (registerRun.seq hb (registerRun.seq hshift hclear))).exec s.slot

/-- The padded gate tests the cutoff without changing the continuation's start state.
On rejection it returns the original start state with its zero acceptance flag. -/
theorem paddedGate_run (c : RMCmd (Rn n) n) (e : ℕ) (hW : 2 ≤ W) (he : 0 < e)
    (hcut : initCutoff n B e ≤ W) (Q : RMState (Rn n) n → Prop)
    (hnext : paddedCutoff n B e ≤ W → ∃ t, Q t ∧ RMExec B W M c (startRM n W e) t) :
    ∃ t, (if paddedCutoff n B e ≤ W then Q t else t = startRM n W e) ∧
      RMExec B W M (paddedGate n B c) (startRM n W e) t := by
  let s := startRM n W e
  have hcount : s.reg (rQ n) = codeQ e := startRM_count n W e
  by_cases hq : codeQ e = 0
  · have hg : paddedCutoff n B e ≤ W := by simpa only [paddedCutoff, ite_eq_left hq] using hcut
    obtain ⟨t, ht, hr⟩ := hnext hg
    exact ⟨t, by simpa only [ite_eq_left hg] using ht,
      RMExec.ifZ_z (hcount.trans hq) hr⟩
  · have hqPos := Nat.pos_of_ne_zero hq
    let L := 12 * codeBits (n + 1) (totalStateCount (n + 1) (codeQ e))
    let x := W / 2 ^ L
    let shifted := s.setReg (rX n) x
    have hquot : RMExec B W M (paddedQuotientCmd n) s shifted :=
      paddedQuotient_run e hW he hcut
    have hx : shifted.reg (rX n) = x := Function.update_self _ _ _
    have hxzero : s.reg (rX n) = 0 :=
      startScalar_zero W e 25 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hazero : s.reg (rAccept n) = 0 :=
      startScalar_zero W e 31 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hrestore : Function.update shifted.reg (rX n) 0 = s.reg := by
      exact congrArg RMState.reg ((RMState.setReg_setReg s (rX n) x 0).trans
        (s.setReg_self (rX n) 0 hxzero))
    have htest : paddedCutoff n B e ≤ W ↔ initScale n B ^ 12 ≤ x :=
      (paddedCutoff_le_iff hqPos).trans (and_iff_right hcut)
    let limit := initScale n B ^ 12
    have hfinish : ∃ t, (if paddedCutoff n B e ≤ W then Q t else t = s) ∧
        RMExec B W M
          (.seq (cmpCScan (rX n) .skip (.inc (rAccept n)) (.inc (rAccept n)) limit)
            (.ifZ (rAccept n) .skip (.seq (clearRegister (rAccept n)) c))) shifted t := by
      by_cases hg : paddedCutoff n B e ≤ W
      · have hlt : ¬ shifted.reg (rX n) < limit := by
          rw [hx, not_lt]
          exact htest.mp hg
        have hinc : registerRun B W M (.inc (rAccept n) : RMCmd (Rn n) n) s.reg
            (s.setReg (rAccept n) 1).reg := by
          simpa only [RMState.setReg, hazero, Nat.zero_add] using
            (registerRun.inc (B := B) (W := W) (M := M) (S := n) (r := rAccept n) (x := s.reg)
              (by rw [hazero]; omega))
        have hcmp := cmpCScan_run (B := B) (W := W) (M := M) (S := n)
          (rX n) .skip (.inc (rAccept n)) (.inc (rAccept n))
          limit shifted.reg (s.setReg (rAccept n) 1).reg (by
            rw [ite_eq_right hlt, hrestore]
            split_ifs <;> exact hinc)
        have hclear := clrR_run (B := B) (W := W) (M := M) (S := n)
          (rAccept n) (s.setReg (rAccept n) 1).reg
        have hback : Function.update (s.setReg (rAccept n) 1).reg (rAccept n) 0 = s.reg := by
          exact congrArg RMState.reg ((RMState.setReg_setReg s (rAccept n) 1 0).trans
            (s.setReg_self (rAccept n) 0 hazero))
        rw [hback] at hclear
        obtain ⟨t, ht, hr⟩ := hnext hg
        refine ⟨t, by simpa only [ite_eq_left hg] using ht, RMExec.seq (hcmp.exec s.slot) ?_⟩
        exact RMExec.ifZ_nz (show 0 < (s.setReg (rAccept n) 1).reg (rAccept n) by
          simp only [RMState.setReg, Function.update_self, Nat.zero_lt_one])
          (RMExec.seq (hclear.exec s.slot) hr)
      · have hlt : shifted.reg (rX n) < limit := by
          rw [hx]
          exact Nat.lt_of_not_ge (fun h => hg (htest.mpr h))
        have hcmp := cmpCScan_run (B := B) (W := W) (M := M) (S := n)
          (rX n) .skip (.inc (rAccept n)) (.inc (rAccept n)) limit shifted.reg s.reg (by
            rw [ite_eq_left hlt, hrestore]
            exact registerRun.skip _)
        exact ⟨s, by simp only [ite_eq_right hg], RMExec.seq (hcmp.exec s.slot)
          (RMExec.ifZ_z hazero (RMExec.skip _))⟩
    obtain ⟨t, ht, htail⟩ := hfinish
    exact ⟨t, ht, RMExec.ifZ_nz (by rw [hcount]; exact hqPos) (RMExec.seq hquot htail)⟩

/-- The uniform padded initializer supplies exactly the old entry state at eligible
widths and returns a zero acceptance flag at every other width. -/
theorem paddedInitCmd_run (c : RMCmd (Rn n) n) (hW : 2 ≤ W)
    (hinit : RMInv B W M (widthSeed n W)) (Q : ℕ → RMState (Rn n) n → Prop)
    (hnext : ∀ e j, Odd e → W = e * 2 ^ j → paddedCutoff n B e ≤ W →
      RMInv B W M (startRM n W e) →
      ∃ t, Q e t ∧ RMExec B W M c (startRM n W e) t) :
    ∃ e j t, Odd e ∧ W = e * 2 ^ j ∧
      (if paddedCutoff n B e ≤ W then Q e t else t.reg (rAccept n) = 0) ∧
      RMExec B W M (paddedInitCmd n B c) (widthSeed n W) t := by
  let Post (e : ℕ) (t : RMState (Rn n) n) : Prop :=
    if paddedCutoff n B e ≤ W then Q e t else t.reg (rAccept n) = 0
  obtain ⟨e, j, t, he, hj, ht, hr⟩ :=
    initCmd_run (paddedGate n B c) hW hinit Post (fun e j he hj hcut hs => by
      obtain ⟨t, ht, hr⟩ := paddedGate_run (B := B) (M := M) c e hW he.pos hcut (Q e)
        (fun hg => hnext e j he hj hg hs)
      refine ⟨t, ?_, hr⟩
      by_cases hg : paddedCutoff n B e ≤ W
      · simpa only [Post, ite_eq_left hg] using ht
      · rw [ite_eq_right hg] at ht
        change (if paddedCutoff n B e ≤ W then Q e t else t.reg (rAccept n) = 0)
        rw [ite_eq_right hg, ht]
        exact startScalar_zero W e 31 (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨e, j, t, he, hj, ?_, hr⟩
  by_cases hg : initCutoff n B e ≤ W
  · simpa only [Post, ite_eq_left hg] using ht
  · have hpad : ¬ paddedCutoff n B e ≤ W := fun h =>
      hg ((initCutoff_le_paddedCutoff n B e).trans h)
    simpa only [ite_eq_right hg, ite_eq_right hpad] using ht



end Agafonov.Holzer.Alg
