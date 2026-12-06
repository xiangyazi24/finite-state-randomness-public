module
public import Agafonov.Holzer.UnaryAlgFinSpec
public import Agafonov.Holzer.UnaryAlgOrd
public import Agafonov.Holzer.UnaryDiagCode
@[expose] public section

/-!
# The initial representation for the unary simulation

At an admissible length, the power exponent stays in the width register. The
other scalar values are bounded by the decoded code and head count. These
bounds initialize the representation used by Holzer's Theorem 17.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

private theorem seedHeads_good {n W Z : ℕ} {ρ : Fin (Rn n) → ℕ}
    (hg : Good n W Z ρ) (j : ℕ) (hj : j ≤ n + 1) (hjZ : j ≤ Z + 1) :
    Good n W Z (seedHeads n j ρ) := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    change Good n W Z (Function.update (seedHeads n j ρ) (rHd n j) j)
    exact (ih (by omega) (by omega)).upd (plain_arr (h := j) (c := 1) (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega)) (by omega)

private theorem startRM_good {n W Z e : ℕ} (hZ : 4 ≤ Z) (hW : Z ^ 6 ≤ W)
    (he : e ≤ Z) (hn : n ≤ Z) : Good n W Z (startRM n W e).reg := by
  have hq := (codeQ_le_code e).trans he
  have hg : Good n W Z (headerRegs n W e (codeQ e) 0 0) := by
    refine ⟨headerRegs_clean .., hZ, hW, ?_, ?_⟩
    · intro r hr
      simp only [headerRegs, ite_eq_right hr.1]
      split_ifs <;> omega
    · simp (disch := omega) [headerRegs, rg_eq_iff]
  change Good n W Z
    (seedHeads n (n + 1) (Function.update (headerRegs n W e (codeQ e) 0 0) (rE n) 1))
  exact seedHeads_good
    (hg.upd (plain_lt (by omega)) (rg_ne (by omega) (by omega) (by omega)) (by omega))
    (n + 1) le_rfl (by omega)

/-- Loading an odd code into the starting registers establishes the initial representation
at any width sufficient for that code's register bounds. -/
theorem startRM_rep {n B W M e : ℕ} (hB : 2 ≤ B) (he : Odd e) (hq : 0 < codeQ e)
    (hcut : initCutoff n B e ≤ W) (hM : M = B ^ (W - 1)) :
    Rep n W ((initScale n B * e) ^ 2) e (B * M) (initSt n) (startRM n W e) := by
  let A := initScale n B * e
  let Z := A ^ 2
  have hepos := he.pos
  have hqle := codeQ_le_code e
  have hscale : n + 100 ≤ initScale n B := by
    unfold initScale
    generalize (3 : ℕ) ^ (n + 1) = views
    omega
  have hscaleViews : 3 ^ (n + 1) ≤ initScale n B := by
    unfold initScale
    generalize (3 : ℕ) ^ (n + 1) = views
    omega
  have hscaleA : initScale n B ≤ A := Nat.le_mul_of_pos_right _ hepos
  have hAZ : A ≤ Z := Nat.le_self_pow (by norm_num) A
  have hscaleZ := hscaleA.trans hAZ
  have heZ : 100 * e ≤ Z := (Nat.mul_le_mul_right e (show 100 ≤ initScale n B by omega)).trans hAZ
  have hAZ' : 2 * A ≤ Z := by
    change 2 * A ≤ A ^ 2
    rw [pow_two]
    exact Nat.mul_le_mul_right A (by omega)
  have hZ : 4 ≤ Z := by omega
  have hW : Z ^ 6 ≤ W := calc
    Z ^ 6 = A ^ (2 * 6) := (pow_mul A 2 6).symm
    _ = initCutoff n B e := mul_pow (initScale n B) e 12
    _ ≤ W := hcut
  have hpowZ : Z ≤ Z ^ 6 := Nat.le_self_pow (by norm_num) Z
  have hZW := hpowZ.trans hW
  have hWpos : 0 < W := by omega
  have hNpow : B * M = B ^ W := by
    have hwidth : W - 1 + 1 = W := by omega
    rw [hM, ← pow_succ', hwidth]
  have hWN : W ≤ B * M := by
    rw [hNpow]
    exact (show W < 2 ^ W from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hB W)
  have hN : 10 * (codeQ e + 1) ≤ B * M := by omega
  obtain ⟨hs, hm, hside, hoff⟩ := startRM_control n W e
  change Rep n W Z e (B * M) (initSt n) (startRM n W e)
  exact {
    good := startRM_good hZ hW (by omega) (by omega)
    rs := hs
    rm := hm
    re := hoff
    ral := hside
    re0 := startRM_code n W e
    rq := startRM_count n W e
    rwd := startRM_width n W e
    rhd := fun j => by simpa [initSt] using startRM_head n W e j
    sl := fun _ => rfl
    hq0 := hq
    hz1 := hscaleViews.trans hscaleZ
    hz2 := by omega
    hz3 := (pow_codeQ_le hepos).trans (by omega)
    hz4 := by omega
    hN := hN
    hI := initSt_inv (codeTab_valid _ _ hq) (by omega) }

/-- A positive-state diagonal entry represents the initial simulation of its decoded code. -/
theorem mainLoop_entry_rep {n B W M e : ℕ} {s : RMState (Rn n) n}
    (hB : 2 ≤ B) (hq : 0 < codeQ e) (hentry : MainLoopEntry n B W M e s) :
    Rep n W ((initScale n B * e) ^ 2) e (B * M) (initSt n) s := by
  obtain ⟨he, -, hcut, hM, rfl⟩ := hentry
  exact startRM_rep hB he hq hcut hM


end Agafonov.Holzer.Alg
