import Agafonov.Holzer.UnaryAlgAff

/-!
# Affine slot passes as existential register programs (Theorem 17)

`RT.aff2` / `RT.aff1`: stage the coefficients, run the digit pass, report the low part and the carry.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Finset Aff

local notation "upd" => Function.update

variable {n : ℕ}

/-- The sum of the staged coefficients. -/
def Kv (n : ℕ) (ρ : Fin (Rn n) → ℕ) : ℕ :=
  ρ (rA1P n) + ρ (rA1M n) + ρ (rA2P n) + ρ (rA2M n) + ρ (rC0P n) + ρ (rC0M n)

/-- The affine form of a pass. -/
def affF (n : ℕ) (ρ : Fin (Rn n) → ℕ) (x1 x2 : ℕ) : ℤ :=
  ((ρ (rA1P n) : ℤ) - ρ (rA1M n)) * x1 + ((ρ (rA2P n) : ℤ) - ρ (rA2M n)) * x2 + ρ (rC0P n)
    - ρ (rC0M n)

/-- The capacity condition of a pass. -/
def AffCap (n B W : ℕ) (ρ : Fin (Rn n) → ℕ) : Prop :=
  ρ (rA1P n) * B + ρ (rA2P n) * B + Kv n ρ * B + ρ (rA1M n) * B + ρ (rA2M n) * B + 2 * B
    + 2 * Kv n ρ ≤ W

/-- Staging of the pass registers; every expression reads only non-scratch registers. -/
def setLs (n : ℕ) : List (Fin (Rn n) × Ex (Rn n)) :=
  [(Lr n 0, .reg (rWd n)), (Lr n 2, .const 0), (Lr n 7, .reg (rA1P n)),
    (Lr n 8, .reg (rA1M n)), (Lr n 9, .reg (rA2P n)), (Lr n 10, .reg (rA2M n)),
    (Lr n 11, Ksum2 n), (Lr n 5, .sub (.add (Ksum2 n) (.reg (rC0P n))) (.reg (rC0M n)))]

theorem asgGood_setLs (n : ℕ) : AsgGood (envR n) (setLs n) := by
  intro p hp
  simp only [setLs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨?_, ?_, (plain_Lr n _).1, (plain_Lr n _).2.1, (plain_Lr n _).2.2⟩ <;>
  simp [Env.RegsOk, Ex.regs, Ex.dep, Ksum2, plain_rWd, plain_rA1P, plain_rA1M, plain_rA2P,
    plain_rA2M, plain_rC0P, plain_rC0M, plain_Lr, envR_D]

theorem setLs_eval (n : ℕ) (ρ : Fin (Rn n) → ℕ) :
    asgRun (setLs n) ρ (Lr n 0) = ρ (rWd n) ∧ asgRun (setLs n) ρ (Lr n 2) = 0 ∧
    asgRun (setLs n) ρ (Lr n 7) = ρ (rA1P n) ∧ asgRun (setLs n) ρ (Lr n 8) = ρ (rA1M n) ∧
    asgRun (setLs n) ρ (Lr n 9) = ρ (rA2P n) ∧ asgRun (setLs n) ρ (Lr n 10) = ρ (rA2M n) ∧
    asgRun (setLs n) ρ (Lr n 11) = Kv n ρ ∧
    asgRun (setLs n) ρ (Lr n 5) = Kv n ρ + ρ (rC0P n) - ρ (rC0M n) ∧
    ∀ r, (∀ i, r ≠ Lr n i) → asgRun (setLs n) ρ r = ρ r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro r hr
       simp [setLs, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval, hr 0, hr 2, hr 5,
         hr 7, hr 8, hr 9, hr 10, hr 11])
    | simp (disch := omega) [setLs, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval,
        Ksum2, Kv, rg_eq_Lr, Lr_eq_rg, ne_Lr_rWd, ne_Lr_rA1P, ne_Lr_rA1M, ne_Lr_rA2P, ne_Lr_rA2M,
        ne_Lr_rC0P, ne_Lr_rC0M]

theorem asgOk_frame (W : ℕ) :
    ∀ (l : List (Fin (Rn n) × Ex (Rn n))) (ρ : Fin (Rn n) → ℕ),
    (∀ p ∈ l, ∃ i, p.1 = Lr n i) → (∀ p ∈ l, ∀ r ∈ p.2.regs, ∀ i, r ≠ Lr n i) →
    (∀ p ∈ l, Ex.ok W ρ p.2) → asgOk W l ρ
  | [], ρ, _, _, _ => trivial
  | p :: l, ρ, hd, he, hok => by
    refine ⟨hok p (by simp), asgOk_frame W l _ (fun q hq => hd q (by simp [hq]))
      (fun q hq => he q (by simp [hq])) (fun q hq => ?_)⟩
    obtain ⟨i, hi⟩ := hd p (by simp)
    refine Ex.ok_congr (x := ρ) (fun r hr => ?_) (hok q (by simp [hq]))
    have hne : r ≠ p.1 := by rw [hi]; exact he q (by simp [hq]) r hr i
    simp [Function.update_of_ne hne]

theorem stg_ne (n : ℕ) (r : Fin (Rn n))
    (h : r = rWd n ∨ r = rA1P n ∨ r = rA1M n ∨ r = rA2P n ∨ r = rA2M n ∨ r = rC0P n ∨
      r = rC0M n) (i : Fin 12) : r ≠ Lr n i := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_Lr_rWd n i
  · exact ne_Lr_rA1P n i
  · exact ne_Lr_rA1M n i
  · exact ne_Lr_rA2P n i
  · exact ne_Lr_rA2M n i
  · exact ne_Lr_rC0P n i
  · exact ne_Lr_rC0M n i

theorem setLs_ok (W : ℕ) (ρ : Fin (Rn n) → ℕ) (hreg : ∀ i, ρ i ≤ W)
    (hK : 2 * Kv n ρ ≤ W) : asgOk W (setLs n) ρ := by
  unfold Kv at hK
  have h1 := hreg (rWd n)
  have h2 := hreg (rA1P n)
  have h3 := hreg (rA1M n)
  have h4 := hreg (rA2P n)
  have h5 := hreg (rA2M n)
  have h6 := hreg (rC0P n)
  have h7 := hreg (rC0M n)
  refine asgOk_frame W _ ρ ?_ ?_ ?_
  · intro p hp
    simp only [setLs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · intro p hp r hr i
    simp only [setLs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Ex.regs, Ksum2] at hr <;>
    exact stg_ne n r (by tauto) i
  · intro p hp
    simp only [setLs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Ex.ok, Ex.eval, Ksum2] <;> omega

theorem Good.of_frame {W Z : ℕ} {ρ ρ' : Fin (Rn n) → ℕ} (h : Good n W Z ρ)
    (hc : Ex.Clean (envR n) 0 ρ') (hf : ∀ r, (∀ i, r ≠ Lr n i) → ρ' r = ρ r) :
    Good n W Z ρ' := by
  refine ⟨hc, h.hZ, h.hW, fun r hr => ?_, ?_⟩
  · rw [hf r hr.2.2]; exact h.hb r hr
  · rw [hf _ (rFl_ne_Lr n)]; exact h.hf

/-- The output of an affine pass. -/
def AffOut (n B w : ℕ) (wr : Bool) (j1 : Fin n) (s s' : RMState (Rn n) n) (F : ℤ) (K : ℕ) :
    Prop :=
  ∃ X C : ℕ, X < B ^ w ∧ (X : ℤ) + ((C : ℤ) - K) * (B : ℤ) ^ w = F ∧
    s'.reg (Lr n 5) = C ∧ s'.reg (Lr n 11) = K ∧ C ≤ 2 * K ∧
    (∀ r, (∀ i, r ≠ Lr n i) → s'.reg r = s.reg r) ∧ Ex.Clean (envR n) 0 s'.reg ∧
    (∀ j, j ≠ j1 → s'.slot j = s.slot j) ∧ s'.slot j1 = (if wr then X else s.slot j1)

theorem AffOut.good {n B w : ℕ} {wr : Bool} {j1 : Fin n} {s s' : RMState (Rn n) n} {F : ℤ}
    {K W Z : ℕ} (h : AffOut n B w wr j1 s s' F K) (hg : Good n W Z s.reg) :
    Good n W Z s'.reg := by
  obtain ⟨X, C, _, _, _, _, _, hf, hc, _⟩ := h
  exact hg.of_frame hc hf

theorem affCap_of_good {B W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (hg : Good n W Z ρ) (hBZ : B ≤ Z) :
    AffCap n B W ρ := by
  have a1 := hg.hb (rA1P n) (smallReg_rg (i := 33) (by omega) (by omega) (by omega) (by omega))
  have a2 := hg.hb (rA1M n) (smallReg_rg (i := 34) (by omega) (by omega) (by omega) (by omega))
  have a3 := hg.hb (rA2P n) (smallReg_rg (i := 35) (by omega) (by omega) (by omega) (by omega))
  have a4 := hg.hb (rA2M n) (smallReg_rg (i := 36) (by omega) (by omega) (by omega) (by omega))
  have a5 := hg.hb (rC0P n) (smallReg_rg (i := 37) (by omega) (by omega) (by omega) (by omega))
  have a6 := hg.hb (rC0M n) (smallReg_rg (i := 38) (by omega) (by omega) (by omega) (by omega))
  have hZ := hg.hZ
  have hW := hg.hW
  have hK : Kv n ρ ≤ 6 * Z := by unfold Kv; omega
  have h1 : (ρ (rA1P n) + ρ (rA2P n) + Kv n ρ + ρ (rA1M n) + ρ (rA2M n) + 2) * B ≤
      (10 * Z + 2) * Z := Nat.mul_le_mul (by omega) hBZ
  have h4 : 256 ≤ Z ^ 4 := by
    calc 256 = 4 ^ 4 := by norm_num
      _ ≤ Z ^ 4 := Nat.pow_le_pow_left hZ 4
  have h6 : Z ^ 6 = Z ^ 2 * Z ^ 4 := by ring
  have h2 : (10 * Z + 2) * Z + 12 * Z ≤ Z ^ 6 := by nlinarith
  unfold AffCap
  nlinarith

/-- The command of a two-slot affine pass. -/
def aff2Cmd (n B : ℕ) (wr : Bool) (j1 j2 : Fin n) : RMCmd (Rn n) n :=
  .seq (asgCmd (envR n) (setLs n))
    (pass2 j1 j2 (Lr n 0) (Lr n 1) (Lr n 2) (Lr n 3) (Lr n 4)
      (asgCmd (envR n) (gCoreR (Lr n) B wr)))

/-- The command of a one-slot affine pass. -/
def aff1Cmd (n B : ℕ) (wr : Bool) (j : Fin n) : RMCmd (Rn n) n :=
  .seq (asgCmd (envR n) (setLs n))
    (pass1 j (Lr n 0) (Lr n 1) (Lr n 3) (asgCmd (envR n) (gCoreR (Lr n) B wr)))

theorem staged_inv (B W : ℕ) (s : RMState (Rn n) n) (hcl : Ex.Clean (envR n) 0 s.reg)
    (hreg : ∀ i, s.reg i ≤ W) (hcap : AffCap n B W s.reg) (hB : 2 ≤ B) :
    RunR B W M (asgCmd (envR n) (setLs n) : RMCmd (Rn n) n) s.reg
        (asgRun (setLs n) s.reg) ∧
      Ex.Clean (envR n) 0 (asgRun (setLs n) s.reg) ∧
      asgRun (setLs n) s.reg (Lr n 0) = s.reg (rWd n) ∧
      asgRun (setLs n) s.reg (Lr n 2) = 0 ∧
      asgRun (setLs n) s.reg (Lr n 7) = s.reg (rA1P n) ∧
      asgRun (setLs n) s.reg (Lr n 8) = s.reg (rA1M n) ∧
      asgRun (setLs n) s.reg (Lr n 9) = s.reg (rA2P n) ∧
      asgRun (setLs n) s.reg (Lr n 10) = s.reg (rA2M n) ∧
      asgRun (setLs n) s.reg (Lr n 11) = Kv n s.reg ∧
      asgRun (setLs n) s.reg (Lr n 5) = Kv n s.reg + s.reg (rC0P n) - s.reg (rC0M n) ∧
      (∀ r, (∀ i, r ≠ Lr n i) → asgRun (setLs n) s.reg r = s.reg r) := by
  obtain ⟨e0, e2, e7, e8, e9, e10, e11, e5, ef⟩ := setLs_eval n s.reg
  have hK2 : 2 * Kv n s.reg ≤ W := by unfold AffCap at hcap; omega
  have hok := setLs_ok W s.reg hreg hK2
  have m1 := asg_run (B := B) (W := W) (M := M) (S := n) (envR n) (setLs n) s.reg
    (asgGood_setLs n) hcl hok
  exact ⟨m1, clean_of_frameR (plain_Lr n) hcl ef, e0, e2, e7, e8, e9, e10, e11, e5, ef⟩

theorem aff2_exec (B W M : ℕ) (wr : Bool) (j1 j2 : Fin n) (hj : j1 ≠ j2)
    (s : RMState (Rn n) n) {w : ℕ} (hcl : Ex.Clean (envR n) 0 s.reg)
    (hreg : ∀ i, s.reg i ≤ W) (hB : 2 ≤ B) (hw : 0 < w) (hwd : s.reg (rWd n) = w)
    (hM : M = B ^ (w - 1)) (hx1 : s.slot j1 < B ^ w) (hx2 : s.slot j2 < B ^ w)
    (hcap : AffCap n B W s.reg) :
    ∃ s', RMExec B W M (aff2Cmd n B wr j1 j2) s s' ∧
      AffOut n B w wr j1 s s' (affF n s.reg (s.slot j1) (s.slot j2)) (Kv n s.reg) ∧
      s'.slot j2 = s.slot j2 := by
  obtain ⟨m1, hcl0, e0, e2, e7, e8, e9, e10, e11, e5, ef⟩ :=
    staged_inv (M := M) B W s hcl hreg hcap hB
  have hB0 : 0 < B := by omega
  have hKd : Kv n s.reg = s.reg (rA1P n) + s.reg (rA1M n) + s.reg (rA2P n) + s.reg (rA2M n) +
      s.reg (rC0P n) + s.reg (rC0M n) := rfl
  have hcap' : s.reg (rA1P n) * B + s.reg (rA2P n) * B + Kv n s.reg * B + s.reg (rA1M n) * B +
      s.reg (rA2M n) * B + 2 * B + 2 * Kv n s.reg ≤ W := hcap
  obtain ⟨ρf, hIf, hC, hc0, hfr, hex⟩ := gPass2R_exec (S := n) (M := M)
    (envR n) (Lr n) (plain_Lr n) (by rw [envR_D]; omega) B (Kv n s.reg) (s.reg (rA1P n))
    (s.reg (rA1M n)) (s.reg (rA2P n)) (s.reg (rA2M n)) wr hB (by omega) (by omega) hcap'
    (x1 := s.slot j1) (x2 := s.slot j2) j1 j2 hj hw hM hx1 hx2 (asgRun (setLs n) s.reg)
    ⟨hcl0, by rw [e5]; omega, by rw [e2]; exact Nat.zero_le _, e7, e8, e9, e10, e11⟩
    (by rw [e0, hwd]) s.slot rfl rfl
  have hg := g_final (B := B) (w := w) hB0 (K := Kv n s.reg) (p1 := s.reg (rA1P n))
    (p2 := s.reg (rA2P n)) (m1 := s.reg (rA1M n)) (m2 := s.reg (rA2M n)) (by omega)
    (asgRun (setLs n) s.reg (Lr n 5)) hx1 hx2
  have hcc : (asgRun (setLs n) s.reg (Lr n 5) : ℤ) =
      (Kv n s.reg : ℤ) + s.reg (rC0P n) - s.reg (rC0M n) := by
    rw [e5]; omega
  have hg2 := hg.2
  have hg3 : ((∑ l ∈ range w, gD B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n))
      (s.reg (rA2P n)) (s.reg (rA2M n)) (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j1)
      (s.slot j2) l * B ^ l : ℕ) : ℤ) +
      (gC B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n)) (s.reg (rA2P n)) (s.reg (rA2M n))
        (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j1) (s.slot j2) w : ℤ) * (B : ℤ) ^ w +
      s.reg (rA1M n) * s.slot j1 + s.reg (rA2M n) * s.slot j2 + Kv n s.reg =
      s.reg (rA1P n) * s.slot j1 + s.reg (rA2P n) * s.slot j2 +
        asgRun (setLs n) s.reg (Lr n 5) + Kv n s.reg * (B : ℤ) ^ w := by
    exact_mod_cast hg2
  refine ⟨⟨ρf, upd (upd s.slot j1 (if wr then ∑ l ∈ range w, gD B (Kv n s.reg)
    (s.reg (rA1P n)) (s.reg (rA1M n)) (s.reg (rA2P n)) (s.reg (rA2M n))
    (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j1) (s.slot j2) l * B ^ l else s.slot j1)) j2
    (s.slot j2)⟩, RMExec.seq (m1 s.slot) hex, ?_, ?_⟩
  · refine ⟨∑ l ∈ range w, gD B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n))
      (s.reg (rA2P n)) (s.reg (rA2M n)) (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j1)
      (s.slot j2) l * B ^ l, gC B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n))
      (s.reg (rA2P n)) (s.reg (rA2M n)) (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j1)
      (s.slot j2) w, hg.1, ?_, ?_, ?_, ?_, ?_, hIf.1, ?_, ?_⟩
    · unfold affF
      push_cast at hg3 hcc ⊢
      nlinarith [hg3, hcc]
    · exact hC
    · exact hIf.2.2.2.2.2.2.2
    · rw [← hC]; exact hIf.2.1
    · intro r hr
      have hn : r ∉ ({Lr n 3, Lr n 4, Lr n 5, Lr n 6} : Finset (Fin (Rn n))) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h
        · exact hr 3 h
        · exact hr 4 h
        · exact hr 5 h
        · exact hr 6 h
      show ρf r = s.reg r
      rw [hfr r hn (hr 0) (hr 1) (hr 2), ef r hr]
    · intro j hjn
      show upd (upd s.slot j1 _) j2 (s.slot j2) j = s.slot j
      by_cases h2 : j = j2
      · subst h2; simp
      · rw [Function.update_of_ne h2, Function.update_of_ne hjn]
    · show upd (upd s.slot j1 _) j2 (s.slot j2) j1 = _
      rw [Function.update_of_ne hj, Function.update_self]
  · show upd (upd s.slot j1 _) j2 (s.slot j2) j2 = s.slot j2
    simp

theorem aff1_exec (B W M : ℕ) (wr : Bool) (j : Fin n)
    (s : RMState (Rn n) n) {w : ℕ} (hcl : Ex.Clean (envR n) 0 s.reg)
    (hreg : ∀ i, s.reg i ≤ W) (hB : 2 ≤ B) (hw : 0 < w) (hwd : s.reg (rWd n) = w)
    (hM : M = B ^ (w - 1)) (hx1 : s.slot j < B ^ w)
    (hcap : AffCap n B W s.reg) (h2P : s.reg (rA2P n) = 0) (h2M : s.reg (rA2M n) = 0) :
    ∃ s', RMExec B W M (aff1Cmd n B wr j) s s' ∧
      AffOut n B w wr j s s' (affF n s.reg (s.slot j) 0) (Kv n s.reg) := by
  obtain ⟨m1, hcl0, e0, e2, e7, e8, e9, e10, e11, e5, ef⟩ :=
    staged_inv (M := M) B W s hcl hreg hcap hB
  have hB0 : 0 < B := by omega
  have hKd : Kv n s.reg = s.reg (rA1P n) + s.reg (rA1M n) + s.reg (rA2P n) + s.reg (rA2M n) +
      s.reg (rC0P n) + s.reg (rC0M n) := rfl
  have hcap' : s.reg (rA1P n) * B + 0 * B + Kv n s.reg * B + s.reg (rA1M n) * B +
      0 * B + 2 * B + 2 * Kv n s.reg ≤ W := by
    have h := hcap
    unfold AffCap at h
    rw [h2P, h2M] at h
    exact h
  have e9' : asgRun (setLs n) s.reg (Lr n 9) = 0 := by rw [e9, h2P]
  have e10' : asgRun (setLs n) s.reg (Lr n 10) = 0 := by rw [e10, h2M]
  obtain ⟨ρf, hIf, hC, hc0, hfr, hex⟩ := gPass1R_exec (S := n) (M := M)
    (envR n) (Lr n) (plain_Lr n) (by rw [envR_D]; omega) B (Kv n s.reg) (s.reg (rA1P n))
    (s.reg (rA1M n)) wr hB (by omega) (by omega) hcap'
    (x := s.slot j) j hw hM hx1 (asgRun (setLs n) s.reg)
    ⟨⟨hcl0, by rw [e5]; omega, by rw [e2]; exact Nat.zero_le _, e7, e8, e9', e10', e11⟩, e2⟩
    (by rw [e0, hwd]) s.slot rfl
  have hg := g_final (B := B) (w := w) hB0 (K := Kv n s.reg) (p1 := s.reg (rA1P n))
    (p2 := 0) (m1 := s.reg (rA1M n)) (m2 := 0) (by omega)
    (asgRun (setLs n) s.reg (Lr n 5)) hx1 (x2 := 0) (pow_pos hB0 w)
  have hcc : (asgRun (setLs n) s.reg (Lr n 5) : ℤ) =
      (Kv n s.reg : ℤ) + s.reg (rC0P n) - s.reg (rC0M n) := by
    rw [e5]; omega
  have hg2 := hg.2
  have hg3 : ((∑ l ∈ range w, gD B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n))
      0 0 (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j) 0 l * B ^ l : ℕ) : ℤ) +
      (gC B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n)) 0 0
        (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j) 0 w : ℤ) * (B : ℤ) ^ w +
      s.reg (rA1M n) * s.slot j + Kv n s.reg =
      s.reg (rA1P n) * s.slot j +
        asgRun (setLs n) s.reg (Lr n 5) + Kv n s.reg * (B : ℤ) ^ w := by
    have := hg2
    push_cast at this ⊢
    linarith
  refine ⟨⟨ρf, upd s.slot j (if wr then ∑ l ∈ range w, gD B (Kv n s.reg)
    (s.reg (rA1P n)) (s.reg (rA1M n)) 0 0
    (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j) 0 l * B ^ l else s.slot j)⟩,
    RMExec.seq (m1 s.slot) hex, ?_⟩
  refine ⟨∑ l ∈ range w, gD B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n))
      0 0 (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j) 0 l * B ^ l,
    gC B (Kv n s.reg) (s.reg (rA1P n)) (s.reg (rA1M n)) 0 0
      (asgRun (setLs n) s.reg (Lr n 5)) (s.slot j) 0 w, hg.1, ?_, ?_, ?_, ?_, ?_, hIf.1.1, ?_, ?_⟩
  · unfold affF
    rw [h2P, h2M]
    push_cast at hg3 hcc ⊢
    nlinarith [hg3, hcc]
  · exact hC
  · exact hIf.1.2.2.2.2.2.2.2
  · rw [← hC]; exact hIf.1.2.1
  · intro r hr
    have hn : r ∉ ({Lr n 3, Lr n 4, Lr n 5, Lr n 6} : Finset (Fin (Rn n))) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact hr 3 h
      · exact hr 4 h
      · exact hr 5 h
      · exact hr 6 h
    show ρf r = s.reg r
    rw [hfr r hn (hr 0) (hr 1), ef r hr]
  · intro j' hjn
    show upd s.slot j _ j' = s.slot j'
    rw [Function.update_of_ne hjn]
  · show upd s.slot j _ j = _
    rw [Function.update_self]

end Agafonov.Holzer.Alg
