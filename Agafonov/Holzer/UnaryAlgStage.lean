module
public import Agafonov.Holzer.UnaryAlgChain
@[expose] public section

/-!
# Parallel assignments (Theorem 17, register layer)

A list of assignments `d := e` whose right-hand sides read none of the targets and whose targets
are pairwise distinct behaves as one simultaneous assignment.  `RT.stage` runs such a list as one
block; `Good.asgRun` and `FrameT.asg` describe the resulting register state.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

local notation "upd" => Function.update

variable {n : ℕ}

/-- The targets are pairwise distinct and no right-hand side reads a target of an earlier
assignment. -/
def AsgInd {R : ℕ} : List (Fin R × Ex R) → Prop
  | [] => True
  | (d, _) :: l => (∀ p ∈ l, p.1 ≠ d) ∧ (∀ p ∈ l, d ∉ p.2.regs) ∧ AsgInd l

theorem asgRun_not {R : ℕ} : ∀ (l : List (Fin R × Ex R)) (ρ : Fin R → ℕ) (r : Fin R),
    (∀ p ∈ l, p.1 ≠ r) → asgRun l ρ r = ρ r
  | [], _, _, _ => rfl
  | (d, e) :: l, ρ, r, h => by
    rw [asgRun_cons, asgRun_not l _ r (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    exact Function.update_of_ne (h (d, e) (by simp)).symm _ _

theorem asgRun_mem {R : ℕ} : ∀ (l : List (Fin R × Ex R)) (ρ : Fin R → ℕ), AsgInd l →
    ∀ p ∈ l, asgRun l ρ p.1 = Ex.eval ρ p.2
  | [], _, _, _, hp => absurd hp (by simp)
  | (d, e) :: l, ρ, hI, p, hp => by
    rw [asgRun_cons]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [asgRun_not l _ _ (fun q hq hqd => hI.1 q hq hqd)]
      simp
    · rw [asgRun_mem l _ hI.2.2 p hp']
      refine Ex.eval_congr (fun r hr => ?_)
      exact Function.update_of_ne (by rintro rfl; exact hI.2.1 p hp' hr) _ _

theorem asgOk_of_ind {R : ℕ} (W : ℕ) : ∀ (l : List (Fin R × Ex R)) (ρ : Fin R → ℕ),
    AsgInd l → (∀ p ∈ l, Ex.ok W ρ p.2) → asgOk W l ρ
  | [], _, _, _ => trivial
  | (d, e) :: l, ρ, hI, hok => by
    refine ⟨hok (d, e) (by simp), asgOk_of_ind W l _ hI.2.2 (fun q hq => ?_)⟩
    refine Ex.ok_congr (x := ρ) (fun r hr => ?_) (hok q (List.mem_cons_of_mem _ hq))
    exact (Function.update_of_ne (by rintro rfl; exact hI.2.1 q hq hr) _ _).symm

theorem asgRun_clean {R : ℕ} (E : Env R) : ∀ (l : List (Fin R × Ex R)) (ρ : Fin R → ℕ),
    AsgGood E l → Ex.Clean E 0 ρ → Ex.Clean E 0 (asgRun l ρ)
  | [], _, _, hc => hc
  | (d, e) :: l, ρ, hg, hc => by
    have h1 := hg (d, e) (by simp)
    exact asgRun_clean E l _ (fun p hp => hg p (List.mem_cons_of_mem _ hp))
      (Clean.upd_other hc h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 _)

theorem Good.asgRun {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (hg : Good n W Z ρ)
    {l : List (Fin (Rn n) × Ex (Rn n))} (hG : AsgGood (registerEnv n) l) (hI : AsgInd l)
    (hF : ∀ p ∈ l, p.1 ≠ rFl n)
    (hv : ∀ p ∈ l, SmallReg n p.1 → Ex.eval ρ p.2 ≤ Z) :
    Good n W Z (asgRun l ρ) := by
  refine ⟨asgRun_clean _ l ρ hG hg.hc, hg.hZ, hg.hW, fun r hr => ?_, ?_⟩
  · by_cases ht : ∃ p ∈ l, p.1 = r
    · obtain ⟨p, hp, rfl⟩ := ht
      rw [asgRun_mem l ρ hI p hp]
      exact hv p hp hr
    · rw [asgRun_not l ρ r (fun p hp h => ht ⟨p, hp, h⟩)]
      exact hg.hb r hr
  · rw [asgRun_not l ρ _ (fun p hp h => hF p hp h)]
    exact hg.hf

theorem FrameT.asg {W Z : ℕ} {T : ℕ → Prop} {J : Fin n → Prop} {s0 s : RMState (Rn n) n}
    (h : FrameT n W Z T J s0 s) {l : List (Fin (Rn n) × Ex (Rn n))}
    (hG : AsgGood (registerEnv n) l) (hI : AsgInd l) (hF : ∀ p ∈ l, p.1 ≠ rFl n)
    (hv : ∀ p ∈ l, SmallReg n p.1 → Ex.eval s.reg p.2 ≤ Z)
    (hT : ∀ p ∈ l, ∃ i, i < Rn n ∧ p.1 = rg n i ∧
      (T i ∨ Ex.eval s.reg p.2 = s0.reg (rg n i))) :
    FrameT n W Z T J s0 ⟨asgRun l s.reg, s.slot⟩ := by
  refine ⟨h.good.asgRun hG hI hF hv, fun i hi hn => ?_, fun j hj => h.slot j hj⟩
  show asgRun l s.reg (rg n i) = _
  by_cases ht : ∃ p ∈ l, p.1 = rg n i
  · obtain ⟨p, hp, hpe⟩ := ht
    rw [← hpe, asgRun_mem l s.reg hI p hp]
    obtain ⟨k, hk, hpk, hTk⟩ := hT p hp
    rw [hpk] at hpe
    have := rg_inj hk hi hpe
    subst this
    rcases hTk with h1 | h1
    · exact absurd h1 hn
    · rw [hpk]; exact h1
  · rw [asgRun_not l s.reg _ (fun p hp heq => ht ⟨p, hp, heq⟩)]
    exact h.reg i hi hn

/-- Run a list of independent assignments as one block. -/
theorem RT.stage {S B : ℕ} {α : Type} {P Q : ℕ → ℕ → α → RMState (Rn n) S → Prop}
    (Zf : α → ℕ) (l : List (Fin (Rn n) × Ex (Rn n)))
    (hG : AsgGood (registerEnv n) l) (hI : AsgInd l)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s →
      Good n W (Zf a) s.reg ∧ (∀ p ∈ l, Ex.ok W s.reg p.2))
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a ⟨asgRun l s.reg, s.slot⟩) :
    RT B P Q :=
  RT.ofRun (asgCmd (registerEnv n) l) (fun _ _ _ ρ => asgRun l ρ)
    (fun W M a s hs hp => by
      obtain ⟨hg, hok⟩ := hP W M a s hs hp
      exact asg_run (B := B) (W := W) (M := M) (registerEnv n) l s.reg hG hg.hc
        (asgOk_of_ind W l _ hI hok)) hQ

end Agafonov.Holzer.Alg
