module
public import Agafonov.Holzer.UnaryAlgBlockBit
public import Agafonov.Holzer.UnaryAlgNearMarker
@[expose] public section

/-!
# From a far checkpoint to a full simulation round

Small anchor offsets and near physical slots use the bounded marker search.
The far branch supplies the remaining checkpoint outcomes of Holzer's
Theorem 17. Every continuing checkpoint is followed by an ordinary step.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

/-- The result of a register round, including loop and acceptance flags. -/
def RoundOutput (n B W M : ℕ) (a : Gh n) (s : RMState (Rn n) n) : Prop :=
  ∃ r, RoundOutcome (B * M) (codeTab (n + 1) a.e) a.st r ∧
    match r with
    | .cont st => Rep n W a.Z a.e (B * M) st s ∧ s.reg (rDef n) = 1
    | .acc => s.reg (rDef n) = 0 ∧ s.reg (rAccept n) = 1
    | .rej => s.reg (rDef n) = 0 ∧ s.reg (rAccept n) = 0

/-- The far checkpoint is called only after every near test has failed. -/
def FarSpec (n B : ℕ) : Prop :=
  RT (α := Gh n) B (fun W M a s => LoopBounds n B W M a.e a.Z ∧
    Rep n W a.Z a.e (B * M) a.st s ∧ a.st.m = codeQ a.e + 1 ∧
    2 * codeQ a.e + 2 < a.st.e ∧ ∀ j, ¬ near (B * M) (codeQ a.e) (a.st.xs j))
    (fun W M a s =>
      (s.reg (rDef n) = 0 ∧ s.reg (rAccept n) = 0 ∧
        CheckpointOutcome (B * M) (codeTab (n + 1) a.e) a.st none) ∨
      (s.reg (rDef n) = 1 ∧ ∃ st, CheckpointOutcome (B * M) (codeTab (n + 1) a.e) a.st (some st) ∧
        Rep n W a.Z a.e (B * M) st s))

private theorem ordinary_command (n B : ℕ) :
    ∃ c : RMCmd (Rn n) n, ∀ W M (a : Gh n) st s,
      RMInv B W M s → Rep n W a.Z a.e (B * M) st s →
      Pre (B * M) (codeTab (n + 1) a.e) a.st st → st.m ≤ codeQ a.e →
      ∃ t, RoundOutput n B W M a t ∧ RMExec B W M c s t := by
  obtain ⟨ord, ho⟩ := ordStep (n := n) B
  refine ⟨.seq ord (.ifZ (rDef n) (blockBitCmd n) .skip), ?_⟩
  intro W M a st s hs hr hpre hm
  obtain ⟨t, ht, hrun⟩ := ho W M ⟨st, a.e, a.Z⟩ s hs ⟨hr, hm⟩
  rcases ht with ⟨hstop, ht, hstep⟩ | ⟨hnext, st', hstep, ht⟩
  · obtain ⟨u, hb, hdef, hbit⟩ := blockBit_run ⟨st, a.e, a.Z⟩ t ht
    change u.reg (rAccept n) = (if (codeTab (n + 1) a.e).fin st.s then 0 else 1) at hbit
    refine ⟨u, ?_, RMExec.seq hrun (RMExec.ifZ_z hstop hb)⟩
    cases hf : (codeTab (n + 1) a.e).fin st.s with
    | false => exact ⟨.acc, .accept st hpre hstep hf, hdef.trans hstop, by simpa [hf] using hbit⟩
    | true => exact ⟨.rej, .final st hpre hstep hf, hdef.trans hstop, by simpa [hf] using hbit⟩
  · exact ⟨t, ⟨.cont st', .step st st' hpre hstep, ht, hnext⟩,
      RMExec.seq hrun (RMExec.ifZ_nz (hnext ▸ Nat.zero_lt_one) (RMExec.skip _))⟩

private theorem checkpoint_zero {N : ℕ} {t : Tab (n + 1)} {st st' : St n}
    (h : CheckpointOutcome N t st (some st')) : st'.m = 0 := by cases h <;> rfl

/-- A far checkpoint implementation completes the uniform register round. -/
theorem round_of_far {B : ℕ} (hfar : FarSpec n B) : RoundBlockSpec n B := by
  obtain ⟨ord, ho⟩ := ordinary_command n B
  obtain ⟨far, hf⟩ := hfar
  let expr : Ex (Rn n) := .sub (.reg (rM n)) (.reg (rQ n))
  let fc : RMCmd (Rn n) n := .seq far (.ifZ (rDef n) .skip ord)
  let chk := nearCheckpoint n ord fc
  refine ⟨.seq (assign (registerEnv n) (rV n) expr) (.ifZ (rV n) ord chk), ?_⟩
  rintro W M a s hs ⟨hbound, hrep, _⟩
  let d := a.st.m - codeQ a.e
  let u := s.setReg (rV n) d
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hm : a.st.m ≤ codeQ a.e + 1 := hrep.hI.hm
  have hfree : Free n 7 := by unfold Free; omega
  have hregs : (registerEnv n).RegsOk expr := by
    intro r hr
    simp [expr, Ex.regs] at hr
    rcases hr with rfl | rfl <;> exact plain_lt (by omega)
  have hl : RMExec B W M (assign (registerEnv n) (rV n) expr) s u := by
    have he := assign_run (B := B) (M := M) (S := n) (registerEnv n) (rV n) expr s.reg hregs
      (show Ex.ok W s.reg expr from ⟨hs.1 _, hs.1 _⟩) hrep.good.hc (by change 4 ≤ 12; omega)
      hfree.plain.1
    change RMExec B W M _ ⟨s.reg, s.slot⟩ ⟨Function.update s.reg (rV n) d, s.slot⟩
    simpa only [d, expr, Ex.eval, hrep.rm, hrep.rq] using he.exec s.slot
  have hdu : u.reg (rV n) = d := by
    change Function.update s.reg (rV n) d (rV n) = d
    exact Function.update_self _ _ _
  have hrep' : Rep n W a.Z a.e (B * M) a.st u := hrep.upd hfree (by
    dsimp [d]; have := hrep.zle; omega)
  have hu := rm_exec_inv hl hs
  by_cases hck : a.st.m = codeQ a.e + 1
  · have hd : 0 < u.reg (rV n) := by rw [hdu]; dsimp [d]; omega
    have done (st : St n) (v : RMState (Rn n) n) (hv : RMInv B W M v)
        (hr : Rep n W a.Z a.e (B * M) st v)
        (hc : CheckpointOutcome (B * M) (codeTab (n + 1) a.e) a.st (some st)) :=
      ho W M a st v hv hr (Or.inl ⟨hck, hc⟩) ((checkpoint_zero hc) ▸ Nat.zero_le _)
    obtain ⟨v, hv, hr⟩ := nearCheckpoint_run hu hrep' ord fc (RoundOutput n B W M a) done (by
      intro x hx hre hxoff hnear
      obtain ⟨y, hy, hr⟩ := hf W M a x hx ⟨hbound, hre, hck, hxoff, hnear⟩
      rcases hy with ⟨hz, hbit, hst⟩ | ⟨hkeep, st, hchk, hrep₂⟩
      · exact ⟨y, ⟨.rej, .stuck hck hst, hz, hbit⟩, RMExec.seq hr (RMExec.ifZ_z hz (.skip _))⟩
      · obtain ⟨z, hz, he⟩ := done st y (rm_exec_inv hr hx) hrep₂ hchk
        exact ⟨z, hz, RMExec.seq hr (RMExec.ifZ_nz (hkeep ▸ Nat.zero_lt_one) he)⟩)
    exact ⟨v, hv, RMExec.seq hl (RMExec.ifZ_nz hd hr)⟩
  · have hd : u.reg (rV n) = 0 := by rw [hdu]; dsimp [d]; omega
    obtain ⟨t, ht, he⟩ := ho W M a a.st u hu hrep' (Or.inr ⟨hck, rfl⟩) (by omega)
    exact ⟨t, ht, RMExec.seq hl (RMExec.ifZ_z hd he)⟩


end Agafonov.Holzer.Alg
