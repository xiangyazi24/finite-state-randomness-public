module
public import Agafonov.Closing.Holzer3.CompleteProjectionRounds
@[expose] public section

/-!
# Initialization of an on-demand projection simulation

Holzer (2002), Lemma 7. Initialize the physical register layout so
that each virtual source head starts at cell one on the projected
word. Both ordinary and masked defined-time simulations use the same
length count and position-register initialization.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

section Simulation

variable {m : ℕ → ℕ} {ell : ℕ → ℕ → ℕ} {k q : ℕ}
variable (PA : RProg 2 (fun z => completeLiteralAddress ell (z 0) (z 1)))
  (PT : RProg 2 (fun z => completeLiteralTag m ell (z 0) (z 1)))
variable (d : ℕ)

local notation "K" => completeHeads k PA.m PT.m d
local notation "L" => completeLayout k PA.m PT.m d
local notation "W" => completeRegisters k PA.m PT.m
local notation "N" => completeN k PA.m PT.m
local notation "P" => completePos k PA.m PT.m
local notation "V" => completeProjectionWord m ell

/-- At a macro boundary the numeric registers encode exactly the
source word length and the current source head positions. -/
def completeSimulationInv (w : List Bool)
    (c : HolzerConfig k q (V w).length) (p : HeadPos K w.length) : Prop :=
  ∃ s : Fin W → ℕ, RInv L p s ∧ s N=w.length ∧ ∀ i, s (P i)=(c.pos i).val

/-- The input layout of the complete simulation: one source register holding the input length. -/
def completeInputLayout : UniformInputLayout K (d+1) 1 :=
  concreteInput (d := d+1) (fun _ : Fin 1 => rI N) (fun _ _ _ => Subsingleton.elim _ _)

/-- Initialize length, a zero scratch and all source positions. -/
def completeInitialize : HeadProg K Unit :=
  headSeq (uniformLength (completeInputLayout (k:=k) PA PT d))
    (headSeq (uniformClear ((L).reg (rZ W))) ((completeSetPositions k PA.m PT.m).compile L))

/-- Length counting and source-register initialization are deterministic. -/
theorem completeInitialize_det : HeadDet (completeInitialize (k:=k) PA PT d) := by
  unfold completeInitialize
  exact headSeq_det (uniformLength_det _) (headSeq_det (uniformClear_det _) (RCmd.compile_det _ _))

/-- Initialization establishes the macro-boundary register invariant. -/
theorem completeInitialize_returns (M : HolzerMachine Bool k q) (w : List Bool)
    (p : HeadPos K w.length) :
    TransferReturns w (completeInitialize (k:=k) PA PT d) p
      (fun _ u => completeSimulationInv PA PT d w (HolzerInitial M.start) u) := by
  have hcap : w.length+2 ≤ headCap w.length (d+1) := by
    unfold headCap
    calc w.length+2 = (w.length+2)^1 := (pow_one _).symm
      _ ≤ (w.length+2)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  let I := completeInputLayout (k:=k) PA PT d
  obtain ⟨v,hv,hfr,hlen,hleft⟩ := uniformLength_exists I w p (by omega)
  have hlength : TransferReturns w (uniformLength I) p
      (fun _ u => headRegValue (I.registers.reg 0) u = w.length) := by
    refine ⟨⟨(),v,hv⟩,fun b u hu => ?_⟩
    cases b
    exact ((uniformLength_iff I w p u (by omega)).mp hu).2.1
  unfold completeInitialize
  refine transfer_returns_bind hlength ?_
  intro _ u hu
  refine transfer_returns_bind (transfer_clear ((L).reg (rZ W)) w u) ?_
  rintro _ z ⟨hfrz,hzero⟩
  let s : Fin W → ℕ := fun j => headRegValue ((L).reg (rI j)) z
  have hinv : RInv L z s := ⟨fun _ => rfl,hzero⟩
  have hN : s N = w.length := by
    change headRegValue ((L).reg (rI N)) z = w.length
    rw [regValue_frame _ hfrz (layout_reg_notMem L (rI_ne_rZ N))]
    exact hu
  obtain ⟨t,ht,htN,htPos⟩ := completeSetPositions_run k PA.m PT.m (headCap w.length (d+1)) (by omega) s
  refine transfer_returns_weaken (completeCommand_returns L w s t _ ht z hinv) ?_
  intro _ y hy
  exact ⟨t,hy,htN.trans hN,fun i => htPos i⟩

end Simulation

end

end Agafonov.Closing.Holzer3
