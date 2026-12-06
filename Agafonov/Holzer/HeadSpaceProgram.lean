module
public import Agafonov.Holzer.HeadRegisters
public import Agafonov.Holzer.UniformStatement
public import Mathlib.Tactic.DeriveFintype
@[expose] public section

/-!
# The space-bounded simulation program

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), reverse half.  A log-space Turing
machine is simulated by one input head and four digit registers (work head,
left stack, right stack, temporary).  The representation, one simulation round,
the loop program and the frozen supplier `HeadLogspaceSupplier`.
-/

namespace Agafonov.Holzer

open scoped BigOperators

/-- Code blank as zero so an omitted high digit means blank. -/
structure HeadAlphabetCode (M : Logspace.Machine) (g : ℕ) where
  two_le : 2 ≤ g
  encode : M.Γ ↪ Fin g
  decode : Fin g → M.Γ
  decode_encode : ∀ a, decode (encode a) = a
  blank_zero : (encode M.blank).val = 0

inductive HeadStackRegister where
  | work
  | leftStack
  | rightStack
  | temp
  deriving DecidableEq

/-- The finite set of all constructors of HeadStackRegister. -/
instance : Fintype HeadStackRegister where
  elems := {.work,.leftStack,.rightStack,.temp}
  complete := by
    intro x
    cases x <;> simp

/-- Disjoint arrays of physical head indices, with no unaccounted
heads. This makes the boundary representation unique. -/
structure HeadStackLayout (k d : ℕ) where
  input : Fin k
  reg : HeadStackRegister → HeadReg k d
  apart : ∀ r s, r ≠ s → HeadRegApart (reg r) (reg s)
  input_apart : ∀ r j, input ≠ reg r j
  covers : ∀ i : Fin k, i = input ∨ ∃ r j, reg r j = i

abbrev HeadReady (M : Logspace.Machine) := M.Q × M.Γ
abbrev HeadRoundResult (M : Logspace.Machine) := HeadReady M ⊕ Bool

def headLeftValue {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (z : M.Config) : ℕ :=
  ∑ j ∈ Finset.range z.workHead,
    ((C.encode (z.tape (z.workHead-1-j))).val * g^j)

def headRightValue {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (s : ℕ) (z : M.Config) : ℕ :=
  ∑ j ∈ Finset.range (s-(z.workHead+1)),
    ((C.encode (z.tape (z.workHead+1+j))).val * g^j)

/-- The exact boundary representation, including blank support.
The work symbol at the head lives in finite control, not either stack. -/
def HeadStackRep {M : Logspace.Machine} {k d g : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (s : ℕ) (w : List Bool) (z : M.Config) (r : HeadReady M)
    (p : HeadPos k w.length) : Prop :=
  z.inputHead < w.length+2 ∧ z.workHead < s ∧
  (∀ i : ℕ, s ≤ i → z.tape i = M.blank) ∧
  r = (z.state,z.tape z.workHead) ∧
  (p L.input).val = z.inputHead ∧
  headRegValue (L.reg .work) p = z.workHead ∧
  headRegValue (L.reg .leftStack) p = headLeftValue C z ∧
  headRegValue (L.reg .rightStack) p = headRightValue C s z ∧
  headRegValue (L.reg .temp) p = 0

def HeadAlphabetStatement : Prop :=
  ∀ M : Logspace.Machine,
    Nonempty (HeadAlphabetCode M (max 2 (Fintype.card M.Γ)))

def HeadLayoutStatement : Prop :=
  ∀ d : ℕ, Nonempty (HeadStackLayout (1+4*d) d)

def HeadReachableSupportStatement : Prop :=
  ∀ (M : Logspace.Machine) (c : ℕ),
    (∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length)) →
    ∀ (w : List Bool) (t : ℕ) (z : M.Config), M.Run w t z →
      z.inputHead < w.length+2 ∧ z.workHead < c*Logspace.logBound w.length ∧
      ∀ i : ℕ, c*Logspace.logBound w.length ≤ i → z.tape i = M.blank

def HeadRepresentableStatement : Prop :=
  ∀ (M : Logspace.Machine) (c g k : ℕ), 0 < c →
    ∀ (C : HeadAlphabetCode M g) (L : HeadStackLayout k (c*g+1)),
      (∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length)) →
      ∀ (w : List Bool) (t : ℕ) (z : M.Config), M.Run w t z →
        ∃ p : HeadPos k w.length,
          HeadStackRep C L (c*Logspace.logBound w.length) w z
            (z.state,z.tape z.workHead) p

/-- A small record of the only arithmetic routines used by the
simulation. Copy and full-test are not on its critical path. -/
structure HeadStackOps (k g : ℕ) where
  incWork : HeadProg k Bool
  decWork : HeadProg k Bool
  zeroWork : HeadProg k Bool
  pushLeft : Fin g → HeadProg k Unit
  pushRight : Fin g → HeadProg k Unit
  popLeft : HeadProg k (Fin g)
  popRight : HeadProg k (Fin g)

def HeadStackRoutineSpec {k d g : ℕ} (L : HeadStackLayout k d)
    (O : HeadStackOps k g) : Prop :=
  HeadIncSpec (L.reg .work) O.incWork ∧
  HeadDecSpec (L.reg .work) O.decWork ∧
  HeadZeroSpec (L.reg .work) O.zeroWork ∧
  (∀ a, HeadPushSpec (L.reg .leftStack) (L.reg .temp) a (O.pushLeft a)) ∧
  (∀ a, HeadPushSpec (L.reg .rightStack) (L.reg .temp) a (O.pushRight a)) ∧
  HeadPopSpec (L.reg .leftStack) (L.reg .temp) O.popLeft ∧
  HeadPopSpec (L.reg .rightStack) (L.reg .temp) O.popRight

def headWorkRound {M : Logspace.Machine} {k g : ℕ}
    (C : HeadAlphabetCode M g) (O : HeadStackOps k g)
    (a : Logspace.Action M.Γ M.Q) : HeadProg k (HeadRoundResult M) :=
  match a.workMove with
  | .stay => .ret (.inl (a.state,a.write))
  | .right =>
      headSeq (O.pushLeft (C.encode a.write))
        (headBind O.popRight (fun r =>
          headBind O.incWork (fun carry =>
            if carry then .fail else .ret (.inl (a.state,C.decode r)))))
  | .left =>
      headBind O.zeroWork (fun z =>
        if z then .ret (.inl (a.state,a.write))
        else headSeq (O.pushRight (C.encode a.write))
          (headBind O.popLeft (fun r =>
            headBind O.decWork (fun borrow =>
              if borrow then .fail else .ret (.inl (a.state,C.decode r))))))

/-- One stationary read and exactly one choice of a raw source
action, or a terminal decision when the source table is empty.
F is a finite enumeration of the four-field Action product. -/
noncomputable def headRound {M : Logspace.Machine} {k d g : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (F : Fintype (Logspace.Action M.Γ M.Q))
    (r : HeadReady M) : HeadProg k (HeadRoundResult M) := by
  classical
  exact headBind (.read L.input) (fun a =>
    let S := M.transition r.1 a r.2
    if S = ∅ then .ret (.inr (M.accept r.1))
    else .bind F (.pick S) (fun u =>
      headSeq (.act (headMoveAt L.input (headClippedDir u.inputMove a)))
        (headWorkRound C O u)))

/-- Round equivalence is only required at related reachable source
configurations. On the continuing branch the target is precisely
Machine.execute, with the repository's clipping and write convention.
The terminal decision never changes the positions. -/
def HeadRoundSpec {M : Logspace.Machine} {k d g : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d) (c : ℕ)
    (P : HeadReady M → HeadProg k (HeadRoundResult M)) : Prop :=
  (M.Deterministic → ∀ r, HeadDet (P r)) ∧
  ∀ (w : List Bool) (t : ℕ) (z : M.Config) (r : HeadReady M)
    (p : HeadPos k w.length),
    M.Run w t z →
    HeadStackRep C L (c*Logspace.logBound w.length) w z r p →
    ∀ (o : HeadRoundResult M) (p' : HeadPos k w.length),
      HeadExec w (P r) p o p' ↔
        match o with
        | .inl r' =>
            ∃ a ∈ M.transition z.state (Logspace.readInput w z.inputHead)
                (z.tape z.workHead),
              HeadStackRep C L (c*Logspace.logBound w.length) w
                (M.execute w z a) r' p'
        | .inr b => M.Terminal w z ∧ b = M.accept z.state ∧ p' = p

def HeadRoundStatement : Prop :=
  ∀ (M : Logspace.Machine) (c g k : ℕ), 0 < c →
    ∀ (C : HeadAlphabetCode M g) (L : HeadStackLayout k (c*g+1)),
      (∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length)) →
      ∃ P : HeadReady M → HeadProg k (HeadRoundResult M),
        HeadRoundSpec C L c P

/-- The actual initial head configuration is all ones. One legal
simultaneous left move initializes all counters and the TM input head. -/
def headInit (k : ℕ) : HeadProg k Unit :=
  .act (fun _ => .left)

def headSimProgram {M : Logspace.Machine} {k : ℕ}
    (F : Fintype (HeadReady M))
    (P : HeadReady M → HeadProg k (HeadRoundResult M)) : HeadProg k Bool :=
  headSeq (headInit k) (.loop F P (M.start,M.blank))

/-- The whole structured program witnesses the required pointwise
acceptance relation, with a single syntax chosen before all words. -/
def HeadSpaceProgramStatement : Prop :=
  ∀ (M : Logspace.Machine) (c : ℕ), 0 < c →
    (∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length)) →
    ∃ k : ℕ, 0 < k ∧ ∃ P : HeadProg k Bool,
      (M.Deterministic → HeadDet P) ∧
      ∀ w : List Bool,
        (∃ p', HeadExec w P (headOrigin k w.length) true p') ↔ M.Accepts w

/-- Exactly the machine-level supplier of audit section 3.
No clock, all-branch-halting condition, or complexity axiom. -/
def HeadLogspaceSupplier : Prop :=
  ∀ (M : Logspace.Machine) (c : ℕ), 0 < c →
    (∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length)) →
    ∃ k q : ℕ, 0 < k ∧ ∃ H : HolzerMachine Bool k q,
      (M.Deterministic → HolzerDeterministic H.instruction) ∧
      ∀ w : List Bool, HolzerUniformAccepts H w ↔ M.Accepts w

end Agafonov.Holzer
