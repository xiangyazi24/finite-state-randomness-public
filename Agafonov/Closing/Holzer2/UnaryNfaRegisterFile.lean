module
public import Agafonov.Closing.Holzer2.RegisterPredicateCall
public import Agafonov.Closing.Holzer2.UnaryNfaCountProgram
@[expose] public section

/-!
# The register file for unary nonreachability

Immerman, *Nondeterministic Space Is Closed Under Complementation*,
Theorem 1. The input length is measured once. Numerical subroutines
share a work area disjoint from the thirteen live counting registers.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- The register file has a fixed prefix, a shared workspace, and one
private register for the output of a predicate call. -/
abbrev unaryCountSize (W : ℕ) := 13 + W + 1

/-- The number of physical heads allotted to the register file. -/
abbrev unaryCountHeads (W d : ℕ) := (unaryCountSize W + 2) * d + 1

theorem unaryCountSize_ge (W : ℕ) : 13 ≤ unaryCountSize W := by
  unfold unaryCountSize
  omega

/-- Assign radix registers to disjoint groups of physical heads. -/
abbrev unaryCountFull (W d : ℕ) :
    UniformRegLayout (unaryCountHeads W d) d (unaryCountSize W + 2) :=
  concreteLayout _ _

/-- The live registers with the original scratch and dispatch registers. -/
def unaryCountLayout (W d : ℕ) :
    UniformRegLayout (unaryCountHeads W d) d (13 + 2) :=
  visibleRegisterLayout (unaryCountFull W d) (registerPrefix (unaryCountSize_ge W))

def unaryCountVisible (W : ℕ) : Fin 13 ↪ Fin (unaryCountSize W) :=
  ⟨Fin.castLE (unaryCountSize_ge W),
    fun _ _ h => Fin.ext (congrArg (fun i : Fin (unaryCountSize W) => i.val) h)⟩

def unaryCountWorkspace {m W : ℕ} (h : m ≤ W) : Fin m ↪ Fin (unaryCountSize W) where
  toFun i := ⟨13 + i.val, by have := i.isLt; unfold unaryCountSize; omega⟩
  inj' := by
    intro i j he
    have hv : 13 + i.val = 13 + j.val := congrArg Fin.val he
    exact Fin.ext (by omega)

private theorem unaryCountWorkspace_apart {m W : ℕ} (h : m ≤ W)
    (i : Fin 13) (j : Fin m) :
    unaryCountVisible W i ≠ unaryCountWorkspace h j := by
  intro he
  have hv : i.val = 13 + j.val := congrArg Fin.val he
  have := i.isLt
  omega

/-- A private calculation can write one of the live registers. -/
def unaryCountValue {W d r : ℕ} {g : (Fin r → ℕ) → ℕ} (P : RProg r g)
    (h : P.m ≤ W) (src : Fin r → Fin 13) (dest : Fin 13) :
    HeadProg (unaryCountHeads W d) Unit :=
  (P.call (unaryCountWorkspace h) (fun i => unaryCountVisible W (src i))
    (unaryCountVisible W dest)).compile (unaryCountFull W d)

/-- The assignment preserves all other live register values. -/
theorem unaryCountValue_returns {W d r : ℕ} {g : (Fin r → ℕ) → ℕ}
    (P : RProg r g) (h : P.m ≤ W) (src : Fin r → Fin 13) (dest : Fin 13)
    {w : List Bool} {a : Fin 13 → ℕ} {p : HeadPos (unaryCountHeads W d) w.length}
    (hp : RInv (unaryCountLayout W d) p a)
    (hc : rCap (fun i => a (src i)) P.d ≤ headCap w.length d) :
    TransferReturns w (unaryCountValue P h src dest) p
      (fun _ q => RInv (unaryCountLayout W d) q
        (uniformRegWrite a dest (g (fun i => a (src i))))) :=
  registerValueCall_returns (unaryCountFull W d) P (unaryCountWorkspace h) src dest
    (unaryCountVisible W) (registerPrefix (unaryCountSize_ge W)) (registerPrefix_user _)
    (registerPrefix_zero _) (unaryCountWorkspace_apart h) hp hc

/-- A private predicate supplies a bit and keeps all live registers. -/
def unaryCountPredicate {W d r : ℕ} {g : (Fin r → ℕ) → ℕ} (P : RProg r g)
    (h : P.m ≤ W) (src : Fin r → Fin 13) : HeadProg (unaryCountHeads W d) Bool :=
  registerPredicateCall (unaryCountFull W d) P (unaryCountWorkspace h)
    (fun i => unaryCountVisible W (src i)) (Fin.last (13 + W))

/-- A private predicate tests the numerical function for nonzero output. -/
theorem unaryCountPredicate_returns {W d r : ℕ} {g : (Fin r → ℕ) → ℕ}
    (P : RProg r g) (h : P.m ≤ W) (src : Fin r → Fin 13)
    {w : List Bool} {a : Fin 13 → ℕ} {p : HeadPos (unaryCountHeads W d) w.length}
    (hp : RInv (unaryCountLayout W d) p a)
    (hc : rCap (fun i => a (src i)) P.d ≤ headCap w.length d) :
    TransferReturns w (unaryCountPredicate P h src) p
      (fun bit q => RInv (unaryCountLayout W d) q a ∧
        (bit = true ↔ g (fun i => a (src i)) ≠ 0)) := by
  refine registerPredicateCall_returns (unaryCountFull W d) P (unaryCountWorkspace h) src _
    (unaryCountVisible W) (registerPrefix (unaryCountSize_ge W)) (registerPrefix_user _)
    (registerPrefix_zero _) (unaryCountWorkspace_apart h) ?_ ?_ hp hc
  · intro i he
    have hv : i.val = 13 + W := congrArg Fin.val he
    have := i.isLt
    omega
  · intro j he
    have hv : 13 + W = 13 + j.val := congrArg Fin.val he
    have := j.isLt
    omega

def unaryCountLengthLayout (W d : ℕ) : UniformInputLayout (unaryCountHeads W d) d 1 :=
  concreteInput (fun _ => rI (unaryCountVisible W 8)) (fun _ _ _ => Subsingleton.elim _ _)

def unaryCountAllHeads (K : ℕ) : HeadReg K K := Function.Embedding.refl (Fin K)

/-- Initialize the length register by a sweep with the dedicated input head. -/
def unaryCountLength (W d : ℕ) : HeadProg (unaryCountHeads W d) Unit :=
  headSeq (headClearDigits _ (unaryCountAllHeads _))
    (uniformLength (unaryCountLengthLayout W d))

/-- At the origin, the sweep puts the input length in register eight
and leaves all other live registers at zero. -/
theorem unaryCountLength_returns (W d : ℕ) (w : List Bool) (hcap : w.length < headCap w.length d) :
    TransferReturns w (unaryCountLength W d) (headOrigin (unaryCountHeads W d) w.length)
      (fun _ q => RInv (unaryCountLayout W d) q
        (uniformRegWrite (fun _ : Fin 13 => 0) 8 w.length)) := by
  let A := unaryCountLengthLayout W d
  let B := unaryCountFull W d
  unfold unaryCountLength headSeq
  refine transfer_returns_bind
    (transfer_returns_contract (headClearDigits_spec (unaryCountAllHeads _)) w
      (headOrigin (unaryCountHeads W d) w.length) trivial) ?_
  rintro _ p ⟨_, hp⟩
  have hpzero (i : Fin (unaryCountHeads W d)) : (p i).val = 0 :=
    (headRegValue_zero_iff (unaryCountAllHeads _) p).mp hp i
  have hother {q : HeadPos (unaryCountHeads W d) w.length}
      (hf : HeadFrame (headRegHeads (A.registers.reg 0) ∪ {A.readHead}) p q)
      (i : Fin (unaryCountSize W + 2)) (hi : i ≠ rI (unaryCountVisible W 8)) :
      headRegValue (B.reg i) q = 0 := by
    apply (headRegValue_zero_iff _ _).mpr
    intro t
    have hnot : B.reg i t ∉ headRegHeads (A.registers.reg 0) ∪ {A.readHead} := by
      rintro (⟨s, hs⟩ | hs)
      · exact B.apart _ _ hi t s hs.symm
      · have he := congrArg Fin.val (Set.mem_singleton_iff.mp hs)
        change i.val * d + t.val = (unaryCountSize W + 2) * d at he
        have hbound : (i.val + 1) * d ≤ (unaryCountSize W + 2) * d :=
          Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
        rw [Nat.add_mul, one_mul] at hbound
        have := t.isLt
        omega
    exact (congrArg Fin.val (hf _ hnot)).trans (hpzero _)
  obtain ⟨q, hq, _, _, _⟩ := uniformLength_exists A w p hcap
  refine ⟨⟨(), q, hq⟩, ?_⟩
  rintro ⟨⟩ z hz
  obtain ⟨hf, hv, _⟩ := (uniformLength_iff A w p z hcap).mp hz
  constructor
  · intro i
    change headRegValue (B.reg (registerPrefix (unaryCountSize_ge W) (rI i))) z = _
    rw [registerPrefix_user]
    by_cases hi : i = 8
    · subst i
      rw [uniformRegWrite_self]
      exact hv
    · rw [uniformRegWrite_ne _ _ hi]
      exact hother hf _ (rI_ne (fun he => hi ((unaryCountVisible W).injective he)))
  · change headRegValue (B.reg (registerPrefix (unaryCountSize_ge W) (rZ 13))) z = 0
    rw [registerPrefix_zero]
    exact hother hf _ (rI_ne_rZ _).symm


end Agafonov.Closing.Holzer2
