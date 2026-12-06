module
public import Agafonov.Closing.Holzer3.CandidateSchedulesCorrectness
public import Agafonov.Closing.Holzer3.ActualObservationsCorrectness
@[expose] public section

/-!
# Jointly indexed lists of accepting head schedules

Holzer (2002), Theorem 8. A polynomial family of candidate schedules can
be verified one at a time. The descriptors of every candidate are
computed from the same ternary-indexed position functions; the outer
stream never has to choose a correct candidate in advance.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q r : ℕ}

/-- The position functions are jointly indexed in candidate number,
input length and time. A separate nonuniform indexing machine for
each candidate would not suffice. -/
def CandidateListIndexed (p : ℕ → Fin k → ℕ → ℕ → ℕ) : Prop :=
  ∀ j, LIndexed 3 (fun a => p (a 0) j (a 1) (a 2))

/-- A polynomially bounded list covers all accepting prefixes when
each accepted run has one candidate among the indicated indices. -/
def CandidateListCovers (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ (w : List Bool) T (c : HolzerConfig k q w.length),
    HolzerMaximalFinite (HolzerUniformExecution M) w T c → c.state ∈ M.final →
    ∃ i < D w.length, ∀ t (d : HolzerConfig k q w.length), t ≤ T →
      HolzerRun (HolzerUniformExecution M) w t d →
      ∀ j, p i j w.length t = HolzerPositions d j

/-- Evaluate a jointly indexed position at register-computable indices. -/
theorem regComp_candidatePosition (p : ℕ → Fin k → ℕ → ℕ → ℕ)
    (hi : CandidateListIndexed p) {gi gn gt : (Fin r → ℕ) → ℕ}
    (hI : RegComp r gi) (hN : RegComp r gn) (hT : RegComp r gt) (j : Fin k) :
    RegComp r (fun a => p (gi a) j (gn a) (gt a)) := by
  have hs : ∀ i : Fin 3, RegComp r (![gi,gn,gt] i) := by
    intro i
    fin_cases i
    · exact hI
    · exact hN
    · exact hT
  exact RegComp.comp (regComp_of_lindexed (hi j)) hs

/-- The finite validation code remains indexed jointly in the candidate
and machine time. -/
theorem regComp_jointCommitIndex (p : ℕ → Fin k → ℕ → ℕ → ℕ)
    (hi : CandidateListIndexed p) {gi gn gt : (Fin r → ℕ) → ℕ}
    (hI : RegComp r gi) (hN : RegComp r gn) (hT : RegComp r gt) :
    RegComp r (fun a => candidateCommitIndex (p (gi a)) (gn a) (gt a)) := by
  have h1 := RegComp.const r 1
  have hp (j : Fin k) := regComp_candidatePosition p hi hI hN hT j
  have hn (j : Fin k) := regComp_candidatePosition p hi hI hN (RegComp.add hT h1) j
  have hm : RegComp r (fun a => candidateMotionCode (p (gi a)) (gn a) (gt a)) :=
    RegComp.finsum (fun j => RegComp.mul (RegComp.const r (4^j.val))
      (regComp_candidateMotionDigit hN (hp j) (hn j)))
  have hb : RegComp r (fun a => candidateBadCount (p (gi a)) (gn a) (gt a)) := by
    apply RegComp.finsum
    intro j
    exact RegComp.ite (candidateIndReg_and (IndReg.le (hp j) (RegComp.add hN h1))
      (IndReg.or (IndReg.not (IndReg.eq hT (RegComp.const r 0))) (IndReg.eq (hp j) h1)))
      (RegComp.const r 0) h1
  exact RegComp.ite (IndReg.eq hb (RegComp.const r 0)) hm (RegComp.const r (4^k))

/-- The dispatch to a head slot is jointly register computable. -/
theorem regComp_jointLivePos (p : ℕ → Fin k → ℕ → ℕ → ℕ)
    (hi : CandidateListIndexed p) {gi gn gτ : (Fin r → ℕ) → ℕ}
    (hI : RegComp r gi) (hN : RegComp r gn) (hτ : RegComp r gτ) :
    RegComp r (fun a => livePosAt (p (gi a)) (gn a) (gτ a)) := by
  have ht := RegComp.div hτ (RegComp.const r (k+1))
  have hj := RegComp.mod hτ (RegComp.const r (k+1))
  exact RegComp.finsum (fun j => RegComp.mul (RegComp.indEq hj (RegComp.const r j.val))
    (regComp_candidatePosition p hi hI hN ht j))

/-- All descriptor projections of a candidate stream are register
computable jointly in its candidate index, length and instruction
slot. Encoding of finite maps uses the fixed alphabet. -/
theorem regComp_jointCandidateDescriptor (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (hi : CandidateListIndexed p)
    {gi gn gτ : (Fin r → ℕ) → ℕ}
    (hI : RegComp r gi) (hN : RegComp r gn) (hτ : RegComp r gτ) :
    RegComp r (fun a => (candidateDescriptor M (p (gi a)) (gn a) (gτ a)).1) ∧
    RegComp r (fun a => (candidateDescriptor M (p (gi a)) (gn a) (gτ a)).2.1) ∧
    RegComp r (fun a => (candidateDescriptor M (p (gi a)) (gn a) (gτ a)).2.2.1) ∧
    RegComp r (fun a => (candidateDescriptor M (p (gi a)) (gn a) (gτ a)).2.2.2) := by
  have ht := RegComp.div hτ (RegComp.const r (k+1))
  have hj := RegComp.mod hτ (RegComp.const r (k+1))
  have hg := IndReg.eq hj (RegComp.const r k)
  have hp := regComp_jointLivePos p hi hI hN hτ
  have hc : RegComp r (fun a => candidateCommitCode M
      (candidateCommitIndex (p (gi a)) (gn a) (gτ a/(k+1)))) :=
    RegComp.table_of_lt (regComp_jointCommitIndex p hi hI hN ht)
      (candidateCommitCode M) (4^k+1) (fun a => candidateCommitIndex_lt _ _ _)
  have hz : RegComp r (fun a => liveMapCode (candidateReadMachine M)
      (4*(gτ a%(k+1))+cat0Of (gn a) (livePosAt (p (gi a)) (gn a) (gτ a)))) := by
    refine regComp_liveMapCode (candidateReadMachine M)
      (RegComp.add (RegComp.mul (RegComp.const r 4) hj) (regComp_cat0Of hN hp)) ?_
    intro a
    have hm : gτ a%(k+1)<k+1 := Nat.mod_lt _ (by omega)
    have hcat := cat0Of_le (gn a) (livePosAt (p (gi a)) (gn a) (gτ a))
    omega
  have ho : RegComp r (fun a => liveMapCode (candidateReadMachine M)
      (4*(gτ a%(k+1))+cat1Of (gn a) (livePosAt (p (gi a)) (gn a) (gτ a)))) := by
    refine regComp_liveMapCode (candidateReadMachine M)
      (RegComp.add (RegComp.mul (RegComp.const r 4) hj) (regComp_cat1Of hN hp)) ?_
    intro a
    have hm : gτ a%(k+1)<k+1 := Nat.mod_lt _ (by omega)
    have hcat := cat1Of_le (gn a) (livePosAt (p (gi a)) (gn a) (gτ a))
    omega
  refine ⟨?_,?_,?_,?_⟩
  · refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg (RegComp.const r 0)
      (regComp_tagOf hN hp))
    by_cases h : gτ a%(k+1)=k <;> simp [candidateDescriptor,liveScheduleSpec,h]
  · refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg (RegComp.const r 0)
      (regComp_addrOf hN hp))
    by_cases h : gτ a%(k+1)=k <;> simp [candidateDescriptor,liveScheduleSpec,h]
  · refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg hc hz)
    by_cases h : gτ a%(k+1)=k <;> simp [candidateDescriptor,liveScheduleSpec,h]
  · refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg hc ho)
    by_cases h : gτ a%(k+1)=k <;> simp [candidateDescriptor,liveScheduleSpec,h]

/-- The candidate depth is positive since the original start state
exists. -/
theorem candidateDepth_pos (M : HolzerMachine Bool k q) (n : ℕ) :
    0 < candidateDepth k q n :=
  Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos
    (lt_of_le_of_lt (Nat.zero_le _) M.start.isLt) (pow_pos (by omega) _))

/-- Concatenate the candidate descriptors, with a common block length
equal to the original verification cutoff including the final commit. -/
def candidateListStream (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) : CWStreamSpec where
  b := refB k (q+1)
  b_pos := (candidateSpec M (p 0)).b_pos
  start := (candidateSpec M (p 0)).start
  accepting := (candidateSpec M (p 0)).accepting
  depth := fun n => (n+2)^e * candidateDepth k q n
  descriptor := fun n τ =>
    candidateDescriptor M (p (τ/candidateDepth k q n)) n (τ%candidateDepth k q n)
  descriptor_valid := fun n τ _ =>
    candidateDescriptor_valid M (p (τ/candidateDepth k q n)) n (τ%candidateDepth k q n)
      (Nat.mod_lt τ (candidateDepth_pos M n))

/-- The jointly indexed input gives all descriptor graphs of the
concatenated candidate stream. -/
theorem candidateListStream_indexable (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (hi : CandidateListIndexed p) (e : ℕ) :
    CWStreamIndexable (candidateListStream M p e) := by
  have hdepth : RegComp 1 (fun a => candidateDepth k q (a 0)) :=
    RegComp.mul (RegComp.const 1 (k+1)) (RegComp.mul (RegComp.const 1 q)
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) k))
  have hb : RegComp 2 (fun a => candidateDepth k q (a 0)) :=
    RegComp.mul (RegComp.const 2 (k+1)) (RegComp.mul (RegComp.const 2 q)
      (RegComp.powc (RegComp.add (RegComp.coord 2 0) (RegComp.const 2 2)) k))
  obtain ⟨h0,h1,h2,h3⟩ := regComp_jointCandidateDescriptor M p hi
    (RegComp.div (RegComp.coord 2 1) hb) (RegComp.coord 2 0)
    (RegComp.mod (RegComp.coord 2 1) hb)
  exact ⟨lindexed_of_regComp (RegComp.mul
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) e) hdepth),
    lindexed_of_regComp h0,lindexed_of_regComp h1,lindexed_of_regComp h2,lindexed_of_regComp h3⟩

end

end Agafonov.Closing.Holzer3
