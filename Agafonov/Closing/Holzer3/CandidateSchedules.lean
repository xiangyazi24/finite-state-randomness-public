module
public import Agafonov.Closing.Holzer3.LiveScheduleCorrectness
public import Agafonov.Holzer.UniformDescentRegStep
@[expose] public section

/-!
# Verification of a supplied accepting head schedule

Holzer (2002), Theorem 8. Unlike a common trajectory, a candidate
schedule may be wrong on rejecting words. A finite-control check of
the supplied initial position and each proposed signed displacement
ensures that a candidate can accept only a real computation.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- A candidate need agree only with actual prefixes of accepting
computations, including the blocked endpoint. -/
def CandidateCoversAccepting (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) : Prop :=
  ∀ (w : List Bool) T (c : HolzerConfig k q w.length),
    HolzerMaximalFinite (HolzerUniformExecution M) w T c → c.state ∈ M.final →
    ∀ t (d : HolzerConfig k q w.length), t ≤ T →
      HolzerRun (HolzerUniformExecution M) w t d →
      ∀ j, p j w.length t = HolzerPositions d j

/-- Digit 3 denotes an invalid next position or nonunit displacement.
Digits 0, 1 and 2 are the original machine's direction codes. -/
def candidateMotionDigit (n u v : ℕ) : ℕ :=
  if n+1 < v then 3 else if v+1=u then 0
  else if v=u then 1 else if u+1=v then 2 else 3

/-- Motion digits are bounded by the fixed radix. -/
theorem candidateMotionDigit_lt (n u v : ℕ) : candidateMotionDigit n u v < 4 := by
  unfold candidateMotionDigit
  split_ifs <;> omega

/-- A valid digit equals a direction code precisely for the
corresponding legal bounded displacement. -/
theorem candidateMotionDigit_iff (n u v : ℕ) (m : HolzerDir) :
    candidateMotionDigit n u v = dirCode m ↔
      v ≤ n+1 ∧ (v : ℤ) = (u : ℤ) + HolzerOffset m := by
  cases m <;> unfold candidateMotionDigit dirCode HolzerOffset <;>
    split_ifs <;> simp_all <;> omega

/-- The entire vector is packed into a fixed-size finite alphabet. -/
def candidateMotionCode (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ) : ℕ :=
  packDigits 4 (fun j => candidateMotionDigit n (p j n t) (p j n (t+1)))

/-- The packed candidate vector is bounded independently of input length. -/
theorem candidateMotionCode_lt (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ) :
    candidateMotionCode p n t < 4^k :=
  packDigits_lt _ (fun _ => candidateMotionDigit_lt _ _ _)

/-- Equality of packed vectors is exactly the conjunction of their
coordinate displacement checks. -/
theorem candidateMotionCode_iff (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ)
    (m : Fin k → HolzerDir) :
    candidateMotionCode p n t = packDigits 4 (fun j => dirCode (m j)) ↔
      ∀ j, p j n (t+1) ≤ n+1 ∧
        (p j n (t+1) : ℤ) = (p j n t : ℤ) + HolzerOffset (m j) := by
  have hd : ∀ j, dirCode (m j) < 4 := by
    intro j
    cases m j <;> simp [dirCode]
  constructor
  · intro h j
    have he := congrArg (fun z : ℕ => z / 4^j.val % 4) h
    unfold candidateMotionCode at he
    rw [packDigits_digit (by decide : 0 < (4:ℕ)) _
      (fun _ => candidateMotionDigit_lt _ _ _) j,
      packDigits_digit (by decide : 0 < (4:ℕ)) _ hd j] at he
    exact (candidateMotionDigit_iff _ _ _ _).mp he
  · intro h
    unfold candidateMotionCode
    congr 1
    funext j
    exact (candidateMotionDigit_iff _ _ _ _).mpr (h j)

/-- A source-position violation includes a wrong initial head cell. -/
def candidateBadDigit (n t u : ℕ) : ℕ :=
  if u ≤ n+1 ∧ (t ≠ 0 ∨ u = 1) then 0 else 1

/-- A zero sum means every current position passes its local check. -/
def candidateBadCount (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ) : ℕ :=
  ∑ j : Fin k, candidateBadDigit n t (p j n t)

/-- The source tuple is valid, and at time zero it is the initial tuple. -/
theorem candidateBadCount_zero (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ) :
    candidateBadCount p n t = 0 ↔
      ∀ j, p j n t ≤ n+1 ∧ (t ≠ 0 ∨ p j n t = 1) := by
  unfold candidateBadCount
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    by_cases hg : p j n t ≤ n+1 ∧ (t ≠ 0 ∨ p j n t = 1)
    · exact hg
    · simp [candidateBadDigit, hg] at hj
  · intro h j _
    simp [candidateBadDigit, h j]

/-- The final index is the packed movement vector when current
positions pass validation, and a distinguished invalid code otherwise. -/
def candidateCommitIndex (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ) : ℕ :=
  if candidateBadCount p n t = 0 then candidateMotionCode p n t else 4^k

/-- There are only finitely many possible commit indices. -/
theorem candidateCommitIndex_lt (p : Fin k → ℕ → ℕ → ℕ) (n t : ℕ) :
    candidateCommitIndex p n t < 4^k+1 := by
  unfold candidateCommitIndex
  split
  · exact Nat.lt_succ_of_lt (candidateMotionCode_lt p n t)
  · exact Nat.lt_succ_self _

/-- Add a rejecting state to the finite control. This machine supplies
only the reading maps and initial finite state, not the transition
semantics of the verification stream. -/
def candidateReadMachine (M : HolzerMachine Bool k q) : HolzerMachine Bool k (q+1) where
  start := M.start.castSucc
  final := ∅
  instruction := fun _ _ => ∅

/-- Latch a rejecting verdict in the additional control state. -/
def candidateReject (s : RefState k (q+1)) : RefState k (q+1) :=
  ((Fin.last q, true), s.2)

/-- The verification commit checks the current tuple, then tests
blocking before checking the next tuple. A mismatch rejects forever. -/
def candidateCommitMap (M : HolzerMachine Bool k q) (i : ℕ)
    (s : RefState k (q+1)) : RefState k (q+1) :=
  if s.1.2 = true then s else
  if i < 4^k then
    if hs : s.1.1.val < q then
      match act0 M ⟨s.1.1.val, hs⟩ (slotView s.2) with
      | none => ((s.1.1, true), s.2)
      | some a =>
          if i = packDigits 4 (fun j => dirCode (a.2 j)) then
            ((a.1.castSucc, false), s.2)
          else candidateReject s
    else candidateReject s
  else candidateReject s

/-- The numerical code of a verification commit. -/
def candidateCommitCode (M : HolzerMachine Bool k q) (i : ℕ) : ℕ :=
  (cwMapEncode (liftMap (candidateCommitMap M i))).val

/-- The verification stream length uses the configuration bound of the
original machine, not the enlarged finite control. -/
def candidateDepth (k q n : ℕ) : ℕ := (k+1)*(q*(n+2)^k)

/-- At read slots use the original slot maps. At each commit slot
choose a map from the finite alphabet of verification maps. -/
def candidateDescriptor (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ)
    (n τ : ℕ) : CWStreamDescriptor :=
  if τ%(k+1)=k then
    let c := candidateCommitCode M (candidateCommitIndex p n (τ/(k+1)))
    (0,0,c,c)
  else (liveScheduleSpec (candidateReadMachine M) p).descriptor n τ

/-- Every verification time lies below the enlarged read stream's depth. -/
theorem candidateDepth_le (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ) (n : ℕ) :
    candidateDepth k q n ≤ (liveScheduleSpec (candidateReadMachine M) p).depth n :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ q))

/-- The commit always gives a valid constant-map descriptor, and
the reading maps inherit their validity from the scheduled stream. -/
theorem candidateDescriptor_valid (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (n τ : ℕ) (ht : τ < candidateDepth k q n) :
    let d := candidateDescriptor M p n τ
    (d.1=0 ∧ d.2.1=0 ∧ d.2.2.1=d.2.2.2 ∧
      d.2.2.1 < refB k (q+1)^refB k (q+1)) ∨
    (d.1=1 ∧ d.2.1<n ∧ d.2.2.1 < refB k (q+1)^refB k (q+1) ∧
      d.2.2.2 < refB k (q+1)^refB k (q+1)) := by
  dsimp only
  by_cases h : τ%(k+1)=k
  · left
    have hc : candidateCommitCode M (candidateCommitIndex p n (τ/(k+1))) <
        refB k (q+1)^refB k (q+1) :=
      (cwMapEncode (liftMap (candidateCommitMap M (candidateCommitIndex p n (τ/(k+1)))))).isLt
    simp [candidateDescriptor, h, hc]
  · simp only [candidateDescriptor, ite_eq_right h]
    exact (liveScheduleSpec (candidateReadMachine M) p).descriptor_valid n τ
      (lt_of_lt_of_le ht (candidateDepth_le M p n))

/-- The accepting states are the latched original final states;
the added rejecting state is never accepting. -/
def candidateSpec (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) : CWStreamSpec where
  b := refB k (q+1)
  b_pos := Fintype.card_pos_iff.mpr ⟨((M.start.castSucc,false),fun _ => 0)⟩
  start := refEquiv k (q+1) ((M.start.castSucc,false),fun _ => 0)
  accepting := Finset.univ.filter (fun s =>
    ((refEquiv k (q+1)).symm s).1.2=true ∧
      ∃ r ∈ M.final, ((refEquiv k (q+1)).symm s).1.1 = r.castSucc)
  depth := candidateDepth k q
  descriptor := candidateDescriptor M p
  descriptor_valid := candidateDescriptor_valid M p

/-- Motion-digit computation uses only comparisons with the two
candidate coordinates and the tape bound. -/
theorem regComp_candidateMotionDigit {r : ℕ} {gn gu gv : (Fin r → ℕ) → ℕ}
    (hn : RegComp r gn) (hu : RegComp r gu) (hv : RegComp r gv) :
    RegComp r (fun a => candidateMotionDigit (gn a) (gu a) (gv a)) := by
  have h1 := RegComp.const r 1
  exact RegComp.ite (IndReg.lt (RegComp.add hn h1) hv) (RegComp.const r 3)
    (RegComp.ite (IndReg.eq (RegComp.add hv h1) hu) (RegComp.const r 0)
      (RegComp.ite (IndReg.eq hv hu) h1
        (RegComp.ite (IndReg.eq (RegComp.add hu h1) hv)
          (RegComp.const r 2) (RegComp.const r 3))))

/-- Each candidate's packed movement code is indexable. -/
theorem regComp_candidateMotionCode (p : Fin k → ℕ → ℕ → ℕ)
    (hi : ∀ j, HolzerIndexedBinary (p j)) :
    RegComp 2 (fun a => candidateMotionCode p (a 0) (a 1)) := by
  have hd (j : Fin k) := regComp_candidateMotionDigit (RegComp.coord 2 0)
    (regComp_of_lindexed (hi j))
    (RegComp.comp2 (regComp_of_lindexed (hi j)) (RegComp.coord 2 0)
      (RegComp.add (RegComp.coord 2 1) (RegComp.const 2 1)))
  exact RegComp.finsum (fun j => RegComp.mul (RegComp.const 2 (4^j.val)) (hd j))

/-- The indicator of a conjunction is the product of its two
zero-one indicators. -/
theorem candidateIndReg_and {r : ℕ} {P Q : (Fin r → ℕ) → Prop}
    [DecidablePred P] [DecidablePred Q] (hp : IndReg P) (hq : IndReg Q) :
    IndReg (fun a => P a ∧ Q a) := by
  refine RegComp.of_eq (fun a => ?_) (RegComp.mul hp hq)
  by_cases h : P a <;> by_cases h' : Q a <;> simp [h,h']

/-- The bad-position count is indexable by a finite sum of indicators. -/
theorem regComp_candidateBadCount (p : Fin k → ℕ → ℕ → ℕ)
    (hi : ∀ j, HolzerIndexedBinary (p j)) :
    RegComp 2 (fun a => candidateBadCount p (a 0) (a 1)) := by
  apply RegComp.finsum
  intro j
  have hu := regComp_of_lindexed (hi j)
  have h1 := RegComp.const 2 1
  exact RegComp.ite (candidateIndReg_and (IndReg.le hu (RegComp.add (RegComp.coord 2 0) h1))
    (IndReg.or (IndReg.not (IndReg.eq (RegComp.coord 2 1) (RegComp.const 2 0)))
      (IndReg.eq hu h1))) (RegComp.const 2 0) h1

/-- The commit index is a bounded, register-computable number. -/
theorem regComp_candidateCommitIndex (p : Fin k → ℕ → ℕ → ℕ)
    (hi : ∀ j, HolzerIndexedBinary (p j)) :
    RegComp 2 (fun a => candidateCommitIndex p (a 0) (a 1)) :=
  RegComp.ite (IndReg.eq (regComp_candidateBadCount p hi) (RegComp.const 2 0))
    (regComp_candidateMotionCode p hi) (RegComp.const 2 (4^k))

/-- The finite table of commit codes is selected using the macro time. -/
theorem regComp_candidateCommitCode (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (hi : ∀ j, HolzerIndexedBinary (p j)) :
    RegComp 2 (fun a => candidateCommitCode M (candidateCommitIndex p (a 0) (a 1/(k+1)))) := by
  apply RegComp.table_of_lt
    (RegComp.comp2 (regComp_candidateCommitIndex p hi) (RegComp.coord 2 0)
      (RegComp.div (RegComp.coord 2 1) (RegComp.const 2 (k+1))))
    (candidateCommitCode M) (4^k+1)
  intro a
  exact candidateCommitIndex_lt p _ _

/-- All candidate descriptors have genuine logspace-indexed unary
graph languages. -/
theorem candidateSpec_indexable (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (hi : ∀ j, HolzerIndexedBinary (p j)) :
    CWStreamIndexable (candidateSpec M p) := by
  have hd : RegComp 1 (fun a => candidateDepth k q (a 0)) :=
    RegComp.mul (RegComp.const 1 (k+1)) (RegComp.mul (RegComp.const 1 q)
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) k))
  have hg := IndReg.eq (RegComp.mod (RegComp.coord 2 1) (RegComp.const 2 (k+1)))
    (RegComp.const 2 k)
  have hc := regComp_candidateCommitCode M p hi
  obtain ⟨_,ht,ha,hz,ho⟩ := liveScheduleSpec_indexable (candidateReadMachine M) p hi
  refine ⟨lindexed_of_regComp hd, ?_, ?_, ?_, ?_⟩
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg (RegComp.const 2 0) (regComp_of_lindexed ht))
    by_cases h : a 1%(k+1)=k <;> simp [candidateSpec, candidateDescriptor, h]
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg (RegComp.const 2 0) (regComp_of_lindexed ha))
    by_cases h : a 1%(k+1)=k <;> simp [candidateSpec, candidateDescriptor, h]
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg hc (regComp_of_lindexed hz))
    by_cases h : a 1%(k+1)=k <;> simp [candidateSpec, candidateDescriptor, h]
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg hc (regComp_of_lindexed ho))
    by_cases h : a 1%(k+1)=k <;> simp [candidateSpec, candidateDescriptor, h]

end

end Agafonov.Closing.Holzer3
