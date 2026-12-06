module
public import Agafonov.Closing.Holzer3.LiveSchedule
public import Agafonov.Holzer.UniformDescentRegStep
@[expose] public section

/-!
# Constant-width streams of actual input observations

Holzer (2002), Theorem 8. A single indexed stream contains equal-length
blocks, each independently evaluating on the original input to obtain
the marked observations at a given machine time. The blocks need not
compute a length-only head trajectory.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- Each time block of the same indexed stream is evaluated separately
from the supplier's fixed starting state. Its result is a symbol tuple. -/
structure ActualObservationStream (k : ℕ) where
  stream : CWStreamSpec
  blockLength : ℕ → ℕ
  decode : Fin stream.b → HolzerView Bool k

/-- The supplier has enough stream positions to address all time blocks
through the finite configuration bound. -/
def ActualObservationFits (S : ActualObservationStream k) (q : ℕ) : Prop :=
  ∀ n, S.blockLength n * (q*(n+2)^k) ≤ S.stream.depth n

/-- The supplier's joint descriptor graph and block length are indexed. -/
def ActualObservationIndexed (S : ActualObservationStream k) : Prop :=
  CWStreamIndexable S.stream ∧ HolzerIndexedUnary S.blockLength

/-- The independently evaluated block returns the observations of the
actual input on every legal prefix. No correctness is required after a
block or beyond the configuration-count cutoff. -/
def ActualObservationCorrect (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) : Prop :=
  ∀ (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length),
    t < q*(w.length+2)^k → HolzerRun (HolzerUniformExecution M) w t c →
      S.decode (cwStreamFoldInterval S.stream (HolzerBPInput w)
        (S.blockLength w.length*t) (S.blockLength w.length) S.stream.start) =
          HolzerObserve w c

/-- The product control comprises the simulated control and blocked
flag, and the working state of the observation stream. -/
abbrev ObservationState (q b : ℕ) := (Fin q × Bool) × Fin b

/-- Product-stream width. -/
def observationWidth (q b : ℕ) : ℕ := Fintype.card (ObservationState q b)

/-- Finite representation of the product state. -/
def observationEquiv (q b : ℕ) : ObservationState q b ≃ Fin (observationWidth q b) :=
  Fintype.equivFin _

/-- Transport a product-state map to the width-indexed finite set. -/
def liftObservationMap {b : ℕ} (f : ObservationState q b → ObservationState q b) :
    Fin (observationWidth q b) → Fin (observationWidth q b) :=
  fun s => observationEquiv q b (f ((observationEquiv q b).symm s))

/-- Apply an observation-state map, leaving the outer control unchanged. -/
def observationReadMap {b : ℕ} (f : Fin b → Fin b) :
    ObservationState q b → ObservationState q b :=
  fun s => (s.1, f s.2)

/-- The read code transports a map of the supplier to the product state. -/
def observationReadCode (b c : ℕ) : ℕ :=
  (cwMapEncode (liftObservationMap (q := q) (observationReadMap (cwMapDecodeNat b c)))).val

/-- Commit the buffered symbols to the simulated control, latching
the first blocked outcome and restarting the supplier state. -/
def observationCommitMap (M : HolzerMachine Bool k q) (S : ActualObservationStream k)
    (s : ObservationState q S.stream.b) : ObservationState q S.stream.b :=
  let control := if s.1.2 = true then s.1
    else match act0 M s.1.1 (S.decode s.2) with
      | none => (s.1.1, true)
      | some a => (a.1, false)
  (control, S.stream.start)

/-- The constant code of the commit instruction. -/
def observationCommitCode (M : HolzerMachine Bool k q) (S : ActualObservationStream k) : ℕ :=
  (cwMapEncode (liftObservationMap (observationCommitMap M S))).val

/-- The compiler inserts a commit after every fixed-length read block. -/
def observationDepth (S : ActualObservationStream k) (q n : ℕ) : ℕ :=
  (S.blockLength n+1)*(q*(n+2)^k)

/-- The source stream position corresponding to a noncommit slot. -/
def observationSlot (S : ActualObservationStream k) (n τ : ℕ) : ℕ :=
  S.blockLength n*(τ/(S.blockLength n+1)) + τ%(S.blockLength n+1)

/-- The last slot of each macro is its commit instruction. -/
def observationCommitSlot (S : ActualObservationStream k) (n τ : ℕ) : Prop :=
  τ%(S.blockLength n+1) = S.blockLength n

/-- The commit-slot guard is an ordinary numerical equality. -/
instance observationCommitSlotDecidable (S : ActualObservationStream k) (n τ : ℕ) :
    Decidable (observationCommitSlot S n τ) :=
  inferInstanceAs (Decidable (_ = _))

/-- Product descriptor: copy a read descriptor with product map codes,
or insert a constant commit map. -/
def observationDescriptor (M : HolzerMachine Bool k q) (S : ActualObservationStream k)
    (n τ : ℕ) : CWStreamDescriptor :=
  if observationCommitSlot S n τ then
    (0,0,observationCommitCode M S, observationCommitCode M S)
  else
    let d := S.stream.descriptor n (observationSlot S n τ)
    (d.1, d.2.1, observationReadCode (q := q) S.stream.b d.2.2.1,
      observationReadCode (q := q) S.stream.b d.2.2.2)

/-- Every noncommit slot within the compiled depth is within the
advertised depth of the supplier. -/
theorem observationSlot_lt (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    (n τ : ℕ) (ht : τ < observationDepth S q n)
    (hc : ¬ observationCommitSlot S n τ) :
    observationSlot S n τ < S.stream.depth n := by
  have hb : 0 < S.blockLength n+1 := Nat.succ_pos _
  have hdiv : τ/(S.blockLength n+1) < q*(n+2)^k :=
    (Nat.div_lt_iff_lt_mul hb).mpr (by
      rw [Nat.mul_comm (q*(n+2)^k)]
      exact ht)
  have hmod : τ%(S.blockLength n+1) < S.blockLength n := by
    have hm := Nat.mod_lt τ hb
    unfold observationCommitSlot at hc
    omega
  unfold observationSlot
  calc
    _ < S.blockLength n*(τ/(S.blockLength n+1)) + S.blockLength n :=
      Nat.add_lt_add_left hmod _
    _ = S.blockLength n*(τ/(S.blockLength n+1)+1) := by rw [Nat.mul_succ]
    _ ≤ S.blockLength n*(q*(n+2)^k) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ S.stream.depth n := hf n

/-- Transported codes always fit the fixed product-map alphabet. -/
theorem observationReadCode_lt (b c : ℕ) :
    observationReadCode (q := q) b c < observationWidth q b ^ observationWidth q b :=
  (cwMapEncode (liftObservationMap (q := q) (observationReadMap (cwMapDecodeNat b c)))).isLt

/-- The commit code fits the fixed product-map alphabet. -/
theorem observationCommitCode_lt (M : HolzerMachine Bool k q) (S : ActualObservationStream k) :
    observationCommitCode M S < observationWidth q S.stream.b ^ observationWidth q S.stream.b :=
  (cwMapEncode (liftObservationMap (observationCommitMap M S))).isLt

/-- Every valid supplier descriptor transports to a valid product
descriptor; the additional commit descriptor is always valid. -/
theorem observationDescriptor_valid (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    (n τ : ℕ) (ht : τ < observationDepth S q n) :
    let d := observationDescriptor M S n τ
    (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2.1 = d.2.2.2 ∧
        d.2.2.1 < observationWidth q S.stream.b ^ observationWidth q S.stream.b) ∨
    (d.1 = 1 ∧ d.2.1 < n ∧
        d.2.2.1 < observationWidth q S.stream.b ^ observationWidth q S.stream.b ∧
        d.2.2.2 < observationWidth q S.stream.b ^ observationWidth q S.stream.b) := by
  dsimp only
  by_cases hc : observationCommitSlot S n τ
  · left
    simp [observationDescriptor, hc, observationCommitCode_lt]
  · simp only [observationDescriptor, ite_eq_right hc]
    obtain h | h := S.stream.descriptor_valid n (observationSlot S n τ)
      (observationSlot_lt S hf n τ ht hc)
    · exact Or.inl ⟨h.1, h.2.1, congrArg (observationReadCode (q := q) S.stream.b) h.2.2.1,
        observationReadCode_lt _ _⟩
    · exact Or.inr ⟨h.1, h.2.1, observationReadCode_lt _ _, observationReadCode_lt _ _⟩

/-- The compiled stream has fixed product width, reads the original
input only, and accepts exactly when the outer verdict is latched final. -/
def observationProductSpec (M : HolzerMachine Bool k q) (S : ActualObservationStream k)
    (hf : ActualObservationFits S q) : CWStreamSpec where
  b := observationWidth q S.stream.b
  b_pos := Fintype.card_pos_iff.mpr ⟨((M.start, false), S.stream.start)⟩
  start := observationEquiv q S.stream.b ((M.start,false), S.stream.start)
  accepting := Finset.univ.filter (fun s =>
    ((observationEquiv q S.stream.b).symm s).1.2 = true ∧
      ((observationEquiv q S.stream.b).symm s).1.1 ∈ M.final)
  depth := observationDepth S q
  descriptor := observationDescriptor M S
  descriptor_valid := observationDescriptor_valid M S hf

/-- Unary indexability of the block length yields an indexed function
of the length coordinate of a two-variable query. -/
theorem regComp_observationLength (S : ActualObservationStream k)
    (hi : ActualObservationIndexed S) : RegComp 2 (fun a => S.blockLength (a 0)) := by
  exact RegComp.comp (regComp_of_lindexed hi.2) (fun _ => RegComp.coord 2 0)

/-- The source-slot address is computed by bounded arithmetic. -/
theorem regComp_observationSlot (S : ActualObservationStream k)
    (hi : ActualObservationIndexed S) : RegComp 2 (fun a => observationSlot S (a 0) (a 1)) := by
  have hl := regComp_observationLength S hi
  have hb := RegComp.add hl (RegComp.const 2 1)
  have ht := RegComp.div (RegComp.coord 2 1) hb
  have hu := RegComp.mod (RegComp.coord 2 1) hb
  exact RegComp.add (RegComp.mul hl ht) hu

/-- The commit guard is register computable. -/
theorem regComp_observationCommitSlot (S : ActualObservationStream k)
    (hi : ActualObservationIndexed S) :
    IndReg (fun a : Fin 2 → ℕ => observationCommitSlot S (a 0) (a 1)) := by
  have hl := regComp_observationLength S hi
  exact IndReg.eq (RegComp.mod (RegComp.coord 2 1)
    (RegComp.add hl (RegComp.const 2 1))) hl

/-- Product read codes form a finite table with a constant default,
the transported identity map, at malformed source codes. -/
theorem regComp_observationReadCode (b : ℕ) {r : ℕ} {f : (Fin r → ℕ) → ℕ}
    (hf : RegComp r f) : RegComp r (fun a => observationReadCode (q := q) b (f a)) := by
  refine RegComp.of_eq (fun a => ?_) (RegComp.ite (IndReg.lt hf (RegComp.const r (b^b)))
    (RegComp.table hf (observationReadCode (q := q) b) (b^b))
    (RegComp.const r (observationReadCode (q := q) b (b^b))))
  by_cases h : f a < b^b
  · simp [h]
  · simp [h, observationReadCode, cwMapDecodeNat]

/-- Composition of an indexed descriptor component with the source-slot
address preserves register computability. -/
theorem regComp_observationComponent (S : ActualObservationStream k)
    (hi : ActualObservationIndexed S) (f : ℕ → ℕ → ℕ) (hf : HolzerIndexedBinary f) :
    RegComp 2 (fun a => f (a 0) (observationSlot S (a 0) (a 1))) :=
  RegComp.comp2 (regComp_of_lindexed hf) (RegComp.coord 2 0) (regComp_observationSlot S hi)

/-- The product descriptor graph is in logspace, and its depth is
indexed. This uses the same actual unary tuple graph as NC¹ uniformity. -/
theorem observationProductSpec_indexable (M : HolzerMachine Bool k q)
    (S : ActualObservationStream k) (hf : ActualObservationFits S q)
    (hi : ActualObservationIndexed S) : CWStreamIndexable (observationProductSpec M S hf) := by
  have hl : RegComp 1 (fun a => S.blockLength (a 0)) := regComp_of_lindexed hi.2
  have hdepth : RegComp 1 (fun a => observationDepth S q (a 0)) :=
    RegComp.mul (RegComp.add hl (RegComp.const 1 1))
      (RegComp.mul (RegComp.const 1 q)
        (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) k))
  have hg := regComp_observationCommitSlot S hi
  obtain ⟨_,htag,haddr,hzero,hone⟩ := hi.1
  have ht := regComp_observationComponent S hi _ htag
  have ha := regComp_observationComponent S hi _ haddr
  have hz := regComp_observationReadCode (q := q) S.stream.b
    (regComp_observationComponent S hi _ hzero)
  have ho := regComp_observationReadCode (q := q) S.stream.b
    (regComp_observationComponent S hi _ hone)
  refine ⟨lindexed_of_regComp hdepth, ?_, ?_, ?_, ?_⟩
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg (RegComp.const 2 0) ht)
    by_cases h : observationCommitSlot S (a 0) (a 1) <;>
      simp [observationProductSpec, observationDescriptor, h]
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg (RegComp.const 2 0) ha)
    by_cases h : observationCommitSlot S (a 0) (a 1) <;>
      simp [observationProductSpec, observationDescriptor, h]
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg
      (RegComp.const 2 (observationCommitCode M S)) hz)
    by_cases h : observationCommitSlot S (a 0) (a 1) <;>
      simp [observationProductSpec, observationDescriptor, h]
  · apply lindexed_of_regComp
    refine RegComp.of_eq (fun a => ?_) (RegComp.ite hg
      (RegComp.const 2 (observationCommitCode M S)) ho)
    by_cases h : observationCommitSlot S (a 0) (a 1) <;>
      simp [observationProductSpec, observationDescriptor, h]

end

end Agafonov.Closing.Holzer3
