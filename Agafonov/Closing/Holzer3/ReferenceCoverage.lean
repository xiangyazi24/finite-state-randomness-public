module
public import Agafonov.Closing.Holzer.ReferenceTrace
public import Agafonov.Closing.Holzer3.LiveScheduleCorrectness
public import Agafonov.Holzer.HierarchyProof
public import Agafonov.Holzer.OneHead
@[expose] public section

/-!
# Reference words in Holzer's uniform branching-program construction

For Theorem 8 of Holzer (2002), a single reference suffices if it reaches
every time at which the simulator still needs a head observation. Different
words may halt at different times. Synchronized machines supply such a
reference, giving a characterization of L-uniform NC¹ by coverage.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

variable {k q : ℕ}

/-- The all-zero word reaches every time below the configuration bound
that is realized on any word of the same length. -/
def ZeroReferenceCovers (M : HolzerMachine Bool k q) : Prop :=
  ∀ (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length),
    t < q * (w.length + 2)^k →
    HolzerRun (HolzerUniformExecution M) w t c →
    ∃ d, HolzerRun (HolzerUniformExecution M) (List.replicate w.length false) t d

/-- A common halting time provides a live zero reference up to that time. -/
theorem zeroReferenceCovers_of_commonHalt (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hh : HolzerCommonHalt (HolzerUniformExecution M)) : ZeroReferenceCovers M := by
  intro w t c _ hc
  obtain ⟨T, hT⟩ := hh w.length
  have ht := ((hT w rfl).2 t c hc).1
  let z := List.replicate w.length false
  obtain ⟨d, hr⟩ := (hT z (List.length_replicate ..)).1
  have hb := (ref_of_run M hd z T d hr).2.2
  obtain ⟨v, hv, _, _⟩ := run_of_ref M z t (fun s hs => hb s (lt_of_lt_of_le hs ht))
  exact ⟨v, hv⟩

/-- The tally simulation of Holzer's Theorem 8 gives a uniform formula
when the tally word covers the live prefixes. -/
theorem uniformNC_of_zeroReferenceCovers (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hp : HolzerP (HolzerUniformExecution M)) (hz : ZeroReferenceCovers M) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  let p (j : Fin k) (n t : ℕ) := curN q n (iterN M n t) j.val
  apply liveSchedule_uniformNC M hd p
  · intro w t c ht hc j
    let z := List.replicate w.length false
    have hlen : z.length = w.length := List.length_replicate ..
    obtain ⟨d, hd'⟩ := hz w t c ht hc
    have hpos := congrFun (hp z w hlen t d c hd' hc) j
    have href := congrFun (ref_of_run M hd z t d hd').2.1 j
    have he := congrArg (fun n => (refRun M n z t).2 j) hlen
    exact (curN_iterN M w.length t j).trans (he.symm.trans (href.symm.trans hpos))
  · intro j
    exact lindexed_of_regComp (regComp_curN (RegComp.coord 2 0) (regComp_iterN M) j.val)

/-- Exactly the L-uniform NC¹ languages have a deterministic defined-time
recognizer whose zero reference covers its live computations. -/
theorem uniformNC_iff_zeroReferenceCovers (A : Set (List Bool)) :
    A ∈ HolzerUniformNCClass ↔ ∃ k q, 0 < k ∧ ∃ M : HolzerMachine Bool k q,
      HolzerDeterministic M.instruction ∧ HolzerP (HolzerUniformExecution M) ∧
      ZeroReferenceCovers M ∧ HolzerUniformLanguage M = A := by
  constructor
  · intro h
    rw [(holzerTheoremEight_holds .synchronized (Or.inr rfl)).2] at h
    obtain ⟨k, hk, _, _, _, q, M, hd, _, hU, hA⟩ := h
    exact ⟨k, q, hk, M, hd rfl, hU.1,
      zeroReferenceCovers_of_commonHalt M (hd rfl) hU.2, hA⟩
  · rintro ⟨_, _, _, M, hd, hp, hz, rfl⟩
    exact uniformNC_of_zeroReferenceCovers M hd hp hz

/-- Coverage can fail for a given recognizer even though its language
has a uniform NC¹ formula family (Holzer, Theorems 5 and 8). -/
theorem zeroReferenceCovers_can_fail_in_uniformNC :
    ∃ M : HolzerMachine Bool 1 1, HolzerDeterministic M.instruction ∧
      HolzerP (HolzerUniformExecution M) ∧ ¬ ZeroReferenceCovers M ∧
      HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  obtain ⟨M, hd, hp, ⟨c, hr⟩, hz⟩ :=
    Agafonov.Closing.Holzer.definedTime_zeroReference_shortfall
  refine ⟨M, hd, hp, ?_, ?_⟩
  · intro h
    obtain ⟨d, hd'⟩ := h [true] 1 c (by decide) hr
    exact hz d hd'
  · rw [(holzerTheoremEight_holds .full (Or.inl rfl)).2]
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [(HolzerTheoremFiveRegularStatement_holds Bool inferInstance inferInstance).2 .full true false]
    exact holzer_oneHead_regular M

/-- Deterministic machines with a fixed positive number of heads,
agreement at defined times, and coverage by the all-zero reference. -/
def ReferenceCoveredClass (k : ℕ) : HolzerBinaryClass :=
  {A | ∃ q, 0 < k ∧ ∃ M : HolzerMachine Bool k q,
    HolzerDeterministic M.instruction ∧ HolzerP (HolzerUniformExecution M) ∧
    ZeroReferenceCovers M ∧ HolzerUniformLanguage M = A}

/-- Holzer's Theorem 8 with the tally-reference hypothesis used in
the construction on p. 104. -/
theorem referenceCovered_theoremEight :
    HolzerUniformNCClass = {A | ∃ k, A ∈ ReferenceCoveredClass k} :=
  Set.ext uniformNC_iff_zeroReferenceCovers

/-- The two completeness comparisons of Corollary 9 for recognizers
with tally-reference coverage. -/
theorem referenceCovered_corollaryNine :
    (HolzerUniformNCClass = LogspaceL ↔ HolzerUniformClass Bool 2 true true ⊆
      {A | ∃ k, A ∈ ReferenceCoveredClass k}) ∧
    (HolzerUniformNCClass = LogspaceNL ↔ HolzerUniformClass Bool 2 false true ⊆
      {A | ∃ k, A ∈ ReferenceCoveredClass k}) := by
  have h := holzerCorollaryNine_holds .full (Or.inl rfl)
  rw [← (holzerTheoremEight_holds .full (Or.inl rfl)).2] at h
  simpa only [← referenceCovered_theoremEight] using h

/-- The fixed-head comparison of Theorem 19 with tally-reference coverage
in the head-class hypothesis. -/
theorem referenceCovered_theoremNineteen
    (h : ∃ k, 2 ≤ k ∧ ReferenceCoveredClass k = HolzerUniformClass Bool k true false) :
    HolzerUniformNCClass = LogspaceL := by
  obtain ⟨k, hk, he⟩ := h
  apply referenceCovered_corollaryNine.1.mpr
  intro A hA
  refine ⟨k, ?_⟩
  rw [he]
  exact holzerUniform_det_mono hk (holzerUniformClass_oneWay_subset 2 true hA)

end Agafonov.Closing.Holzer3
