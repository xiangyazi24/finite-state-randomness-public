module
public import Agafonov.Algthermo.Heads.SelectorTargetReplay
public import Agafonov.Algthermo.Heads.UniformRootFiberTest
@[expose] public section

/-!
# Uniform capital bound for a prepared noncontact block

The fixed-interface replay in *Selection-based multi-head
Kamae–Weiss* (§3.14.14) hides a finite source interval. Conditional
on exterior raw roots, predictable sampling supplies a fair source
vector independent of the target's raw letters. The target replay
uses distinct addresses, and its old view is fixed in each fiber.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- Arrange the target reader's raw vector first and sampled source
vector second in the finite joint input. -/
def selectorPreparedReader {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r H : ℕ) (copy : ℕ → Prop) (w : List (Fin 2)) : Fin ((H+1)+(H+1)) :=
  finSumFinEquiv ((Equiv.sumComm (Fin (H+1)) (Fin (H+1))) (selectorTargetReplayRead S s r H copy w))

/-- The prepared reader preserves the distinct-query property of the
two-stream target rule. -/
theorem selectorPreparedReader_injective {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r H : ℕ) (copy : ℕ → Prop) (x : ℕ → Fin 2) :
    Function.Injective (fun i : Fin H => selectorPreparedReader S s r H copy (prefixList x i.val)) :=
  finSumFinEquiv.injective.comp ((Equiv.sumComm (Fin (H+1)) (Fin (H+1))).injective.comp
    (selectorTargetReplayRead_injective S s r H copy x))

/-- The target word reconstructed from the finite hidden source
roots and target vector. The source is predictably marked and
padded to the full reserved length. -/
def selectorPreparedBlockWord {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r H sourceWidth : ℕ) (copy : ℕ → Prop) (mark : List (Fin 2) → Prop)
    (w : Fin ((H+1)+(sourceWidth+(H+1))) → Fin 2) : Fin H → Fin 2 :=
  let raw (i : Fin (H+1)) := w (i.castAdd (sourceWidth+(H+1)))
  let hidden (i : Fin (sourceWidth+(H+1))) := w (i.natAdd (H+1))
  let sampled (j : Fin (H+1)) := paddedRetainedSample sourceWidth mark (paddedRetainedInput hidden) j.val
  freshQueryTuple (selectorPreparedReader S s r H copy) (Fin.addCases raw sampled) H

/-- Every fixed prepared block has the ordinary fair capital
multiplier tail, uniform in its source cap and old replay view. -/
theorem selectorPreparedBlock_fraction {Q : Type*} {q k : ℕ}
    (S : Selector (Fin 2) Q) (s : Q) (r H sourceWidth : ℕ) (copy : ℕ → Prop)
    (mark : List (Fin 2) → Prop) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (old : List (Fin 2)) (g : Fin q) (p : Fin k → ℕ) (T : ℝ) (hT : 0 < T) :
    rootTestFraction (fun w => T ≤ (blockTrace G old g p
      (List.ofFn (selectorPreparedBlockWord S s r H sourceWidth copy mark w))).factors.prod) ≤ ENNReal.ofReal (1/T) := by
  let test (a : Fin H → Fin 2) := T ≤ (blockTrace G old g p (List.ofFn a)).factors.prod
  let read := selectorPreparedReader S s r H copy
  let test' (u v : Fin (H+1) → Fin 2) := test (freshQueryTuple read (Fin.addCases u v) H)
  change rootTestFraction (fun w => test'
    (fun i => w (i.castAdd (sourceWidth+(H+1))))
    (fun j => paddedRetainedSample sourceWidth mark
      (paddedRetainedInput (fun i => w (i.natAdd (H+1)))) j.val)) ≤ _
  rw [paddedRetainedSample_joint_test]
  have he (w : Fin ((H+1)+(H+1)) → Fin 2) :
      Fin.addCases (fun i : Fin (H+1) => w (i.castAdd (H+1)))
        (fun j : Fin (H+1) => w (j.natAdd (H+1))) = w := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [Fin.addCases_left]
    · intro j; rw [Fin.addCases_right]
  have he' : (fun w : Fin ((H+1)+(H+1)) → Fin 2 => test'
      (fun i => w (i.castAdd (H+1))) (fun j => w (j.natAdd (H+1)))) =
      fun w => test (freshQueryTuple read w H) := by
    funext w
    unfold test'
    rw [he]
  rw [he',freshQueryTuple_test_fraction read (selectorPreparedReader_injective S s r H copy) test]
  exact blockTrace_bad_fraction G old g p H T hT

/-- Averaging fixed exterior views gives the same Markov tail for
any matched actual event included in the prepared replay test. -/
theorem selectorPreparedBlock_tail {I Q : Type*} [DecidableEq I] {q k : ℕ}
    (outside : Finset I) (H sourceWidth : ℕ)
    (addr : Fin ((H+1)+(sourceWidth+(H+1))) → I) (hinj : Function.Injective addr)
    (hfresh : ∀ i, addr i ∉ outside)
    (S : (outside → Fin 2) → Selector (Fin 2) Q) (s : (outside → Fin 2) → Q)
    (r : ℕ) (copy : ℕ → Prop) (mark : (outside → Fin 2) → List (Fin 2) → Prop)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (old : (outside → Fin 2) → List (Fin 2)) (g : Fin q) (p : Fin k → ℕ) (T : ℝ) (hT : 0 < T)
    (bad : Set (I → Fin 2))
    (hmatch : ∀ x ∈ bad, let v := fun i : outside => x i.val
      T ≤ (blockTrace G (old v) g p (List.ofFn (selectorPreparedBlockWord (S v) (s v) r H sourceWidth copy
        (mark v) (fun i => x (addr i))))).factors.prod) :
    fairRootLaw I bad ≤ ENNReal.ofReal (1/T) := by
  let test (v : outside → Fin 2) (w : Fin ((H+1)+(sourceWidth+(H+1))) → Fin 2) :=
    T ≤ (blockTrace G (old v) g p (List.ofFn (selectorPreparedBlockWord (S v) (s v) r H sourceWidth copy (mark v) w))).factors.prod
  apply (measure_mono (show bad ⊆ {x | test (fun i => x i.val) (fun j => x (addr j))} from hmatch)).trans
  exact fairRoot_fiberTest_le outside addr hinj hfresh test _ (fun v =>
    selectorPreparedBlock_fraction (S v) (s v) r H sourceWidth copy (mark v) G (old v) g p T hT)

end
end Agafonov.Algthermo.Heads
