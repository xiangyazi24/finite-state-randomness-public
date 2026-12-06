module
public import Agafonov.Closing.Holzer3.SyntacticFrontierReg
public import Agafonov.Closing.Holzer3.ReferenceCoverage
@[expose] public section

/-!
# Fixed-motion syntactic machines without reference coverage

Holzer (2002), Theorem 8. If every effective action moves every head
right, only the control state can differ within a syntactic layer.
A first-bit recognizer gives agreement even when the all-zero
reference stops earlier than an accepting computation.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

private theorem syntacticRun_right {k q : ℕ} (M : HolzerMachine Bool k q)
    (hm : ∀ s v a, HolzerEnabled M.instruction s v a → ∀ j, a.2 j = .right)
    (n t : ℕ) (c : HolzerConfig k q n) (hr : SyntacticRun M n t c) :
    ∀ j, HolzerPositions c j = t+1 := by
  induction t generalizing c with
  | zero =>
    change c = HolzerInitial M.start at hr
    subst c
    intro j
    rfl
  | succ t ih =>
    obtain ⟨d,hd,u,hu,htag,_,hp⟩ := hr
    obtain ⟨_,a,ha⟩ := htag
    have he : act0 M d.state (viewOfCode q u.val) = some a := by
      rw [hu,actN_eq] at ha
      exact ha
    intro j
    have hD : tabD M j u.val = 2 := by
      simp [tabD,hu,actN_eq,he,hm _ _ _ (act0_enabled M he) j,dirCode]
    rw [hp j, ih d hd j, hD]
    omega

/-- Fixed rightward motion of every enabled action gives syntactic agreement. -/
theorem syntacticAgreement_of_rightward {k q : ℕ} (M : HolzerMachine Bool k q)
    (hm : ∀ s v a, HolzerEnabled M.instruction s v a → ∀ j, a.2 j = .right) :
    SyntacticAgreement M := by
  intro n t c d hc hd
  funext j
  rw [syntacticRun_right M hm n t c hc j,syntacticRun_right M hm n t d hd j]

/-- Enter the final state and move right. -/
def firstBitAction : HolzerAction 1 2 := (1,fun _ => .right)

/-- The one-head machine whose only action, from the start state on the letter `true`,
enters the final state and moves right. -/
def firstBitMachine : HolzerMachine Bool 1 2 :=
  ⟨0,{1},fun s v => if s = 0 ∧ v 0 = .letter true then {firstBitAction} else ∅⟩

private theorem firstBitAction_only (s : Fin 2) (v : HolzerView Bool 1)
    (a : HolzerAction 1 2) (h : HolzerEnabled firstBitMachine.instruction s v a) :
    a = firstBitAction := by
  by_cases he : s = 0 ∧ v 0 = .letter true
  · simpa [firstBitMachine,he] using h.1
  · have hh := h.1
    simp [firstBitMachine,he] at hh

private theorem firstBit_det :
    HolzerDeterministic firstBitMachine.instruction := by
  intro s v a b ha hb
  exact (firstBitAction_only s v a ha).trans (firstBitAction_only s v b hb).symm

private theorem firstBit_syntactic : SyntacticAgreement firstBitMachine := by
  apply syntacticAgreement_of_rightward
  intro s v a ha j
  rw [firstBitAction_only s v a ha]
  rfl

private theorem firstBit_live :
    ∃ c : HolzerConfig 1 2 ([true] : List Bool).length,
      HolzerRun (HolzerUniformExecution firstBitMachine) [true] 1 c := by
  let c : HolzerConfig 1 2 ([true] : List Bool).length := ⟨1,fun _ => 2⟩
  let start : HolzerConfig 1 2 ([true] : List Bool).length := HolzerInitial 0
  refine ⟨c,start,rfl,firstBitAction,firstBitMachine.instruction,rfl,?_,rfl,?_⟩
  · refine ⟨?_,fun j => ?_⟩
    · change firstBitAction ∈
        (if start.state = 0 ∧ HolzerObserve [true] start 0 = .letter true
        then {firstBitAction} else ∅)
      have ht : start.state = 0 ∧ HolzerObserve [true] start 0 = .letter true :=
        ⟨rfl,rfl⟩
      rw [ite_eq_left ht]
      exact Finset.mem_singleton_self _
    · have hobs : HolzerObserve [true] start j = .letter true := rfl
      rw [hobs]
      constructor <;> intro h <;> cases h
  · intro j
    rfl

private theorem firstBit_zero_dead (d : HolzerConfig 1 2 ([false] : List Bool).length) :
    ¬ HolzerRun (HolzerUniformExecution firstBitMachine) [false] 1 d := by
  rintro ⟨c,hc,a,δ,hδ,hmem,_,_⟩
  change c = HolzerInitial firstBitMachine.start at hc
  subst c
  have he : δ = firstBitMachine.instruction := Option.some.inj hδ.symm
  subst δ
  have ha := hmem.1
  change a ∈ (if firstBitMachine.start = 0 ∧
    HolzerObserve [false] (HolzerInitial firstBitMachine.start : HolzerConfig 1 2 1) 0 = .letter true
    then {firstBitAction} else ∅) at ha
  have ho : HolzerObserve [false] (HolzerInitial firstBitMachine.start : HolzerConfig 1 2 1) 0 = .letter false := rfl
  rw [ho] at ha
  simp at ha

/-- Syntactic agreement is a nonempty sufficient condition not
requiring coverage by the all-zero reference. -/
theorem syntacticAgreement_without_zeroReference :
    ∃ M : HolzerMachine Bool 1 2,
      HolzerDeterministic M.instruction ∧ SyntacticAgreement M ∧
      ¬ ZeroReferenceCovers M ∧ HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  refine ⟨firstBitMachine,firstBit_det,firstBit_syntactic,?_,
    syntacticAgreement_uniformNC firstBitMachine firstBit_det firstBit_syntactic⟩
  intro h
  obtain ⟨c,hc⟩ := firstBit_live
  obtain ⟨d,hd⟩ := h [true] 1 c (by decide) hc
  exact firstBit_zero_dead d hd

end Agafonov.Closing.Holzer3
