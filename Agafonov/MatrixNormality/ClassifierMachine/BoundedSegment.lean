module
public import Agafonov.Holzer.LogSpaceDefinitions

@[expose] public section

/-!
# Bounded finite computation segments

A single constructed deterministic terminal run suffices to certify the
work-head bound over every run prefix. This module gives the finite-path
lemmata needed to compose scans without imposing a clock on those scans.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace

/-- A finite run segment, including the bound on both endpoints. -/
inductive BoundedSegment (M : Machine) (w : List Bool) (S : ℕ) :
    M.Config → M.Config → Prop
  | single (c) (h : c.workHead < S) : BoundedSegment M w S c c
  | snoc {c d e} : BoundedSegment M w S c d → M.Step w d e →
      e.workHead < S → BoundedSegment M w S c e

/-- Both the initial and final configurations of a bounded segment
satisfy its work-head bound. -/
theorem BoundedSegment.endpoints {M : Machine} {w : List Bool} {S : ℕ}
    {c d : M.Config} (h : BoundedSegment M w S c d) :
    c.workHead < S ∧ d.workHead < S := by
  induction h with
  | single h => exact ⟨h, h⟩
  | snoc _ _ he ih => exact ⟨ih.1, he⟩

/-- Concatenation of bounded segments. -/
theorem BoundedSegment.trans {M : Machine} {w : List Bool} {S : ℕ}
    {c d e : M.Config} (h : BoundedSegment M w S c d)
    (h' : BoundedSegment M w S d e) : BoundedSegment M w S c e := by
  induction h' with
  | single => exact h
  | snoc _ hstep he ih => exact .snoc ih hstep he

/-- A deterministic machine has at most one successor of a configuration. -/
theorem foldedStep_unique (M : Machine) (hM : M.Deterministic) (w : List Bool)
    {c d d' : M.Config} (h : M.Step w c d) (h' : M.Step w c d') : d = d' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨a', ha', rfl⟩ := h'
  rw [hM _ _ _ a ha a' ha']

/-- Numbered runs of a deterministic machine have a unique endpoint at
each time at which they exist. -/
theorem foldedRun_unique (M : Machine) (hM : M.Deterministic) (w : List Bool)
    {t : ℕ} {c d : M.Config} (h : M.Run w t c) (h' : M.Run w t d) : c = d := by
  induction h generalizing d with
  | zero => cases h'; rfl
  | succ hrun hstep ih =>
      cases h' with
      | succ hrun' hstep' =>
          have he := ih hrun'
          subst he
          exact foldedStep_unique M hM w hstep hstep'

/-- A longer legal computation has a prefix at every smaller time. -/
theorem foldedRun_prefix (M : Machine) (w : List Bool) {n m : ℕ}
    {c : M.Config} (h : M.Run w n c) (hm : m ≤ n) :
    ∃ d, M.Run w m d := by
  induction h with
  | zero =>
      have he : m = 0 := by omega
      subst m
      exact ⟨M.initial, .zero⟩
  | @succ n c d hrun hstep ih =>
      by_cases he : m = n + 1
      · subst m
        exact ⟨d, .succ hrun hstep⟩
      · exact ih (by omega)

/-- A terminal numbered run bounds the length of every run of a
deterministic machine. -/
theorem foldedRun_terminal_le (M : Machine) (hM : M.Deterministic) (w : List Bool)
    {t n : ℕ} {c d : M.Config}
    (h : M.Run w t c) (ht : M.Terminal w c) (h' : M.Run w n d) : n ≤ t := by
  by_contra hn
  obtain ⟨e, he⟩ := foldedRun_prefix M w h' (m := t + 1) (by omega)
  cases he with
  | succ hp hstep =>
      have hc := foldedRun_unique M hM w h hp
      subst hc
      exact ht _ hstep

/-- If a deterministic run prefix satisfies a uniform space bound, a
bounded continuation keeps every run no longer than the new endpoint
within that same bound. -/
theorem BoundedSegment.extend_run {M : Machine} {w : List Bool} {S t : ℕ}
    {c d : M.Config} (h : BoundedSegment M w S c d) (hM : M.Deterministic)
    (hstart : M.Run w t c)
    (hbound : ∀ n e, n ≤ t → M.Run w n e → e.workHead < S) :
    ∃ u, t ≤ u ∧ M.Run w u d ∧
      ∀ n e, n ≤ u → M.Run w n e → e.workHead < S := by
  induction h with
  | single => exact ⟨t, le_rfl, hstart, hbound⟩
  | snoc _ hstep he ih =>
      obtain ⟨u, htu, hu, hb⟩ := ih
      have hd := Machine.Run.succ hu hstep
      refine ⟨u + 1, by omega, hd, ?_⟩
      intro n e hn hrun
      by_cases hle : n ≤ u
      · exact hb n e hle hrun
      · have hen : n = u + 1 := by omega
        subst n
        have heq := foldedRun_unique M hM w hd hrun
        subst e
        exact he

/-- A bounded segment from the initial configuration to a terminal
configuration gives all-prefix halting and space guarantees. -/
theorem BoundedSegment.halts_space {M : Machine} {w : List Bool} {S : ℕ}
    {c : M.Config} (h : BoundedSegment M w S M.initial c)
    (hM : M.Deterministic) (ht : M.Terminal w c) :
    M.HaltsOn w ∧ M.UsesSpace w S ∧ ∃ n, M.Run w n c := by
  obtain ⟨u, _, hu, hb⟩ := h.extend_run (t := 0) hM (.zero) (by
    intro n e hn he
    have he0 : n = 0 := by omega
    subst n
    cases he
    exact h.endpoints.1)
  have hle : ∀ n e, M.Run w n e → n ≤ u :=
    fun _ _ he => foldedRun_terminal_le M hM w hu ht he
  exact ⟨⟨u, hle⟩, fun n e he => hb n e (hle n e he) he, u, hu⟩

end Agafonov.MatrixNormality.ClassifierMachine
