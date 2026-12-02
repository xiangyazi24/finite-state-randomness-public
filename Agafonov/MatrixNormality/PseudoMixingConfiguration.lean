import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.CaseTwoLiveDecay
import Agafonov.MatrixNormality.StronglyConnectedCapital
import Mathlib.Data.Fintype.Powerset

/-!
# Finite configurations for pseudo-mixing words

For a fixed support E, a configuration records the current support
image of E and the current support image of each singleton contained
in E. Each input letter applies the support-selector transition to
every recorded support. The terminal predicate says that E has
returned to itself and each tracked singleton has either returned to
E or vanished.

The terminal predicate is equivalent to the existing list-word
pseudo-mixing predicate. Lemma 25 supplies a pseudo-mixing word on
a nonempty closed support; the positive-word lemma makes its path
nontrivial. This is the finite configuration representation of
Bienvenu, Cifuentes, and Gimbert, Lemma 25, arXiv:2604.12457v1,
Section 3.3, pp. 19--20.

This module proves finiteness and path existence only. It does not
assert a numerical word-length bound.
-/

namespace Agafonov

noncomputable section

/-- A configuration for a fixed support E: the current image of E
and the current image of every singleton contained in E. -/
structure PseudoMixingConfiguration {m : ℕ}
    (E : Finset (Fin m)) where
  supportImage : Finset (Fin m)
  singletonImages : {i : Fin m // i ∈ E} → Finset (Fin m)

/-- The configuration space is finite: it is a product of a finite
powerset and a finite function space. -/
instance pseudoMixingConfigurationFintype
    {m : ℕ} (E : Finset (Fin m)) :
    Fintype (PseudoMixingConfiguration E) := by
  classical
  letI : Fintype {i : Fin m // i ∈ E} :=
    Fintype.ofFinite {i : Fin m // i ∈ E}
  exact Fintype.ofEquiv
    (Finset (Fin m) ×
      ({i : Fin m // i ∈ E} → Finset (Fin m)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.supportImage, c.singletonImages)
      left_inv := by
        intro p
        cases p
        rfl
      right_inv := by
        intro c
        cases c
        rfl }

/-- In particular, the configuration space is a finite type. -/
theorem pseudoMixingConfiguration_finite
    {m : ℕ} (E : Finset (Fin m)) :
    Finite (PseudoMixingConfiguration E) := by
  infer_instance

/-- The one-letter transition relation updates the image of E and
each tracked singleton by the support automaton's one-letter step. -/
def pseudoMixingConfigurationTransition
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E)
    (a : Fin q)
    (d : PseudoMixingConfiguration E) : Prop :=
  d.supportImage = (supportSelector M).step c.supportImage a ∧
    ∀ i : {i : Fin m // i ∈ E},
      d.singletonImages i =
        (supportSelector M).step (c.singletonImages i) a

/-- The unique configuration obtained by reading one letter. -/
def pseudoMixingConfigurationStep
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E)
    (a : Fin q) : PseudoMixingConfiguration E :=
  { supportImage := (supportSelector M).step c.supportImage a
    singletonImages := fun i =>
      (supportSelector M).step (c.singletonImages i) a }

/-- The one-letter transition function satisfies the componentwise
transition relation. -/
theorem pseudoMixingConfigurationStep_spec
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E)
    (a : Fin q) :
    pseudoMixingConfigurationTransition M E c a
      (pseudoMixingConfigurationStep M E c a) := by
  constructor
  · rfl
  · intro i
    rfl

/-- The componentwise transition relation is deterministic. -/
theorem pseudoMixingConfigurationTransition_unique
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E)
    (a : Fin q)
    {d₁ d₂ : PseudoMixingConfiguration E}
    (h₁ : pseudoMixingConfigurationTransition M E c a d₁)
    (h₂ : pseudoMixingConfigurationTransition M E c a d₂) :
    d₁ = d₂ := by
  cases d₁ with
  | mk s₁ f₁ =>
    cases d₂ with
    | mk s₂ f₂ =>
      change
        s₁ = (supportSelector M).step c.supportImage a ∧
          (∀ i : {i : Fin m // i ∈ E},
            f₁ i = (supportSelector M).step (c.singletonImages i) a)
        at h₁
      change
        s₂ = (supportSelector M).step c.supportImage a ∧
          (∀ i : {i : Fin m // i ∈ E},
            f₂ i = (supportSelector M).step (c.singletonImages i) a)
        at h₂
      have hSupport : s₁ = s₂ := h₁.1.trans h₂.1.symm
      have hSingleton : f₁ = f₂ :=
        funext fun i => (h₁.2 i).trans (h₂.2 i).symm
      cases hSupport
      cases hSingleton
      rfl

/-- The initial configuration has support image E and singleton
images equal to the corresponding singleton supports. -/
def pseudoMixingConfigurationInitial
    {m : ℕ} (E : Finset (Fin m)) :
    PseudoMixingConfiguration E :=
  { supportImage := E
    singletonImages := fun i => {i.1} }

/-- The deterministic configuration machine reads every input
letter and starts at the initial configuration for E. -/
def pseudoMixingConfigurationSelector
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) :
    Selector (Fin q) (PseudoMixingConfiguration E) where
  step := pseudoMixingConfigurationStep M E
  keep := fun _ => true
  start := pseudoMixingConfigurationInitial E

/-- A configuration is terminal when E is invariant and each
tracked singleton either reaches all of E or vanishes. -/
def PseudoMixingTerminal
    {m : ℕ}
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E) : Prop :=
  c.supportImage = E ∧
    ∀ i : {i : Fin m // i ∈ E},
      c.singletonImages i = E ∨ c.singletonImages i = ∅

/-- A classical decision instance for terminality: the tracked singletons
form a finite family, so terminality is a finite conjunction of
equalities of finite sets. (Classical; it is not an algorithm on real
matrix entries.) -/
noncomputable def pseudoMixingTerminalDecidable
    {m : ℕ}
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E) :
    Decidable (PseudoMixingTerminal E c) := by
  classical
  letI : Fintype {i : Fin m // i ∈ E} :=
    Fintype.ofFinite {i : Fin m // i ∈ E}
  unfold PseudoMixingTerminal
  infer_instance

/-- The support coordinate of a configuration run is the support
automaton run from its initial support coordinate. -/
theorem pseudoMixingConfiguration_run_support
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E)
    (w : List (Fin q)) :
    ((pseudoMixingConfigurationSelector M E).run c w).supportImage =
      (supportSelector M).run c.supportImage w := by
  induction w generalizing c with
  | nil =>
      rfl
  | cons a w ih =>
      exact ih (pseudoMixingConfigurationStep M E c a)

/-- Each tracked singleton coordinate of a configuration run is
the support automaton run from that singleton's current image. -/
theorem pseudoMixingConfiguration_run_singleton
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (c : PseudoMixingConfiguration E)
    (i : {i : Fin m // i ∈ E})
    (w : List (Fin q)) :
    ((pseudoMixingConfigurationSelector M E).run c w).singletonImages i =
      (supportSelector M).run (c.singletonImages i) w := by
  induction w generalizing c with
  | nil =>
      rfl
  | cons a w ih =>
      exact ih (pseudoMixingConfigurationStep M E c a)

/-- From the initial configuration, the support coordinate after
a word is exactly the support-selector image of E. -/
theorem pseudoMixingConfiguration_run_initial_support
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (w : List (Fin q)) :
    ((pseudoMixingConfigurationSelector M E).run
      (pseudoMixingConfigurationInitial E) w).supportImage =
      (supportSelector M).run E w := by
  simpa only [pseudoMixingConfigurationInitial] using
    pseudoMixingConfiguration_run_support M E
      (pseudoMixingConfigurationInitial E) w

/-- From the initial configuration, the tracked image of singleton
{i} after a word is exactly the support-selector image of {i}. -/
theorem pseudoMixingConfiguration_run_initial_singleton
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (i : {i : Fin m // i ∈ E})
    (w : List (Fin q)) :
    ((pseudoMixingConfigurationSelector M E).run
      (pseudoMixingConfigurationInitial E) w).singletonImages i =
      (supportSelector M).run {i.1} w := by
  simpa only [pseudoMixingConfigurationInitial] using
    pseudoMixingConfiguration_run_singleton M E
      (pseudoMixingConfigurationInitial E) i w

/-- A word reaches a terminal configuration exactly when it
pseudo-mixes E in the existing list-word formulation. -/
theorem pseudoMixingConfiguration_path_iff_listPseudoMixes
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (w : List (Fin q)) :
    PseudoMixingTerminal E
      ((pseudoMixingConfigurationSelector M E).run
        (pseudoMixingConfigurationInitial E) w) ↔
      ListPseudoMixes M E w := by
  constructor
  · rintro ⟨hSupport, hSingleton⟩
    refine ⟨?_, ?_⟩
    · simpa only [pseudoMixingConfiguration_run_initial_support] using hSupport
    · intro i hi
      simpa only [pseudoMixingConfiguration_run_initial_singleton] using
        hSingleton ⟨i, hi⟩
  · rintro ⟨hSupport, hSingleton⟩
    refine ⟨
      (pseudoMixingConfiguration_run_initial_support M E w).trans hSupport,
      ?_⟩
    rintro ⟨i, hi⟩
    rcases hSingleton i hi with h | h
    · exact Or.inl
        ((pseudoMixingConfiguration_run_initial_singleton M E
          ⟨i, hi⟩ w).trans h)
    · exact Or.inr
        ((pseudoMixingConfiguration_run_initial_singleton M E
          ⟨i, hi⟩ w).trans h)

/-- Under the hypotheses of Lemma 25, there is a positive-length
path from the initial finite configuration to a terminal one.
The path is the pseudo-mixing word supplied by the existing
Lemma 25 and positive-word results. -/
theorem caseTwo_choosePositivePseudoMixer_path
    {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ E : Finset (Fin m), E.Nonempty ∧
      (supportSelector M).ClosedState E ∧
      ∃ w : List (Fin q), 0 < w.length ∧
        (pseudoMixingConfigurationSelector M E).Reaches
          (pseudoMixingConfigurationInitial E)
          ((pseudoMixingConfigurationSelector M E).run
            (pseudoMixingConfigurationInitial E) w) ∧
        PseudoMixingTerminal E
          ((pseudoMixingConfigurationSelector M E).run
            (pseudoMixingConfigurationInitial E) w) := by
  obtain ⟨E, hE, hClosed, w, hPseudo⟩ :=
    caseTwo_choosePseudoMixer M hM hstar hnon
  obtain ⟨w', hPositive, hPseudo'⟩ :=
    listPseudoMixes_positive_word hq M E hE hClosed w hPseudo
  refine ⟨E, hE, hClosed, w', hPositive, ?_, ?_⟩
  · exact ⟨w', rfl⟩
  · exact
      (pseudoMixingConfiguration_path_iff_listPseudoMixes M E w').2
        hPseudo'

end
end Agafonov

#print axioms Agafonov.pseudoMixingConfigurationFintype
#print axioms Agafonov.pseudoMixingConfiguration_finite
#print axioms Agafonov.pseudoMixingConfigurationStep_spec
#print axioms Agafonov.pseudoMixingConfigurationTransition_unique
#print axioms Agafonov.pseudoMixingTerminalDecidable
#print axioms Agafonov.pseudoMixingConfiguration_run_support
#print axioms Agafonov.pseudoMixingConfiguration_run_singleton
#print axioms Agafonov.pseudoMixingConfiguration_run_initial_support
#print axioms Agafonov.pseudoMixingConfiguration_run_initial_singleton
#print axioms Agafonov.pseudoMixingConfiguration_path_iff_listPseudoMixes
#print axioms Agafonov.caseTwo_choosePositivePseudoMixer_path
