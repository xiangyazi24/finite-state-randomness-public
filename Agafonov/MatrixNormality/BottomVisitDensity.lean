import Agafonov.MatrixNormality.ClosedStateRestart
import Agafonov.MatrixNormality.SupportBottomComponent

open Filter Topology MeasureTheory
open scoped BigOperators

/-!
# Positive-density visits to the bottom support

Bienvenu, Cifuentes and Gimbert, the restart in the proofs of Propositions 29
and 30. For a support `F` that every nonempty closed support reachable from a
singleton returns to, almost every uniform Bernoulli input gives, from every
singleton start, either extinction of the support run or a positive limiting
frequency of visits to `F` immediately followed by a prescribed word. With the
`F` of Lemma 25 this holds for every nonnegative family satisfying (★) with a
non-null bottom component.
-/

namespace Agafonov

/-- Extinction or positive asymptotic density of visits to a support
immediately followed by a prescribed word.
Bienvenu–Cifuentes–Gimbert, Propositions 29 and 30. -/
def BottomVisitOrExtinct {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q))
    (x : ℕ → Fin q) (i : Fin m) : Prop :=
  (∃ t : ℕ,
      (supportSelector M).run {i} (prefixList x t) = ∅ ∧
        ∀ n : ℕ, t ≤ n →
          (supportSelector M).run {i} (prefixList x n) = ∅) ∨
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N,
            if (supportSelector M).run {i} (prefixList x n) = F ∧
                (∀ j : Fin w.length, x (n + j.val) = w.get j)
            then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 ρ)

/-- Once the support of a singleton has become empty, every later
prefix has empty support.
Bienvenu–Cifuentes–Gimbert, Proposition 29, Case 0. -/
private theorem bottomSupport_empty_later {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin q) (i : Fin m) (t : ℕ)
    (ht : (supportSelector M).run {i} (prefixList x t) = ∅) :
    ∀ n : ℕ, t ≤ n →
      (supportSelector M).run {i} (prefixList x n) = ∅ := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add x t d, Selector.run_append, ht]
  exact supportSelector_run_empty M _

/-- For all singleton starts simultaneously, a support run either
dies permanently or visits the prescribed bottom support followed
by the prescribed word at a strictly positive limiting frequency.
The frequency on the surviving branch is a positive stationary
weight at the attained closed state divided by the number of words.
Bienvenu–Cifuentes–Gimbert, Propositions 29 and 30,
the closed-component restart step. -/
theorem bottomVisitDensity_ae {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F)
    (w : List (Fin q)) :
    ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
      ∀ i : Fin m, BottomVisitOrExtinct M F w x i := by
  classical
  let A := supportSelector M
  obtain ⟨π, hπ, hrestart⟩ :=
    closedState_restart_occupation_ae (b := q) (ell := w.length) hq A
  have hentrance := closedState_entrance_ae hq A
  filter_upwards [hentrance, hrestart] with x hxEntrance hxRestart i
  obtain ⟨t, ht⟩ := hxEntrance ({i} : Finset (Fin m))
  let e : Finset (Fin m) := A.run {i} (prefixList x t)
  have heClosed : A.ClosedState e := ht
  have heReach : A.Reaches {i} e :=
    ⟨prefixList x t, rfl⟩
  change
    (∃ t : ℕ,
      A.run {i} (prefixList x t) = ∅ ∧
        ∀ n : ℕ, t ≤ n →
          A.run {i} (prefixList x n) = ∅) ∨
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N,
            if A.run {i} (prefixList x n) = F ∧
                (∀ j : Fin w.length, x (n + j.val) = w.get j)
            then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 ρ)
  by_cases heEmpty : e = ∅
  · left
    refine ⟨t, heEmpty, ?_⟩
    exact bottomSupport_empty_later M x i t heEmpty
  · right
    have heF : A.Reaches e F :=
      hreturn i e heReach heClosed heEmpty
    have hπpos : 0 < π e F :=
      hπ e F heClosed heF
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast hq
    have hden : 0 < (q : ℝ) ^ w.length :=
      pow_pos hqpos _
    refine ⟨π e F / (q : ℝ) ^ w.length,
      div_pos hπpos hden, ?_⟩
    exact hxRestart ({i} : Finset (Fin m)) t ht F heF
      (fun j : Fin w.length => w.get j)

/-- Under the star condition and the existence of a non-null
singleton-reachable closed support, Lemma 25 produces a common
nonempty bottom support and its complete reachability properties.
Almost every input then satisfies the extinction-or-positive-density
dichotomy for every initial coordinate.
Bienvenu–Cifuentes–Gimbert, Lemma 25 and Propositions 29–30. -/
theorem bottomVisitDensity_of_lemma25 {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅)
    (w : List (Fin q)) :
    ∃ F : Finset (Fin m),
      F.Nonempty ∧
      (supportSelector M).ClosedState F ∧
      (∀ i : Fin m, ∃ E,
        (supportSelector M).Reaches F E ∧ i ∈ E) ∧
      (∀ i : Fin m, (supportSelector M).Reaches {i} F) ∧
      (∀ (i : Fin m) (E : Finset (Fin m)),
        (supportSelector M).Reaches {i} E →
        (supportSelector M).ClosedState E →
        E ≠ ∅ → (supportSelector M).Reaches E F) ∧
      (∀ E, (supportSelector M).Reaches F E →
        ∃ u, ListPseudoMixes M E u) ∧
      (∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ i : Fin m, BottomVisitOrExtinct M F w x i) := by
  obtain ⟨F, hFne, hFclosed, hcover, hsingle,
    hreturn, hpseudo⟩ :=
    lemma25_bottom_component M hM hstar hnon
  refine ⟨F, hFne, hFclosed, hcover, hsingle,
    hreturn, hpseudo, ?_⟩
  exact bottomVisitDensity_ae hq M F hreturn w

end Agafonov

#print axioms Agafonov.bottomVisitDensity_ae
#print axioms Agafonov.bottomVisitDensity_of_lemma25
