import Agafonov.MatrixNormality.T36FiniteDecisionSpec
import Agafonov.MatrixNormality.StronglyConnectedCapital

/-!
# Transport of bottom-component certificates

The component certificate used in Theorem 36 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1, is
preserved when its base support is moved within its closed
component. Lemma 25 supplies the return path; the finite
support-state bound restores the bounded access clauses.
-/

namespace Agafonov

/-- Shorten a path from a singleton to an exact target support,
using the finite support automaton bound of Theorem 36. -/
private theorem t36_certificate_short_singleton {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (E : Finset (Fin m))
    (h : (supportSelector M).Reaches {i} E) :
    T36BoundedSupportPath M {i} E (2 ^ m - 1) := by
  obtain ⟨w, hwlen, hrun⟩ :=
    (supportReachability_finite_bound M i E).mp h
  exact ⟨⟨w, hwlen⟩, hrun⟩

/-- Access from an arbitrary support to a support containing a
coordinate has a bounded witness. A contributing singleton can
first be shortened without changing its final support.
This is the coverage bound used in Lemma 25 and Theorem 36. -/
private theorem t36_certificate_bounded_cover {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (G : Finset (Fin m))
    (hcover : ∀ i : Fin m, ∃ E : Finset (Fin m),
      (supportSelector M).Reaches G E ∧ i ∈ E)
    (i : Fin m) :
    ∃ E : Finset (Fin m),
      T36BoundedSupportPath M G E (2 ^ m - 1) ∧ i ∈ E := by
  obtain ⟨E, ⟨w, hw⟩, hi⟩ := hcover i
  rw [← hw] at hi
  have hsplit : ∃ j ∈ G, i ∈ (supportSelector M).run {j} w := by
    rw [supportSelector_run M hM G w] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, hj, hpos⟩
    refine ⟨j, hj, ?_⟩
    rw [supportSelector_run M hM {j} w]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, by simp, hpos⟩
  obtain ⟨j, hj, hji⟩ := hsplit
  let E' := (supportSelector M).run {j} w
  obtain ⟨v, hv, hshort⟩ :=
    (supportReachability_finite_bound M j E').mp ⟨w, rfl⟩
  have hsub : ({j} : Finset (Fin m)) ⊆ G :=
    Finset.singleton_subset_iff.mpr hj
  have hsubset :
      (supportSelector M).run {j} v ⊆
        (supportSelector M).run G v := by
    rw [supportSelector_run M hM {j} v,
      supportSelector_run M hM G v]
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨u, hu, hp⟩
    exact ⟨u, hsub hu, hp⟩
  have hiShort : i ∈ (supportSelector M).run {j} v := by
    rw [hshort]
    exact hji
  refine ⟨(supportSelector M).run G v, ?_, hsubset hiShort⟩
  exact ⟨⟨v, hv⟩, rfl⟩

/-- Any support reachable from the certified bottom support
inherits its full certificate, including the bounded access
clauses. This is the support-choice invariance needed for
Theorem 36 and Lemma 25. -/
theorem t36_bottomComponentCertificate_of_reaches {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F G : Finset (Fin m))
    (hF : T36BottomComponentCertificate M F)
    (hFG : (supportSelector M).Reaches F G) :
    T36BottomComponentCertificate M G := by
  rcases hF with
    ⟨hFnonempty, hFclosed, hFcover, hFsingle, hFreturn, hFmix⟩
  have hGF : (supportSelector M).Reaches G F :=
    hFclosed G hFG
  have hGnonempty : G.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hGempty
    obtain ⟨v, hv⟩ := hGF
    rw [hGempty, supportSelector_run_empty M v] at hv
    exact (Finset.nonempty_iff_ne_empty.mp hFnonempty) hv.symm
  have hGclosed : (supportSelector M).ClosedState G :=
    hFclosed.of_reaches hFG
  have hGcover (i : Fin m) :
      ∃ E : Finset (Fin m),
        (supportSelector M).Reaches G E ∧ i ∈ E := by
    obtain ⟨E, hBounded, hi⟩ := hFcover i
    obtain ⟨w, hw⟩ := hBounded
    exact ⟨E, hGF.trans ⟨w.1, hw⟩, hi⟩
  refine ⟨hGnonempty, hGclosed, ?_, ?_, ?_, ?_⟩
  · intro i
    exact t36_certificate_bounded_cover M hM G hGcover i
  · intro i
    obtain ⟨w, hw⟩ := hFsingle i
    have hIF : (supportSelector M).Reaches {i} F :=
      ⟨w.1, hw⟩
    exact t36_certificate_short_singleton M i G
      (hIF.trans hFG)
  · intro i E hReach hClosed hNonempty
    exact (hFreturn i E hReach hClosed hNonempty).trans hFG
  · intro E hReach
    exact hFmix E (hFG.trans hReach)

/-- A reachable member of the certified bottom component
admits a positive-length pseudo-mixing word. The positive
alphabet hypothesis handles singleton supports whose empty
word already pseudo-mixes them (Lemma 25, Theorem 36). -/
theorem t36_pseudoMixing_word_of_reaches {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F G : Finset (Fin m))
    (hF : T36BottomComponentCertificate M F)
    (hFG : (supportSelector M).Reaches F G) :
    ∃ w : List (Fin q), 0 < w.length ∧ ListPseudoMixes M G w := by
  have hG : T36BottomComponentCertificate M G :=
    t36_bottomComponentCertificate_of_reaches M hM F G hF hFG
  rcases hG with
    ⟨hGnonempty, hGclosed, _hCover, _hSingleton, _hReturn, hGmix⟩
  obtain ⟨w, hw⟩ :=
    hGmix G (Selector.Reaches.refl (supportSelector M) G)
  exact listPseudoMixes_positive_word hq M G hGnonempty hGclosed w hw

end Agafonov

#print axioms Agafonov.t36_bottomComponentCertificate_of_reaches
#print axioms Agafonov.t36_pseudoMixing_word_of_reaches
