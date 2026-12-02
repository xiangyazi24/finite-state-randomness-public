import Agafonov.MatrixNormality.SupportAutomaton
import Agafonov.MatrixNormality.WordPseudoMixing
import Mathlib.Data.Fintype.Lattice

/-!
# The bottom component of the support automaton

Bienvenu, Cifuentes and Gimbert, *Characterizing normality via automata and
random matrix products*, condition (★) and Lemma 25. The support action of a
nonnegative matrix family is a union-preserving action on supports with the
empty support absorbing. Under (★), if some singleton reaches a non-null closed
support, a minimum-size such support `F` lies in the unique non-null bottom
component: its component visits every coordinate, every singleton reaches `F`,
every non-null closed support reachable from a singleton returns to `F`, and
every support in the component of `F` is pseudo-mixed by some word. The
zero-length word pseudo-mixes only singletons.
-/

namespace Agafonov

/-- Condition (★): every coordinate reaches every other coordinate
through a matrix word. Bienvenu–Cifuentes–Gimbert, §2. -/
def StarCondition {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, ∃ w : List (Fin q), 0 < wordMatrixList M w i j

/-- A list word stabilizes a support and maps every singleton in it
either to the whole support or to the empty support.
Bienvenu–Cifuentes–Gimbert, §3.3 and Lemma 25. -/
def ListPseudoMixes {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (w : List (Fin q)) : Prop :=
  (supportSelector M).run E w = E ∧
    ∀ i ∈ E, (supportSelector M).run {i} w = E ∨
      (supportSelector M).run {i} w = ∅

/-- The one-letter support action preserves unions without needing
nonnegative matrix entries: it is defined by existential reachability. -/
private theorem supportSelector_step_union {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E F : Finset (Fin m)) (a : Fin q) :
    (supportSelector M).step (E ∪ F) a =
      (supportSelector M).step E a ∪
        (supportSelector M).step F a := by
  classical
  ext j
  change
    (j ∈ Finset.univ.filter
      (fun k => ∃ i ∈ E ∪ F, 0 < M a i k)) ↔
    (j ∈ Finset.univ.filter (fun k => ∃ i ∈ E, 0 < M a i k) ∪
      Finset.univ.filter (fun k => ∃ i ∈ F, 0 < M a i k))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hij⟩
    rcases hi with hi | hi
    · exact Or.inl ⟨i, hi, hij⟩
    · exact Or.inr ⟨i, hi, hij⟩
  · rintro (⟨i, hi, hij⟩ | ⟨i, hi, hij⟩)
    · exact ⟨i, Or.inl hi, hij⟩
    · exact ⟨i, Or.inr hi, hij⟩

/-- The empty support is absorbing at a single letter. -/
private theorem supportSelector_step_empty {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (a : Fin q) :
    (supportSelector M).step ∅ a = ∅ := by
  classical
  ext j
  simp [supportSelector]

/-- The support of a union is the union of the two support runs.
Bienvenu–Cifuentes–Gimbert, §3.3 (18:35–19:19). -/
theorem supportSelector_run_union {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E F : Finset (Fin m)) (w : List (Fin q)) :
    (supportSelector M).run (E ∪ F) w =
      (supportSelector M).run E w ∪
        (supportSelector M).run F w := by
  induction w generalizing E F with
  | nil => rfl
  | cons a w ih =>
      change
        (supportSelector M).run ((supportSelector M).step (E ∪ F) a) w =
          (supportSelector M).run ((supportSelector M).step E a) w ∪
            (supportSelector M).run ((supportSelector M).step F a) w
      rw [supportSelector_step_union M E F a]
      exact ih ((supportSelector M).step E a)
        ((supportSelector M).step F a)

/-- The empty support remains empty after every finite input word.
Bienvenu–Cifuentes–Gimbert, §3.3. -/
theorem supportSelector_run_empty {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) :
    (supportSelector M).run ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change
        (supportSelector M).run ((supportSelector M).step ∅ a) w = ∅
      rw [supportSelector_step_empty M a]
      exact ih

/-- The list-word and length-indexed definitions of pseudo-mixing agree.
Bienvenu–Cifuentes–Gimbert, §3.3 (19:01–19:12). -/
theorem wordPseudoMixes_iff_list {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (w : Fin N → Fin q) :
    WordPseudoMixes M E w ↔
      ListPseudoMixes M E (List.ofFn w) := by
  have hbridge (G : Finset (Fin m)) :
      supportStep M G w =
        (supportSelector M).run G (List.ofFn w) := by
    rw [supportSelector_run M hM G (List.ofFn w)]
    change Finset.univ.filter
      (fun j => ∃ i ∈ G, 0 < wordMatrix M w i j) =
        Finset.univ.filter
          (fun j => ∃ i ∈ G, 0 < wordMatrixList M (List.ofFn w) i j)
    rw [wordMatrix_eq_wordMatrixList M w]
  change WordPseudoMixes M E w ↔
    ((supportSelector M).run E (List.ofFn w) = E ∧
      ∀ i ∈ E, (supportSelector M).run {i} (List.ofFn w) = E ∨
        (supportSelector M).run {i} (List.ofFn w) = ∅)
  rw [wordPseudoMixes_iff M hM E w]
  simp only [hbridge]

/-- A nonempty support pseudo-mixed by the empty word is a singleton.
Bienvenu–Cifuentes–Gimbert, Lemma 25 (19:22–20:25). -/
theorem listPseudoMixes_nil_card {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (h : ListPseudoMixes M E []) :
    E.card = 1 := by
  obtain ⟨i, hi⟩ := hE
  have hrow :
      ({i} : Finset (Fin m)) = E ∨
        ({i} : Finset (Fin m)) = ∅ := by
    simpa only [Selector.run_nil] using h.2 i hi
  rcases hrow with hfix | hempty
  · rw [← hfix]
    simp
  · simp at hempty

/-- A singleton's support after a word is determined by the positivity
of the corresponding matrix row. -/
private theorem support_run_singleton_pos {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (i j : Fin m) (w : List (Fin q)) :
    j ∈ (supportSelector M).run {i} w ↔
      0 < wordMatrixList M w i j := by
  classical
  rw [supportSelector_run M hM {i} w]
  simp

/-- A support run is the union of its singleton runs.
Bienvenu–Cifuentes–Gimbert, §3.3. -/
private theorem support_run_mem_iff {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (w : List (Fin q)) (j : Fin m) :
    j ∈ (supportSelector M).run E w ↔
      ∃ i ∈ E, j ∈ (supportSelector M).run {i} w := by
  classical
  rw [supportSelector_run M hM E w]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hij⟩
    exact ⟨i, hi, (support_run_singleton_pos M hM i j w).mpr hij⟩
  · rintro ⟨i, hi, hij⟩
    exact ⟨i, hi, (support_run_singleton_pos M hM i j w).mp hij⟩

/-- Support inclusion is preserved by all words of a nonnegative family. -/
private theorem support_run_mono {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E F : Finset (Fin m)) (w : List (Fin q))
    (hEF : E ⊆ F) :
    (supportSelector M).run E w ⊆
      (supportSelector M).run F w := by
  intro j hj
  obtain ⟨i, hi, hij⟩ :=
    (support_run_mem_iff M hM E w j).mp hj
  exact (support_run_mem_iff M hM F w j).mpr
    ⟨i, hEF hi, hij⟩

/-- The star condition makes every coordinate reachable from every
singleton support. Bienvenu–Cifuentes–Gimbert, §2 (5:24–5:38). -/
private theorem star_support_member {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M) (i j : Fin m) :
    ∃ w : List (Fin q),
      j ∈ (supportSelector M).run {i} w := by
  obtain ⟨w, hw⟩ := hstar i j
  exact ⟨w, (support_run_singleton_pos M hM i j w).mpr hw⟩

/-- A nonempty support lying in a closed strongly connected
component never becomes empty on a word. -/
private theorem support_closed_run_ne_empty {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (hE : (supportSelector M).ClosedState E)
    (hne : E ≠ ∅) (w : List (Fin q)) :
    (supportSelector M).run E w ≠ ∅ := by
  intro hz
  obtain ⟨v, hv⟩ := hE ∅ ⟨w, hz⟩
  rw [supportSelector_run_empty M v] at hv
  exact hne hv.symm

/-- Eligible states for the minimum-cardinality non-null closed
support argument in Bienvenu–Cifuentes–Gimbert, Lemma 25. -/
private def GoodBottomSupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) : Prop :=
  E.Nonempty ∧ (supportSelector M).ClosedState E ∧
    ∃ i : Fin m, (supportSelector M).Reaches {i} E

/-- If F is a minimum-size non-null closed support and its component
can visit every coordinate, every other non-null closed support
reachable from a singleton can return to F. -/
private theorem support_closed_reaches_min {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m))
    (hFc : (supportSelector M).ClosedState F)
    (hmin : ∀ G, GoodBottomSupport M G → F.card ≤ G.card)
    (hcover : ∀ i : Fin m,
      ∃ A, (supportSelector M).Reaches F A ∧ i ∈ A)
    (i : Fin m) (E : Finset (Fin m))
    (hr : (supportSelector M).Reaches {i} E)
    (hc : (supportSelector M).ClosedState E)
    (hne : E ≠ ∅) :
    (supportSelector M).Reaches E F := by
  obtain ⟨A, hFA, hiA⟩ := hcover i
  obtain ⟨w, hw⟩ := id hr
  have hFW :
      (supportSelector M).Reaches F
        ((supportSelector M).run A w) :=
    hFA.trans ⟨w, rfl⟩
  obtain ⟨t, ht⟩ := hFc _ hFW
  have hsubA : ({i} : Finset (Fin m)) ⊆ A :=
    Finset.singleton_subset_iff.mpr hiA
  have hsubE : E ⊆ (supportSelector M).run A w := by
    rw [← hw]
    exact support_run_mono M hM {i} A w hsubA
  have hsubF :
      (supportSelector M).run E t ⊆ F := by
    have h := support_run_mono M hM E
      ((supportSelector M).run A w) t hsubE
    rwa [ht] at h
  have hGood :
      GoodBottomSupport M ((supportSelector M).run E t) :=
    ⟨Finset.nonempty_iff_ne_empty.mpr
        (support_closed_run_ne_empty M E hc hne t),
      hc.run t, ⟨i, hr.trans ⟨t, rfl⟩⟩⟩
  exact ⟨t, Finset.eq_of_subset_of_card_le
    hsubF (hmin _ hGood)⟩

/-- A minimum-size non-null closed support admits a common word
that stabilizes it, pseudo-mixes each singleton and puts every
support into a closed component. -/
private theorem support_min_pseudomixer {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m))
    (hFc : (supportSelector M).ClosedState F)
    (hmin : ∀ G, GoodBottomSupport M G → F.card ≤ G.card) :
    ∃ y : List (Fin q), ListPseudoMixes M F y ∧
      ∀ G, (supportSelector M).ClosedState
        ((supportSelector M).run G y) := by
  classical
  obtain ⟨u, hu⟩ :=
    (supportSelector M).exists_closed_word_of_finite
  obtain ⟨v, hv⟩ :=
    hFc ((supportSelector M).run F u) ⟨u, rfl⟩
  let y : List (Fin q) := u ++ v
  have hFy : (supportSelector M).run F y = F := by
    dsimp [y]
    rw [Selector.run_append, hv]
  have hAll (G : Finset (Fin m)) :
      (supportSelector M).ClosedState
        ((supportSelector M).run G y) := by
    change (supportSelector M).ClosedState
      ((supportSelector M).run G (u ++ v))
    rw [Selector.run_append]
    exact (hu G).run v
  have hRows (i : Fin m) (hi : i ∈ F) :
      (supportSelector M).run {i} y = F ∨
        (supportSelector M).run {i} y = ∅ := by
    by_cases hz : (supportSelector M).run {i} y = ∅
    · exact Or.inr hz
    · have hsub : (supportSelector M).run {i} y ⊆ F := by
        have hh := support_run_mono M hM {i} F y
          (Finset.singleton_subset_iff.mpr hi)
        rwa [hFy] at hh
      have hGood :
          GoodBottomSupport M ((supportSelector M).run {i} y) :=
        ⟨Finset.nonempty_iff_ne_empty.mpr hz,
          hAll {i}, ⟨i, ⟨y, rfl⟩⟩⟩
      exact Or.inl
        (Finset.eq_of_subset_of_card_le hsub (hmin _ hGood))
  exact ⟨y, ⟨hFy, hRows⟩, hAll⟩

/-- Under a pseudo-mixing word, any sub-support of the stabilized
support either reaches the whole support or vanishes. -/
private theorem list_pseudomixes_subsupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F G : Finset (Fin m)) (y : List (Fin q))
    (hy : ListPseudoMixes M F y)
    (hGF : G ⊆ F) :
    (supportSelector M).run G y = F ∨
      (supportSelector M).run G y = ∅ := by
  by_cases hz : (supportSelector M).run G y = ∅
  · exact Or.inr hz
  · obtain ⟨k, hk⟩ :=
      Finset.nonempty_iff_ne_empty.mpr hz
    obtain ⟨i, hiG, hki⟩ :=
      (support_run_mem_iff M hM G y k).mp hk
    rcases hy.2 i (hGF hiG) with hiFull | hiEmpty
    · left
      apply Finset.Subset.antisymm
      · have hsub := support_run_mono M hM G F y hGF
        rw [hy.1] at hsub
        exact hsub
      · have hsub := support_run_mono M hM {i} G y
          (Finset.singleton_subset_iff.mpr hiG)
        rw [hiFull] at hsub
        exact hsub
    · rw [hiEmpty] at hki
      simp at hki

/-- In the non-null case of Lemma 25, one closed support F
represents the unique non-null bottom component reachable from
singletons; its component reaches every coordinate, is reachable
from every singleton, and each of its states is pseudo-mixable.
Bienvenu–Cifuentes–Gimbert, Lemma 25 (19:22–20:25). -/
theorem lemma25_bottom_component {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ F : Finset (Fin m), F.Nonempty ∧
      (supportSelector M).ClosedState F ∧
      (∀ i : Fin m, ∃ E,
        (supportSelector M).Reaches F E ∧ i ∈ E) ∧
      (∀ i : Fin m, (supportSelector M).Reaches {i} F) ∧
      (∀ (i : Fin m) (E : Finset (Fin m)),
        (supportSelector M).Reaches {i} E →
        (supportSelector M).ClosedState E → E ≠ ∅ →
        (supportSelector M).Reaches E F) ∧
      (∀ E, (supportSelector M).Reaches F E →
        ∃ w, ListPseudoMixes M E w) := by
  classical
  let T := {E : Finset (Fin m) // GoodBottomSupport M E}
  have hT : Nonempty T := by
    obtain ⟨i, E, hr, hc, hne⟩ := hnon
    refine ⟨⟨E, ?_⟩⟩
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hne,
      hc, ⟨i, hr⟩⟩
  letI : Nonempty T := hT
  obtain ⟨F₀, hmin₀⟩ :=
    Finite.exists_min (fun G : T => G.1.card)
  let F : Finset (Fin m) := F₀.1
  have hGood : GoodBottomSupport M F := F₀.2
  have hFne : F.Nonempty := hGood.1
  have hFc : (supportSelector M).ClosedState F := hGood.2.1
  have hmin (G : Finset (Fin m)) (hG : GoodBottomSupport M G) :
      F.card ≤ G.card :=
    hmin₀ ⟨G, hG⟩
  have hcover (i : Fin m) :
      ∃ E, (supportSelector M).Reaches F E ∧ i ∈ E := by
    obtain ⟨j, hj⟩ := hFne
    obtain ⟨w, hw⟩ := star_support_member M hM hstar j i
    refine ⟨(supportSelector M).run F w, ⟨w, rfl⟩, ?_⟩
    exact (support_run_mono M hM {j} F w
      (Finset.singleton_subset_iff.mpr hj)) hw
  have hEvery (i : Fin m) (E : Finset (Fin m))
      (hr : (supportSelector M).Reaches {i} E)
      (hc : (supportSelector M).ClosedState E)
      (hne : E ≠ ∅) :
      (supportSelector M).Reaches E F :=
    support_closed_reaches_min M hM F hFc hmin hcover i E hr hc hne
  obtain ⟨y, hy, hAll⟩ :=
    support_min_pseudomixer M hM F hFc hmin
  have hLive :
      ∃ j ∈ F, (supportSelector M).run {j} y = F := by
    obtain ⟨k, hk⟩ := hFne
    have hkRun : k ∈ (supportSelector M).run F y := by
      rw [hy.1]
      exact hk
    obtain ⟨j, hj, hkj⟩ :=
      (support_run_mem_iff M hM F y k).mp hkRun
    rcases hy.2 j hj with hfull | hdead
    · exact ⟨j, hj, hfull⟩
    · rw [hdead] at hkj
      simp at hkj
  have hSingle (i : Fin m) :
      (supportSelector M).Reaches {i} F := by
    obtain ⟨j, _hj, hjRun⟩ := hLive
    obtain ⟨u, hju⟩ := star_support_member M hM hstar i j
    let G := (supportSelector M).run {i} (u ++ y)
    have hsubj :
        ({j} : Finset (Fin m)) ⊆
          (supportSelector M).run {i} u :=
      Finset.singleton_subset_iff.mpr hju
    have hFsub : F ⊆ G := by
      change F ⊆ (supportSelector M).run {i} (u ++ y)
      rw [Selector.run_append]
      have hh := support_run_mono M hM {j}
        ((supportSelector M).run {i} u) y hsubj
      simpa only [hjRun] using hh
    have hGne : G ≠ ∅ := by
      intro hz
      obtain ⟨k, hk⟩ := hFne
      have hkg : k ∈ G := hFsub hk
      rw [hz] at hkg
      simp at hkg
    have hGc : (supportSelector M).ClosedState G := by
      dsimp [G]
      rw [Selector.run_append]
      exact hAll ((supportSelector M).run {i} u)
    have hGr : (supportSelector M).Reaches {i} G :=
      ⟨u ++ y, rfl⟩
    exact hGr.trans (hEvery i G hGr hGc hGne)
  refine ⟨F, hFne, hFc, hcover, hSingle, hEvery, ?_⟩
  intro E hFE
  obtain ⟨p, hp⟩ := hFc E hFE
  obtain ⟨r, hr⟩ := hFE
  refine ⟨(p ++ y) ++ r, ?_⟩
  change
    (supportSelector M).run E ((p ++ y) ++ r) = E ∧
      ∀ i ∈ E,
        (supportSelector M).run {i} ((p ++ y) ++ r) = E ∨
          (supportSelector M).run {i} ((p ++ y) ++ r) = ∅
  constructor
  · simp only [Selector.run_append, hp, hy.1, hr]
  · intro i hi
    have hsub :
        (supportSelector M).run {i} p ⊆ F := by
      have hh := support_run_mono M hM {i} E p
        (Finset.singleton_subset_iff.mpr hi)
      simpa only [hp] using hh
    rcases list_pseudomixes_subsupport M hM F
      ((supportSelector M).run {i} p) y hy hsub with hfull | hdead
    · left
      simp only [Selector.run_append, hfull, hr]
    · right
      simp only [Selector.run_append, hdead,
        supportSelector_run_empty M r]

end Agafonov

#print axioms Agafonov.supportSelector_run_union
#print axioms Agafonov.supportSelector_run_empty
#print axioms Agafonov.wordPseudoMixes_iff_list
#print axioms Agafonov.listPseudoMixes_nil_card
#print axioms Agafonov.lemma25_bottom_component
