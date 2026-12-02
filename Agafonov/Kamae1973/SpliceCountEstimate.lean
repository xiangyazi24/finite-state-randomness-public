import Agafonov.Kamae1973.SpliceDefinitions
import Agafonov.Kamae1973.SpliceBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rank bijections and splice-window counting

The zero-based rank maps enumerate the positions of a set and of its
complement. A window whose colors do not change is copied from exactly one
input sequence at the corresponding rank. The discrepancy in word counts is
therefore supported only on windows meeting a transition. These are the
finite counting steps in Kamae (1973), Lemma 2.1, pp. 124–125.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The rank of the elements of D below a cutoff is enumerated without
repetition by the zero-based rank map. This is the rank enumeration in
Kamae (1973), Lemma 2.1, p. 124. -/
theorem spliceRank_bijOn_D (D : Set ℕ) (N : ℕ) :
    Set.BijOn (spliceRank D)
      {i : ℕ | i < N ∧ i ∈ D}
      (Set.Iio (countBelow D N)) := by
  classical
  let A : Finset ℕ := (Finset.range N).filter (fun i => i ∈ D)
  let B : Finset ℕ := Finset.range (countBelow D N)
  have hMaps : Set.MapsTo (spliceRank D)
      {i : ℕ | i < N ∧ i ∈ D}
      (Set.Iio (countBelow D N)) := by
    intro i hi
    exact lt_of_lt_of_le
      (spliceRank_mem_D D hi.2)
      (countBelow_mono D (Nat.succ_le_of_lt hi.1))
  have hInj : Set.InjOn (spliceRank D)
      {i : ℕ | i < N ∧ i ∈ D} := by
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hltRank : spliceRank D i < spliceRank D j :=
        lt_of_lt_of_le
          (spliceRank_mem_D D hi.2)
          (countBelow_mono D (Nat.succ_le_of_lt hlt))
      exact (ne_of_lt hltRank) hij
    · have hltRank : spliceRank D j < spliceRank D i :=
        lt_of_lt_of_le
          (spliceRank_mem_D D hj.2)
          (countBelow_mono D (Nat.succ_le_of_lt hgt))
      exact (ne_of_lt hltRank) hij.symm
  have hInjA : Set.InjOn (spliceRank D) (A : Set ℕ) := by
    intro i hi j hj hij
    apply hInj
    · rcases Finset.mem_filter.mp hi with ⟨hiN, hiD⟩
      exact ⟨Finset.mem_range.mp hiN, hiD⟩
    · rcases Finset.mem_filter.mp hj with ⟨hjN, hjD⟩
      exact ⟨Finset.mem_range.mp hjN, hjD⟩
    · exact hij
  have hsubset : A.image (spliceRank D) ⊆ B := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hiN, hiD⟩
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le
        (spliceRank_mem_D D hiD)
        (countBelow_mono D
          (Nat.succ_le_of_lt (Finset.mem_range.mp hiN))))
  have hcardImage : (A.image (spliceRank D)).card = B.card := by
    calc
      (A.image (spliceRank D)).card = A.card :=
        Finset.card_image_of_injOn hInjA
      _ = countBelow D N := rfl
      _ = B.card := by simp [B]
  have hImageEq : A.image (spliceRank D) = B :=
    Finset.eq_of_subset_of_card_le hsubset (by rw [hcardImage])
  have hSurj : Set.SurjOn (spliceRank D)
      {i : ℕ | i < N ∧ i ∈ D}
      (Set.Iio (countBelow D N)) := by
    intro k hk
    have hkImage : k ∈ A.image (spliceRank D) := by
      rw [hImageEq]
      exact Finset.mem_range.mpr hk
    rcases Finset.mem_image.mp hkImage with ⟨i, hi, hik⟩
    refine ⟨i, ?_, hik⟩
    rcases Finset.mem_filter.mp hi with ⟨hiN, hiD⟩
    exact ⟨Finset.mem_range.mp hiN, hiD⟩
  exact Set.BijOn.mk hMaps hInj hSurj

private theorem complementRank_eq (D : Set ℕ) (i : ℕ) :
    i - spliceRank D i = spliceRank Dᶜ i := by
  have h := countBelow_compl D i
  unfold spliceRank
  omega

/-- The complementary zero-based rank enumerates the positions outside D.
This is the second rank enumeration in Kamae (1973), Lemma 2.1, p. 124. -/
theorem spliceRank_bijOn_compl (D : Set ℕ) (N : ℕ) :
    Set.BijOn (fun i => i - spliceRank D i)
      {i : ℕ | i < N ∧ i ∉ D}
      (Set.Iio (countBelow (Dᶜ) N)) := by
  have hDomain :
      {i : ℕ | i < N ∧ i ∉ D} =
        {i : ℕ | i < N ∧ i ∈ Dᶜ} := by
    ext i
    simp
  have hbij : Set.BijOn (spliceRank Dᶜ)
      {i : ℕ | i < N ∧ i ∉ D}
      (Set.Iio (countBelow (Dᶜ) N)) := by
    rw [hDomain]
    exact spliceRank_bijOn_D Dᶜ N
  have hEq : Set.EqOn (fun i => i - spliceRank D i)
      (spliceRank Dᶜ) {i : ℕ | i < N ∧ i ∉ D} := by
    intro i _hi
    exact complementRank_eq D i
  exact hEq.bijOn_iff.mpr hbij

private theorem countBelow_shift_preimage_le
    (T : Set ℕ) (j N : ℕ) :
    countBelow {i : ℕ | i + j ∈ T} N ≤ countBelow T (N + j) := by
  classical
  let starts := (Finset.range N).filter (fun i => i + j ∈ T)
  have hsubset :
      starts.image (fun i => i + j) ⊆
        (Finset.range (N + j)).filter (fun i => i ∈ T) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hiN, hiT⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr
        (Nat.add_lt_add_right (Finset.mem_range.mp hiN) j), hiT⟩
  change starts.card ≤
    ((Finset.range (N + j)).filter (fun i => i ∈ T)).card
  calc
    starts.card = (starts.image (fun i => i + j)).card := by
      rw [Finset.card_image_of_injective _ (by
        intro a b hab
        exact Nat.add_right_cancel hab)]
    _ ≤ ((Finset.range (N + j)).filter (fun i => i ∈ T)).card :=
      Finset.card_le_card hsubset

/-- At most r-1 starts can be charged to any one transition in their
length-r window. This is the exceptional-window estimate in Kamae (1973),
Lemma 2.1, p. 124. -/
theorem exceptionalStarts_card_le
    (D : Set ℕ) (r N : ℕ) :
    (exceptionalStarts D r N).card ≤
      (r - 1) * countBelow (colorTransitionSet D) (N + r) := by
  classical
  let J : Finset ℕ := Finset.range (r - 1)
  let A : ℕ → Finset ℕ :=
    fun j => (Finset.range N).filter
      (fun i => i + j ∈ colorTransitionSet D)
  have hsubset : exceptionalStarts D r N ⊆ J.biUnion A := by
    intro i hi
    change i ∈ (Finset.range N).filter
      (fun i => exceptionalStart D r i) at hi
    rcases Finset.mem_filter.mp hi with ⟨hiN, hstart⟩
    rcases hstart with ⟨j, hj, htransition⟩
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨hiN, htransition⟩⟩
  calc
    (exceptionalStarts D r N).card ≤ (J.biUnion A).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ j ∈ J, (A j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ J, countBelow (colorTransitionSet D) (N + r) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < r - 1 := Finset.mem_range.mp hj
      calc
        (A j).card =
            countBelow {i : ℕ | i + j ∈ colorTransitionSet D} N := rfl
        _ ≤ countBelow (colorTransitionSet D) (N + j) :=
          countBelow_shift_preimage_le (colorTransitionSet D) j N
        _ ≤ countBelow (colorTransitionSet D) (N + r) :=
          countBelow_mono (colorTransitionSet D) (by omega)
    _ = (r - 1) * countBelow (colorTransitionSet D) (N + r) := by
      simp [J, Finset.sum_const, Finset.card_range]

private abbrev wordMatches
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (u : List C) (i : ℕ) : Prop :=
  prefixList (fun j => x (i + j)) u.length = u

private def wordHitNat
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (u : List C) (i : ℕ) : ℕ :=
  if wordMatches x u i then 1 else 0

private def wordHitInt
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (u : List C) (i : ℕ) : ℤ :=
  if wordMatches x u i then 1 else 0

private theorem card_filter_range_eq_countP
    (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ, ih, hp]

private theorem wordCount_eq_sum_wordHitNat
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (u : List C) (N : ℕ) :
    wordCount x u N =
      ∑ i ∈ Finset.range N, wordHitNat x u i := by
  classical
  have hcard :
      ((Finset.range N).filter
        (fun i => decide (wordMatches x u i) = true)).card =
        (List.range N).countP (fun i => decide (wordMatches x u i)) :=
    card_filter_range_eq_countP
      (fun i => decide (wordMatches x u i)) N
  change
    (List.range N).countP (fun i => decide (wordMatches x u i)) =
      ∑ i ∈ Finset.range N, wordHitNat x u i
  rw [← hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp [wordHitNat]

private theorem wordCount_eq_sum_wordHitInt
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (u : List C) (N : ℕ) :
    (wordCount x u N : ℤ) =
      ∑ i ∈ Finset.range N, wordHitInt x u i := by
  rw [wordCount_eq_sum_wordHitNat]
  simp [wordHitInt, wordHitNat]

private theorem countBelow_succ_of_mem
    {E : Set ℕ} {N : ℕ} (h : N ∈ E) :
    countBelow E (N + 1) = countBelow E N + 1 := by
  classical
  unfold countBelow
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h,
    Finset.card_insert_of_notMem (by simp)]

private theorem countBelow_succ_of_not_mem
    {E : Set ℕ} {N : ℕ} (h : N ∉ E) :
    countBelow E (N + 1) = countBelow E N := by
  classical
  unfold countBelow
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

private theorem countBelow_add_of_mem
    (E : Set ℕ) (i n : ℕ)
    (h : ∀ j < n, i + j ∈ E) :
    countBelow E (i + n) = countBelow E i + n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      have hlast := h n (by omega)
      have hprev := ih (fun j hj => h j (by omega))
      calc
        countBelow E (i + (n + 1)) =
            countBelow E (i + n) + 1 := by
              rw [show i + (n + 1) = (i + n) + 1 by omega]
              exact countBelow_succ_of_mem hlast
        _ = countBelow E i + n + 1 := by rw [hprev]
        _ = countBelow E i + (n + 1) := by omega

private theorem countBelow_add_of_not_mem
    (E : Set ℕ) (i n : ℕ)
    (h : ∀ j < n, i + j ∉ E) :
    countBelow E (i + n) = countBelow E i := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      have hlast := h n (by omega)
      have hprev := ih (fun j hj => h j (by omega))
      calc
        countBelow E (i + (n + 1)) =
            countBelow E (i + n) := by
              rw [show i + (n + 1) = (i + n) + 1 by omega]
              exact countBelow_succ_of_not_mem hlast
        _ = countBelow E i := hprev

private theorem countBelow_le (E : Set ℕ) (N : ℕ) :
    countBelow E N ≤ N := by
  classical
  unfold countBelow
  calc
    ((Finset.range N).filter (fun i => i ∈ E)).card ≤
        (Finset.range N).card :=
      Finset.card_le_card
        (Finset.filter_subset (fun i => i ∈ E) (Finset.range N))
    _ = N := by simp

private theorem same_color_on_nonexceptional
    (D : Set ℕ) (r i : ℕ)
    (hno : ¬ exceptionalStart D r i) :
    ∀ j < r, (i + j ∈ D ↔ i ∈ D) := by
  have hno' :
      ¬ ∃ j < r - 1, (i + j ∈ D) ≠ (i + j + 1 ∈ D) := by
    change ¬ ∃ j < r - 1,
      (i + j ∈ D) ≠ (i + j + 1 ∈ D) at hno
    exact hno
  have hstep : ∀ j < r - 1,
      (i + j ∈ D) ↔ (i + j + 1 ∈ D) := by
    intro j hj
    have heq : (i + j ∈ D) = (i + j + 1 ∈ D) := by
      by_contra hne
      exact hno' ⟨j, hj, hne⟩
    exact Iff.of_eq heq
  have haux : ∀ j ≤ r - 1, (i + j ∈ D ↔ i ∈ D) := by
    intro j
    induction j with
    | zero =>
        intro _hj
        simp
    | succ j ih =>
        intro hj
        have hjlt : j < r - 1 := by omega
        have hprev := ih (by omega)
        have hnext : (i + (j + 1) ∈ D) ↔ (i + j ∈ D) := by
          change (i + j + 1 ∈ D) ↔ (i + j ∈ D)
          exact (hstep j hjlt).symm
        exact hnext.trans hprev
  intro j hj
  exact haux j (by omega)

private noncomputable def spliceSourceHitInt
    {C : Type*} [DecidableEq C]
    (s₁ s₂ : ℕ → C) (D : Set ℕ) (u : List C) (i : ℕ) : ℤ := by
  classical
  exact if i ∈ D then wordHitInt s₁ u (spliceRank D i)
    else wordHitInt s₂ u (i - spliceRank D i)

private theorem wordHitInt_splice_eq_source
    {C : Type*} [DecidableEq C]
    (s₁ s₂ : ℕ → C) (D : Set ℕ) (u : List C) (i : ℕ)
    (hno : ¬ exceptionalStart D u.length i) :
    wordHitInt (spliceSequence s₁ s₂ D) u i =
      spliceSourceHitInt s₁ s₂ D u i := by
  classical
  have hsame := same_color_on_nonexceptional D u.length i hno
  by_cases hi : i ∈ D
  · have hprefix :
        prefixList (fun j => spliceSequence s₁ s₂ D (i + j)) u.length =
          prefixList (fun j => s₁ (spliceRank D i + j)) u.length := by
      unfold prefixList
      apply congrArg List.ofFn
      funext j
      have hjD : i + j.val ∈ D :=
        (hsame j.val j.is_lt).2 hi
      have hcount := countBelow_add_of_mem D i j.val
        (fun k hk => (hsame k (lt_trans hk j.is_lt)).2 hi)
      have hidx : spliceRank D (i + j.val) = spliceRank D i + j.val := by
        change countBelow D (i + j.val) =
          countBelow D i + j.val
        exact hcount
      simp only [spliceSequence, if_pos hjD, hidx]
    have hmatches :
        wordMatches (spliceSequence s₁ s₂ D) u i =
          wordMatches s₁ u (spliceRank D i) := by
      change
        (prefixList (fun j => spliceSequence s₁ s₂ D (i + j)) u.length = u) =
          (prefixList (fun j => s₁ (spliceRank D i + j)) u.length = u)
      rw [hprefix]
    simp only [wordHitInt, spliceSourceHitInt, if_pos hi, hmatches]
  · have hprefix :
        prefixList (fun j => spliceSequence s₁ s₂ D (i + j)) u.length =
          prefixList (fun j => s₂ (i - spliceRank D i + j)) u.length := by
      unfold prefixList
      apply congrArg List.ofFn
      funext j
      have hjNot : i + j.val ∉ D := by
        intro hjD
        exact hi ((hsame j.val j.is_lt).mp hjD)
      have hcount := countBelow_add_of_not_mem D i j.val
        (fun k hk => by
          intro hkD
          exact hi ((hsame k (lt_trans hk j.is_lt)).mp hkD))
      have hidx :
          i + j.val - spliceRank D (i + j.val) =
            (i - spliceRank D i) + j.val := by
        change
          i + j.val - countBelow D (i + j.val) =
            (i - countBelow D i) + j.val
        rw [hcount]
        have hle := countBelow_le D i
        omega
      simp only [spliceSequence, if_neg hjNot, hidx]
    have hmatches :
        wordMatches (spliceSequence s₁ s₂ D) u i =
          wordMatches s₂ u (i - spliceRank D i) := by
      change
        (prefixList (fun j => spliceSequence s₁ s₂ D (i + j)) u.length = u) =
          (prefixList (fun j => s₂ (i - spliceRank D i + j)) u.length = u)
      rw [hprefix]
    simp only [wordHitInt, spliceSourceHitInt, if_neg hi, hmatches]

private theorem wordHitInt_zero_or_one
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (u : List C) (i : ℕ) :
    wordHitInt x u i = 0 ∨ wordHitInt x u i = 1 := by
  unfold wordHitInt
  split_ifs <;> norm_num

private theorem spliceSourceHitInt_zero_or_one
    {C : Type*} [DecidableEq C]
    (s₁ s₂ : ℕ → C) (D : Set ℕ) (u : List C) (i : ℕ) :
    spliceSourceHitInt s₁ s₂ D u i = 0 ∨
      spliceSourceHitInt s₁ s₂ D u i = 1 := by
  classical
  unfold spliceSourceHitInt
  split_ifs <;> exact wordHitInt_zero_or_one _ _ _

/-- The exceptional-window count is the exact error budget for replacing a
rank splice by its source windows. This is the word-count estimate in
Kamae (1973), Lemma 2.1, p. 124. -/
theorem splice_wordCount_error
    {C : Type*} [Fintype C] [DecidableEq C]
    (s₁ s₂ : ℕ → C) (D : Set ℕ) (u : List C) (N : ℕ) :
    |(wordCount (spliceSequence s₁ s₂ D) u N : ℤ) -
      (wordCount s₁ u (countBelow D N) : ℤ) -
      (wordCount s₂ u (N - countBelow D N) : ℤ)| ≤
        ((exceptionalStarts D u.length N).card : ℤ) := by
  classical
  let A : Finset ℕ := (Finset.range N).filter (fun i => i ∈ D)
  let Acomp : Finset ℕ := (Finset.range N).filter (fun i => i ∉ D)
  let B : Finset ℕ := Finset.range (countBelow D N)
  let Bcomp : Finset ℕ := Finset.range (countBelow (Dᶜ) N)
  have hA : (A : Set ℕ) = {i : ℕ | i < N ∧ i ∈ D} := by
    ext i
    simp [A]
  have hAcomp : (Acomp : Set ℕ) = {i : ℕ | i < N ∧ i ∉ D} := by
    ext i
    simp [Acomp]
  have hB : (B : Set ℕ) = Set.Iio (countBelow D N) := by
    ext i
    simp [B]
  have hBcomp : (Bcomp : Set ℕ) =
      Set.Iio (countBelow (Dᶜ) N) := by
    ext i
    simp [Bcomp]
  have hbijD : Set.BijOn (spliceRank D) (A : Set ℕ) (B : Set ℕ) := by
    rw [hA, hB]
    exact spliceRank_bijOn_D D N
  have hbijComp :
      Set.BijOn (fun i => i - spliceRank D i)
        (Acomp : Set ℕ) (Bcomp : Set ℕ) := by
    rw [hAcomp, hBcomp]
    exact spliceRank_bijOn_compl D N
  have hsumD :
      (∑ i ∈ A, wordHitInt s₁ u (spliceRank D i)) =
        ∑ k ∈ B, wordHitInt s₁ u k := by
    refine Finset.sum_of_injOn (spliceRank D)
      hbijD.injOn hbijD.mapsTo ?_ ?_
    · intro k hk hnot
      obtain ⟨i, hi, hik⟩ := hbijD.surjOn hk
      exact False.elim (hnot ⟨i, hi, hik⟩)
    · intro i _hi
      rfl
  have hsumComp :
      (∑ i ∈ Acomp, wordHitInt s₂ u (i - spliceRank D i)) =
        ∑ k ∈ Bcomp, wordHitInt s₂ u k := by
    refine Finset.sum_of_injOn (fun i => i - spliceRank D i)
      hbijComp.injOn hbijComp.mapsTo ?_ ?_
    · intro k hk hnot
      obtain ⟨i, hi, hik⟩ := hbijComp.surjOn hk
      exact False.elim (hnot ⟨i, hi, hik⟩)
    · intro i _hi
      rfl
  have hsourceSplit :
      (∑ i ∈ Finset.range N, spliceSourceHitInt s₁ s₂ D u i) =
        (∑ i ∈ A, spliceSourceHitInt s₁ s₂ D u i) +
          (∑ i ∈ Acomp, spliceSourceHitInt s₁ s₂ D u i) := by
    change
      (∑ i ∈ Finset.range N, spliceSourceHitInt s₁ s₂ D u i) =
        (∑ i ∈ (Finset.range N).filter (fun i => i ∈ D),
          spliceSourceHitInt s₁ s₂ D u i) +
        (∑ i ∈ (Finset.range N).filter (fun i => i ∉ D),
          spliceSourceHitInt s₁ s₂ D u i)
    exact (Finset.sum_filter_add_sum_filter_not
      (Finset.range N) (fun i => i ∈ D)
      (fun i => spliceSourceHitInt s₁ s₂ D u i)).symm
  have hsourceOnD :
      (∑ i ∈ A, spliceSourceHitInt s₁ s₂ D u i) =
        ∑ i ∈ A, wordHitInt s₁ u (spliceRank D i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiD : i ∈ D := (Finset.mem_filter.mp hi).2
    simp only [spliceSourceHitInt, if_pos hiD]
  have hsourceOnComp :
      (∑ i ∈ Acomp, spliceSourceHitInt s₁ s₂ D u i) =
        ∑ i ∈ Acomp, wordHitInt s₂ u (i - spliceRank D i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiNot : i ∉ D := (Finset.mem_filter.mp hi).2
    simp only [spliceSourceHitInt, if_neg hiNot]
  have hsource :
      (∑ i ∈ Finset.range N, spliceSourceHitInt s₁ s₂ D u i) =
        (wordCount s₁ u (countBelow D N) : ℤ) +
          (wordCount s₂ u (countBelow (Dᶜ) N) : ℤ) := by
    calc
      (∑ i ∈ Finset.range N, spliceSourceHitInt s₁ s₂ D u i) =
          (∑ i ∈ A, spliceSourceHitInt s₁ s₂ D u i) +
            (∑ i ∈ Acomp, spliceSourceHitInt s₁ s₂ D u i) := hsourceSplit
      _ = (∑ i ∈ A, wordHitInt s₁ u (spliceRank D i)) +
            (∑ i ∈ Acomp, wordHitInt s₂ u (i - spliceRank D i)) := by
              rw [hsourceOnD, hsourceOnComp]
      _ = (wordCount s₁ u (countBelow D N) : ℤ) +
            (wordCount s₂ u (countBelow (Dᶜ) N) : ℤ) := by
              rw [hsumD, hsumComp]
              change
                (∑ k ∈ Finset.range (countBelow D N), wordHitInt s₁ u k) +
                  (∑ k ∈ Finset.range (countBelow (Dᶜ) N), wordHitInt s₂ u k) =
                (wordCount s₁ u (countBelow D N) : ℤ) +
                  (wordCount s₂ u (countBelow (Dᶜ) N) : ℤ)
              rw [← wordCount_eq_sum_wordHitInt s₁ u (countBelow D N)]
              rw [← wordCount_eq_sum_wordHitInt s₂ u (countBelow (Dᶜ) N)]
  have hsplitCount := countBelow_compl D N
  have hcompCount :
      countBelow (Dᶜ) N = N - countBelow D N := by omega
  have hsource' :
      (∑ i ∈ Finset.range N, spliceSourceHitInt s₁ s₂ D u i) =
        (wordCount s₁ u (countBelow D N) : ℤ) +
          (wordCount s₂ u (N - countBelow D N) : ℤ) := by
    rw [hcompCount] at hsource
    exact hsource
  have hdiffBound :
      |∑ i ∈ Finset.range N,
        (wordHitInt (spliceSequence s₁ s₂ D) u i -
          spliceSourceHitInt s₁ s₂ D u i)| ≤
        (exceptionalStarts D u.length N).card := by
    calc
      |∑ i ∈ Finset.range N,
          (wordHitInt (spliceSequence s₁ s₂ D) u i -
            spliceSourceHitInt s₁ s₂ D u i)| ≤
        ∑ i ∈ Finset.range N,
          |wordHitInt (spliceSequence s₁ s₂ D) u i -
            spliceSourceHitInt s₁ s₂ D u i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N,
          (if exceptionalStart D u.length i then (1 : ℤ) else 0) := by
        apply Finset.sum_le_sum
        intro i _hi
        by_cases hEx : exceptionalStart D u.length i
        · have hleft :
              wordHitInt (spliceSequence s₁ s₂ D) u i = 0 ∨
                wordHitInt (spliceSequence s₁ s₂ D) u i = 1 :=
            wordHitInt_zero_or_one (spliceSequence s₁ s₂ D) u i
          have hright :
              spliceSourceHitInt s₁ s₂ D u i = 0 ∨
                spliceSourceHitInt s₁ s₂ D u i = 1 :=
            spliceSourceHitInt_zero_or_one s₁ s₂ D u i
          rw [if_pos hEx]
          rcases hleft with hleft | hleft <;>
            rcases hright with hright | hright <;>
            rw [hleft, hright] <;> norm_num
        · have hhit :=
            wordHitInt_splice_eq_source s₁ s₂ D u i hEx
          rw [if_neg hEx, hhit]
          norm_num
      _ = (exceptionalStarts D u.length N).card := by
        unfold exceptionalStarts
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        simp only [Nat.cast_one]
  have hsumDiff :
      (wordCount (spliceSequence s₁ s₂ D) u N : ℤ) -
          (wordCount s₁ u (countBelow D N) : ℤ) -
          (wordCount s₂ u (N - countBelow D N) : ℤ) =
        ∑ i ∈ Finset.range N,
          (wordHitInt (spliceSequence s₁ s₂ D) u i -
            spliceSourceHitInt s₁ s₂ D u i) := by
    calc
      _ = (wordCount (spliceSequence s₁ s₂ D) u N : ℤ) -
          ((wordCount s₁ u (countBelow D N) : ℤ) +
            (wordCount s₂ u (N - countBelow D N) : ℤ)) := by ring
      _ = (∑ i ∈ Finset.range N, wordHitInt (spliceSequence s₁ s₂ D) u i) -
          (∑ i ∈ Finset.range N, spliceSourceHitInt s₁ s₂ D u i) := by
            have hsplice :=
              wordCount_eq_sum_wordHitInt (spliceSequence s₁ s₂ D) u N
            rw [hsplice, hsource']
      _ = ∑ i ∈ Finset.range N,
          (wordHitInt (spliceSequence s₁ s₂ D) u i -
            spliceSourceHitInt s₁ s₂ D u i) := by
              rw [Finset.sum_sub_distrib]
  rw [hsumDiff]
  exact hdiffBound

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.spliceRank_bijOn_D
#print axioms Agafonov.Kamae1973.spliceRank_bijOn_compl
#print axioms Agafonov.Kamae1973.exceptionalStarts_card_le
#print axioms Agafonov.Kamae1973.splice_wordCount_error
