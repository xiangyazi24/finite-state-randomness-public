module
public import Agafonov.FSD.RegularEntropy.LanguageGrowth
public import Agafonov.FSD.RegularEntropy.Saturation
public import Agafonov.FSD.BHVLanguageEntropy
@[expose] public section

/-!
# Prefix closure and regular covers

Regular prefix closure preserves the convergence threshold in Bourke,
Hitchcock and Vinodchandran (2005), Lemma 3.2. This identifies all three
regular cover entropies and gives the box dimension bound (Theorem 3.3,
Corollary 3.4) and the prefix count criterion (Lemma 4.2).
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV Filter

noncomputable section

/-- A finite-state readout on any finite state type, expressed using numbered states (BHV §2). -/
def numberedReadout {α β Q : Type} [Fintype Q] (q : Q) (step : Q → α → Q)
    (label : Q → β) : Readout α β where
  states := Fintype.card Q
  start := Fintype.equivFin Q q
  step x b := Fintype.equivFin Q (step ((Fintype.equivFin Q).symm x) b)
  label x := label ((Fintype.equivFin Q).symm x)

/-- Numbering states preserves the readout on every input (BHV §2). -/
@[simp] theorem numberedReadout_eval {α β Q : Type} [Fintype Q] (q : Q)
    (step : Q → α → Q) (label : Q → β) (w : List α) :
    (numberedReadout q step label).eval w = label (w.foldl step q) := by
  let e := Fintype.equivFin Q
  let move (x : Fin (Fintype.card Q)) (b : α) := e (step (e.symm x) b)
  have h (r : Q) : w.foldl move (e r) = e (w.foldl step r) := by
    induction w generalizing r with
    | nil => rfl
    | cons b w ih =>
      simpa only [List.foldl_cons, move, Equiv.symm_apply_apply] using ih (step r b)
  change label (e.symm (w.foldl move (e q))) = _
  rw [h q, Equiv.symm_apply_apply]

/-- A prefix is accepted by the readout that labels the coaccessible states (BHV Lemma 3.2). -/
theorem isRegular_prefixClosure {A : Set Word} (hA : IsRegular A) :
    IsRegular (prefixClosure A) := by
  classical
  obtain ⟨M, hM⟩ := hA
  refine ⟨{ M with label := fun q => decide (∃ u : Word, M.label (u.foldl M.step q) = true) }, ?_⟩
  intro w
  simp only [prefixClosure, Set.mem_ofPred_eq, hM, Readout.eval, List.foldl_append,
    decide_eq_true_eq]

private theorem summable_prefixClosure {A : Set Word} (hA : IsRegular A) (s : ℝ)
    (hs : Summable (fun w : A => (2 : ℝ) ^ (-s * (w.val.length : ℝ)))) :
    Summable (fun w : prefixClosure A => (2 : ℝ) ^ (-s * (w.val.length : ℝ))) := by
  classical
  obtain ⟨M, hM⟩ := hA
  let Q (q : Fin M.states) : Set (prefixClosure A) :=
    {w | w.val.foldl M.step M.start = q}
  have hQ (w : prefixClosure A) : ∃! q, w ∈ Q q :=
    ⟨w.val.foldl M.step M.start, rfl, fun _ hw => hw.symm⟩
  apply (summable_partition
    (f := fun w : prefixClosure A => (2 : ℝ) ^ (-s * (w.val.length : ℝ)))
    (fun _ => by positivity) hQ).mpr
  refine ⟨fun q => ?_, Summable.of_finite⟩
  by_cases hq : Nonempty (Q q)
  · obtain ⟨v⟩ := hq
    obtain ⟨u, hu⟩ := v.val.property
    have ha : M.label (u.foldl M.step q) = true := by
      have hv : v.val.val.foldl M.step M.start = q := v.property
      simpa only [Readout.eval, List.foldl_append, hv] using (hM _).mp hu
    let f (w : Q q) : A :=
      ⟨w.val.val ++ u, (hM _).mpr (by
        have hw : w.val.val.foldl M.step M.start = q := w.property
        simpa only [Readout.eval, List.foldl_append, hw] using ha)⟩
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Subtype.ext (List.append_left_injective u (congrArg Subtype.val h)))
    have hh := (hs.comp_injective hf).mul_left ((2 : ℝ) ^ (s * (u.length : ℝ)))
    have he (w : Q q) :
        (2 : ℝ) ^ (s * (u.length : ℝ)) * (2 : ℝ) ^ (-s * ((f w).val.length : ℝ)) =
          (2 : ℝ) ^ (-s * (w.val.val.length : ℝ)) := by
      simp only [f, List.length_append, Nat.cast_add,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    exact hh.congr he
  · let : IsEmpty (Q q) := not_nonempty_iff.mp hq
    exact Summable.of_finite

/-- Every prefix of a stream with arbitrarily late accepted prefixes has an accepted extension
(BHV Theorem 3.3). -/
theorem infinitelyOften_subset_everywhere_prefixClosure (A : Set Word) :
    infinitelyOftenClass A ⊆ everywhereClass (prefixClosure A) := by
  intro S hS n
  obtain ⟨m, hm, ha⟩ := hS n
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨window S n l, pref_add_window S n l ▸ ha⟩

private theorem everywhere_subset_eventually (A : Set Word) :
    everywhereClass A ⊆ eventuallyClass A := fun _ h => ⟨0, fun n _ => h n⟩

private theorem eventually_subset_infinitelyOften (A : Set Word) :
    eventuallyClass A ⊆ infinitelyOftenClass A := by
  rintro S ⟨N, hN⟩ n
  exact ⟨max n N, le_max_left _ _, hN _ (le_max_right _ _)⟩

private theorem universal_regular : IsRegular (Set.univ : Set Word) := by
  refine ⟨⟨1, 0, fun _ _ => 0, fun _ => true⟩, ?_⟩
  intro w
  change w ∈ (Set.univ : Set Word) ↔ true = true
  simp

/-- Universal words provide a cover of finite entropy for each of the three conventions (BHV §3). -/
theorem regular_cover_finite {cover : Set Word → Set Sequence}
    (hcover : cover Set.univ = Set.univ) (X : Set Sequence) :
    coverEntropy {A | IsRegular A} cover X ≠ ⊤ := by
  have h : coverEntropy {A | IsRegular A} cover X ≤
      ENNReal.ofReal (languageEntropy Set.univ) :=
    sInf_le ⟨Set.univ, universal_regular, hcover ▸ Set.subset_univ X, rfl⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

private theorem io_univ : infinitelyOftenClass Set.univ = Set.univ := by
  ext S
  exact ⟨fun _ => Set.mem_univ _, fun _ N => ⟨N, le_rfl, Set.mem_univ _⟩⟩

/-- Every regular infinitely-often cover bounds the regular entropy (BHV §3). -/
theorem regularEntropy_le_of_cover {X : Set Sequence} {A : Set Word}
    (hA : IsRegular A) (hX : X ⊆ infinitelyOftenClass A) : regularEntropy X ≤ languageEntropy A := by
  have h : coverEntropy {A | IsRegular A} infinitelyOftenClass X ≤
      ENNReal.ofReal (languageEntropy A) := sInf_le ⟨A, hA, hX, rfl⟩
  exact (ENNReal.toReal_ofReal (languageEntropy_bounds A).1) ▸
    (ENNReal.toReal_le_toReal (regular_cover_finite io_univ X) ENNReal.ofReal_ne_top).mpr h

/-- A strict upper bound on regular entropy admits a witnessing regular cover (BHV §3). -/
theorem exists_regular_cover_of_entropy_lt {X : Set Sequence} {s : ℝ}
    (h : regularEntropy X < s) :
    ∃ A : Set Word, IsRegular A ∧ X ⊆ infinitelyOftenClass A ∧ languageEntropy A < s := by
  have hs : 0 < s := ENNReal.toReal_nonneg.trans_lt h
  have ht : coverEntropy {A | IsRegular A} infinitelyOftenClass X < ENNReal.ofReal s := by
    apply (ENNReal.toReal_lt_toReal (regular_cover_finite io_univ X) ENNReal.ofReal_ne_top).mp
    simpa only [regularEntropy, ENNReal.toReal_ofReal hs.le] using h
  obtain ⟨_, ⟨A, hA, hX, rfl⟩, ha⟩ := sInf_lt_iff.mp ht
  exact ⟨A, hA, hX, by
    have hp := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr ha
    simpa only [ENNReal.toReal_ofReal (languageEntropy_bounds A).1, ENNReal.toReal_ofReal hs.le]
      using hp⟩

/-- Regular entropy is monotone in the class of streams (BHV §3). -/
theorem regularEntropy_mono {X Y : Set Sequence} (h : X ⊆ Y) :
    regularEntropy X ≤ regularEntropy Y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  obtain ⟨A, hr, hY, ht⟩ := exists_regular_cover_of_entropy_lt hs
  exact (regularEntropy_le_of_cover hr (h.trans hY)).trans ht.le

/-- Binary regular entropy lies in the unit interval (BHV §3). -/
theorem regularEntropy_bounds (X : Set Sequence) : 0 ≤ regularEntropy X ∧ regularEntropy X ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    (regularEntropy_le_of_cover universal_regular (io_univ ▸ Set.subset_univ X)).trans
      (languageEntropy_bounds Set.univ).2⟩


end
end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- Regular prefix closure preserves entropy (BHV Lemma 3.2). -/
theorem regularPrefixEntropy_holds : regularPrefixEntropyStatement := by
  intro A hA
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro s hs
    let f (w : A) : prefixClosure A := ⟨w.val, [], by simp [w.property]⟩
    have hi : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun w : prefixClosure A => w.val) h)
    have ht := (summable_wordWeight_of_entropy_lt hs).comp_injective hi
    exact languageEntropy_le_of_summable_wordWeight
      ((languageEntropy_bounds (prefixClosure A)).1.trans hs.le) ht
  · apply le_of_forall_gt_imp_ge_of_dense
    intro s hs
    exact languageEntropy_le_of_summable_wordWeight
      ((languageEntropy_bounds A).1.trans hs.le)
      (summable_prefixClosure hA s (summable_wordWeight_of_entropy_lt hs))

/-- The three regular covering conventions yield the same entropy (BHV Theorem 3.3). -/
theorem regularCoverageEquivalence_holds : regularCoverageEquivalenceStatement := by
  intro X
  let L : Set (Set Word) := {A | IsRegular A}
  have h₁ : coverEntropy L infinitelyOftenClass X ≤ coverEntropy L eventuallyClass X := by
    apply le_sInf
    rintro _ ⟨A, hA, hX, rfl⟩
    exact sInf_le ⟨A, hA, hX.trans (eventually_subset_infinitelyOften A), rfl⟩
  have h₂ : coverEntropy L eventuallyClass X ≤ coverEntropy L everywhereClass X := by
    apply le_sInf
    rintro _ ⟨A, hA, hX, rfl⟩
    exact sInf_le ⟨A, hA, hX.trans (everywhere_subset_eventually A), rfl⟩
  have h₃ : coverEntropy L everywhereClass X ≤ coverEntropy L infinitelyOftenClass X := by
    apply le_sInf
    rintro _ ⟨A, hA, hX, rfl⟩
    rw [regularPrefixEntropy_holds A hA]
    exact sInf_le ⟨prefixClosure A, isRegular_prefixClosure hA,
      hX.trans (infinitelyOften_subset_everywhere_prefixClosure A), rfl⟩
  exact ⟨congrArg ENNReal.toReal (le_antisymm h₁ (h₂.trans h₃)),
    congrArg ENNReal.toReal (le_antisymm (h₁.trans h₂) h₃)⟩

/-- Upper box dimension is bounded by regular entropy (BHV Corollary 3.4). -/
theorem boxLeRegularEntropy_holds : boxLeRegularEntropyStatement := by
  intro X
  rw [boxDimensionCover_holds X, (regularCoverageEquivalence_holds X).2]
  have hc (S : Sequence) : S ∈ everywhereClass Set.univ := fun _ => Set.mem_univ _
  have he : everywhereClass Set.univ = Set.univ := Set.eq_univ_of_forall hc
  apply (ENNReal.toReal_le_toReal _ (regular_cover_finite he X)).mpr
  · apply le_sInf
    rintro _ ⟨A, _, hX, rfl⟩
    exact sInf_le ⟨A, Set.mem_univ _, hX, rfl⟩
  · have h : coverEntropy Set.univ everywhereClass X ≤ ENNReal.ofReal (languageEntropy Set.univ) :=
      sInf_le ⟨Set.univ, Set.mem_univ _, fun S _ => hc S, rfl⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- Frequent exponential prefix counts bound the original regular entropy (BHV Lemma 4.2). -/
theorem prefixCountEntropy_holds : prefixCountEntropyStatement := by
  intro A s hA hs
  rw [regularPrefixEntropy_holds A hA]
  exact le_languageEntropy_of_frequent_count hs


end Agafonov.FSD.BHV
