import Agafonov.Algthermo.SelectorCyclePreservation

/-!
# Equal-count return words

A retained state in a closed communicating selector class has a
positive-count return word. If all returns at that state have the
same ratio, transport through connecting words makes that ratio
valid at every state of the class. Thus failure of cycle balance
gives two return words with equal positive output counts but
different lengths, and neither can be an initial segment of the
other.
-/

namespace Agafonov.Algthermo

noncomputable section

private theorem markerRun_foldl {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (z : Fin q) (w : List (Fin 2)) :
    S.run z w = w.foldl S.step z := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => exact ih (S.step z a)

private theorem markerSelected_pos {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (z : Fin q)
    (hz : S.keep z = true) (w : List (Fin 2)) (hw : w ≠ []) :
    0 < (S.select z w).length := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      simp [Selector.select, hz]

/-- A retained state has a nonempty return with strictly positive
selection count. -/
theorem selectorClass_positiveReturn {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (z : Fin q) (hz : z ∈ C)
    (hk : S.keep z = true) :
    ∃ u : List (Fin 2), u ≠ [] ∧ S.run z u = z ∧
      0 < (S.select z u).length := by
  have hn := hC.2.1 z hz (0 : Fin 2)
  obtain ⟨v, hv⟩ := hC.2.2 (S.step z 0) hn z hz
  have hrun : S.run z (0 :: v) = z :=
    (markerRun_foldl S (S.step z 0) v).trans hv
  exact ⟨0 :: v, List.cons_ne_nil _ _, hrun,
    markerSelected_pos S z hk _ (List.cons_ne_nil _ _)⟩

private def markerDefect {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (δ : ℝ)
    (z : Fin q) (w : List (Fin 2)) : ℝ :=
  ((S.select z w).length : ℝ) - δ * (w.length : ℝ)

private theorem markerDefect_append {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (δ : ℝ) (z : Fin q)
    (u v : List (Fin 2)) :
    markerDefect S δ z (u ++ v) =
      markerDefect S δ z u + markerDefect S δ (S.run z u) v := by
  simp only [markerDefect, Selector.select_append, List.length_append, Nat.cast_add]
  ring

/-- A common ratio for all returns at one state forces the same
ratio for all returns in the communicating class. -/
theorem selectorClass_ratio_of_base {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (z : Fin q) (hz : z ∈ C)
    (δ : ℝ)
    (hbase : ∀ w : List (Fin 2), S.run z w = z →
      ((S.select z w).length : ℝ) = δ * (w.length : ℝ)) :
    ∀ s ∈ C, ∀ w : List (Fin 2), S.run s w = s →
      ((S.select s w).length : ℝ) = δ * (w.length : ℝ) := by
  intro s hs w hw
  obtain ⟨u, hu⟩ := hC.2.2 z hz s hs
  obtain ⟨v, hv⟩ := hC.2.2 s hs z hz
  have hzu : S.run z u = s := (markerRun_foldl S z u).trans hu
  have hsv : S.run s v = z := (markerRun_foldl S s v).trans hv
  have hlong : S.run z ((u ++ w) ++ v) = z := by
    rw [Selector.run_append, Selector.run_append, hzu, hw, hsv]
  have hshort : S.run z (u ++ v) = z := by
    rw [Selector.run_append, hzu, hsv]
  have ha : markerDefect S δ z ((u ++ w) ++ v) = 0 :=
    sub_eq_zero.mpr (hbase _ hlong)
  have hb : markerDefect S δ z (u ++ v) = 0 :=
    sub_eq_zero.mpr (hbase _ hshort)
  rw [markerDefect_append, markerDefect_append, Selector.run_append, hzu, hw] at ha
  rw [markerDefect_append, hzu] at hb
  apply sub_eq_zero.mp
  change markerDefect S δ s w = 0
  calc
    markerDefect S δ s w =
        (markerDefect S δ z u + markerDefect S δ s w +
          markerDefect S δ s v) -
        (markerDefect S δ z u + markerDefect S δ s v) := by ring
    _ = 0 := by rw [ha, hb, sub_self]

/-- At any retained base, a failure of the positive common ratio
is witnessed by two returns with different cross products. -/
theorem selectorClass_distinctReturnRatios {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (z : Fin q) (hz : z ∈ C)
    (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s →
        ((S.select s w).length : ℝ) = δ * (w.length : ℝ)) :
    ∃ u v : List (Fin 2), S.run z u = z ∧ S.run z v = z ∧
      0 < (S.select z u).length ∧ 0 < (S.select z v).length ∧
      (S.select z u).length * v.length ≠
        (S.select z v).length * u.length := by
  classical
  obtain ⟨u, hu, hrun, hcount⟩ := selectorClass_positiveReturn S C hC z hz hk
  by_cases he : ∃ v : List (Fin 2), v ≠ [] ∧ S.run z v = z ∧
      (S.select z u).length * v.length ≠
        (S.select z v).length * u.length
  · obtain ⟨v, hv, hvrun, hcross⟩ := he
    exact ⟨u, v, hrun, hvrun, hcount, markerSelected_pos S z hk v hv, hcross⟩
  · exfalso
    apply hbad
    have hlen : 0 < u.length :=
      hcount.trans_le (S.select_length_le z u)
    have hlenR : (0 : ℝ) < u.length := Nat.cast_pos.mpr hlen
    let δ : ℝ := ((S.select z u).length : ℝ) / (u.length : ℝ)
    have hδ : 0 < δ := div_pos (Nat.cast_pos.mpr hcount) hlenR
    have hbase (v : List (Fin 2)) (hv : S.run z v = z) :
        ((S.select z v).length : ℝ) = δ * (v.length : ℝ) := by
      by_cases hvnil : v = []
      · subst v
        simp
      · have hc : (S.select z u).length * v.length =
            (S.select z v).length * u.length := by
          by_cases hc : (S.select z u).length * v.length =
              (S.select z v).length * u.length
          · exact hc
          · exact (he ⟨v, hvnil, hv, hc⟩).elim
        have hcR : ((S.select z u).length : ℝ) * (v.length : ℝ) =
            ((S.select z v).length : ℝ) * (u.length : ℝ) := by
          exact_mod_cast hc
        calc
          _ = (((S.select z v).length : ℝ) * (u.length : ℝ)) /
              (u.length : ℝ) := (mul_div_cancel_right₀ _ hlenR.ne').symm
          _ = (((S.select z u).length : ℝ) * (v.length : ℝ)) /
              (u.length : ℝ) := congrArg (fun t : ℝ => t / (u.length : ℝ)) hcR.symm
          _ = δ * (v.length : ℝ) := by dsimp [δ]; ring
    refine ⟨δ, hδ, ?_⟩
    intro s hs w _ hw
    exact selectorClass_ratio_of_base S C hC z hz δ hbase s hs w hw

private def markerRepeat (w : List (Fin 2)) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => markerRepeat w n ++ w

private theorem markerRepeat_length (w : List (Fin 2)) (n : ℕ) :
    (markerRepeat w n).length = n * w.length := by
  induction n with
  | zero => simp [markerRepeat]
  | succ n ih =>
      rw [markerRepeat, List.length_append, ih, Nat.succ_mul]

private theorem markerRepeat_run {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (z : Fin q) (w : List (Fin 2))
    (hw : S.run z w = z) (n : ℕ) :
    S.run z (markerRepeat w n) = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [markerRepeat, Selector.run_append, ih, hw]

private theorem markerRepeat_select_length {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (z : Fin q) (w : List (Fin 2))
    (hw : S.run z w = z) (n : ℕ) :
    (S.select z (markerRepeat w n)).length = n * (S.select z w).length := by
  induction n with
  | zero => simp [markerRepeat]
  | succ n ih =>
      rw [markerRepeat, Selector.select_append, List.length_append,
        markerRepeat_run S z w hw n, ih, Nat.succ_mul]

private theorem marker_not_extension {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (z : Fin q) (hk : S.keep z = true)
    (u v : List (Fin 2)) (hu : S.run z u = z)
    (hc : (S.select z u).length = (S.select z v).length)
    (hlen : u.length ≠ v.length) :
    ¬ ∃ t : List (Fin 2), u ++ t = v := by
  rintro ⟨t, ht⟩
  by_cases he : t = []
  · subst t
    rw [List.append_nil] at ht
    exact hlen (congrArg List.length ht)
  · have hp := markerSelected_pos S z hk t he
    have h := congrArg (fun w : List (Fin 2) => (S.select z w).length) ht
    rw [Selector.select_append, List.length_append, hu] at h
    omega

/-- Positive-count markers with distinct lengths can be chosen
at the same retained base, and are incomparable as initial words. -/
theorem selectorClass_equalCountMarkers {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (z : Fin q) (hz : z ∈ C)
    (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s →
        ((S.select s w).length : ℝ) = δ * (w.length : ℝ)) :
    ∃ a b : List (Fin 2), S.run z a = z ∧ S.run z b = z ∧
      0 < (S.select z a).length ∧
      (S.select z a).length = (S.select z b).length ∧
      a.length ≠ b.length ∧
      (¬ ∃ t : List (Fin 2), a ++ t = b) ∧
      (¬ ∃ t : List (Fin 2), b ++ t = a) := by
  obtain ⟨u, v, hu, hv, hcu, hcv, hcross⟩ :=
    selectorClass_distinctReturnRatios S C hC z hz hk hbad
  let a := markerRepeat u (S.select z v).length
  let b := markerRepeat v (S.select z u).length
  have ha : S.run z a = z := markerRepeat_run S z u hu _
  have hb : S.run z b = z := markerRepeat_run S z v hv _
  have hca : (S.select z a).length =
      (S.select z v).length * (S.select z u).length :=
    markerRepeat_select_length S z u hu _
  have hcb : (S.select z b).length =
      (S.select z u).length * (S.select z v).length :=
    markerRepeat_select_length S z v hv _
  have hc : (S.select z a).length = (S.select z b).length := by
    rw [hca, hcb, Nat.mul_comm]
  have hpos : 0 < (S.select z a).length := by
    rw [hca]
    exact Nat.mul_pos hcv hcu
  have hlen : a.length ≠ b.length := by
    change (markerRepeat u (S.select z v).length).length ≠
      (markerRepeat v (S.select z u).length).length
    rw [markerRepeat_length, markerRepeat_length]
    exact Ne.symm hcross
  exact ⟨a,b,ha,hb,hpos,hc,hlen,
    marker_not_extension S z hk a b ha hc hlen,
    marker_not_extension S z hk b a hb hc.symm hlen.symm⟩

/-- An unbalanced selector has a reachable retained marker base
in a closed class, with two distinguishable return lengths at
one positive output count. -/
theorem selectorUnbalanced_returnMarkers {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbad : ¬ SelectorCycleBalance S) :
    ∃ C : Finset (Fin q), ClosedLetterClass S.step C ∧
      ∃ z ∈ C, S.keep z = true ∧
        (∃ w : List (Fin 2), S.run S.start w = z) ∧
        ∃ a b : List (Fin 2), S.run z a = z ∧ S.run z b = z ∧
          0 < (S.select z a).length ∧
          (S.select z a).length = (S.select z b).length ∧
          a.length ≠ b.length ∧
          (¬ ∃ t : List (Fin 2), a ++ t = b) ∧
          (¬ ∃ t : List (Fin 2), b ++ t = a) := by
  obtain ⟨C,hC,hreach,hkeep,hCbad⟩ := selectorUnbalanced_class S hbad
  obtain ⟨z,hz,hk⟩ := hkeep
  obtain ⟨u,hu⟩ := hreach
  obtain ⟨v,hv⟩ := hC.2.2 (S.run S.start u) hu z hz
  have hrun : S.run S.start (u ++ v) = z := by
    rw [Selector.run_append]
    exact (markerRun_foldl S (S.run S.start u) v).trans hv
  exact ⟨C,hC,z,hz,hk,⟨u ++ v,hrun⟩,
    selectorClass_equalCountMarkers S C hC z hz hk hCbad⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectorClass_positiveReturn
#print axioms Agafonov.Algthermo.selectorClass_ratio_of_base
#print axioms Agafonov.Algthermo.selectorClass_distinctReturnRatios
#print axioms Agafonov.Algthermo.selectorClass_equalCountMarkers
#print axioms Agafonov.Algthermo.selectorUnbalanced_returnMarkers
