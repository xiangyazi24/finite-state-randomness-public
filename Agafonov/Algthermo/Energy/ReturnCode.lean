module
public import Agafonov.Algthermo.ReturnChannels
@[expose] public section

/-!
# The first-return code

Deterministic parts of the return-code lemma in §4 of
*Partition functions of finite-state energies and loss of normality*.
The parser starts again at each completed marker, so an occurrence
overlapping a previous cut does not determine a new cut.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo

/-- The marker itself is a first return word. -/
theorem firstReturnWord_marker {b : ℕ} (v : List (Fin b)) : FirstReturnWord v v := by
  refine ⟨⟨[], rfl⟩, ?_⟩
  intro u t h
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  exact List.length_eq_zero_iff.mp (by omega)

/-- A return word has space for at least one copy of the marker. -/
theorem firstReturnWord_length_le {b : ℕ} {v y : List (Fin b)}
    (hy : FirstReturnWord v y) : v.length ≤ y.length := by
  obtain ⟨u, rfl⟩ := hy.1
  simp only [List.length_append]
  omega

/-- A nonempty marker forces every return word to be nonempty. -/
theorem firstReturnWord_ne_nil {b : ℕ} {v y : List (Fin b)}
    (hv : v ≠ []) (hy : FirstReturnWord v y) : y ≠ [] :=
  List.length_pos_iff.mp (lt_of_lt_of_le (List.length_pos_iff.mpr hv)
    (firstReturnWord_length_le hy))

/-- A prefix relation between return words forces equality. -/
theorem firstReturnWord_eq_of_isPrefix {b : ℕ} {v y z : List (Fin b)}
    (hy : FirstReturnWord v y) (hz : FirstReturnWord v z)
    (h : y.IsPrefix z) : y = z := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := hy.1
  have he : t = [] := hz.2 u t (by rw [← hu, ht])
  simpa only [he, List.append_nil] using ht

/-- A word contains the marker exactly when it starts with a return word. -/
theorem marker_factor_iff_firstReturnPrefix {b : ℕ} (v w : List (Fin b)) :
    (∃ u t, w = u ++ v ++ t) ↔ ∃ y, FirstReturnWord v y ∧ y.IsPrefix w := by
  constructor
  · classical
    intro h
    have he : ∃ i : ℕ, ∃ u t, u.length = i ∧ w = u ++ v ++ t := by
      obtain ⟨u, t, ht⟩ := h
      exact ⟨u.length, u, t, rfl, ht⟩
    obtain ⟨u, t, hu, hwt⟩ := Nat.find_spec he
    refine ⟨u ++ v, ⟨⟨u, rfl⟩, ?_⟩, ⟨t, hwt.symm⟩⟩
    intro r s hrs
    have hmin : Nat.find he ≤ r.length :=
      Nat.find_min' he ⟨r, s ++ t, rfl, by rw [hwt, hrs, List.append_assoc]⟩
    have hlen := congrArg List.length hrs
    simp only [List.length_append] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro ⟨y, hy, t, ht⟩
    obtain ⟨u, hu⟩ := hy.1
    exact ⟨u, t, by rw [← hu, ht]⟩

/-- Two return words that start the same word agree. -/
theorem firstReturnPrefix_unique {b : ℕ} {v w y z : List (Fin b)}
    (hy : FirstReturnWord v y) (hz : FirstReturnWord v z)
    (hyp : y.IsPrefix w) (hzp : z.IsPrefix w) : y = z := by
  rcases List.prefix_or_prefix_of_prefix hyp hzp with h | h
  · exact firstReturnWord_eq_of_isPrefix hy hz h
  · exact (firstReturnWord_eq_of_isPrefix hz hy h).symm

/-- Concatenating finite lists of return words determines their lists of blocks. -/
theorem firstReturn_flatten_injective {b : ℕ} {v : List (Fin b)} (hv : v ≠ [])
    {Y Z : List (List (Fin b))}
    (hY : ∀ y ∈ Y, FirstReturnWord v y) (hZ : ∀ z ∈ Z, FirstReturnWord v z)
    (h : Y.flatten = Z.flatten) : Y = Z := by
  induction Y generalizing Z with
  | nil =>
      cases Z with
      | nil => rfl
      | cons z Z =>
          have hflat : z ++ Z.flatten = [] := h.symm
          have hp := List.prefix_append z Z.flatten
          rw [hflat] at hp
          exact (firstReturnWord_ne_nil hv (hZ z List.mem_cons_self) (List.prefix_nil.mp hp)).elim
  | cons y Y ih =>
      cases Z with
      | nil =>
          have hflat : y ++ Y.flatten = [] := h
          have hp := List.prefix_append y Y.flatten
          rw [hflat] at hp
          exact (firstReturnWord_ne_nil hv (hY y List.mem_cons_self) (List.prefix_nil.mp hp)).elim
      | cons z Z =>
          change y ++ Y.flatten = z ++ Z.flatten at h
          have hyp : y.IsPrefix (z ++ Z.flatten) := by
            rw [← h]
            exact List.prefix_append y Y.flatten
          have hyz := firstReturnPrefix_unique (hY y List.mem_cons_self)
            (hZ z List.mem_cons_self) hyp (List.prefix_append z Z.flatten)
          subst z
          exact congrArg (List.cons y) (ih (Z := Z)
            (fun u hu => hY u (List.mem_cons_of_mem _ hu))
            (fun u hu => hZ u (List.mem_cons_of_mem _ hu)) (List.append_cancel_left h))

/-- Greedy cutting leaves a suffix with no complete occurrence of the marker. -/
theorem firstReturn_greedy_factorization {b : ℕ} {v : List (Fin b)}
    (hv : v ≠ []) (w : List (Fin b)) :
    ∃ (Y : List (List (Fin b))) (z : List (Fin b)),
      (∀ y ∈ Y, FirstReturnWord v y) ∧
      (¬ ∃ u t, z = u ++ v ++ t) ∧ w = Y.flatten ++ z := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hf : ∃ u t, w = u ++ v ++ t
    · obtain ⟨y, hy, t, ht⟩ := (marker_factor_iff_firstReturnPrefix v w).mp hf
      have hypos := List.length_pos_iff.mpr (firstReturnWord_ne_nil hv hy)
      have hlen := congrArg List.length ht
      simp only [List.length_append] at hlen
      have hlt : t.length < n := by omega
      obtain ⟨Y, z, hY, hz, htz⟩ := ih t.length hlt t rfl
      refine ⟨y :: Y, z, ?_, hz, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hy
        · exact hY r hr
      · rw [List.flatten_cons, List.append_assoc, ← htz, ht]
    · exact ⟨[], w, by simp, hf, rfl⟩

/-- Appending a nonempty prefix of the marker completes a nonempty list of
return blocks. The added length is therefore at most the marker length. -/
theorem firstReturn_bounded_extension {b : ℕ} {v : List (Fin b)}
    (hv : v ≠ []) (w : List (Fin b)) :
    ∃ (e : List (Fin b)) (Y : List (List (Fin b))),
      e ≠ [] ∧ e.IsPrefix v ∧ Y ≠ [] ∧
      (∀ y ∈ Y, FirstReturnWord v y) ∧ Y.flatten = w ++ e := by
  obtain ⟨Z, z, hZ, hz, hw⟩ := firstReturn_greedy_factorization hv w
  obtain ⟨y, hy, hyp⟩ := (marker_factor_iff_firstReturnPrefix v (z ++ v)).mp
    ⟨z, [], by rw [List.append_nil]⟩
  have hp : z.IsPrefix y := by
    rcases List.prefix_or_prefix_of_prefix hyp (List.prefix_append z v) with h | h
    · exact (hz ((marker_factor_iff_firstReturnPrefix v z).mpr ⟨y, hy, h⟩)).elim
    · exact h
  obtain ⟨e, he⟩ := hp
  have hne : e ≠ [] := by
    intro he0
    have hyz : y = z := by simpa only [he0, List.append_nil] using he.symm
    have hyzp : y.IsPrefix z := ⟨[], by simpa only [List.append_nil] using hyz⟩
    exact hz ((marker_factor_iff_firstReturnPrefix v z).mpr ⟨y, hy, hyzp⟩)
  have hev : e.IsPrefix v := (List.prefix_append_right_inj z).mp (he.symm ▸ hyp)
  refine ⟨e, Z ++ [y], hne, hev, by simp, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hZ r hr
    · simpa only [List.mem_singleton.mp hr] using hy
  · rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      ← he, ← List.append_assoc, ← hw]


end Agafonov.Algthermo.Energy
