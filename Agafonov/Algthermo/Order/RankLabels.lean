module
public import Agafonov.Algthermo.Order.RankMatching
@[expose] public section

/-!
# Independent labels for a rank matching

The geometry obstruction used in item 7 assigns the same fair letter
to each pair of matched cells. All other cells have individual labels.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology

noncomputable section

/-- An upper endpoint uses the label of its lower endpoint. -/
def matchedLabel (e : ℕ → ℕ) (q : ℕ) (S : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, S t ∧ e (q * t) = n then e (Classical.choose h) else n

/-- A matched upper endpoint shares the label of its lower endpoint. -/
theorem matchedLabel_upper {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 0 < q) {S : ℕ → Prop} {t : ℕ} (ht : S t) :
    matchedLabel e q S (e (q * t)) = e t := by
  classical
  let h : ∃ s, S s ∧ e (q * s) = e (q * t) := ⟨t, ht, rfl⟩
  have h' := he.injective (Classical.choose_spec h).2
  have heq : Classical.choose h = t := Nat.eq_of_mul_eq_mul_left hq h'
  unfold matchedLabel
  rw [dite_eq_left h, heq]

/-- A matched lower endpoint keeps its own label. -/
theorem matchedLabel_lower {e : ℕ → ℕ} (he : StrictMono e) (q : ℕ)
    {S : ℕ → Prop} (hS : ∀ t, S t → ¬ S (q * t)) {t : ℕ} (ht : S t) :
    matchedLabel e q S (e t) = e t := by
  classical
  unfold matchedLabel
  apply dite_eq_right
  rintro ⟨s, hs, heq⟩
  exact hS s hs (he.injective heq ▸ ht)

/-- Distinct cells with the same label are endpoints of one matched pair. -/
theorem matchedLabel_collision {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} {S : ℕ → Prop} {m n : ℕ} (hne : m ≠ n)
    (h : matchedLabel e q S m = matchedLabel e q S n) :
    ∃ t, S t ∧ ((m = e t ∧ n = e (q * t)) ∨ (n = e t ∧ m = e (q * t))) := by
  classical
  unfold matchedLabel at h
  by_cases hm : ∃ t, S t ∧ e (q * t) = m
  · rw [dite_eq_left hm] at h
    by_cases hn : ∃ t, S t ∧ e (q * t) = n
    · rw [dite_eq_left hn] at h
      have hh := he.injective h
      exact (hne ((Classical.choose_spec hm).2.symm.trans
        (hh ▸ (Classical.choose_spec hn).2))).elim
    · rw [dite_eq_right hn] at h
      exact ⟨Classical.choose hm, (Classical.choose_spec hm).1,
        Or.inr ⟨h.symm, (Classical.choose_spec hm).2.symm⟩⟩
  · rw [dite_eq_right hm] at h
    by_cases hn : ∃ t, S t ∧ e (q * t) = n
    · rw [dite_eq_left hn] at h
      exact ⟨Classical.choose hn, (Classical.choose_spec hn).1,
        Or.inl ⟨h, (Classical.choose_spec hn).2.symm⟩⟩
    · rw [dite_eq_right hn] at h
      exact (hne h).elim

/-- Each independent label supplies at most two cells. -/
theorem matchedLabel_finite_fibers {e : ℕ → ℕ} (he : StrictMono e) (q : ℕ) (S : ℕ → Prop) :
    ∃ F : ℕ → Finset ℕ, (∀ t, t ∈ F (matchedLabel e q S t)) ∧ ∀ i, (F i).card ≤ 2 := by
  classical
  let mate (n : ℕ) := if h : ∃ t, S t ∧ e t = n
    then e (q * (Classical.choose h)) else n
  let F (n : ℕ) : Finset ℕ := {n, mate n}
  refine ⟨F, ?_, fun i => Finset.card_insert_le _ _ |>.trans (by simp)⟩
  intro n
  unfold matchedLabel
  by_cases H : ∃ t, S t ∧ e (q * t) = n
  · rw [dite_eq_left H]
    let t := Classical.choose H
    have hS := (Classical.choose_spec H).1
    have ht := (Classical.choose_spec H).2
    have hh : ∃ s, S s ∧ e s = e t := ⟨t, hS, rfl⟩
    have he' := he.injective (Classical.choose_spec hh).2
    have hmate : mate (e t) = n := by
      dsimp only [mate]
      rw [dite_eq_left hh, he', ht]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hmate.symm)
  · rw [dite_eq_right H]
    exact Finset.mem_insert_self _ _

/-- On the selected pair test the two labels agree precisely at
matched start ranks, once the initial diagonal rank is passed. -/
theorem matchedLabel_selected_iff {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 2 ≤ q) {S : ℕ → Prop} (hS : ∀ t, S t → ¬ S (q * t))
    {t : ℕ} (ht : 0 < t) :
    matchedLabel e q S (e t) = matchedLabel e q S (e (q * t)) ↔ S t := by
  constructor
  · intro H
    have hlt : t < q * t := by
      have H' := Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) ht
      simpa only [one_mul] using H'
    obtain ⟨j, hSj, h⟩ := matchedLabel_collision he (he hlt).ne H
    rcases h with h | h
    · exact he.injective h.1 ▸ hSj
    · have Hj : e j ≤ e (q * j) := he.monotone (by
        simpa only [one_mul] using Nat.mul_le_mul_right j (show 1 ≤ q by omega))
      rw [← h.1, ← h.2] at Hj
      exact (not_le_of_gt (he hlt) Hj).elim
  · intro H
    rw [matchedLabel_lower he q hS H, matchedLabel_upper he (by omega) H]

end

end Agafonov.Algthermo.Order
