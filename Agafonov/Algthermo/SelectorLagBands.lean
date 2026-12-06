module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section

/-! # Monotone tracking of a bounded sequence of delays

A local count estimate consisting of a linear term and a fixed error
bounds contacts with any monotone schedule, uniformly in the schedule.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

private theorem selectorBand_bounds (x y w : ℕ) (hw : 0 < w)
    (low : x ≤ y + w) (high : y ≤ x + w) :
    (2*w)*((x-w)/(2*w)) ≤ y ∧ y < (2*w)*((x-w)/(2*w)) + 4*w := by
  have hrem := Nat.div_add_mod (x-w) (2*w)
  have hlt := Nat.mod_lt (x-w) (show 0 < 2*w by omega)
  omega

private theorem selectorBand_interval (f : ℕ → ℕ) (hf : Monotone f) (N b : ℕ) :
    ∃ a L : ℕ, a+L ≤ N ∧
      (Finset.range N).filter (fun t => f t = b) = Finset.Ico a (a+L) := by
  classical
  let s := (Finset.range N).filter (fun t => f t = b)
  by_cases h : s.Nonempty
  · let a := s.min' h
    let u := s.max' h
    have ha := Finset.mem_filter.mp (s.min'_mem h)
    have hu := Finset.mem_filter.mp (s.max'_mem h)
    have hal : a ≤ u := s.min'_le _ (s.max'_mem h)
    have hul : u < N := Finset.mem_range.mp hu.1
    refine ⟨a, u+1-a, by omega, ?_⟩
    rw [show a+(u+1-a)=u+1 by omega]
    ext t
    constructor
    · intro ht
      have hlo := s.min'_le _ ht
      have hhi := s.le_max' _ ht
      exact Finset.mem_Ico.mpr ⟨hlo, by omega⟩
    · intro ht
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
      have h₁ : b ≤ f t := ha.2 ▸ hf hlo
      have h₂ : f t ≤ b := hu.2 ▸ hf (show t ≤ u by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_antisymm h₂ h₁⟩
  · exact ⟨0, 0, by simp, by simp [s, Finset.not_nonempty_iff_eq_empty.mp h]⟩

/-- Charges for all near matches of a monotone tracker. The per-interval
linear term is charged once in total; only the fixed error is multiplied
by the number of lag bands. A fixed eligibility predicate restricts the
rows, and the lag sequence itself need not be monotone. -/
theorem selectorLag_contacts_le (eligible : ℕ → Prop) [DecidablePred eligible]
    (lag g : ℕ → ℕ) (N w R : ℕ) (hw : 0 < w)
    (hg : Monotone g) (hlag : ∀ t < N, eligible t → lag t ≤ R) (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ a L z : ℕ, a+L ≤ N →
      (((Finset.Ico a (a+L)).filter (fun t => eligible t ∧ z ≤ lag t ∧ lag t < z+4*w)).card : ℝ)
        ≤ p * L + e) :
    (((Finset.range N).filter (fun t => eligible t ∧ lag t ≤ g t+w ∧ g t ≤ lag t+w)).card : ℝ)
      ≤ p * N + (↑(R/(2*w)+1) : ℝ) * e := by
  classical
  let H := (Finset.range N).filter (fun t => eligible t ∧ lag t ≤ g t+w ∧ g t ≤ lag t+w)
  let bucket := fun t => (g t - w)/(2*w)
  have hmono : Monotone bucket := by
    intro a b hab
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (hg hab) w)
  let B := H.image bucket
  have hbound : ∀ b ∈ B, b ≤ R/(2*w) := by
    intro b hb
    obtain ⟨t, ht, hb'⟩ := Finset.mem_image.mp hb
    have h := (Finset.mem_filter.mp ht).2
    have hs := (selectorBand_bounds (g t) (lag t) w hw h.2.2 h.2.1).1
    change 2*w*bucket t ≤ lag t at hs
    rw [hb'] at hs
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*w)).mpr
    rw [mul_comm]
    exact hs.trans (hlag t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1) h.1)
  have hB : B.card ≤ R/(2*w)+1 := by
    rw [← Finset.card_range (R/(2*w)+1)]
    apply Finset.card_le_card
    intro b hb
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound b hb))
  have intervals (b : ℕ) := selectorBand_interval bucket hmono N b
  let a (b : ℕ) := Classical.choose (intervals b)
  let L (b : ℕ) := Classical.choose (Classical.choose_spec (intervals b))
  have hN (b : ℕ) : a b + L b ≤ N := (Classical.choose_spec (Classical.choose_spec (intervals b))).1
  have hI (b : ℕ) : (Finset.range N).filter (fun t => bucket t = b) =
      Finset.Ico (a b) (a b + L b) := (Classical.choose_spec (Classical.choose_spec (intervals b))).2
  have localCount (b : ℕ) :
      ((H.filter (fun t => bucket t = b)).card : ℝ) ≤ p * L b + e := by
    have hsub : H.filter (fun t => bucket t = b) ⊆
        (Finset.Ico (a b) (a b + L b)).filter (fun t =>
          eligible t ∧ 2*w*b ≤ lag t ∧ lag t < 2*w*b+4*w) := by
      intro t ht
      obtain ⟨hHt, hbt⟩ := Finset.mem_filter.mp ht
      obtain ⟨hrt, hel, hlo, hhi⟩ := Finset.mem_filter.mp hHt
      have hti : t ∈ Finset.Ico (a b) (a b+L b) := by
        rw [← hI]
        exact Finset.mem_filter.mpr ⟨hrt, hbt⟩
      have hs := selectorBand_bounds (g t) (lag t) w hw hhi hlo
      change 2*w*bucket t ≤ lag t ∧ lag t < 2*w*bucket t+4*w at hs
      rw [hbt] at hs
      exact Finset.mem_filter.mpr ⟨hti, hel, hs⟩
    have hcard := Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans (hlocal _ _ _ (hN b))
  have lengthSum : (∑ b ∈ B, L b) ≤ N := by
    let U := (Finset.range N).filter (fun t => bucket t ∈ B)
    have hm : (U : Set ℕ).MapsTo bucket B := by
      intro t ht
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have hsum := Finset.card_eq_sum_card_fiberwise hm
    have hcard (b : ℕ) (hb : b ∈ B) :
        (U.filter (fun t => bucket t = b)).card = L b := by
      have hset : U.filter (fun t => bucket t = b) =
          (Finset.range N).filter (fun t => bucket t = b) := by
        ext t
        simp only [U, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hb⟩, h.2⟩⟩
      rw [hset, hI]
      simp
    rw [Finset.sum_congr rfl hcard] at hsum
    rw [← hsum, ← Finset.card_range N]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum : H.card = ∑ b ∈ B, (H.filter (fun t => bucket t = b)).card :=
    Finset.card_eq_sum_card_image bucket H
  change (H.card : ℝ) ≤ _
  calc
    (H.card : ℝ) = ∑ b ∈ B, ((H.filter (fun t => bucket t = b)).card : ℝ) := by
      exact_mod_cast hsum
    _ ≤ ∑ b ∈ B, (p * L b + e) := Finset.sum_le_sum (fun b _ => localCount b)
    _ = p * (↑(∑ b ∈ B, L b) : ℝ) + (B.card : ℝ) * e := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]
    _ ≤ p * N + (↑(R/(2*w)+1) : ℝ) * e := by
      exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lengthSum) hp)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) he)

/-- A block is charged if any trailer approaches the copied-source delay. -/
theorem selectorLag_anyContacts_le {h : ℕ} (eligible : ℕ → Prop) [DecidablePred eligible]
    (lag : ℕ → ℕ) (g : Fin h → ℕ → ℕ)
    (N w R : ℕ) (hw : 0 < w) (hg : ∀ i, Monotone (g i))
    (hlag : ∀ t < N, eligible t → lag t ≤ R) (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ a L z : ℕ, a+L ≤ N →
      (((Finset.Ico a (a+L)).filter (fun t => eligible t ∧ z ≤ lag t ∧ lag t < z+4*w)).card : ℝ)
        ≤ p * L + e) :
    (((Finset.range N).filter
      (fun t => eligible t ∧ ∃ i : Fin h, lag t ≤ g i t+w ∧ g i t ≤ lag t+w)).card : ℝ)
      ≤ (h : ℝ) * (p * N + (↑(R/(2*w)+1) : ℝ) * e) := by
  classical
  let hits (i : Fin h) := (Finset.range N).filter
    (fun t => eligible t ∧ lag t ≤ g i t+w ∧ g i t ≤ lag t+w)
  have hall : ((Finset.range N).filter
        (fun t => eligible t ∧ ∃ i : Fin h, lag t ≤ g i t+w ∧ g i t ≤ lag t+w)) =
      Finset.univ.biUnion hits := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hits]
    constructor
    · rintro ⟨ht, hel, i, hi⟩
      exact ⟨i, ht, hel, hi⟩
    · rintro ⟨i, ht, hel, hi⟩
      exact ⟨ht, hel, i, hi⟩
  rw [hall]
  calc
    ((Finset.univ.biUnion hits).card : ℝ) ≤ ∑ i : Fin h, ((hits i).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := hits))
    _ ≤ ∑ _i : Fin h, (p * (N : ℝ) + (↑(R/(2*w)+1) : ℝ) * e) :=
      Finset.sum_le_sum (fun i _ => selectorLag_contacts_le eligible lag (g i) N w R hw
        (hg i) hlag p e hp he hlocal)
    _ = _ := by simp [nsmul_eq_mul]

/-- Physical contact of two forward windows entails a contact in lag space.
The clocks start no later than the current leading boundary. -/
theorem selectorLag_contact_of_window_overlap (time tail source u v : ℕ)
    (htail : tail ≤ time) (hsource : source ≤ time)
    (hmeet : ∃ t, tail ≤ t ∧ t < tail + u ∧ source ≤ t ∧ t < source + v) :
    time-source ≤ time-tail + max u v ∧ time-tail ≤ time-source + max u v := by
  obtain ⟨t, ht, htu, hs, hsv⟩ := hmeet
  have hu := le_max_left u v
  have hv := le_max_right u v
  omega

end Agafonov.Algthermo
