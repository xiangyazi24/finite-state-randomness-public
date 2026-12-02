import Agafonov.Algthermo.NormalOutput
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact selected-window decomposition

An increasing tuple with first offset zero and the specified mask
pattern enumerates the consecutive retained symbols, not just an
arbitrary subset of them. This identifies the unique contribution at
each short selected start.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- The admissible offsets and their exact intervening mask bits. -/
def shortOffsetMatch {k L : ℕ} (d : Fin (k+1) → Fin L)
    (a : Fin L → Bool) : Prop :=
  StrictMono d ∧ (d 0).val = 0 ∧ maskOffsetPattern d a

/-- A matched tuple starts at a retained physical position. -/
theorem shortOffsetMatch_start {e : ℕ → ℕ} {k L n : ℕ}
    (d : Fin (k+1) → Fin L)
    (h : shortOffsetMatch d (fun j => Kamae1973.rangeIndicator e (n+j.val))) :
    Kamae1973.rangeIndicator e n = true := by
  have hz : (0 : Fin (k+1)) ≤ Fin.last k := Fin.le_last _
  have hj : d 0 ≤ d (Fin.last k) := h.1.monotone hz
  have hm := (h.2.2 (d 0) hj).2 ⟨0,rfl⟩
  simpa only [h.2.1,Nat.add_zero] using hm

/-- At a retained start every matched offset is the corresponding
consecutive retained rank. The intervening-zero condition rules out
skipping any earlier retained position. -/
theorem shortOffsetMatch_rank {e : ℕ → ℕ} (he : StrictMono e)
    {t k L : ℕ} (d : Fin (k+1) → Fin L)
    (h : shortOffsetMatch d (fun j => Kamae1973.rangeIndicator e (e t+j.val))) :
    ∀ i : Fin (k+1), e t+(d i).val = e (t+i.val) := by
  have hnat : ∀ i : ℕ, ∀ hi : i < k+1,
      e t+(d ⟨i,hi⟩).val=e (t+i) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hz : (d (⟨0,hi⟩ : Fin (k+1))).val=0 := h.2.1
        simp only [hz,Nat.add_zero]
    | succ i ih =>
        intro hi
        let p : Fin (k+1) := ⟨i,by omega⟩
        let q : Fin (k+1) := ⟨i+1,hi⟩
        have hp : e t+(d p).val=e (t+i) := ih p.isLt
        have hpq : p<q := by
          change i < i + 1
          omega
        have hpqd : (d p).val<(d q).val := h.1 hpq
        have hq : d q≤d (Fin.last k) := h.1.monotone (Fin.le_last q)
        have hselected := (h.2.2 (d q) hq).2 ⟨q,rfl⟩
        obtain ⟨m,hm⟩ :=
          (Kamae1973.rangeIndicator_eq_true_iff e _).mp hselected
        have hlt : e (t+i)<e m := by omega
        have hmlt : t+i<m := (he.lt_iff_lt).mp hlt
        have hbound : e (t+(i+1))≤e t+(d q).val := by
          rw [← hm]
          exact he.monotone (by omega)
        have hbase : e t≤e (t+(i+1)) := he.monotone (by omega)
        let j : Fin L := ⟨e (t+(i+1))-e t,by
          have hqL := (d q).isLt
          omega⟩
        have hjq : j≤d q := by
          change e (t+(i+1))-e t≤(d q).val
          omega
        have hselectedJ : Kamae1973.rangeIndicator e (e t+j.val)=true := by
          apply (Kamae1973.rangeIndicator_eq_true_iff e _).mpr
          refine ⟨t+(i+1),?_⟩
          change e (t+(i+1))=e t+(e (t+(i+1))-e t)
          omega
        obtain ⟨v,hv⟩ := (h.2.2 j (hjq.trans hq)).1 hselectedJ
        have hprev : d p<d v := by
          rw [hv]
          change (d p).val<e (t+(i+1))-e t
          have H := he (show t+i<t+(i+1) by omega)
          omega
        have hnext : d v≤d q := by rw [hv]; exact hjq
        have hpi : p<v := (h.1.lt_iff_lt).mp hprev
        have hiv : v≤q := (h.1.le_iff_le).mp hnext
        have hveq : v=q := by
          apply Fin.ext
          change i < v.val at hpi
          change v.val ≤ i + 1 at hiv
          change v.val = i + 1
          omega
        rw [hveq] at hv
        change e t + (d q).val = e (t + (i + 1))
        have hjval : (d q).val = e (t + (i + 1)) - e t :=
          congrArg Fin.val hv
        calc
          e t + (d q).val = e t + (e (t + (i + 1)) - e t) :=
            congrArg (fun n : ℕ => e t + n) hjval
          _ = e (t + (i + 1)) := Nat.add_sub_of_le hbase
  rintro ⟨i, hi⟩
  exact hnat i hi

/-- Existence of a matched tuple forces the window to be short. -/
theorem shortOffsetMatch_short {e : ℕ → ℕ} (he : StrictMono e)
    {t k L : ℕ} (d : Fin (k+1) → Fin L)
    (h : shortOffsetMatch d (fun j => Kamae1973.rangeIndicator e (e t+j.val))) :
    e (t+k)<e t+L := by
  have hlast := shortOffsetMatch_rank he d h (Fin.last k)
  have hlt := (d (Fin.last k)).isLt
  change e t+(d (Fin.last k)).val=e (t+k) at hlast
  omega

/-- A matched tuple is exactly the canonical tuple of selected offsets. -/
theorem shortOffsetMatch_unique {e : ℕ → ℕ} (he : StrictMono e)
    {t k L : ℕ} (hs : e (t+k)<e t+L) (d : Fin (k+1) → Fin L)
    (h : shortOffsetMatch d (fun j => Kamae1973.rangeIndicator e (e t+j.val))) :
    d=selectedOffsets he t k L hs := by
  funext i
  apply Fin.ext
  have hr := shortOffsetMatch_rank he d h i
  change (d i).val=e (t+i.val)-e t
  omega

/-- A short window's canonical tuple satisfies the complete pattern. -/
theorem shortOffsetMatch_canonical {e : ℕ → ℕ} (he : StrictMono e)
    {t k L : ℕ} (hs : e (t+k)<e t+L) :
    shortOffsetMatch (selectedOffsets he t k L hs)
      (fun j => Kamae1973.rangeIndicator e (e t+j.val)) :=
  ⟨selectedOffsets_strictMono he t k L hs,
    selectedOffsets_zero he t k L hs,selectedOffsets_mask he t k L hs⟩

/-- A long selected start has fewer than k+1 retained cells in the
half-open length-L window. -/
theorem longSelectedStart_bad {e : ℕ → ℕ} (he : StrictMono e)
    (t k L : ℕ) (h : ¬e (t+k)<e t+L) :
    Kamae1973.IsBadStart (Kamae1973.rangeIndicator e) (k+1) L (e t) := by
  classical
  constructor
  · exact (Kamae1973.rangeIndicator_eq_true_iff e _).mpr ⟨t,rfl⟩
  · unfold Kamae1973.trueCountInWindow
    let S := (Finset.Ico (e t) (e t+L)).filter
      (fun j => Kamae1973.rangeIndicator e j=true)
    have hsub : S ⊆ (Finset.range k).image (fun i => e (t+i)) := by
      intro n hn
      obtain ⟨hwin,hmask⟩ := Finset.mem_filter.mp hn
      obtain ⟨m,hm⟩ := (Kamae1973.rangeIndicator_eq_true_iff e n).mp hmask
      obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hwin
      have htm : t≤m := by
        apply (he.le_iff_le).mp
        rw [hm]
        exact hlo
      have hmk : m<t+k := by
        apply (he.lt_iff_lt).mp
        rw [hm]
        exact hhi.trans_le (le_of_not_gt h)
      refine Finset.mem_image.mpr ⟨m-t,Finset.mem_range.mpr (by omega),?_⟩
      rw [Nat.add_sub_of_le htm]
      exact hm
    have hc : S.card≤k := (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_range k))
    change S.card<k+1
    omega

/-- The packing bound on physical bad starts transfers to the selected
rank axis with the exact cutoff e(M). -/
theorem longSelectedRank_card_le {e : ℕ → ℕ} (he : StrictMono e)
    (k L M : ℕ) (hL : 0<L) :
    ((Finset.range M).filter (fun t => ¬e (t+k)<e t+L)).card ≤
      k*(e M/L+1) := by
  classical
  let R := (Finset.range M).filter (fun t => ¬e (t+k)<e t+L)
  have hsub : R.image e ⊆
      Kamae1973.badStartSet (Kamae1973.rangeIndicator e) (k+1) L (e M) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨htM,hbad⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (he (Finset.mem_range.mp htM)),
        longSelectedStart_bad he t k L hbad⟩
  calc
    R.card = (R.image e).card := (Finset.card_image_of_injective R he.injective).symm
    _ ≤ (Kamae1973.badStartSet (Kamae1973.rangeIndicator e) (k+1) L (e M)).card := Finset.card_le_card hsub
    _ ≤ _ := by
      simpa only [Nat.add_sub_cancel] using
        Kamae1973.badStart_packing_bound (Kamae1973.rangeIndicator e) (k+1) L (e M) hL

/-- The centered contribution of a source word at a matched tuple,
with zero contribution when the match fails. -/
def selectedWindowTerm {b k L : ℕ} (z : ℕ → Bool) (x : ℕ → Fin b)
    (w : Fin (k+1) → Fin b) (d : Fin (k+1) → Fin L) (n : ℕ) : ℝ :=
  if shortOffsetMatch d (fun j => z (n+j.val))
  then centeredSourceWord w (fun i => x (n+(d i).val)) else 0

/-- A selected-rank contribution before discarding long windows. -/
def selectedRankTerm {b k : ℕ} (e : ℕ → ℕ) (x : ℕ → Fin b)
    (w : Fin (k+1) → Fin b) (t : ℕ) : ℝ :=
  centeredSourceWord w (fun i => x (e (t+i.val)))

/-- At a selected position exactly one summand survives if the window
is short; all summands vanish otherwise. -/
theorem selectedWindowSum_at_rank {e : ℕ → ℕ} (he : StrictMono e)
    {b k L : ℕ} (x : ℕ → Fin b) (w : Fin (k+1) → Fin b) (t : ℕ) :
    (∑ d : Fin (k+1) → Fin L,
        selectedWindowTerm (Kamae1973.rangeIndicator e) x w d (e t)) =
      if e (t+k)<e t+L then selectedRankTerm e x w t else 0 := by
  classical
  by_cases hs : e (t+k)<e t+L
  · rw [if_pos hs,Finset.sum_eq_single (selectedOffsets he t k L hs)]
    · unfold selectedWindowTerm
      rw [if_pos (shortOffsetMatch_canonical he hs)]
      unfold selectedRankTerm
      congr 1
      funext i
      exact congrArg x (shortOffsetMatch_rank he _ (shortOffsetMatch_canonical he hs) i)
    · intro d _ hd
      unfold selectedWindowTerm
      exact if_neg (fun hmatch => hd (shortOffsetMatch_unique he hs d hmatch))
    · simp
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro d _
    unfold selectedWindowTerm
    exact if_neg (fun hmatch => hs (shortOffsetMatch_short he d hmatch))

/-- The complete finite tuple sum below a physical cutoff is exactly
the centered rank sum with long starts discarded. -/
theorem selectedWindowSum_at_cutoff {e : ℕ → ℕ} (he : StrictMono e)
    {b k L : ℕ} (x : ℕ → Fin b) (w : Fin (k+1) → Fin b) (M : ℕ) :
    (∑ n ∈ Finset.range (e M), ∑ d : Fin (k+1) → Fin L,
        selectedWindowTerm (Kamae1973.rangeIndicator e) x w d n) =
      ∑ t ∈ Finset.range M,
        if e (t+k)<e t+L then selectedRankTerm e x w t else 0 := by
  classical
  let F (n : ℕ) : ℝ := ∑ d : Fin (k+1) → Fin L,
    selectedWindowTerm (Kamae1973.rangeIndicator e) x w d n
  have hz (n : ℕ) (hn : ¬Kamae1973.rangeIndicator e n=true) : F n=0 := by
    apply Finset.sum_eq_zero
    intro d _
    unfold selectedWindowTerm
    exact if_neg (fun hm => hn (shortOffsetMatch_start d hm))
  calc
    _ = ∑ n ∈ (Finset.range (e M)).filter
        (fun n => Kamae1973.rangeIndicator e n=true), F n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : Kamae1973.rangeIndicator e n=true
      · rw [if_pos hn]
      · rw [if_neg hn]
        exact hz n hn
    _ = ∑ t ∈ Finset.range M, F (e t) := by
      rw [selectedRange_filter he M]
      exact Finset.sum_image (fun _ _ _ _ h => he.injective h)
    _ = _ := Finset.sum_congr rfl (fun t _ => selectedWindowSum_at_rank he x w t)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.shortOffsetMatch_start
#print axioms Agafonov.Algthermo.shortOffsetMatch_rank
#print axioms Agafonov.Algthermo.shortOffsetMatch_short
#print axioms Agafonov.Algthermo.shortOffsetMatch_unique
#print axioms Agafonov.Algthermo.shortOffsetMatch_canonical
#print axioms Agafonov.Algthermo.longSelectedStart_bad
#print axioms Agafonov.Algthermo.longSelectedRank_card_le
#print axioms Agafonov.Algthermo.selectedWindowSum_at_rank
#print axioms Agafonov.Algthermo.selectedWindowSum_at_cutoff
