module
public import Agafonov.Algthermo.FiniteWordSlicePositions
public import Agafonov.Algthermo.PushdownConditionalEntropy
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

/-! Causal slice weights, disjoint paid reads, and aggregate duration charges. -/

namespace Agafonov.Algthermo.Storage.FiniteWordPieces

open scoped BigOperators Classical

noncomputable section

def firstFairInputMass (G : PushdownGambler)
    (q : Fin G.states) (z : Fin G.symbols) : Word → ℝ
  | [] => 1
  | b :: v =>
      (1/2 : ℝ) * causalWagerMass (sliceHistoryWager G q z) [b] v

theorem causalWagerMass_product
    (B : Word → Wager) (history v : Word) :
    causalWagerMass B history v =
      ∏ r : Fin v.length,
        ((B (history ++ v.take r.val)).weight (v.get r) : ℝ) := by
  induction v generalizing history with
  | nil => simp [causalWagerMass]
  | cons a v ih =>
      rw [causalWagerMass, ih]
      let F : Fin (v.length+1) → ℝ := fun r =>
        ((B (history ++ (a :: v).take r.val)).weight ((a :: v).get r) : ℝ)
      change _ = ∏ r : Fin (v.length+1), F r
      refine Eq.trans ?_ (Fin.prod_univ_succ F).symm
      change ((B history).weight a : ℝ) *
        (∏ r : Fin v.length, ((B ((history ++ [a]) ++ v.take r.val)).weight
          (v.get r) : ℝ)) =
        ((B (history ++ [])).weight a : ℝ) *
          (∏ r : Fin v.length, ((B (history ++ (a :: v.take r.val))).weight
            (v.get r) : ℝ))
      rw [List.append_nil]
      apply congrArg (fun y : ℝ => ((B history).weight a : ℝ) * y)
      apply Finset.prod_congr rfl
      intro r _
      exact congrArg (fun h : Word => ((B h).weight (v.get r) : ℝ))
        (List.append_assoc history [a] (v.take r.val))

theorem firstFairInputMass_nonneg
    (G : PushdownGambler) (q : Fin G.states) (z : Fin G.symbols)
    (x : Word) :
    0 ≤ firstFairInputMass G q z x := by
  cases x with
  | nil => exact zero_le_one
  | cons b v =>
      exact mul_nonneg (by norm_num)
        (causalWagerMass_nonneg (sliceHistoryWager G q z) [b] v)

theorem firstFairInputMass_sum
    (G : PushdownGambler) (q : Fin G.states) (z : Fin G.symbols)
    (m : ℕ) :
    (∑ x : Fin m → Bit,
      firstFairInputMass G q z (List.ofFn x)) = 1 := by
  cases m with
  | zero => simp [firstFairInputMass]
  | succ m =>
      rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bit)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk,
        List.ofFn_cons, firstFairInputMass]
      change (∑ b : Bit, ∑ x : Fin m → Bit,
        (1/2 : ℝ) * causalWagerMass (sliceHistoryWager G q z) [b]
          (List.ofFn x)) = 1
      calc
        _ = ∑ _b : Bit, (1/2 : ℝ) := by
          apply Finset.sum_congr rfl
          intro b _
          calc
            _ = (1/2 : ℝ) * (∑ x : Fin m → Bit,
                causalWagerMass (sliceHistoryWager G q z) [b]
                  (List.ofFn x)) := by rw [Finset.mul_sum]
            _ = _ :=
              (congrArg (fun y : ℝ => (1/2 : ℝ)*y)
                (causalWagerMass_sum (sliceHistoryWager G q z) [b] m)).trans
                (mul_one _)
        _ = 1 := by norm_num

private theorem sliceWeight_paidRanks_endpoints
    (G : PushdownGambler) (w : Word) (k i j : ℕ)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    slicePaidRanks G w k i j =
      Finset.Ico (cursorAt G w (sliceBegin G w k i j)+1)
        (cursorAt G w (sliceEnd G w k i j)) := by
  unfold slicePaidRanks sliceBegin sliceEnd
  dsimp only
  cases ha : (slicePositions G w k i (j+1)).head? with
  | none => exact False.elim (hne (List.head?_eq_none_iff.mp ha))
  | some a =>
      cases hb : (slicePositions G w k i (j+1)).getLast? with
      | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp hb))
      | some b => rfl

theorem slice_tail_mass_cost
    (G : PushdownGambler) (w : Word) (k i j : ℕ)
    (hblock : (i+1)*k ≤ w.length)
    (hji : j < i)
    (hne : slicePositions G w k i (j+1) ≠ [])
    (hm : 0 < G.wordMass w) :
    let c := traceConfig G w (sliceBegin G w k i j)
    let x := sliceInput G w k i j
    let P := causalWagerMass (sliceHistoryWager G c.state c.top)
      (x.take 1) (x.drop 1)
    0 < P ∧ logBits (1/P) = sliceCost G w k i j := by
  let s := sliceBegin G w k i j
  let e := sliceEnd G w k i j
  let u := cursorAt G w s
  let v := cursorAt G w e
  let c := traceConfig G w s
  let x := sliceInput G w k i j
  let B := sliceHistoryWager G c.state c.top
  let f (r : ℕ) := pushdownReadWeight G w (u+1+r)
  change 0 < causalWagerMass B (x.take 1) (x.drop 1) ∧
    logBits (1/causalWagerMass B (x.take 1) (x.drop 1)) = sliceCost G w k i j
  have hd := defined_of_wordMass_pos G w hm
  have hg := positive_slice_geometry G w k i j hd hblock hji hne
  dsimp only at hg
  obtain ⟨_,_,_,_,_,_,_,_,hu,hv,hxlen,_⟩ := hg
  change u ≤ v at hu
  change v ≤ w.length at hv
  change x.length = v-u at hxlen
  have hlen : (x.drop 1).length = v-(u+1) := by
    rw [List.length_drop, hxlen]
    omega
  have hlt (r : Fin (x.drop 1).length) : 1+r.val < x.length := by
    have hdrop : (x.drop 1).length = x.length-1 := by
      simp only [List.length_drop]
    have hr : r.val < x.length-1 := lt_of_lt_of_le r.isLt hdrop.le
    omega
  have hidx (r : Fin (x.drop 1).length) : u+1+r.val < w.length := by
    have hr := hlt r
    omega
  have hfactor (r : Fin (x.drop 1).length) :
      ((B (x.take 1 ++ (x.drop 1).take r.val)).weight
        ((x.drop 1).get r) : ℝ) = f r.val := by
    have hhist : x.take 1 ++ (x.drop 1).take r.val = x.take (1+r.val) :=
      (List.take_add (l := x) (i := 1) (j := r.val)).symm
    have hwager : B (x.take (1+r.val)) =
        G.bet (pushdownReadConfig G w (u+1+r.val)).state
          (pushdownReadConfig G w (u+1+r.val)).top := by
      have h := slice_tail_wager_agrees G w k i j (1+r.val)
        hd hblock hji hne (by omega) (hlt r)
      dsimp only at h
      simpa only [Nat.add_assoc] using h
    have hletter : some ((x.drop 1).get r) = w[u+1+r.val]? := by
      calc
        _ = (x.drop 1)[r.val]? := (List.getElem?_eq_getElem r.isLt).symm
        _ = x[1+r.val]? := List.getElem?_drop
        _ = w[u+(1+r.val)]? := by
          change ((w.drop u).take (v-u))[1+r.val]? = w[u+(1+r.val)]?
          rw [List.getElem?_take_of_lt (by have := hlt r; omega),
            List.getElem?_drop]
        _ = _ := by rw [Nat.add_assoc]
    have hbit : (x.drop 1).get r = (w[u+1+r.val]?).getD 0 :=
      congrArg (fun o : Option Bit => o.getD 0) hletter
    change _ = ((G.bet (pushdownReadConfig G w (u+1+r.val)).state
      (pushdownReadConfig G w (u+1+r.val)).top).weight
      ((w[u+1+r.val]?).getD 0) : ℝ)
    rw [hhist, hwager, hbit]
  have hP : causalWagerMass B (x.take 1) (x.drop 1) =
      ∏ r : Fin (x.drop 1).length, f r.val := by
    rw [causalWagerMass_product]
    exact Finset.prod_congr rfl (fun r _ => hfactor r)
  have hp (r : Fin (x.drop 1).length) : 0 < f r.val :=
    pushdownReadWeight_pos G w hm (u+1+r.val) (hidx r)
  have hprod : 0 < ∏ r : Fin (x.drop 1).length, f r.val :=
    Finset.prod_pos fun r _ => hp r
  have hcost : sliceCost G w k i j =
      ∑ r : Fin (x.drop 1).length, logBits (1/f r.val) := by
    rw [sliceCost_eq_paidRanks_sum, sliceWeight_paidRanks_endpoints G w k i j hne,
      Finset.sum_Ico_eq_sum_range]
    change (∑ r ∈ Finset.range (v-(u+1)), readCost G w (u+1+r)) = _
    rw [← hlen]
    rw [← Fin.sum_univ_eq_sum_range
      (fun r : ℕ => readCost G w (u+1+r)) (x.drop 1).length]
    apply Finset.sum_congr rfl
    intro r _
    exact readCost_eq_weight G w hd (u+1+r.val) (hidx r)
  rw [hP, hcost]
  refine ⟨hprod, ?_⟩
  unfold logBits
  rw [Real.log_div one_ne_zero hprod.ne', Real.log_one, zero_sub,
    Real.log_prod (fun r _ => (hp r).ne'), ← Finset.sum_neg_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [Real.log_div one_ne_zero (hp r).ne', Real.log_one, zero_sub]

private theorem sliceWeight_positive_data
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ positiveSlices G w k N) :
    x.1 < N ∧ x.2 < x.1 ∧ slicePositions G w k x.1 (x.2+1) ≠ [] := by
  have h := Finset.mem_filter.mp hx
  exact ⟨Finset.mem_range.mp (Finset.mem_product.mp h.1).1, h.2⟩

private theorem sliceWeight_time_bounds
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hlen : w.length = N*k)
    (x : ℕ × ℕ) (hx : x ∈ positiveSlices G w k N) :
    snapshotClock G w (x.2*k) ≤ sliceBegin G w k x.1 x.2 ∧
      sliceEnd G w k x.1 x.2 ≤ snapshotClock G w ((x.2+1)*k) := by
  obtain ⟨hi,hji,hne⟩ := sliceWeight_positive_data G w k N x hx
  have hb : (x.1+1)*k ≤ w.length := by
    rw [hlen]
    exact Nat.mul_le_mul_right k (by omega)
  have h := positive_slice_geometry G w k x.1 x.2 hd hb hji hne
  dsimp only at h
  exact ⟨h.1,h.2.2.1⟩

private theorem sliceWeight_head_mem (l : List ℕ) (hne : l ≠ []) :
    l.head?.getD 0 ∈ l := by
  cases h : l.head? with
  | none => exact False.elim (hne (List.head?_eq_none_iff.mp h))
  | some a => exact List.mem_of_head? h

private theorem sliceWeight_last_mem (l : List ℕ) (hne : l ≠ []) :
    l.getLast?.getD 0 ∈ l := by
  cases h : l.getLast? with
  | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp h))
  | some a => exact List.mem_of_getLast? h

private theorem sliceWeight_same_owner_end
    (G : PushdownGambler) (w : Word) (k i i' j : ℕ)
    (hi : i < i')
    (ha : slicePositions G w k i (j+1) ≠ [])
    (hb : slicePositions G w k i' (j+1) ≠ []) :
    sliceEnd G w k i' j ≤ sliceBegin G w k i j+1 := by
  let a := (slicePositions G w k i (j+1)).head?.getD 0
  let b := (slicePositions G w k i' (j+1)).getLast?.getD 0
  have h := slice_positions_later_below G w k i i' (j+1) a b hi
    (sliceWeight_head_mem _ ha) (sliceWeight_last_mem _ hb)
  have hba : b ≤ a := h.1.le.trans h.2
  have ht : lastVisit G w k j b ≤ lastVisit G w k j a :=
    lastVisit_mono_height G w k j hba
  change min (lastVisit G w k j b+1) (snapshotClock G w ((j+1)*k)) ≤
    lastVisit G w k j a+1
  exact (min_le_left _ _).trans (Nat.add_le_add_right ht 1)

private theorem sliceWeight_cross_owner_end
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hlen : w.length = N*k)
    (x : ℕ × ℕ) (hx : x ∈ positiveSlices G w k N)
    (y : ℕ × ℕ) (hy : y ∈ positiveSlices G w k N)
    (h : x.2 < y.2) :
    sliceEnd G w k x.1 x.2 ≤ sliceBegin G w k y.1 y.2+1 := by
  obtain ⟨hi,hji,_⟩ := sliceWeight_positive_data G w k N y hy
  have hb : y.2*k ≤ w.length := by
    rw [hlen]
    exact Nat.mul_le_mul_right k (by omega)
  have hc := snapshotClock_mono_of_defined G w hd
    (Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)) hb
  have h1 := (sliceWeight_time_bounds G w k N hd hlen x hx).2
  have h2 := (sliceWeight_time_bounds G w k N hd hlen y hy).1
  exact (h1.trans (hc.trans h2)).trans (Nat.le_succ _)

theorem slice_spans_ordered
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hlen : w.length = N*k) :
    ∀ x ∈ positiveSlices G w k N,
      ∀ y ∈ positiveSlices G w k N, x ≠ y →
        sliceEnd G w k x.1 x.2 ≤
          sliceBegin G w k y.1 y.2+1 ∨
        sliceEnd G w k y.1 y.2 ≤
          sliceBegin G w k x.1 x.2+1 := by
  intro x hx y hy hxy
  by_cases h : x.2 = y.2
  · have hx' := sliceWeight_positive_data G w k N x hx
    have hy' := sliceWeight_positive_data G w k N y hy
    rcases x with ⟨i,j⟩
    rcases y with ⟨i',j'⟩
    change j = j' at h
    subst j'
    have hi : i ≠ i' := by
      intro he
      subst i'
      exact hxy rfl
    rcases lt_or_gt_of_ne hi with hi' | hi'
    · exact Or.inr (sliceWeight_same_owner_end G w k i i' j hi' hx'.2.2 hy'.2.2)
    · exact Or.inl (sliceWeight_same_owner_end G w k i' i j hi' hy'.2.2 hx'.2.2)
  · rcases lt_or_gt_of_ne h with hlt | hlt
    · exact Or.inl (sliceWeight_cross_owner_end G w k N hd hlen x hx y hy hlt)
    · exact Or.inr (sliceWeight_cross_owner_end G w k N hd hlen y hy x hx hlt)

theorem slice_interiors_disjoint
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hlen : w.length = N*k) :
    ∀ x ∈ positiveSlices G w k N,
      ∀ y ∈ positiveSlices G w k N, x ≠ y →
        Disjoint
          (Finset.Ioc (sliceBegin G w k x.1 x.2+1)
            (sliceEnd G w k x.1 x.2))
          (Finset.Ioc (sliceBegin G w k y.1 y.2+1)
            (sliceEnd G w k y.1 y.2)) := by
  intro x hx y hy hxy
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp ht
  obtain ⟨hl',hu'⟩ := Finset.mem_Ioc.mp ht'
  rcases slice_spans_ordered G w k N hd hlen x hx y hy hxy with h | h
  · exact (not_lt_of_ge (hu.trans h)) hl'
  · exact (not_lt_of_ge (hu'.trans h)) hl

-- Use slicePaidRanks, which agrees with the endpoint interval for each nonempty slice.
theorem slice_paidReads_disjoint
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hlen : w.length = N*k) :
    (∀ x ∈ positiveSlices G w k N,
      slicePaidRanks G w k x.1 x.2 ⊆ Finset.range w.length) ∧
    ∀ x ∈ positiveSlices G w k N,
      ∀ y ∈ positiveSlices G w k N, x ≠ y →
        Disjoint
          (slicePaidRanks G w k x.1 x.2)
          (slicePaidRanks G w k y.1 y.2) := by
  have hdata (x : ℕ × ℕ) (hx : x ∈ positiveSlices G w k N) :=
    sliceWeight_positive_data G w k N x hx
  have hEnd (x : ℕ × ℕ) (hx : x ∈ positiveSlices G w k N) :
      (x.2+1)*k ≤ w.length := by
    obtain ⟨hi,hji,_⟩ := hdata x hx
    rw [hlen]
    exact Nat.mul_le_mul_right k (by omega)
  have hsub (x : ℕ × ℕ) (hx : x ∈ positiveSlices G w k N) :
      slicePaidRanks G w k x.1 x.2 ⊆ Finset.Ico (x.2*k) ((x.2+1)*k) :=
    slicePaidRanks_subset_block G w k x.1 x.2 (hdata x hx).2.1 (hEnd x hx) hd
  constructor
  · intro x hx r hr
    exact Finset.mem_range.mpr
      ((Finset.mem_Ico.mp (hsub x hx hr)).2.trans_le (hEnd x hx))
  · intro x hx y hy hxy
    by_cases h : x.2 = y.2
    · rcases x with ⟨i,j⟩
      rcases y with ⟨i',j'⟩
      change j = j' at h
      subst j'
      have hi : i ≠ i' := by
        intro he
        subst i'
        exact hxy rfl
      rcases lt_or_gt_of_ne hi with hi' | hi'
      · exact slicePaidRanks_disjoint_same_owner G w k i i' j hi'
          (hEnd _ hx) hd
      · exact (slicePaidRanks_disjoint_same_owner G w k i' i j hi'
          (hEnd _ hy) hd).symm
    · have hdisj : Disjoint (Finset.Ico (x.2*k) ((x.2+1)*k))
          (Finset.Ico (y.2*k) ((y.2+1)*k)) := by
        apply Finset.disjoint_left.mpr
        intro r hr hr'
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
        obtain ⟨hl',hu'⟩ := Finset.mem_Ico.mp hr'
        rcases lt_or_gt_of_ne h with hlt | hlt
        · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
          exact (not_lt_of_ge (hmul.trans hl')) hu
        · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
          exact (not_lt_of_ge (hmul.trans hl)) hu'
      exact hdisj.mono (hsub x hx) (hsub y hy)

private theorem sliceWeight_filter_card (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun j => f j = true)).card =
      ((List.range n).filter f).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, List.range_succ,
        List.filter_append, List.length_append]
      have hn : n ∉ (Finset.range n).filter (fun j => f j = true) := by simp
      cases h : f n with
      | false => simp [h, ih]
      | true => simp [h, hn, ih]

theorem positiveSlices_card_le
    (G : PushdownGambler) (w : Word) (k N : ℕ) :
    (positiveSlices G w k N).card ≤ 2*N := by
  let R (i : ℕ) := (Finset.range (i+1)).filter
    (fun a => (!(slicePositions G w k i a).isEmpty) = true)
  let U := (Finset.range N).biUnion (fun i => (R i).image (fun a => (i,a)))
  let f (x : ℕ × ℕ) := (x.1,x.2+1)
  have hmaps : Set.MapsTo f (↑(positiveSlices G w k N) : Set (ℕ × ℕ))
      (↑U : Set (ℕ × ℕ)) := by
    intro x hx
    have h := sliceWeight_positive_data G w k N x hx
    change f x ∈ U
    apply Finset.mem_biUnion.mpr
    refine ⟨x.1, Finset.mem_range.mpr h.1, Finset.mem_image.mpr
      ⟨x.2+1, ?_, rfl⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by have := h.2.1; omega), ?_⟩
    cases he : slicePositions G w k x.1 (x.2+1) with
    | nil => exact False.elim (h.2.2 he)
    | cons a as => rfl
  have hinj : Set.InjOn f (↑(positiveSlices G w k N) : Set (ℕ × ℕ)) := by
    intro x _ y _ he
    change (x.1,x.2+1) = (y.1,y.2+1) at he
    have hfst := congrArg (fun p : ℕ × ℕ => p.1) he
    have hsnd := congrArg (fun p : ℕ × ℕ => p.2) he
    change x.1 = y.1 at hfst
    change x.2+1 = y.2+1 at hsnd
    exact Prod.ext hfst (Nat.add_right_cancel hsnd)
  calc
    _ ≤ U.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ ∑ i ∈ Finset.range N, ((R i).image (fun a => (i,a))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range N, (R i).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ i ∈ Finset.range N, ((List.range (i+1)).filter
          (fun a => !(slicePositions G w k i a).isEmpty)).length := by
      apply Finset.sum_congr rfl
      intro i _
      exact sliceWeight_filter_card
        (fun a => !(slicePositions G w k i a).isEmpty) (i+1)
    _ ≤ 2*N := slice_count_bound G w k N

theorem slice_duration_sum_le
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hlen : w.length = N*k) :
    (∑ x ∈ positiveSlices G w k N,
      sliceDuration G w k x.1 x.2) ≤
        snapshotClock G w w.length+2*N := by
  let S := positiveSlices G w k N
  let A (x : ℕ × ℕ) := Finset.Ioc (sliceBegin G w k x.1 x.2+1)
    (sliceEnd G w k x.1 x.2)
  have hdisj : Set.PairwiseDisjoint (↑S : Set (ℕ × ℕ)) A := by
    intro x hx y hy hxy
    exact slice_interiors_disjoint G w k N hd hlen x hx y hy hxy
  have hsub : S.biUnion A ⊆ Finset.Ioc 0 (snapshotClock G w w.length) := by
    intro t ht
    obtain ⟨x,hx,htx⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hi,hji,_⟩ := sliceWeight_positive_data G w k N x hx
    have hb : (x.2+1)*k ≤ w.length := by
      rw [hlen]
      exact Nat.mul_le_mul_right k (by omega)
    have hclock := snapshotClock_mono_of_defined G w hd hb le_rfl
    have he := (sliceWeight_time_bounds G w k N hd hlen x hx).2
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp htx
    exact Finset.mem_Ioc.mpr ⟨by omega, hu.trans (he.trans hclock)⟩
  have hsum : (∑ x ∈ S, (A x).card) ≤ snapshotClock G w w.length := by
    calc
      _ = (S.biUnion A).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.Ioc 0 (snapshotClock G w w.length)).card :=
        Finset.card_le_card hsub
      _ = _ := by simp
  calc
    _ ≤ ∑ x ∈ S, ((A x).card+1) := by
      apply Finset.sum_le_sum
      intro x _
      change sliceEnd G w k x.1 x.2 - sliceBegin G w k x.1 x.2 ≤
        (Finset.Ioc (sliceBegin G w k x.1 x.2+1)
          (sliceEnd G w k x.1 x.2)).card+1
      rw [Nat.card_Ioc]
      omega
    _ = (∑ x ∈ S, (A x).card) + S.card := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ _ := Nat.add_le_add hsum (positiveSlices_card_le G w k N)

-- The total wager bound pushCost_le_logMass is already proved.

-- Specialize logBits_sum_of_total_bound to the duration budget.
theorem interval_log_sum_bound
    {I : Type*} (S : Finset I) (length : I → ℕ)
    (c k N : ℕ)
    (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hcard : S.card ≤ 2*N)
    (htotal : (∑ i ∈ S, length i) ≤ c*(N*k+1)+2*N) :
    (∑ i ∈ S, logBits ((length i : ℝ)+1)) ≤
      (2*(N : ℝ)) * logBits (3+(c : ℝ)*(k : ℝ)) := by
  have hNK : 1 ≤ N*k := Nat.mul_pos (by omega) (by omega)
  have hbudget : c*(N*k+1)+2*N ≤ (2*N)*(2+c*k) := by
    calc
      _ ≤ c*(N*k+N*k)+2*N :=
        Nat.add_le_add_right (Nat.mul_le_mul_left c (by omega)) _
      _ = 2*N*(c*k)+2*N := by ring
      _ ≤ 2*N*(c*k)+2*N*2 := Nat.add_le_add_left (by omega) _
      _ = _ := by ring
  have hcast : (∑ i ∈ S, (length i : ℝ)) ≤
      ((2*N : ℕ) : ℝ)*((2+c*k : ℕ) : ℝ) := by
    exact_mod_cast htotal.trans hbudget
  have hA : (1 : ℝ) ≤ 3+(c : ℝ)*(k : ℝ) := by
    have h : 0 ≤ (c : ℝ)*(k : ℝ) := by positivity
    linarith
  have hlen' : (∑ i ∈ S, (length i : ℝ)) ≤
      ((2*N : ℕ) : ℝ)*(3+(c : ℝ)*(k : ℝ)-1) := by
    calc
      _ ≤ ((2*N : ℕ) : ℝ)*((2+c*k : ℕ) : ℝ) := hcast
      _ = _ := by push_cast; ring
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    logBits_sum_of_total_bound S length (2*N) (3+(c : ℝ)*(k : ℝ)) hcard hA hlen'

def intervalPrior (t : ℕ) : ℝ :=
  1/(((t : ℝ)+1)*((t : ℝ)+2))

private theorem sliceWeight_prior_split (t : ℕ) :
    intervalPrior t = 1/((t : ℝ)+1)-1/((t : ℝ)+2) := by
  have ha : (0 : ℝ) < (t : ℝ)+1 := by positivity
  have hb : (0 : ℝ) < (t : ℝ)+2 := by positivity
  unfold intervalPrior
  field_simp [ha.ne', hb.ne']
  ring

theorem intervalPrior_sum (T : ℕ) :
    (∑ t ∈ Finset.range (T+1), intervalPrior t) =
      1-1/((T : ℝ)+2) := by
  induction T with
  | zero => norm_num [intervalPrior]
  | succ T ih =>
      rw [Finset.sum_range_succ, ih, sliceWeight_prior_split]
      push_cast
      have h : (T : ℝ)+1+1 = (T : ℝ)+2 := by ring
      rw [h]
      ring

theorem intervalPrior_cost (t : ℕ) :
    0 < intervalPrior t ∧
      logBits (1/intervalPrior t) ≤
        2*logBits ((t : ℝ)+1)+1 := by
  have ha : (0 : ℝ) < (t : ℝ)+1 := by positivity
  have hb : (0 : ℝ) < (t : ℝ)+2 := by positivity
  have hbase : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨div_pos (by norm_num) (mul_pos ha hb), ?_⟩
  have hrecip : 1/intervalPrior t = ((t : ℝ)+1)*((t : ℝ)+2) := by
    simp [intervalPrior, one_div]
  have harg : (t : ℝ)+2 ≤ 2*((t : ℝ)+1) := by
    have h : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have hlog := Real.log_le_log hb harg
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne'] at hlog
  rw [hrecip]
  unfold logBits
  rw [Real.log_mul ha.ne' hb.ne']
  calc
    _ ≤ (Real.log ((t : ℝ)+1) +
        (Real.log 2 + Real.log ((t : ℝ)+1))) / Real.log 2 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hlog) hbase.le
    _ = _ := by
      field_simp [hbase.ne']
      ring

end
end Agafonov.Algthermo.Storage.FiniteWordPieces
