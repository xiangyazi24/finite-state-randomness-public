module
public import Agafonov.Algthermo.CompressorEntropySlices
@[expose] public section

/-! Coding the consumed segment by a list of slices, summing its
output and duration charges, and absorbing logarithmic overhead. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

def compressorOwnerDuration (G : PushdownGambler) (w : Word)
    (k i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => compressorSliceDuration G w k i j

def compressorOwnerCharge (C : Compressor) (w : Word)
    (k i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => ∑ r ∈ slicePaidRanks C.storageGambler w k i j,
      (C.readEmission w r).length

def compressorSegmentDescriptions (C : Compressor) (w : Word) (k : ℕ)
    (code : ℕ → ℕ → CompressorSliceDescription C) (i : ℕ) :
    List (CompressorSliceDescription C) :=
  (compressorSliceOwners C.storageGambler w k i).map (code i)

def compressorDescriptionsValid (C : Compressor) (w : Word) (k N : ℕ)
    (code : ℕ → ℕ → CompressorSliceDescription C) : Prop :=
  ∀ i < N, ∀ j ∈ compressorSliceOwners C.storageGambler w k i,
    compressorSliceMeaning C (code i j)
      (compressorSliceContent C.storageGambler w k i j) ∧
    (code i j).2.1 = compressorOwnerDuration C.storageGambler w k i j ∧
    (code i j).2.2.length ≤ C.emissionBound*k ∧
    (code i j).2.2.length ≤ compressorOwnerCharge C w k i j

private theorem compressorBounds_owner_mem (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hj : j ∈ compressorSliceOwners G w k i) :
    j ≤ i ∧ slicePositions G w k i j ≠ [] := by
  unfold compressorSliceOwners at hj
  obtain ⟨hr,hf⟩ := List.mem_filter.mp hj
  refine ⟨by have H := List.mem_range.mp hr; omega, ?_⟩
  intro h
  simp [h] at hf

private theorem compressorBounds_filtered_sum {R : Type} [AddCommMonoid R]
    (p : ℕ → Bool) (f : ℕ → R) (n : ℕ) :
    (((List.range n).filter p).map f).sum =
      ∑ j ∈ Finset.range n, if p j then f j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ,List.filter_append,List.map_append,List.sum_append,
        ih,Finset.sum_range_succ]
      cases h : p n <;> simp [h]

private theorem compressorBounds_positive_sum {R : Type} [AddCommMonoid R]
    (G : PushdownGambler) (w : Word) (k N : ℕ) (f : ℕ → ℕ → R)
    (hz : ∀ i, f i 0 = 0) :
    (∑ i ∈ Finset.range N, ((compressorSliceOwners G w k i).map (f i)).sum) =
      ∑ p ∈ compressorPositiveSlices G w k N, f p.1 (p.2+1) := by
  classical
  unfold compressorPositiveSlices
  rw [Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  have hiN := Finset.mem_range.mp hi
  have hflag (j : ℕ) :
      (!(slicePositions G w k i j).isEmpty) = true ↔
        slicePositions G w k i j ≠ [] := by
    cases slicePositions G w k i j <;> simp
  calc
    _ = ∑ j ∈ Finset.range i,
        if slicePositions G w k i (j+1) ≠ [] then f i (j+1) else 0 := by
      unfold compressorSliceOwners
      rw [compressorBounds_filtered_sum,Finset.sum_range_succ']
      simp only [hz,ite_self,add_zero,hflag]
    _ = ∑ j ∈ Finset.range i,
        if j < i ∧ slicePositions G w k i (j+1) ≠ [] then f i (j+1) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range.mp hj,true_and]
    _ = ∑ j ∈ Finset.range N,
        if j < i ∧ slicePositions G w k i (j+1) ≠ [] then f i (j+1) else 0 := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr hiN.le)
      intro j _ hj
      exact ite_eq_right (fun h => hj (Finset.mem_range.mpr h.1))

private theorem compressorBounds_map_collision {A B D E : Type}
    (l : List A) (r : List B) (f : A → D) (g : B → D)
    (u : A → E) (v : B → E)
    (he : l.map f = r.map g)
    (hc : ∀ a ∈ l, ∀ b ∈ r, f a = g b → u a = v b) :
    l.map u = r.map v := by
  induction l generalizing r with
  | nil =>
      cases r with
      | nil => rfl
      | cons b r => simp at he
  | cons a l ih =>
      cases r with
      | nil => simp at he
      | cons b r =>
          have H : f a = g b ∧ l.map f = r.map g := List.cons.inj he
          have ha := hc a (by simp) b (by simp) H.1
          have ht := ih r H.2 (fun x hx y hy hxy =>
            hc x (List.mem_cons.mpr (Or.inr hx))
              y (List.mem_cons.mpr (Or.inr hy)) hxy)
          simp only [List.map_cons,ha,ht]

private theorem compressorBounds_sum_score (js : List ℕ) (p q : ℕ → ℝ)
    (charge : ℕ → ℕ) (A : ℝ)
    (h : ∀ j ∈ js, p j ≤ (charge j : ℝ)+A+2*q j) :
    (js.map p).sum ≤ (js.length : ℝ)*A +
      ((js.map charge).sum : ℝ) + 2*(js.map q).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
      have hj := h j (by simp)
      have ht := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,Nat.cast_add]
      linarith only [hj,ht]

private theorem compressorBounds_log_nonneg (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ logBits x :=
  div_nonneg (Real.log_nonneg hx) (Real.log_nonneg (by norm_num))

private theorem compressorBounds_log_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    logBits x ≤ logBits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_nonneg (by norm_num))

private theorem compressorBounds_log_mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    logBits (x*y) = logBits x + logBits y := by
  simp only [logBits,Real.log_mul hx.ne' hy.ne',add_div]

theorem compressor_owner_description (C : Compressor) (w : Word)
    (k i j : ℕ) (hb : (i+1)*k ≤ w.length)
    (hj : j ∈ compressorSliceOwners C.storageGambler w k i) :
    ∃ d : CompressorSliceDescription C,
      compressorSliceMeaning C d (compressorSliceContent C.storageGambler w k i j) ∧
      d.2.1 = compressorOwnerDuration C.storageGambler w k i j ∧
      d.2.2.length ≤ C.emissionBound*k ∧
      d.2.2.length ≤ compressorOwnerCharge C w k i j := by
  classical
  have hd := C.storageGambler_defined w
  obtain ⟨hji,hne⟩ := compressorBounds_owner_mem C.storageGambler w k i j hj
  cases j with
  | zero =>
      obtain ⟨a,b,h⟩ := compressor_initial_slice C.storageGambler w k i hd hb
      exact ⟨(Sum.inl (a,b),0,[]),h,rfl,Nat.zero_le _,le_rfl⟩
  | succ j =>
      have hj' : j < i := by omega
      obtain ⟨d,hm,ht,ho⟩ :=
        compressor_positive_slice_description C w k i j hb hj' hne
      let G := C.storageGambler
      let a := compressorMiddleBegin G w k i j
      let b := compressorMiddleEnd G w k i j
      have hRank := compressor_slice_rank_bounds G w k i j hd hb hj' hne
      dsimp only at hRank
      obtain ⟨hu,_,hv,_⟩ := hRank
      have hMid := compressor_middle_rank_bounds G w k i j hd hb hj' hne
      dsimp only at hMid
      obtain ⟨ha,hab,hbv,_,_⟩ := hMid
      change cursorAt G w (compressorSliceBegin G w k i j) ≤ a at ha
      change a ≤ b at hab
      change b ≤ cursorAt G w (compressorSliceEnd G w k i j) at hbv
      have hlo : j*k ≤ a := hu.trans ha
      have hhi : b ≤ (j+1)*k := hbv.trans hv
      rw [Nat.add_mul,Nat.one_mul] at hhi
      have hlen : b-a ≤ k := by omega
      change d.2.2 = compressorRangeOutput C w a b at ho
      refine ⟨d,hm,ht,?_,?_⟩
      · rw [ho]
        calc
          _ ≤ (b-a)*C.emissionBound := compressor_rangeOutput_bound C w a b
          _ ≤ k*C.emissionBound := Nat.mul_le_mul_right _ hlen
          _ = C.emissionBound*k := Nat.mul_comm _ _
      · rw [ho,compressor_rangeOutput_length]
        change (∑ r ∈ Finset.Ico a b, (C.readEmission w r).length) ≤
          ∑ r ∈ slicePaidRanks G w k i j, (C.readEmission w r).length
        exact Finset.sum_le_sum_of_subset
          (compressor_slice_middle_paid G w k i j hd hb hj' hne)

theorem compressor_descriptions_exist (C : Compressor) (w : Word)
    (k N : ℕ) (hw : w.length = N*k) :
    ∃ code : ℕ → ℕ → CompressorSliceDescription C,
      compressorDescriptionsValid C w k N code := by
  classical
  have H (i j : ℕ) : ∃ d : CompressorSliceDescription C,
      i < N → j ∈ compressorSliceOwners C.storageGambler w k i →
      compressorSliceMeaning C d (compressorSliceContent C.storageGambler w k i j) ∧
      d.2.1 = compressorOwnerDuration C.storageGambler w k i j ∧
      d.2.2.length ≤ C.emissionBound*k ∧
      d.2.2.length ≤ compressorOwnerCharge C w k i j := by
    by_cases h : i < N ∧ j ∈ compressorSliceOwners C.storageGambler w k i
    · have hb : (i+1)*k ≤ w.length := by
        rw [hw]
        exact Nat.mul_le_mul_right k (by omega)
      obtain ⟨d,hd⟩ := compressor_owner_description C w k i j hb h.2
      exact ⟨d,fun _ _ => hd⟩
    · refine ⟨(Sum.inl (⟨0,by omega⟩,⟨0,by omega⟩),0,[]),?_⟩
      intro hi hj
      exact False.elim (h ⟨hi,hj⟩)
  exact ⟨fun i j => Classical.choose (H i j),
    fun i hi j hj => Classical.choose_spec (H i j) hi hj⟩

theorem compressor_segment_description_collision (C : Compressor)
    (hC : C.Lossless) (w : Word) (k N : ℕ) (hw : w.length = N*k)
    (code : ℕ → ℕ → CompressorSliceDescription C)
    (hc : compressorDescriptionsValid C w k N code)
    (i j : ℕ) (hi : i < N) (hj : j < N)
    (he : compressorSegmentDescriptions C w k code i =
      compressorSegmentDescriptions C w k code j) :
    consumedSegment C.storageGambler w k i =
      consumedSegment C.storageGambler w k j := by
  let G := C.storageGambler
  have hbi : (i+1)*k ≤ w.length := by
    rw [hw]
    exact Nat.mul_le_mul_right k (by omega)
  have hbj : (j+1)*k ≤ w.length := by
    rw [hw]
    exact Nat.mul_le_mul_right k (by omega)
  have H := compressorBounds_map_collision
    (compressorSliceOwners G w k i) (compressorSliceOwners G w k j)
    (code i) (code j) (compressorSliceContent G w k i)
    (compressorSliceContent G w k j) he (by
      intro a ha b hb hab
      have hm := (hc i hi a ha).1
      rw [hab] at hm
      exact compressor_slice_meaning_unique C hC _ _ _ hm (hc j hj b hb).1)
  rw [← compressor_slice_partition G w k i (C.storageGambler_defined w) hbi,
    ← compressor_slice_partition G w k j (C.storageGambler_defined w) hbj]
  exact congrArg List.flatten H

theorem compressor_segment_entropy_code_bound (C : Compressor)
    (hC : C.Lossless) (w : Word) (k N : ℕ) (hN : 1 ≤ N)
    (hw : w.length = N*k)
    (code : ℕ → ℕ → CompressorSliceDescription C)
    (hc : compressorDescriptionsValid C w k N code) :
    segmentEntropy C.storageGambler w k N ≤
      (∑ i ∈ Finset.range N, logBits
        (1 / compressorListWeight (compressorSliceWeight C k)
          (compressorSegmentDescriptions C w k code i))) / (N : ℝ) := by
  classical
  let S := Finset.range N
  let obs := consumedSegment C.storageGambler w k
  let desc := compressorSegmentDescriptions C w k code
  let p := compressorListWeight (compressorSliceWeight C k)
  have hS : S.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hpos (i : ℕ) (hi : i ∈ S) : 0 < p (desc i) := by
    apply (compressor_list_weight_score (compressorSliceWeight C k) (desc i) ?_).1
    intro d hd
    change d ∈ (compressorSliceOwners C.storageGambler w k i).map (code i) at hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    exact (compressor_slice_weight_score C k _ (hc i (Finset.mem_range.mp hi) j hj).2.2.1).1
  have H := compressor_empirical_code_bound S hS (S.image desc) obs desc p
    (fun i hi => Finset.mem_image_of_mem desc hi)
    (fun d _ => compressor_list_weight_nonneg _ (compressor_slice_weight_nonneg C k) d)
    (compressor_list_weight_sum _ (compressor_slice_weight_nonneg C k)
      (compressor_slice_weight_sum C k) (S.image desc))
    hpos (fun i hi j hj he => compressor_segment_description_collision C hC w k N hw
      code hc i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he)
  rw [segmentEntropy_eq_empiricalSurprisal]
  simpa only [S,obs,desc,p,Finset.card_range] using H

theorem compressor_owner_charge_sum (C : Compressor) (w : Word)
    (k N : ℕ) (hw : w.length = N*k) :
    (∑ i ∈ Finset.range N,
      ((compressorSliceOwners C.storageGambler w k i).map
        (compressorOwnerCharge C w k i)).sum) ≤ (C.output w).length := by
  classical
  let G := C.storageGambler
  let U := compressorPositiveSlices G w k N
  let A (p : ℕ × ℕ) := slicePaidRanks G w k p.1 p.2
  have hd := C.storageGambler_defined w
  have hmem (p : ℕ × ℕ) (hp : p ∈ U) : p.1 < N ∧ p.2 < p.1 := by
    change p ∈ ((Finset.range N).product (Finset.range N)).filter
      (fun ij => ij.2 < ij.1 ∧ slicePositions G w k ij.1 (ij.2+1) ≠ []) at hp
    obtain ⟨hprod,hij,_⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_range.mp (Finset.mem_product.mp hprod).1,hij⟩
  have hEnd (p : ℕ × ℕ) (hp : p ∈ U) : (p.2+1)*k ≤ w.length := by
    rw [hw]
    exact Nat.mul_le_mul_right k (by have := hmem p hp; omega)
  have hsub (p : ℕ × ℕ) (hp : p ∈ U) :
      A p ⊆ Finset.Ico (p.2*k) ((p.2+1)*k) :=
    slicePaidRanks_subset_block G w k p.1 p.2 (hmem p hp).2 (hEnd p hp) hd
  have hdisj : Set.PairwiseDisjoint (↑U : Set (ℕ × ℕ)) A := by
    rintro ⟨i,j⟩ hu ⟨i',j'⟩ hv huv
    have hu' : (i,j) ∈ U := hu
    have hv' : (i',j') ∈ U := hv
    by_cases hEq : j = j'
    · subst j'
      have hdiff : i ≠ i' := by
        intro he
        subst i'
        exact huv rfl
      rcases lt_or_gt_of_ne hdiff with hh | hh
      · exact slicePaidRanks_disjoint_same_owner G w k i i' j hh (hEnd _ hu') hd
      · exact (slicePaidRanks_disjoint_same_owner G w k i' i j hh (hEnd _ hv') hd).symm
    · have hdisj' : Disjoint (Finset.Ico (j*k) ((j+1)*k))
          (Finset.Ico (j'*k) ((j'+1)*k)) := by
        apply Finset.disjoint_left.mpr
        intro r hr hr'
        obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hr
        obtain ⟨hl',hh'⟩ := Finset.mem_Ico.mp hr'
        rcases lt_or_gt_of_ne hEq with h | h
        · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
          simp only [Nat.succ_eq_add_one] at hmul
          omega
        · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
          simp only [Nat.succ_eq_add_one] at hmul
          omega
      exact hdisj'.mono (hsub _ hu') (hsub _ hv')
  have huni : U.biUnion A ⊆ Finset.range w.length := by
    intro r hr
    obtain ⟨p,hp,hr'⟩ := Finset.mem_biUnion.mp hr
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp (hsub p hp hr')).2.trans_le (hEnd p hp))
  calc
    _ = ∑ p ∈ U, ∑ r ∈ A p, (C.readEmission w r).length :=
      compressorBounds_positive_sum G w k N (compressorOwnerCharge C w k) (fun _ => rfl)
    _ = ∑ r ∈ U.biUnion A, (C.readEmission w r).length :=
      (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ r ∈ Finset.range w.length, (C.readEmission w r).length :=
      Finset.sum_le_sum_of_subset huni
    _ = _ := (compressor_output_length_sum C w).symm

theorem compressor_owner_duration_log_sum (C : Compressor) (w : Word)
    (k N c : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) (hw : w.length = N*k)
    (hclock : snapshotClock C.storageGambler w w.length ≤ c*(w.length+1)) :
    (∑ i ∈ Finset.range N,
      ((compressorSliceOwners C.storageGambler w k i).map
        (fun j => logBits ((compressorOwnerDuration
          C.storageGambler w k i j : ℝ)+1))).sum) ≤
      (2*(N : ℝ))*logBits (3+(c : ℝ)*k) := by
  let G := C.storageGambler
  let U := compressorPositiveSlices G w k N
  let len (p : ℕ × ℕ) := compressorSliceDuration G w k p.1 p.2
  have hcard : U.card ≤ 2*N :=
    (compressor_positive_slice_count G w k N).trans (slice_count_bound G w k N)
  have htime : (∑ p ∈ U, len p) ≤ c*(N*k+1)+2*N := by
    have H := compressor_slice_duration_sum G w k N hw (C.storageGambler_defined w)
    change (∑ p ∈ U, len p) ≤ snapshotClock G w w.length + 2*N at H
    have hh : snapshotClock G w w.length ≤ c*(N*k+1) := by
      simpa only [← hw] using hclock
    exact H.trans (Nat.add_le_add_right hh _)
  calc
    _ = ∑ p ∈ U, logBits ((len p : ℝ)+1) :=
      compressorBounds_positive_sum G w k N
        (fun i j => logBits ((compressorOwnerDuration G w k i j : ℝ)+1))
        (fun i => by simp [compressorOwnerDuration,logBits])
    _ ≤ _ := interval_log_sum_bound U len c k N hN hk hcard htime

theorem compressor_segment_description_score (C : Compressor) (w : Word)
    (k N : ℕ) (code : ℕ → ℕ → CompressorSliceDescription C)
    (hc : compressorDescriptionsValid C w k N code) (i : ℕ) (hi : i < N) :
    let js := compressorSliceOwners C.storageGambler w k i
    let ds := compressorSegmentDescriptions C w k code i
    logBits (1 / compressorListWeight (compressorSliceWeight C k) ds) ≤
      1 + (js.length : ℝ) *
        (2 + logBits (compressorSliceTagCount C : ℝ) +
          logBits ((C.emissionBound*k : ℕ) + 1 : ℝ)) +
      ((js.map (compressorOwnerCharge C w k i)).sum : ℝ) +
      2 * (js.map (fun j => logBits
        ((compressorOwnerDuration C.storageGambler w k i j : ℝ)+1))).sum := by
  let js := compressorSliceOwners C.storageGambler w k i
  let ds := compressorSegmentDescriptions C w k code i
  let p (j : ℕ) := logBits (1 / compressorSliceWeight C k (code i j))
  let q (j : ℕ) := logBits ((compressorOwnerDuration C.storageGambler w k i j : ℝ)+1)
  let A := 1 + logBits (compressorSliceTagCount C : ℝ) +
    logBits ((C.emissionBound*k : ℕ)+1 : ℝ)
  have hpos (d : CompressorSliceDescription C) (hd : d ∈ ds) :
      0 < compressorSliceWeight C k d := by
    change d ∈ js.map (code i) at hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    exact (compressor_slice_weight_score C k _ (hc i hi j hj).2.2.1).1
  have H := (compressor_list_weight_score (compressorSliceWeight C k) ds hpos).2
  have hpoint (j : ℕ) (hj : j ∈ js) :
      p j ≤ (compressorOwnerCharge C w k i j : ℝ)+A+2*q j := by
    have hdata := hc i hi j hj
    have hs := (compressor_slice_weight_score C k (code i j) hdata.2.2.1).2
    rw [hdata.2.1] at hs
    have hcharge : ((code i j).2.2.length : ℝ) ≤
        (compressorOwnerCharge C w k i j : ℝ) := by
      exact_mod_cast hdata.2.2.2
    change p j ≤ ((code i j).2.2.length : ℝ) +
      logBits (compressorSliceTagCount C : ℝ) +
      logBits ((C.emissionBound*k : ℕ)+1 : ℝ) + 2*q j + 1 at hs
    dsimp only [A]
    linarith only [hs,hcharge]
  have hsum := compressorBounds_sum_score js p q (compressorOwnerCharge C w k i) A hpoint
  have hlen : ds.length = js.length := by
    change (js.map (code i)).length = js.length
    exact List.length_map (code i)
  have hmap : (ds.map fun d => logBits (1 / compressorSliceWeight C k d)).sum =
      (js.map p).sum := by
    change ((js.map (code i)).map fun d => logBits (1 / compressorSliceWeight C k d)).sum =
      (js.map p).sum
    rw [List.map_map]; rfl
  change logBits (1 / compressorListWeight (compressorSliceWeight C k) ds) ≤
      1 + (js.length : ℝ) *
        (2 + logBits (compressorSliceTagCount C : ℝ) +
          logBits ((C.emissionBound*k : ℕ) + 1 : ℝ)) +
      ((js.map (compressorOwnerCharge C w k i)).sum : ℝ) + 2 * (js.map q).sum
  rw [H,hlen,hmap]
  dsimp only [A] at hsum
  linarith only [hsum]

theorem compressor_segment_entropy_bound (C : Compressor) (hC : C.Lossless)
    (w : Word) (k N c : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hw : w.length = N*k)
    (hclock : snapshotClock C.storageGambler w w.length ≤ c*(w.length+1)) :
    segmentEntropy C.storageGambler w k N ≤
      ((C.output w).length : ℝ)/N + 5 +
      2 * logBits (compressorSliceTagCount C : ℝ) +
      2 * logBits ((C.emissionBound*k : ℕ) + 1 : ℝ) +
      4 * logBits (3+(c : ℝ)*k) := by
  let G := C.storageGambler
  let S := Finset.range N
  let js := compressorSliceOwners G w k
  let L := logBits ((C.emissionBound*k : ℕ)+1 : ℝ)
  let F := logBits (compressorSliceTagCount C : ℝ)
  let D := logBits (3+(c : ℝ)*k)
  let A := 2+F+L
  let charge (i : ℕ) := ((js i).map (compressorOwnerCharge C w k i)).sum
  let dur (i : ℕ) := ((js i).map (fun j =>
    logBits ((compressorOwnerDuration G w k i j : ℝ)+1))).sum
  obtain ⟨code,hcode⟩ := compressor_descriptions_exist C w k N hw
  let score (i : ℕ) := logBits (1 / compressorListWeight (compressorSliceWeight C k)
    (compressorSegmentDescriptions C w k code i))
  have hE := compressor_segment_entropy_code_bound C hC w k N hN hw code hcode
  change segmentEntropy G w k N ≤ (∑ i ∈ S, score i)/(N : ℝ) at hE
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcount : (∑ i ∈ S, (js i).length) ≤ 2*N := slice_count_bound G w k N
  have hcountR : (∑ i ∈ S, ((js i).length : ℝ)) ≤ 2*(N : ℝ) := by
    exact_mod_cast hcount
  have hcharge : (∑ i ∈ S, charge i) ≤ (C.output w).length :=
    compressor_owner_charge_sum C w k N hw
  have hchargeR : (∑ i ∈ S, (charge i : ℝ)) ≤ ((C.output w).length : ℝ) := by
    exact_mod_cast hcharge
  have hdur : (∑ i ∈ S, dur i) ≤ (2*(N : ℝ))*D :=
    compressor_owner_duration_log_sum C w k N c hk hN hw hclock
  have hF : 0 ≤ F := compressorBounds_log_nonneg _
    (by exact_mod_cast (show 1 ≤ compressorSliceTagCount C from compressor_slice_tag_count_pos C))
  have hL : 0 ≤ L := compressorBounds_log_nonneg _ (by
    have hn : (0 : ℝ) ≤ ((C.emissionBound*k : ℕ) : ℝ) := Nat.cast_nonneg _
    change (1 : ℝ) ≤ ((C.emissionBound*k : ℕ) : ℝ)+1
    linarith only [hn])
  have hA : 0 ≤ A := by dsimp only [A]; linarith
  have hpoint (i : ℕ) (hi : i ∈ S) :
      score i ≤ 1+((js i).length : ℝ)*A+(charge i : ℝ)+2*dur i :=
    compressor_segment_description_score C w k N code hcode i (Finset.mem_range.mp hi)
  have hs := Finset.sum_le_sum hpoint
  have hsum : (∑ i ∈ S, score i) ≤
      (N : ℝ) + (∑ i ∈ S, ((js i).length : ℝ))*A +
        (∑ i ∈ S, (charge i : ℝ)) + 2*(∑ i ∈ S, dur i) := by
    calc
      _ ≤ ∑ i ∈ S, (1+((js i).length : ℝ)*A+(charge i : ℝ)+2*dur i) := hs
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
          S,Finset.card_range,mul_one,← Finset.sum_mul,← Finset.mul_sum]
  have htotal : (∑ i ∈ S, score i) ≤
      (N : ℝ) + (2*(N : ℝ))*A + ((C.output w).length : ℝ) +
        2*((2*(N : ℝ))*D) := by
    have H := mul_le_mul_of_nonneg_right hcountR hA
    linarith only [hsum,H,hchargeR,hdur]
  apply hE.trans
  change (∑ i ∈ S, score i)/(N : ℝ) ≤
    ((C.output w).length : ℝ)/N + 5 + 2*F + 2*L + 4*D
  calc
    _ ≤ ((N : ℝ)+(2*(N : ℝ))*A+((C.output w).length : ℝ)+
        2*((2*(N : ℝ))*D))/(N : ℝ) :=
      div_le_div_of_nonneg_right htotal hNpos.le
    _ = _ := by
      dsimp only [A]
      field_simp [hNpos.ne']; ring

theorem compressor_entropy_overhead (C : Compressor) (c : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, 2 ≤ k →
      5 + 2 * logBits (C.states : ℝ) +
        2 * logBits (compressorSliceTagCount C : ℝ) +
        3 * logBits ((C.emissionBound*k : ℕ) + 1 : ℝ) +
        4 * logBits (3+(c : ℝ)*k) ≤ A * logBits (k : ℝ) := by
  let M := C.emissionBound
  let a := 5 + 2*logBits (C.states : ℝ) +
    2*logBits (compressorSliceTagCount C : ℝ) + 3*logBits ((M : ℝ)+1)
  have hstates : 1 ≤ C.states := Nat.succ_le_of_lt ((Nat.zero_le C.start.state.val).trans_lt C.start.state.isLt)
  have hq : 0 ≤ logBits (C.states : ℝ) :=
    compressorBounds_log_nonneg _ (by exact_mod_cast hstates)
  have htag : 0 ≤ logBits (compressorSliceTagCount C : ℝ) :=
    compressorBounds_log_nonneg _
      (by exact_mod_cast (show 1 ≤ compressorSliceTagCount C from compressor_slice_tag_count_pos C))
  have hm : 0 ≤ logBits ((M : ℝ)+1) := compressorBounds_log_nonneg _ (by
    have hn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith only [hn])
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  obtain ⟨hA,hall⟩ := logarithmic_overhead_absorb a 3 4 (c : ℝ)
    ha (by norm_num) (by norm_num) (Nat.cast_nonneg c)
  refine ⟨a+2*3+4*(1+logBits (3+(c : ℝ))),hA,?_⟩
  intro k hk
  have hprod : logBits ((C.emissionBound*k : ℕ)+1 : ℝ) ≤
      logBits ((M : ℝ)+1) + logBits ((k : ℝ)+1) := by
    have hle : ((C.emissionBound*k : ℕ) : ℝ)+1 ≤ ((M : ℝ)+1)*((k : ℝ)+1) := by
      push_cast
      change (M : ℝ)*(k : ℝ)+1 ≤ ((M : ℝ)+1)*((k : ℝ)+1)
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [hM,hk']
    calc
      _ ≤ logBits (((M : ℝ)+1)*((k : ℝ)+1)) :=
        compressorBounds_log_mono _ _ (by positivity) hle
      _ = _ := compressorBounds_log_mul _ _ (by positivity) (by positivity)
  have H := hall k hk
  dsimp only [a] at H
  linarith only [H,hprod]

theorem compressor_entropy_finite (C : Compressor) (hC : C.Lossless) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (k N : ℕ) (w : Word),
      2 ≤ k → 1 ≤ N → w.length = N*k →
      alignedEntropy w k N ≤ (2 : ℝ)/N * (C.output w).length +
        c * logBits k := by
  obtain ⟨t,ht⟩ := linearTime C.storageGambler
  obtain ⟨c,hc,hbound⟩ := compressor_entropy_overhead C t
  refine ⟨c,hc,?_⟩
  intro k N w hk hN hw
  have hclock := ht w (C.storageGambler_defined w)
  have hseg := compressor_segment_entropy_bound C hC w k N t (by omega) hN hw hclock
  have hblock := compressor_block_entropy_bound C hC w k N hN hw
  have hover := hbound k hk
  have hsum : ((C.output w).length : ℝ)/N + ((C.output w).length : ℝ)/N =
      (2 : ℝ)/N*(C.output w).length := by ring
  linarith only [hseg,hblock,hover,hsum]

end
end Agafonov.Algthermo.Storage
