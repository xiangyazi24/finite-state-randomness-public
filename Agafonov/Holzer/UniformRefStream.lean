module
public import Agafonov.Holzer.UniformRefSpec
@[expose] public section

/-!
# Correctness of the one-query stream of a position-independent machine

Holzer (2002), Theorem 8. Folding the stream instructions of one time step
stores the symbols under the heads, which by F are read at the positions of the
reference run, and then applies the unique enabled action. By induction on the
time the stream state is the control state of the padded actual run together
with a flag recording that the run is blocked.
-/

namespace Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

theorem decodeNat_mapCode (M : HolzerMachine Bool k q) (i : ℕ) :
    cwMapDecodeNat (refB k q) (mapCode M i) = liftMap (idxMap M i) := by
  unfold cwMapDecodeNat mapCode
  rw [dite_eq_left (cwMapEncode _).isLt]
  exact cwMapDecode_encode _

theorem instr_const (M : HolzerMachine Bool k q) (n τ p : ℕ)
    (hτ : τ < (refSpec M).depth n) (hp : posAt M n τ = p) (h : tagOf n p = 0) :
    cwStreamInstruction (refSpec M) n τ =
      .constMap (liftMap (idxMap M (4 * (τ % (k + 1)) + cat0Of n p))) := by
  subst hp
  unfold cwStreamInstruction
  rw [ite_eq_left hτ]
  simp [cwStreamDecodeDescriptor, refSpec, h, decodeNat_mapCode]

theorem instr_query (M : HolzerMachine Bool k q) (n τ p : ℕ)
    (hτ : τ < (refSpec M).depth n) (hp : posAt M n τ = p) (h : tagOf n p = 1)
    (ha : addrOf n p < n) :
    cwStreamInstruction (refSpec M) n τ =
      .queryMap ⟨addrOf n p, ha⟩ (liftMap (idxMap M (4 * (τ % (k + 1)) + cat0Of n p)))
        (liftMap (idxMap M (4 * (τ % (k + 1)) + cat1Of n p))) := by
  subst hp
  unfold cwStreamInstruction
  rw [ite_eq_left hτ]
  simp [cwStreamDecodeDescriptor, refSpec, h, ha, decodeNat_mapCode]

theorem idxMap_slot (M : HolzerMachine Bool k q) (j : Fin k) {c : ℕ} (hc : c < 4) :
    idxMap M (4 * j.val + c) = setSlot j (catSlot c) := by
  unfold idxMap
  have h : 4 * j.val + c < 4 * k := by have := j.isLt; omega
  rw [dite_eq_left h]
  have e1 : (4 * j.val + c) / 4 = j.val := by omega
  have e2 : (4 * j.val + c) % 4 = c := by omega
  have e3 : ∀ hh : (4 * j.val + c) / 4 < k, (⟨(4 * j.val + c) / 4, hh⟩ : Fin k) = j :=
    fun hh => Fin.ext e1
  simp only [e3, e2]

theorem idxMap_apply (M : HolzerMachine Bool k q) : idxMap M (4 * k) = applyMap M := by
  unfold idxMap
  rw [dite_eq_right (by omega), ite_eq_left rfl]

/-- The slot value read at position `p`. -/
def readSlot (n : ℕ) (w : List Bool) (p : ℕ) : Fin 4 :=
  if p = 0 then 0 else if n + 1 ≤ p then 3 else if w.getD (p - 1) false then 1 else 2

theorem getD_of_lt (w : List Bool) (m : ℕ) (h : m < w.length) : w.getD m false = w[m]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem apply_read (M : HolzerMachine Bool k q) (w : List Bool) (τ : ℕ)
    (hτ : τ < (refSpec M).depth w.length) (j : Fin k) (hj : τ % (k + 1) = j.val)
    (s : Fin (refB k q)) :
    cwStreamApply (HolzerBPInput w) (cwStreamInstruction (refSpec M) w.length τ) s =
      liftMap (setSlot j (readSlot w.length w (posAt M w.length τ))) s := by
  obtain ⟨p, hp⟩ : ∃ p, posAt M w.length τ = p := ⟨_, rfl⟩
  rw [hp]
  by_cases h0 : p = 0
  · have htag : tagOf w.length p = 0 := by simp [tagOf, zInd, h0]
    rw [instr_const M w.length τ p hτ hp htag]
    have hc : cat0Of w.length p = 0 := by simp [cat0Of, zInd, h0]
    show liftMap (idxMap M (4 * (τ % (k + 1)) + cat0Of w.length p)) s = _
    rw [hj, hc, idxMap_slot M j (c := 0) (by omega)]
    simp [readSlot, h0, catSlot]
  · by_cases hl : p < w.length + 1
    · have htag : tagOf w.length p = 1 := by simp [tagOf, zInd, lInd, h0, hl]
      have haddr' : addrOf w.length p = p - 1 := by simp [addrOf, htag]
      have ha : addrOf w.length p < w.length := by omega
      rw [instr_query M w.length τ p hτ hp htag ha]
      have hc0 : cat0Of w.length p = 2 := by simp [cat0Of, zInd, lInd, h0, hl]
      have hc1 : cat1Of w.length p = 3 := by simp [cat1Of, zInd, lInd, h0, hl]
      show (if HolzerBPInput w ⟨addrOf w.length p, ha⟩ = true then
          liftMap (idxMap M (4 * (τ % (k + 1)) + cat1Of w.length p)) s
        else liftMap (idxMap M (4 * (τ % (k + 1)) + cat0Of w.length p)) s) = _
      rw [hj, hc0, hc1, idxMap_slot M j (c := 2) (by omega),
        idxMap_slot M j (c := 3) (by omega)]
      have hx : HolzerBPInput w ⟨addrOf w.length p, ha⟩ = w.getD (p - 1) false := by
        rw [← haddr', getD_of_lt w _ ha]
        rfl
      rw [hx]
      have e : readSlot w.length w p = if w.getD (p - 1) false = true then 1 else 2 := by
        have hl' : ¬ w.length + 1 ≤ p := by omega
        unfold readSlot
        simp [h0, hl']
      rw [e]
      cases w.getD (p - 1) false <;> simp [catSlot]
    · have htag : tagOf w.length p = 0 := by simp [tagOf, zInd, lInd, h0, hl]
      rw [instr_const M w.length τ p hτ hp htag]
      have hc : cat0Of w.length p = 1 := by simp [cat0Of, zInd, lInd, h0, hl]
      show liftMap (idxMap M (4 * (τ % (k + 1)) + cat0Of w.length p)) s = _
      rw [hj, hc, idxMap_slot M j (by omega)]
      have hl' : w.length + 1 ≤ p := by omega
      simp [readSlot, h0, hl', catSlot]

theorem posAt_apply (M : HolzerMachine Bool k q) (n τ : ℕ) (hj : τ % (k + 1) = k) :
    posAt M n τ = 0 := by
  unfold posAt
  apply Finset.sum_eq_zero
  intro h _
  have : τ % (k + 1) ≠ h.val := by rw [hj]; exact Nat.ne_of_gt h.isLt
  rw [ite_eq_right this, Nat.zero_mul]

theorem apply_last (M : HolzerMachine Bool k q) (w : List Bool) (τ : ℕ)
    (hτ : τ < (refSpec M).depth w.length) (hj : τ % (k + 1) = k) (s : Fin (refB k q)) :
    cwStreamApply (HolzerBPInput w) (cwStreamInstruction (refSpec M) w.length τ) s =
      liftMap (applyMap M) s := by
  have hp := posAt_apply M w.length τ hj
  have htag : tagOf w.length 0 = 0 := by simp [tagOf, zInd]
  rw [instr_const M w.length τ 0 hτ hp htag]
  have hc : cat0Of w.length 0 = 0 := by simp [cat0Of, zInd]
  show liftMap (idxMap M (4 * (τ % (k + 1)) + cat0Of w.length 0)) s = _
  rw [hj, hc, Nat.add_zero, idxMap_apply]

theorem symm_liftMap (f : RefState k q → RefState k q) (s : Fin (refB k q)) :
    (refEquiv k q).symm (liftMap f s) = f ((refEquiv k q).symm s) := by
  simp [liftMap]

theorem posAt_real (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (hF : HolzerF (HolzerUniformExecution M)) (w : List Bool) (t : ℕ) (j : Fin k) :
    posAt M w.length ((k + 1) * t + j.val) = (refRun M w.length w t).2 j := by
  have e1 : ((k + 1) * t + j.val) % (k + 1) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt j.isLt)
  have e2 : ((k + 1) * t + j.val) / (k + 1) = t := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt j.isLt), Nat.zero_add]
  have hP : (refRun M w.length w t).2 =
      (refRun M w.length (List.replicate w.length false) t).2 := by
    have := ref_positions_eq M hdet hF (w := w) (v := List.replicate w.length false)
      (by simp) t
    simpa only [List.length_replicate] using this
  unfold posAt
  simp only [e1, e2]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, Nat.one_mul, curN_iterN, ← congrFun hP j]
  · intro h _ hne
    have : j.val ≠ h.val := fun e => hne (Fin.ext e).symm
    rw [ite_eq_right this, Nat.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem tau_lt {t D j : ℕ} (ht : t < D) (hj : j ≤ k) : (k + 1) * t + j < (k + 1) * D := by
  have h1 : (k + 1) * (t + 1) ≤ (k + 1) * D := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_succ] at h1
  omega

theorem reads_fold (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (hF : HolzerF (HolzerUniformExecution M)) (w : List Bool) (t : ℕ)
    (ht : t < q * (w.length + 2) ^ k) :
    ∀ j, j ≤ k → ∀ s : Fin (refB k q),
      (refEquiv k q).symm (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t) j s) =
        (((refEquiv k q).symm s).1, fun i => if i.val < j then
          readSlot w.length w ((refRun M w.length w t).2 i) else ((refEquiv k q).symm s).2 i) := by
  intro j
  induction j with
  | zero =>
      intro _ s
      simp [cwStreamFoldInterval]
  | succ j ih =>
      intro hj s
      have hjk : j < k := by omega
      have hτ : (k + 1) * t + j < (refSpec M).depth w.length := tau_lt ht (by omega)
      have hmod : ((k + 1) * t + j) % (k + 1) = (⟨j, hjk⟩ : Fin k).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hjk)
      let pre : Fin (refB k q) :=
        cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t) j s
      have hf : (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t)
          (j + 1) s : Fin (refB k q)) =
          cwStreamApply (HolzerBPInput w)
            (cwStreamInstruction (refSpec M) w.length ((k + 1) * t + j)) pre := rfl
      have hr := apply_read M w _ hτ ⟨j, hjk⟩ hmod pre
      refine (congrArg (refEquiv k q).symm (hf.trans hr)).trans ?_
      rw [symm_liftMap]
      have hi' : (refEquiv k q).symm pre =
          (((refEquiv k q).symm s).1, fun i => if i.val < j then
            readSlot w.length w ((refRun M w.length w t).2 i) else
              ((refEquiv k q).symm s).2 i) := ih (by omega) s
      rw [hi', posAt_real M hdet hF w t ⟨j, hjk⟩]
      unfold setSlot
      congr 1
      funext i
      by_cases hi : i = ⟨j, hjk⟩
      · subst hi
        simp
      · have hne : i.val ≠ j := fun e => hi (Fin.ext e)
        rw [Function.update_of_ne hi]
        by_cases hlt : i.val < j
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ i.val < j + 1 := by omega
          simp [hlt, this]

theorem slotView_readSlot (n : ℕ) (w : List Bool) (p : Fin k → ℕ) (hp : ∀ i, p i ≤ n + 1) :
    slotView (fun i => readSlot n w (p i)) = refView n w p := by
  funext i
  have hi := hp i
  by_cases h0 : p i = 0
  · simp [slotView, refView, readSlot, h0, symOfCode]
  · by_cases h1 : p i = n + 1
    · simp [slotView, refView, readSlot, h1, symOfCode]
    · have h2 : ¬ n + 1 ≤ p i := by omega
      have e : readSlot n w (p i) = if w.getD (p i - 1) false = true then 1 else 2 := by
        unfold readSlot
        simp [h0, h2]
      unfold slotView refView
      show symOfCode (readSlot n w (p i)).val = _
      rw [e]
      cases w.getD (p i - 1) false <;> simp [h0, h1, symOfCode]

theorem cycle_fold (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (hF : HolzerF (HolzerUniformExecution M)) (w : List Bool) (t : ℕ)
    (ht : t < q * (w.length + 2) ^ k) (s : Fin (refB k q)) :
    (refEquiv k q).symm (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t)
        (k + 1) s) =
      applyMap M (((refEquiv k q).symm s).1,
        fun i => readSlot w.length w ((refRun M w.length w t).2 i)) := by
  have hτ : (k + 1) * t + k < (refSpec M).depth w.length := tau_lt ht (le_refl k)
  have hmod : ((k + 1) * t + k) % (k + 1) = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_self k)
  let pre : Fin (refB k q) :=
    cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t) k s
  have hf : (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t)
      (k + 1) s : Fin (refB k q)) =
      cwStreamApply (HolzerBPInput w)
        (cwStreamInstruction (refSpec M) w.length ((k + 1) * t + k)) pre := rfl
  have hr := apply_last M w _ hτ hmod pre
  refine (congrArg (refEquiv k q).symm (hf.trans hr)).trans ?_
  rw [symm_liftMap]
  have hi : (refEquiv k q).symm pre =
      (((refEquiv k q).symm s).1, fun i => if i.val < k then
        readSlot w.length w ((refRun M w.length w t).2 i) else
          ((refEquiv k q).symm s).2 i) :=
    reads_fold M hdet hF w t ht k (le_refl k) s
  rw [hi]
  congr 2
  funext i
  simp [i.isLt]

/-- The stream state after `t` time steps (Holzer, Theorem 8). -/
theorem fold_invariant (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (hF : HolzerF (HolzerUniformExecution M)) (w : List Bool) :
    ∀ t, t ≤ q * (w.length + 2) ^ k →
      ∃ (sl : Fin k → Fin 4) (hb : Bool),
        (refEquiv k q).symm (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) 0
          ((k + 1) * t) (refSpec M).start) = (((refRun M w.length w t).1, hb), sl) ∧
        (hb = true ↔ ∃ s < t, RefBlocked M w.length w s) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨fun _ => 0, false, ?_, ?_⟩
      · simp [cwStreamFoldInterval, refSpec, refRun_zero, refInit]
      · simp
  | succ t ih =>
      intro ht
      obtain ⟨sl, hb, h1, h2⟩ := ih (by omega)
      have hlt : t < q * (w.length + 2) ^ k := by omega
      have hsplit : cwStreamFoldInterval (refSpec M) (HolzerBPInput w) 0 ((k + 1) * (t + 1))
          (refSpec M).start = cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t)
            (k + 1) (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) 0 ((k + 1) * t)
              (refSpec M).start) := by
        have := cwStreamFoldInterval_append (refSpec M) (HolzerBPInput w) 0 ((k + 1) * t) (k + 1)
          (refSpec M).start
        rw [Nat.zero_add] at this
        rw [Nat.mul_succ]
        exact this
      rw [hsplit]
      have hc : (refEquiv k q).symm
          (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) ((k + 1) * t) (k + 1)
            (cwStreamFoldInterval (refSpec M) (HolzerBPInput w) 0 ((k + 1) * t)
              (refSpec M).start)) =
            applyMap M (((refEquiv k q).symm (cwStreamFoldInterval (refSpec M)
              (HolzerBPInput w) 0 ((k + 1) * t) (refSpec M).start)).1,
              fun i => readSlot w.length w ((refRun M w.length w t).2 i)) :=
        cycle_fold M hdet hF w t hlt _
      rw [hc, h1]
      have hview := slotView_readSlot w.length w (refRun M w.length w t).2
        (refRun_pos_le M w.length w t)
      refine ⟨fun i => readSlot w.length w ((refRun M w.length w t).2 i), ?_⟩
      cases hact : act0 M (refRun M w.length w t).1
          (refView w.length w (refRun M w.length w t).2) with
      | none =>
          refine ⟨true, ?_, ?_⟩
          · simp only [applyMap, hview, hact]
            rw [refRun_succ]
            simp only [refStep, hact]
          · have hbl : RefBlocked M w.length w t := hact
            exact ⟨fun _ => ⟨t, Nat.lt_succ_self t, hbl⟩, fun _ => rfl⟩
      | some a =>
          refine ⟨hb, ?_, ?_⟩
          · simp only [applyMap, hview, hact]
            rw [refRun_succ]
            simp only [refStep, hact]
          · rw [h2]
            constructor
            · rintro ⟨s, hs, hbl⟩
              exact ⟨s, Nat.lt_succ_of_lt hs, hbl⟩
            · rintro ⟨s, hs, hbl⟩
              by_cases hst : s < t
              · exact ⟨s, hst, hbl⟩
              · have : s = t := by omega
                subst this
                unfold RefBlocked at hbl
                rw [hact] at hbl
                cases hbl

/-- The stream recognises the language of the machine (Holzer, Theorem 8). -/
theorem refSpec_correct (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (hF : HolzerF (HolzerUniformExecution M)) (w : List Bool) :
    w ∈ HolzerUniformLanguage M ↔ cwStreamAccepts (refSpec M) w := by
  show HolzerUniformAccepts M w ↔ _
  rw [accepts_iff_ref M hdet w]
  obtain ⟨sl, hb, h1, h2⟩ := fold_invariant M hdet hF w (q * (w.length + 2) ^ k) le_rfl
  unfold cwStreamAccepts
  have hdepth : (refSpec M).depth w.length = (k + 1) * (q * (w.length + 2) ^ k) := rfl
  rw [hdepth]
  have hmem : ∀ σ, σ ∈ (refSpec M).accepting ↔
      ((refEquiv k q).symm σ).1.2 = true ∧ ((refEquiv k q).symm σ).1.1 ∈ M.final := by
    intro σ
    let τ : Fin (refB k q) := σ
    have h : τ ∈ (Finset.univ.filter (fun u : Fin (refB k q) =>
        ((refEquiv k q).symm u).1.2 = true ∧ ((refEquiv k q).symm u).1.1 ∈ M.final)) ↔
        ((refEquiv k q).symm τ).1.2 = true ∧ ((refEquiv k q).symm τ).1.1 ∈ M.final := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  rw [hmem, h1]
  show _ ↔ hb = true ∧ _
  rw [h2]

/-- Full-trajectory deterministic data-independent multi-head languages are uniform streams
(Holzer, Theorem 8). -/
theorem holzerDiUnion_full_subset_cwStream : HolzerDiUnion .full ⊆ UniformCWStream := by
  rintro A ⟨k, _, _, _, _, q, M, hdet, _, hF, hL⟩
  subst hL
  exact ⟨refSpec M, refSpec_indexable M, fun w => refSpec_correct M (hdet rfl) hF w⟩

/-- Synchronized languages are full-trajectory languages. -/
theorem holzerDiUnion_synchronized_subset_full : HolzerDiUnion .synchronized ⊆ HolzerDiUnion .full := by
  rintro A ⟨k, hk, h1, h2, h3, q, M, hdet, hone, hU, hL⟩
  exact ⟨k, hk, h1, h2, h3, q, M, hdet, hone, HolzerU_implies_F hU, hL⟩

end

end Agafonov.Holzer
