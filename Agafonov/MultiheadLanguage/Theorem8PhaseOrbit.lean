module
public import Agafonov.MultiheadLanguage.Theorem8Phase
@[expose] public section

/-!
# The orbit of a comparison phase

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. The orbit of the checking machine through one comparison
phase: the exact control, the position of every head and the failure bit
after every microstep, and the resulting `PhaseClaim`.
-/

namespace Agafonov.MultiheadLanguage

/-- At elapsed microstep q the candidate has moved q times, the control
and active ordinary heads have moved q / S times, and the other heads
are at the endmarker. -/
private def phasePosition (K n : ℕ) (hK : 3 ≤ K) (p : Fin (K - 3))
    (q : ℕ) (h : Fin K) : ℕ :=
  if h = theorem8PhaseCandidateHead K hK p then theorem8Start n (p.val + 1) + q
  else if h = theorem8PhaseControlHead K hK p then
    theorem8Tail K n + q / theorem8PhaseSpeed K p
  else if p.val ≤ h.val ∧ h.val < K - 3 then
    phaseOrdBase n p.val h.val + q / theorem8PhaseSpeed K p
  else theorem8Length K n

private theorem phasePosition_candidate (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (q : ℕ) :
    phasePosition K n hK p q (theorem8PhaseCandidateHead K hK p) =
      theorem8Start n (p.val + 1) + q := by
  unfold phasePosition
  rw [ite_eq_left rfl]

private theorem phasePosition_control (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (q : ℕ) :
    phasePosition K n hK p q (theorem8PhaseControlHead K hK p) =
      theorem8Tail K n + q / theorem8PhaseSpeed K p := by
  have hne := (theorem8PhaseCandidate_ne_control K hK p).symm
  unfold phasePosition
  rw [ite_eq_right hne, ite_eq_left rfl]

private theorem phasePosition_ordinary (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (q : ℕ) (h : Fin K)
    (hc : h ≠ theorem8PhaseCandidateHead K hK p)
    (hd : h ≠ theorem8PhaseControlHead K hK p)
    (ha : p.val ≤ h.val ∧ h.val < K - 3) :
    phasePosition K n hK p q h =
      phaseOrdBase n p.val h.val + q / theorem8PhaseSpeed K p := by
  unfold phasePosition
  rw [ite_eq_right hc, ite_eq_right hd, ite_eq_left ha]

private theorem phasePosition_other (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (q : ℕ) (h : Fin K)
    (hc : h ≠ theorem8PhaseCandidateHead K hK p)
    (hd : h ≠ theorem8PhaseControlHead K hK p)
    (ha : ¬ (p.val ≤ h.val ∧ h.val < K - 3)) :
    phasePosition K n hK p q h = theorem8Length K n := by
  unfold phasePosition
  rw [ite_eq_right hc, ite_eq_right hd, ite_eq_right ha]

private theorem phasePosition_boundaries (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (h : Fin K) :
    phasePosition K n hK p 0 h = theorem8PhaseStart K n hK p.val h ∧
    phasePosition K n hK p (theorem8Block n * theorem8PhaseSpeed K p) h =
      theorem8PhaseStart K n hK (p.val + 1) h := by
  have hd := Nat.mul_div_cancel (theorem8Block n) (theorem8PhaseSpeed_pos K p)
  by_cases hc : h = theorem8PhaseCandidateHead K hK p
  · subst h
    have he := phaseStart_candidate_pair K n hK p
    constructor
    · rw [phasePosition_candidate, Nat.add_zero]
      exact (congrArg Prod.fst he).symm
    · rw [phasePosition_candidate, phaseCandidate_end]
      exact (congrArg Prod.snd he).symm
  · by_cases ht : h = theorem8PhaseControlHead K hK p
    · subst h
      have he := phaseStart_control_pair K n hK p
      constructor
      · rw [phasePosition_control, Nat.zero_div, Nat.add_zero]
        exact (congrArg Prod.fst he).symm
      · rw [phasePosition_control, hd, theorem8_tail_plus_block_identity]
        exact (congrArg Prod.snd he).symm
    · by_cases ha : p.val ≤ h.val ∧ h.val < K - 3
      · have he := phaseStart_ordinary_pair K n hK p h ha
        constructor
        · rw [phasePosition_ordinary K n hK p 0 h hc ht ha,
            Nat.zero_div, Nat.add_zero]
          exact (congrArg Prod.fst he).symm
        · rw [phasePosition_ordinary K n hK p _ h hc ht ha, hd]
          exact (congrArg Prod.snd he).symm
      · have he := phaseStart_inactive_pair K n hK p h hc ht ha
        constructor
        · rw [phasePosition_other K n hK p 0 h hc ht ha]
          exact (congrArg Prod.fst he).symm
        · rw [phasePosition_other K n hK p _ h hc ht ha]
          exact (congrArg Prod.snd he).symm

private theorem phasePosition_active_lt (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (q : ℕ)
    (hq : q < theorem8Block n * theorem8PhaseSpeed K p) (h : Fin K)
    (ha : h = theorem8PhaseCandidateHead K hK p ∨
      h = theorem8PhaseControlHead K hK p ∨ (p.val ≤ h.val ∧ h.val < K - 3)) :
    phasePosition K n hK p q h < theorem8Length K n := by
  have hdiv := (Nat.div_lt_iff_lt_mul (theorem8PhaseSpeed_pos K p)).2 hq
  have hsum := theorem8_tail_plus_block_identity K n
  by_cases hc : h = theorem8PhaseCandidateHead K hK p
  · subst h
    rw [phasePosition_candidate]
    have he := phaseCandidate_end K n p
    omega
  · by_cases ht : h = theorem8PhaseControlHead K hK p
    · subst h
      rw [phasePosition_control]
      omega
    · have ho := (ha.resolve_left hc).resolve_left ht
      rw [phasePosition_ordinary K n hK p q h hc ht ho]
      have he := phaseOrd_end_le K n p.val h.val ho.1 ho.2
      omega

/-! Microstep arithmetic and movement, including the endmarker guards. -/

private theorem phaseQuotRem_succ (q S : ℕ) (hS : 0 < S) :
    (q + 1) / S = q / S + (if q % S + 1 = S then 1 else 0) ∧
    (q + 1) % S = (if q % S + 1 = S then 0 else q % S + 1) := by
  have hdecomp := Nat.mod_add_div q S
  have hmod := Nat.mod_lt q hS
  by_cases hlast : q % S + 1 = S
  · simp only [ite_eq_left hlast]
    apply (Nat.div_mod_unique hS).2
    constructor
    · rw [Nat.mul_add, Nat.mul_one]
      omega
    · exact hS
  · simp only [ite_eq_right hlast, Nat.add_zero]
    apply (Nat.div_mod_unique hS).2
    exact ⟨by omega, by omega⟩

private def phaseMicroAt (K : ℕ) (p : Fin (K - 3)) (q : ℕ) :
    Fin (theorem8Period K) :=
  ⟨q % theorem8PhaseSpeed K p,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (theorem8PhaseSpeed_pos K p))
      (theorem8_phase_speed_le_period K p)⟩

private theorem phaseMicro_zero (K : ℕ) (p : Fin (K - 3)) :
    phaseMicroAt K p 0 = theorem8MicroZero K := by
  apply Fin.ext
  exact Nat.zero_mod _

private theorem phaseMicro_next (K : ℕ) (hK : 3 ≤ K) (p : Fin (K - 3))
    (q : ℕ) (ends : Fin K → Bool)
    (hend : ends (theorem8PhaseControlHead K hK p) = false) :
    theorem8NextControl K hK (.compare p (phaseMicroAt K p q)) ends =
      .compare p (phaseMicroAt K p (q + 1)) := by
  have hm : (phaseMicroAt K p q).val < theorem8PhaseSpeed K p :=
    Nat.mod_lt _ (theorem8PhaseSpeed_pos K p)
  have hrem := (phaseQuotRem_succ q (theorem8PhaseSpeed K p)
    (theorem8PhaseSpeed_pos K p)).2
  rw [theorem8NextControl_compare_micro K hK p (phaseMicroAt K p q) ends hend hm]
  by_cases hl : q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p
  · have hn : ¬ (phaseMicroAt K p q).val + 1 < theorem8PhaseSpeed K p := by
      change ¬ q % theorem8PhaseSpeed K p + 1 < theorem8PhaseSpeed K p
      omega
    rw [dite_eq_right hn]
    have he : theorem8MicroZero K = phaseMicroAt K p (q + 1) := by
      apply Fin.ext
      change 0 = (q + 1) % theorem8PhaseSpeed K p
      rw [ite_eq_left hl] at hrem
      exact hrem.symm
    rw [he]
  · have hlt : (phaseMicroAt K p q).val + 1 < theorem8PhaseSpeed K p := by
      change q % theorem8PhaseSpeed K p + 1 < theorem8PhaseSpeed K p
      have hm' := Nat.mod_lt q (theorem8PhaseSpeed_pos K p)
      omega
    rw [dite_eq_left hlt]
    have he : (⟨(phaseMicroAt K p q).val + 1,
        Nat.lt_of_lt_of_le hlt (theorem8_phase_speed_le_period K p)⟩ :
        Fin (theorem8Period K)) = phaseMicroAt K p (q + 1) := by
      apply Fin.ext
      change q % theorem8PhaseSpeed K p + 1 =
        (q + 1) % theorem8PhaseSpeed K p
      rw [ite_eq_right hl] at hrem
      exact hrem.symm
    rw [he]

private def phaseIncrement (K : ℕ) (hK : 3 ≤ K) (p : Fin (K - 3))
    (q : ℕ) (h : Fin K) : ℕ :=
  if h = theorem8PhaseCandidateHead K hK p then 1
  else if h = theorem8PhaseControlHead K hK p then
    if q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p then 1 else 0
  else if p.val ≤ h.val ∧ h.val < K - 3 then
    if q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p then 1 else 0
  else 0

private theorem phasePosition_succ (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (q : ℕ) (h : Fin K) :
    phasePosition K n hK p q h + phaseIncrement K hK p q h =
      phasePosition K n hK p (q + 1) h := by
  have hd := (phaseQuotRem_succ q (theorem8PhaseSpeed K p)
    (theorem8PhaseSpeed_pos K p)).1
  by_cases hc : h = theorem8PhaseCandidateHead K hK p
  · simp only [phasePosition, phaseIncrement, ite_eq_left hc]
    omega
  · by_cases ht : h = theorem8PhaseControlHead K hK p
    · simp only [phasePosition, phaseIncrement, ite_eq_right hc, ite_eq_left ht, hd,
        Nat.add_assoc]
    · by_cases ha : p.val ≤ h.val ∧ h.val < K - 3
      · simp only [phasePosition, phaseIncrement, ite_eq_right hc, ite_eq_right ht, ite_eq_left ha,
          hd, Nat.add_assoc]
      · simp only [phasePosition, phaseIncrement, ite_eq_right hc, ite_eq_right ht, ite_eq_right ha,
          Nat.add_zero]

private theorem phaseMove_nat (K : ℕ) (hK : 3 ≤ K) (p : Fin (K - 3))
    (q : ℕ) (ends : Fin K → Bool)
    (hend : ∀ h, (h = theorem8PhaseCandidateHead K hK p ∨
      h = theorem8PhaseControlHead K hK p ∨ (p.val ≤ h.val ∧ h.val < K - 3)) →
        ends h = false)
    (h : Fin K) :
    (theorem8Moves K hK (.compare p (phaseMicroAt K p q)) ends h).toNat =
      phaseIncrement K hK p q h := by
  have hcontrol := hend (theorem8PhaseControlHead K hK p) (Or.inr (Or.inl rfl))
  have hm : (phaseMicroAt K p q).val < theorem8PhaseSpeed K p :=
    Nat.mod_lt _ (theorem8PhaseSpeed_pos K p)
  by_cases hc : h = theorem8PhaseCandidateHead K hK p
  · subst h
    have hcan := hend (theorem8PhaseCandidateHead K hK p) (Or.inl rfl)
    have hmove := theorem8CompareCandidate_moves K hK p (phaseMicroAt K p q)
      ends hcontrol hcan hm
    calc
      _ = 1 := congrArg Bool.toNat hmove
      _ = _ := by simp [phaseIncrement]
  · by_cases ht : h = theorem8PhaseControlHead K hK p
    · subst h
      by_cases hl : q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p
      · have hl' : (phaseMicroAt K p q).val + 1 = theorem8PhaseSpeed K p := hl
        have hmove := theorem8CompareControl_moves K hK p (phaseMicroAt K p q)
          ends hcontrol hc hl'
        calc
          _ = 1 := congrArg Bool.toNat hmove
          _ = _ := by simp [phaseIncrement, hc, hl]
      · have hl' : (phaseMicroAt K p q).val + 1 ≠ theorem8PhaseSpeed K p := hl
        have hmove := theorem8CompareControl_stays K hK p (phaseMicroAt K p q)
          ends hcontrol hc hm hl'
        calc
          _ = 0 := congrArg Bool.toNat hmove
          _ = _ := by simp [phaseIncrement, hc, hl]
    · by_cases ha : p.val ≤ h.val ∧ h.val < K - 3
      · let i : Fin (K - 3) := ⟨h.val, ha.2⟩
        have he : theorem8OrdinaryHead K hK i = h := Fin.ext rfl
        have hpi : p.val ≤ i.val := ha.1
        have hord : ends (theorem8OrdinaryHead K hK i) = false := by
          rw [he]
          exact hend h (Or.inr (Or.inr ha))
        by_cases hl : q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p
        · have hl' : (phaseMicroAt K p q).val + 1 = theorem8PhaseSpeed K p := hl
          have hmove := theorem8CompareOrdinary_moves K hK p i (phaseMicroAt K p q)
            ends hcontrol hord hm hl' hpi
          rw [he] at hmove
          calc
            _ = 1 := congrArg Bool.toNat hmove
            _ = _ := by simp [phaseIncrement, hc, ht, ha, hl]
        · have hl' : (phaseMicroAt K p q).val + 1 ≠ theorem8PhaseSpeed K p := hl
          have hmove := theorem8CompareOrdinary_stays K hK p i (phaseMicroAt K p q)
            ends hcontrol hord hm hl' hpi
          rw [he] at hmove
          calc
            _ = 0 := congrArg Bool.toNat hmove
            _ = _ := by simp [phaseIncrement, hc, ht, ha, hl]
      · have hmove :
            theorem8Moves K hK (.compare p (phaseMicroAt K p q)) ends h = false := by
          by_cases hl : (phaseMicroAt K p q).val + 1 = theorem8PhaseSpeed K p
          · by_cases hs : h.val < K - 3
            · have hn : ¬ p.val ≤ h.val := fun hp => ha ⟨hp, hs⟩
              simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
                theorem8CompareRawMoves, hcontrol, hm, hc, hl, ht, hs, hn]
            · simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
                theorem8CompareRawMoves, hcontrol, hm, hc, hl, ht, hs]
          · simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
              theorem8CompareRawMoves, hcontrol, hm, hc, hl]
        calc
          _ = 0 := congrArg Bool.toNat hmove
          _ = _ := by simp [phaseIncrement, hc, ht, ha]

private theorem phase_end_false {K : ℕ} (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) (h : Fin K)
    (hlt : c.pos h < w.length) :
    endPattern (observe false w c) h = false := by
  simp [endPattern, observe, hlt]

private theorem phase_end_true {K : ℕ} (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) (h : Fin K)
    (he : c.pos h = w.length) :
    endPattern (observe false w c) h = true := by
  have hn : w[c.pos h]? = none := List.getElem?_eq_none (by omega)
  simp [endPattern, observe, hn]

private theorem phaseRun_pos_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (h : Fin K) :
    (ckRun K hK w (t + 1)).pos h =
      (ckRun K hK w t).pos h +
        (theorem8Moves K hK (ckCtl K hK w t)
          (endPattern (observe false w (ckRun K hK w t))) h).toNat := by
  calc
    _ = (ckNext K hK w (ckRun K hK w t)).pos h :=
      congrArg (fun c : Config K (theorem8StateCount K) => c.pos h)
        (ckRun_succ K hK w t)
    _ = _ := ckNext_pos_eq K hK w (ckRun K hK w t) h

/-! Prefixes of the two classes of comparisons. -/

private def phaseScaledCell (K n : ℕ) (w : List (SigmaK K))
    (p : Fin (K - 3)) (q : ℕ) : Prop :=
  trackAt w (theorem8Start n (p.val + 1) + q) (midCount K + p.val + 2) =
    trackAt w (theorem8Tail K n + q / theorem8PhaseSpeed K p)
      (midCount K + p.val + 2)

private def phaseOrdCell (K n : ℕ) (w : List (SigmaK K))
    (p i : Fin (K - 3)) (u : ℕ) : Prop :=
  trackAt w (phaseOrdBase n p.val i.val + u)
      (p.val + 2 + theorem8Triangular (i.val + 1)) =
    trackAt w (theorem8Tail K n + u)
      (p.val + 2 + theorem8Triangular (i.val + 1))

private def phasePrefix (K n : ℕ) (w : List (SigmaK K))
    (p : Fin (K - 3)) (q : ℕ) : Prop :=
  (∀ j, j < q → phaseScaledCell K n w p j) ∧
  (∀ i : Fin (K - 3), p.val ≤ i.val → ∀ u,
    u < q / theorem8PhaseSpeed K p → phaseOrdCell K n w p i u)

private theorem phasePrefix_zero (K n : ℕ) (w : List (SigmaK K))
    (p : Fin (K - 3)) : phasePrefix K n w p 0 := by
  unfold phasePrefix
  rw [Nat.zero_div]
  constructor
  · intro j hj
    omega
  · intro i _hi u hu
    omega

private theorem phasePrefix_succ (K n : ℕ) (w : List (SigmaK K))
    (p : Fin (K - 3)) (q : ℕ) :
    phasePrefix K n w p (q + 1) ↔
      phasePrefix K n w p q ∧ phaseScaledCell K n w p q ∧
      (q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p →
        ∀ i : Fin (K - 3), p.val ≤ i.val →
          phaseOrdCell K n w p i (q / theorem8PhaseSpeed K p)) := by
  have hd := (phaseQuotRem_succ q (theorem8PhaseSpeed K p)
    (theorem8PhaseSpeed_pos K p)).1
  unfold phasePrefix
  by_cases hl : q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p
  · rw [ite_eq_left hl] at hd
    rw [hd]
    constructor
    · rintro ⟨hs, ho⟩
      refine ⟨⟨fun j hj => hs j (by omega),
        fun i hi u hu => ho i hi u (by omega)⟩, hs q (Nat.lt_succ_self q), ?_⟩
      intro _ i hi
      exact ho i hi _ (Nat.lt_succ_self _)
    · rintro ⟨⟨hs, ho⟩, hnew, hlast⟩
      constructor
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
        · exact hs j hj'
        · rw [hj']
          exact hnew
      · intro i hi u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | hu'
        · exact ho i hi u hu'
        · rw [hu']
          exact hlast hl i hi
  · rw [ite_eq_right hl, Nat.add_zero] at hd
    rw [hd]
    constructor
    · rintro ⟨hs, ho⟩
      exact ⟨⟨fun j hj => hs j (by omega), ho⟩, hs q (Nat.lt_succ_self q),
        fun hh => False.elim (hl hh)⟩
    · rintro ⟨⟨hs, ho⟩, hnew, _hlast⟩
      refine ⟨?_, ho⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · exact hs j hj'
      · rw [hj']
        exact hnew

private theorem phasePrefix_full (K n : ℕ) (w : List (SigmaK K))
    (p : Fin (K - 3)) :
    phasePrefix K n w p (theorem8Block n * theorem8PhaseSpeed K p) ↔
      theorem8PhaseEq K n w p.val := by
  unfold phasePrefix theorem8PhaseEq
  rw [Nat.mul_div_cancel (theorem8Block n) (theorem8PhaseSpeed_pos K p)]
  constructor
  · rintro ⟨hs, ho⟩
    refine ⟨hs, ?_⟩
    intro i hpi hi u hu
    let j : Fin (K - 3) := ⟨i, by omega⟩
    exact ho j hpi u hu
  · rintro ⟨hs, ho⟩
    refine ⟨hs, ?_⟩
    intro i hi u hu
    have hib : i.val < K - 3 := i.isLt
    exact ho i.val hi (by omega) u hu

private theorem phaseScaled_good (K n : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (p : Fin (K - 3)) (q : ℕ)
    (c : Config K (theorem8StateCount K))
    (hpos : ∀ h, c.pos h = phasePosition K n hK p q h) :
    theorem8Mismatch (observe false w c) (theorem8PhaseCandidateHead K hK p)
      (theorem8PhaseControlHead K hK p) (midCount K + p.val + 2)
      (midCount K + p.val + 2) = false ↔ phaseScaledCell K n w p q := by
  rw [theorem8Mismatch_observe, hpos (theorem8PhaseCandidateHead K hK p),
    hpos (theorem8PhaseControlHead K hK p), phasePosition_candidate,
    phasePosition_control]
  unfold phaseScaledCell
  constructor
  · intro hb
    by_contra hn
    exact (of_decide_eq_false hb) hn
  · intro he
    exact decide_eq_false (fun hn => hn he)

private theorem phaseOrdCell_good (K n : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (p i : Fin (K - 3)) (q : ℕ)
    (c : Config K (theorem8StateCount K))
    (hpos : ∀ h, c.pos h = phasePosition K n hK p q h)
    (hpi : p.val ≤ i.val) :
    theorem8Mismatch (observe false w c) (theorem8OrdinaryHead K hK i)
      (theorem8PhaseControlHead K hK p)
      (p.val + 2 + (i.val + 1) * i.val / 2)
      (p.val + 2 + (i.val + 1) * i.val / 2) = false ↔
        phaseOrdCell K n w p i (q / theorem8PhaseSpeed K p) := by
  have hc := theorem8OrdinaryHead_ne_candidate K hK p i hpi
  have ht := theorem8OrdinaryHead_ne_control K hK p i hpi
  have ha : p.val ≤ (theorem8OrdinaryHead K hK i).val ∧
      (theorem8OrdinaryHead K hK i).val < K - 3 := ⟨hpi, i.isLt⟩
  rw [theorem8Mismatch_observe, hpos (theorem8OrdinaryHead K hK i),
    hpos (theorem8PhaseControlHead K hK p),
    phasePosition_ordinary K n hK p q _ hc ht ha, phasePosition_control]
  change (decide (trackAt w
      (phaseOrdBase n p.val i.val + q / theorem8PhaseSpeed K p)
        (p.val + 2 + theorem8Triangular (i.val + 1)) ≠
      trackAt w (theorem8Tail K n + q / theorem8PhaseSpeed K p)
        (p.val + 2 + theorem8Triangular (i.val + 1))) = false) ↔ _
  unfold phaseOrdCell
  constructor
  · intro hb
    by_contra hn
    exact (of_decide_eq_false hb) hn
  · intro he
    exact decide_eq_false (fun hn => hn he)

private theorem phaseOrdinary_good (K n : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (p : Fin (K - 3)) (q : ℕ)
    (c : Config K (theorem8StateCount K))
    (hpos : ∀ h, c.pos h = phasePosition K n hK p q h) :
    theorem8OrdinaryMismatch K hK p (observe false w c) = false ↔
      ∀ i : Fin (K - 3), p.val ≤ i.val →
        phaseOrdCell K n w p i (q / theorem8PhaseSpeed K p) := by
  unfold theorem8OrdinaryMismatch
  constructor
  · intro hb i hi
    apply (phaseOrdCell_good K n hK w p i q c hpos hi).mp
    cases he : theorem8Mismatch (observe false w c) (theorem8OrdinaryHead K hK i)
      (theorem8PhaseControlHead K hK p)
      (p.val + 2 + (i.val + 1) * i.val / 2)
      (p.val + 2 + (i.val + 1) * i.val / 2) with
    | false => rfl
    | true => exact False.elim ((of_decide_eq_false hb) ⟨i, hi, he⟩)
  · intro hall
    apply decide_eq_false
    rintro ⟨i, hi, he⟩
    have hf := (phaseOrdCell_good K n hK w p i q c hpos hi).mpr (hall i hi)
    have hcontra : false = true := hf.symm.trans he
    cases hcontra

private theorem phaseLast_good (K n : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (p : Fin (K - 3)) (q : ℕ)
    (c : Config K (theorem8StateCount K))
    (hpos : ∀ h, c.pos h = phasePosition K n hK p q h) :
    (if (phaseMicroAt K p q).val + 1 = theorem8PhaseSpeed K p then
      theorem8OrdinaryMismatch K hK p (observe false w c) else false) = false ↔
      (q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p →
        ∀ i : Fin (K - 3), p.val ≤ i.val →
          phaseOrdCell K n w p i (q / theorem8PhaseSpeed K p)) := by
  change (if q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p then
    theorem8OrdinaryMismatch K hK p (observe false w c) else false) = false ↔ _
  by_cases hl : q % theorem8PhaseSpeed K p + 1 = theorem8PhaseSpeed K p
  · rw [ite_eq_left hl, phaseOrdinary_good K n hK w p q c hpos]
    exact ⟨fun h _ => h, fun h => h hl⟩
  · rw [ite_eq_right hl]
    exact ⟨fun _ hh => False.elim (hl hh), fun _ => rfl⟩

/-- The phase orbit records the exact control, positions of every head,
and the comparisons already completed. This includes the last microstep
before the phase-boundary transition. -/
private theorem phaseOrbit (K n : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (p : Fin (K - 3)) (τ : ℕ)
    (hlen : w.length = theorem8Length K n)
    (hctl : ckCtl K hK w τ = .compare p (theorem8MicroZero K))
    (hpos : ∀ h, (ckRun K hK w τ).pos h = theorem8PhaseStart K n hK p.val h) :
    ∀ q, q ≤ theorem8Block n * theorem8PhaseSpeed K p →
      ckCtl K hK w (τ + q) = .compare p (phaseMicroAt K p q) ∧
      (∀ h, (ckRun K hK w (τ + q)).pos h = phasePosition K n hK p q h) ∧
      (ckBad K hK w (τ + q) = false ↔
        ckBad K hK w τ = false ∧ phasePrefix K n w p q) := by
  intro q
  induction q with
  | zero =>
      intro _hq
      refine ⟨?_, ?_, ?_⟩
      · change ckCtl K hK w τ = .compare p (phaseMicroAt K p 0)
        rw [phaseMicro_zero]
        exact hctl
      · intro h
        exact (hpos h).trans (phasePosition_boundaries K n hK p h).1.symm
      · change ckBad K hK w τ = false ↔
          ckBad K hK w τ = false ∧ phasePrefix K n w p 0
        exact ⟨fun hb => ⟨hb, phasePrefix_zero K n w p⟩, And.left⟩
  | succ q ih =>
      intro hq
      have hlt : q < theorem8Block n * theorem8PhaseSpeed K p := by omega
      obtain ⟨hc, hp, hb⟩ := ih (Nat.le_of_lt hlt)
      have hend : ∀ h, (h = theorem8PhaseCandidateHead K hK p ∨
          h = theorem8PhaseControlHead K hK p ∨ (p.val ≤ h.val ∧ h.val < K - 3)) →
          endPattern (observe false w (ckRun K hK w (τ + q))) h = false := by
        intro h ha
        apply phase_end_false
        rw [hp h, hlen]
        exact phasePosition_active_lt K n hK p q hlt h ha
      have hcontrol := hend (theorem8PhaseControlHead K hK p) (Or.inr (Or.inl rfl))
      have hm : (phaseMicroAt K p q).val < theorem8PhaseSpeed K p :=
        Nat.mod_lt _ (theorem8PhaseSpeed_pos K p)
      refine ⟨?_, ?_, ?_⟩
      · change ckCtl K hK w ((τ + q) + 1) = .compare p (phaseMicroAt K p (q + 1))
        rw [ckRun_control_succ, hc]
        exact phaseMicro_next K hK p q _ hcontrol
      · intro h
        change (ckRun K hK w ((τ + q) + 1)).pos h = phasePosition K n hK p (q + 1) h
        rw [phaseRun_pos_succ, hc, hp h,
          phaseMove_nat K hK p q _ hend h]
        exact phasePosition_succ K n hK p q h
      · change ckBad K hK w ((τ + q) + 1) = false ↔
          ckBad K hK w τ = false ∧ phasePrefix K n w p (q + 1)
        have hnext :
            ckBad K hK w ((τ + q) + 1) =
              ((ckBad K hK w (τ + q) ||
                theorem8Mismatch (observe false w (ckRun K hK w (τ + q)))
                  (theorem8PhaseCandidateHead K hK p) (theorem8PhaseControlHead K hK p)
                  (midCount K + p.val + 2) (midCount K + p.val + 2)) ||
                (if (phaseMicroAt K p q).val + 1 = theorem8PhaseSpeed K p then
                  theorem8OrdinaryMismatch K hK p
                    (observe false w (ckRun K hK w (τ + q))) else false)) := by
          rw [ckRun_bad_succ, hc]
          exact phaseNextFailure_eq K hK p (phaseMicroAt K p q)
            (ckBad K hK w (τ + q)) _ _ hcontrol hm
        rw [hnext, Bool.or_eq_false_iff, Bool.or_eq_false_iff, hb,
          phaseScaled_good K n hK w p q _ hp, phaseLast_good K n hK w p q _ hp,
          phasePrefix_succ K n w p q]
        constructor
        · rintro ⟨⟨⟨hinit, hprev⟩, hscaled⟩, hord⟩
          exact ⟨hinit, hprev, hscaled, hord⟩
        · rintro ⟨hinit, hprev, hscaled, hord⟩
          exact ⟨⟨⟨hinit, hprev⟩, hscaled⟩, hord⟩

private theorem phase_halt_none (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (p : Fin (K - 3))
    (micro : Fin (theorem8Period K)) (hc : ckCtl K hK w t = .compare p micro) :
    (checksMachine K hK).halt (ckRun K hK w t).state = none := by
  have hs : (theorem8StateEquiv K).symm (ckRun K hK w t).state =
      (.compare p micro, ckBad K hK w t) := by
    apply Prod.ext
    · exact hc
    · rfl
  change (match (theorem8StateEquiv K).symm (ckRun K hK w t).state with
    | (.done, bad) => some (!bad)
    | _ => none) = none
  rw [hs]

private theorem phase_bad_from_good (a b : Bool) (P : Prop)
    (h : a = false ↔ b = false ∧ P) :
    a = true ↔ b = true ∨ ¬ P := by
  classical
  by_cases hP : P <;> cases a <;> cases b <;> simp_all

/-- One complete comparison phase of Duris, Kralovic and Pardubska
(2020), Theorem 8, with the unchanged cell equations and endpoint. -/
theorem phaseClaim_holds (K : ℕ) (hK : 3 ≤ K) : PhaseClaim K hK := by
  intro w n _hn hlen τ p hp hctl hpos
  let phase : Fin (K - 3) := ⟨p, hp⟩
  let D := theorem8Block n * theorem8PhaseSpeed K phase
  have hstart : ckCtl K hK w τ = .compare phase (theorem8MicroZero K) := by
    rw [hctl]
    unfold theorem8PhaseControl
    rw [dite_eq_left hp]
  have hstartPos : ∀ h, (ckRun K hK w τ).pos h =
      theorem8PhaseStart K n hK phase.val h := hpos
  have hinv := phaseOrbit K n hK w phase τ hlen hstart hstartPos
  obtain ⟨hc, hps, hb⟩ := hinv D (by exact le_rfl)
  have hcp : (ckRun K hK w (τ + D)).pos (theorem8PhaseControlHead K hK phase) =
      theorem8Length K n := by
    calc
      _ = phasePosition K n hK phase D (theorem8PhaseControlHead K hK phase) := hps _
      _ = theorem8Tail K n + D / theorem8PhaseSpeed K phase :=
        phasePosition_control K n hK phase D
      _ = theorem8Tail K n + theorem8Block n := by
        dsimp [D]
        rw [Nat.mul_div_cancel (theorem8Block n) (theorem8PhaseSpeed_pos K phase)]
      _ = _ := theorem8_tail_plus_block_identity K n
  have hend :
      endPattern (observe false w (ckRun K hK w (τ + D)))
        (theorem8PhaseControlHead K hK phase) = true :=
    phase_end_true w _ _ (hcp.trans hlen.symm)
  have hcf : ckCtl K hK w (τ + D + 1) = theorem8PhaseControl K hK (p + 1) := by
    rw [ckRun_control_succ, hc]
    change theorem8NextControl K hK (.compare phase (phaseMicroAt K phase D))
        (endPattern (observe false w (ckRun K hK w (τ + D)))) =
      theorem8PhaseControl K hK (phase.val + 1)
    simp [theorem8NextControl, hend, theorem8PhaseControl]
  have hpf : ∀ h, (ckRun K hK w (τ + D + 1)).pos h =
      theorem8PhaseStart K n hK (p + 1) h := by
    intro h
    calc
      _ = (ckRun K hK w (τ + D)).pos h +
          (theorem8Moves K hK (ckCtl K hK w (τ + D))
            (endPattern (observe false w (ckRun K hK w (τ + D)))) h).toNat :=
        phaseRun_pos_succ K hK w (τ + D) h
      _ = (ckRun K hK w (τ + D)).pos h := by
        rw [hc]
        simp [theorem8Moves, theorem8RawMoves, theorem8GuardMoves, theorem8ZeroMoves, hend]
      _ = phasePosition K n hK phase D h := hps h
      _ = _ := (phasePosition_boundaries K n hK phase h).2
  have hbf : ckBad K hK w (τ + D + 1) = ckBad K hK w (τ + D) := by
    rw [ckRun_bad_succ, hc]
    simp [theorem8NextFailure, hend]
  have hgood : ckBad K hK w (τ + D + 1) = false ↔
      ckBad K hK w τ = false ∧ theorem8PhaseEq K n w p := by
    rw [hbf, hb]
    constructor
    · rintro ⟨hi, he⟩
      exact ⟨hi, (phasePrefix_full K n w phase).mp he⟩
    · rintro ⟨hi, he⟩
      exact ⟨hi, (phasePrefix_full K n w phase).mpr he⟩
  refine ⟨τ + D + 1, by omega, ?_, hcf, hpf,
    phase_bad_from_good _ _ _ hgood⟩
  intro s hlo hhi
  let q := s - τ
  have hq : q ≤ D := by dsimp [q]; omega
  have he : τ + q = s := by dsimp [q]; omega
  have hcs := (hinv q hq).1
  rw [← he]
  exact phase_halt_none K hK w (τ + q) phase (phaseMicroAt K phase q) hcs


end Agafonov.MultiheadLanguage
