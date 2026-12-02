import Agafonov.MultiheadLanguage.Theorem8Preface
import Agafonov.MultiheadLanguage.Theorem8Phase

/-!
# The valid-length preface orbit

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. The periodic movement counts give every head
position up to the clock's arrival at the endmarker. The failure
bit records precisely the cell comparisons made so far, and the
endmarker transition preserves the positions and the failure bit.
-/

namespace Agafonov.MultiheadLanguage

/-- The quotient and remainder after one additional clock tick. -/
private theorem prefaceQuotRem_step (t P : ℕ) (hP : 0 < P) :
    (t + 1) / P = t / P + (if t % P + 1 = P then 1 else 0) ∧
    (t + 1) % P = (if t % P + 1 = P then 0 else t % P + 1) := by
  have hdecomp := Nat.mod_add_div t P
  have hmod := Nat.mod_lt t hP
  by_cases hlast : t % P + 1 = P
  · simp only [if_pos hlast]
    apply (Nat.div_mod_unique hP).2
    constructor
    · rw [Nat.mul_add, Nat.mul_one]
      omega
    · exact hP
  · simp only [if_neg hlast, Nat.add_zero]
    apply (Nat.div_mod_unique hP).2
    exact ⟨by omega, by omega⟩

/-- A head advancing at the last tick of each period has quotient
position. -/
private theorem prefaceQuot_step (t P : ℕ) (hP : 0 < P) :
    (t + 1) / P = t / P + (if t % P = P - 1 then 1 else 0) := by
  have he : t % P + 1 = P ↔ t % P = P - 1 := by omega
  have h1 := (prefaceQuotRem_step t P hP).1
  simp only [he] at h1
  exact h1

/-- The number of ticks with residue below a among the first t ticks
of a period-P schedule. -/
private def prefaceCount (P a t : ℕ) : ℕ :=
  (t / P) * a + min (t % P) a

private theorem prefaceCount_step (P a t : ℕ) (hP : 0 < P) (ha : a ≤ P) :
    prefaceCount P a (t + 1) =
      prefaceCount P a t + (if t % P < a then 1 else 0) := by
  obtain ⟨hd, hr⟩ := prefaceQuotRem_step t P hP
  unfold prefaceCount
  rw [hd, hr]
  by_cases hlast : t % P + 1 = P
  · simp only [if_pos hlast, Nat.add_mul, Nat.one_mul,
      Nat.min_eq_left (Nat.zero_le a), Nat.add_zero]
    by_cases hs : t % P < a
    · rw [if_pos hs, Nat.min_eq_left hs.le]
      omega
    · have hle : a ≤ t % P := by omega
      rw [if_neg hs, Nat.min_eq_right hle, Nat.add_zero]
  · simp only [if_neg hlast, Nat.add_zero]
    by_cases hs : t % P < a
    · have hle : t % P + 1 ≤ a := by omega
      rw [if_pos hs, Nat.min_eq_left hle, Nat.min_eq_left hs.le]
      omega
    · have hle : a ≤ t % P := by omega
      have hle' : a ≤ t % P + 1 := by omega
      rw [if_neg hs, Nat.min_eq_right hle', Nat.min_eq_right hle,
        Nat.add_zero]

private theorem prefaceDecide_nat (p : Prop) [Decidable p] :
    (decide p).toNat = (if p then 1 else 0) := by
  by_cases hp : p <;> simp [hp]

/-- Reducing the preface residue modulo one period gives the residue
of the actual elapsed time. -/
private theorem prefaceResidue_period (K t : ℕ) :
    (prefaceResidueAt K t).val % theorem8Period K = t % theorem8Period K := by
  change (t % (2 * theorem8Period K)) % theorem8Period K =
    t % theorem8Period K
  exact Nat.mod_mul_left_mod t 2 (theorem8Period K)

/-- The orbit position update is the move bit added to the old position. -/
private theorem prefaceOrbit_pos_step (K : ℕ) (hK : 3 ≤ K)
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

/-- No head can have advanced more often than the elapsed time. -/
private theorem prefaceRun_pos_le_time (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (h : Fin K) :
    (ckRun K hK w t).pos h ≤ t := by
  induction t with
  | zero => simp [ckRun, initial]
  | succ t ih =>
      rw [prefaceOrbit_pos_step]
      have hm := Bool.toNat_le
        (theorem8Moves K hK (ckCtl K hK w t)
          (endPattern (observe false w (ckRun K hK w t))) h)
      omega

/-- Prior to the clock's arrival no head can be on the endmarker,
since each head makes at most one unit move per tick. -/
private theorem prefaceEnd_before (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (ht : t < w.length) (h : Fin K) :
    endPattern (observe false w (ckRun K hK w t)) h = false := by
  have hlt : (ckRun K hK w t).pos h < w.length :=
    lt_of_le_of_lt (prefaceRun_pos_le_time K hK w t h) ht
  simp [endPattern, observe, hlt]

/-- Thus the endmarker guard does not change any preface move
strictly before the clock's arrival. -/
private theorem prefaceMove_raw (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (ht : t < w.length) (h : Fin K) :
    theorem8Moves K hK (ckCtl K hK w t)
        (endPattern (observe false w (ckRun K hK w t))) h =
      theorem8PrefaceRawMoves K hK (prefaceResidueAt K t) h := by
  rw [(prefaceClockControl K hK w t ht.le).1]
  have hclock := prefaceEnd_before K hK w t ht (theorem8ClockHead K hK)
  have hh := prefaceEnd_before K hK w t ht h
  simp [prefaceControlAt, theorem8Moves, theorem8RawMoves,
    theorem8GuardMoves, hclock, hh]

private theorem prefaceCandidate_raw (K : ℕ) (hK : 3 ≤ K) (t : ℕ) :
    theorem8PrefaceRawMoves K hK (prefaceResidueAt K t)
      (theorem8InitialCandidateHead K hK) =
        decide (t % theorem8Period K = theorem8Period K - 1) := by
  have hne : theorem8InitialCandidateHead K hK ≠ theorem8ClockHead K hK := by
    intro he
    have hv := congrArg Fin.val he
    change K - 3 = K - 1 at hv
    omega
  unfold theorem8PrefaceRawMoves
  rw [if_neg hne, if_pos rfl, prefaceResidue_period]

private theorem prefaceControl_raw (K : ℕ) (hK : 3 ≤ K) (t : ℕ) :
    theorem8PrefaceRawMoves K hK (prefaceResidueAt K t)
      (theorem8InitialControlHead K hK) =
        decide (t % theorem8Period K < 2 * midCount K + 1) := by
  have hc : theorem8InitialControlHead K hK ≠ theorem8ClockHead K hK := by
    intro he
    have hv := congrArg Fin.val he
    change K - 2 = K - 1 at hv
    omega
  have ha : theorem8InitialControlHead K hK ≠
      theorem8InitialCandidateHead K hK := by
    intro he
    have hv := congrArg Fin.val he
    change K - 2 = K - 3 at hv
    omega
  unfold theorem8PrefaceRawMoves
  rw [if_neg hc, if_neg ha, if_pos rfl, prefaceResidue_period]

private theorem prefaceOrdinary_raw (K : ℕ) (hK : 3 ≤ K)
    (h : Fin K) (hh : h.val < K - 3) (t : ℕ) :
    theorem8PrefaceRawMoves K hK (prefaceResidueAt K t) h =
      decide (t % theorem8Period K < 1 + theorem8Triangular (h.val + 1)) := by
  have hc : h ≠ theorem8ClockHead K hK := by
    intro he
    have hv := congrArg Fin.val he
    change h.val = K - 1 at hv
    omega
  have ha : h ≠ theorem8InitialCandidateHead K hK := by
    intro he
    have hv := congrArg Fin.val he
    change h.val = K - 3 at hv
    omega
  have hb : h ≠ theorem8InitialControlHead K hK := by
    intro he
    have hv := congrArg Fin.val he
    change h.val = K - 2 at hv
    omega
  unfold theorem8PrefaceRawMoves
  rw [if_neg hc, if_neg ha, if_neg hb, if_pos hh, prefaceResidue_period]
  unfold theorem8Triangular
  rw [Nat.add_sub_cancel]

/-- Every ordinary head's movement count per period is at most the
period length. -/
private theorem prefaceOrdinary_rate_le (K i : ℕ) (hi : i < K - 3) :
    1 + theorem8Triangular (i + 1) ≤ theorem8Period K := by
  have ha : i + 1 ≤ K - 2 := by omega
  have hb : i ≤ K - 3 := by omega
  have hm := Nat.mul_le_mul ha hb
  have ht : theorem8Triangular (i + 1) ≤ (K - 2).choose 2 := by
    unfold theorem8Triangular
    rw [Nat.add_sub_cancel, Nat.choose_two_right]
    exact Nat.div_le_div_right hm
  unfold theorem8Period midCount
  omega

/-- The candidate position during the entire preface is the quotient
of the clock position by one period. -/
theorem prefaceRun_candidate_position (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) :
    ∀ t, t ≤ w.length →
      (ckRun K hK w t).pos (theorem8InitialCandidateHead K hK) =
        t / theorem8Period K := by
  intro t
  induction t with
  | zero =>
      intro _ht
      simp [ckRun, initial]
  | succ t ih =>
      intro ht
      have hlt : t < w.length := by omega
      rw [prefaceOrbit_pos_step, prefaceMove_raw K hK w t hlt,
        prefaceCandidate_raw, ih hlt.le, prefaceDecide_nat]
      exact (prefaceQuot_step t (theorem8Period K) (theorem8Period_pos K)).symm

/-- A head moving on the first a residues of every period follows
the exact quotient/remainder movement count throughout the preface. -/
private theorem prefaceRun_count_position (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (h : Fin K) (a : ℕ)
    (ha : a ≤ theorem8Period K)
    (hraw : ∀ t, theorem8PrefaceRawMoves K hK (prefaceResidueAt K t) h =
      decide (t % theorem8Period K < a)) :
    ∀ t, t ≤ w.length →
      (ckRun K hK w t).pos h = prefaceCount (theorem8Period K) a t := by
  intro t
  induction t with
  | zero =>
      intro _ht
      simp [ckRun, initial, prefaceCount]
  | succ t ih =>
      intro ht
      have hlt : t < w.length := by omega
      rw [prefaceOrbit_pos_step, prefaceMove_raw K hK w t hlt h,
        hraw t, ih hlt.le, prefaceDecide_nat]
      exact (prefaceCount_step (theorem8Period K) a t
        (theorem8Period_pos K) ha).symm

private theorem prefaceCount_endpoint (K n a : ℕ) :
    prefaceCount (theorem8Period K) a (theorem8Length K n) =
      theorem8Block n * a := by
  rw [theorem8_length_period_identity]
  unfold prefaceCount
  rw [Nat.mul_div_cancel (theorem8Block n) (theorem8Period_pos K),
    Nat.mul_mod_left, Nat.min_eq_left (Nat.zero_le a), Nat.add_zero]

private theorem prefaceLength_quotient (K n : ℕ) :
    theorem8Length K n / theorem8Period K = theorem8Block n := by
  rw [theorem8_length_period_identity,
    Nat.mul_div_cancel (theorem8Block n) (theorem8Period_pos K)]

/-- At the clock's first arrival at the endmarker every head is
at the prescribed endpoint, including the ordinary heads. -/
theorem prefaceRun_endpoint (K n : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (hlen : w.length = theorem8Length K n)
    (h : Fin K) :
    (ckRun K hK w (theorem8Length K n)).pos h =
      theorem8PrefaceEndpoint K n hK h := by
  have ht : theorem8Length K n ≤ w.length := hlen.symm.le
  by_cases hc : h = theorem8ClockHead K hK
  · subst h
    rw [theorem8_preface_clock_position]
    exact (prefaceClockControl K hK w (theorem8Length K n) ht).2
  · by_cases ha : h = theorem8InitialCandidateHead K hK
    · subst h
      calc
        _ = theorem8Length K n / theorem8Period K :=
          prefaceRun_candidate_position K hK w (theorem8Length K n) ht
        _ = theorem8Block n := prefaceLength_quotient K n
        _ = _ := (theorem8_preface_candidate_position K n hK).symm
    · by_cases hb : h = theorem8InitialControlHead K hK
      · subst h
        have hr : 2 * midCount K + 1 ≤ theorem8Period K := by
          unfold theorem8Period
          omega
        calc
          _ = prefaceCount (theorem8Period K) (2 * midCount K + 1)
                (theorem8Length K n) :=
            prefaceRun_count_position K hK w (theorem8InitialControlHead K hK)
              (2 * midCount K + 1) hr (prefaceControl_raw K hK)
              (theorem8Length K n) ht
          _ = theorem8Block n * (2 * midCount K + 1) :=
            prefaceCount_endpoint K n _
          _ = _ := (theorem8_preface_control_position K n hK).symm
      · have hc' : h.val ≠ K - 1 := fun he => hc (Fin.ext he)
        have ha' : h.val ≠ K - 3 := fun he => ha (Fin.ext he)
        have hb' : h.val ≠ K - 2 := fun he => hb (Fin.ext he)
        have ho : h.val < K - 3 := by
          have hh := h.isLt
          omega
        calc
          _ = prefaceCount (theorem8Period K)
                (1 + theorem8Triangular (h.val + 1)) (theorem8Length K n) :=
            prefaceRun_count_position K hK w h (1 + theorem8Triangular (h.val + 1))
              (prefaceOrdinary_rate_le K h.val ho) (prefaceOrdinary_raw K hK h ho)
              (theorem8Length K n) ht
          _ = theorem8Block n * (1 + theorem8Triangular (h.val + 1)) :=
            prefaceCount_endpoint K n _
          _ = _ := by
            simp [theorem8PrefaceEndpoint, hc', ha', hb', theorem8Start]

/-- At every preface time the failure bit is clear exactly when every
comparison strictly before that time agrees. -/
theorem prefaceRun_bad_false_iff (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) :
    ∀ t, t ≤ w.length →
      (ckBad K hK w t = false ↔
        ∀ s, s < t →
          trackAt w s 0 = trackAt w (s / theorem8Period K) 1) := by
  intro t
  induction t with
  | zero =>
      intro _ht
      simp [ckBad, ckRun, initial, checksMachine]
  | succ t ih =>
      intro ht
      have hlt : t < w.length := by omega
      obtain ⟨hctl, hclock⟩ := prefaceClockControl K hK w t hlt.le
      have hcand := prefaceRun_candidate_position K hK w t hlt.le
      have hend := prefaceEnd_before K hK w t hlt (theorem8ClockHead K hK)
      have hnext : ckBad K hK w (t + 1) =
          (ckBad K hK w t ||
            decide (trackAt w t 0 ≠ trackAt w (t / theorem8Period K) 1)) := by
        rw [ckRun_bad_succ, hctl]
        simp [prefaceControlAt, theorem8NextFailure, hend,
          theorem8Mismatch_observe, hclock, hcand]
      have hlast :
          decide (trackAt w t 0 ≠ trackAt w (t / theorem8Period K) 1) = false ↔
            trackAt w t 0 = trackAt w (t / theorem8Period K) 1 := by
        simp
      rw [hnext, Bool.or_eq_false_iff, ih hlt.le, hlast]
      constructor
      · rintro ⟨hp, he⟩ s hs
        by_cases hst : s = t
        · subst s
          exact he
        · exact hp s (by omega)
      · intro hp
        exact ⟨fun s hs => hp s (by omega), hp t (by omega)⟩

private theorem prefaceRun_halt_none (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (ht : t ≤ w.length) :
    (checksMachine K hK).halt (ckRun K hK w t).state = none := by
  have hp : (theorem8StateEquiv K).symm (ckRun K hK w t).state =
      (prefaceControlAt K t, ckBad K hK w t) := by
    apply Prod.ext
    · exact (prefaceClockControl K hK w t ht).1
    · rfl
  change (match (theorem8StateEquiv K).symm (ckRun K hK w t).state with
    | (.done, bad) => some (!bad)
    | _ => none) = none
  simp [hp, prefaceControlAt]

private theorem prefaceValid_gate (K n : ℕ) (hn : 1 ≤ n) :
    (decide (0 < theorem8Length K n) &&
      decide ((prefaceResidueAt K (theorem8Length K n)).val = 0)) = true := by
  have he : theorem8Length K n = n * (2 * theorem8Period K) := by
    unfold theorem8Length theorem8Period
    ring
  have hN : 0 < theorem8Length K n := by
    rw [he]
    exact Nat.mul_pos (by omega) (by
      have hP := theorem8Period_pos K
      omega)
  have hr : (prefaceResidueAt K (theorem8Length K n)).val = 0 := by
    change theorem8Length K n % (2 * theorem8Period K) = 0
    rw [he, Nat.mul_mod_left]
  simp [hN, hr]

/-- The valid endmarker step enters the first comparison control.
It makes no moves and retains the accumulated failure bit. -/
private theorem prefaceRun_valid_boundary (K n : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (hn : 1 ≤ n)
    (hlen : w.length = theorem8Length K n) :
    ckCtl K hK w (theorem8Length K n + 1) = theorem8PhaseControl K hK 0 ∧
    (∀ h, (ckRun K hK w (theorem8Length K n + 1)).pos h =
      (ckRun K hK w (theorem8Length K n)).pos h) ∧
    ckBad K hK w (theorem8Length K n + 1) =
      ckBad K hK w (theorem8Length K n) := by
  let N := theorem8Length K n
  have ht : N ≤ w.length := hlen.symm.le
  obtain ⟨hctl, hpos⟩ := prefaceClockControl K hK w N ht
  have hnone : w[(ckRun K hK w N).pos (theorem8ClockHead K hK)]? = none := by
    rw [hpos]
    exact List.getElem?_eq_none (show w.length ≤ N from hlen.le)
  have hend : endPattern (observe false w (ckRun K hK w N))
      (theorem8ClockHead K hK) = true := by
    simp [endPattern, observe, hnone]
  have hg : (decide (0 < N) && decide ((prefaceResidueAt K N).val = 0)) = true :=
    prefaceValid_gate K n hn
  change ckCtl K hK w (N + 1) = theorem8PhaseControl K hK 0 ∧
    (∀ h, (ckRun K hK w (N + 1)).pos h = (ckRun K hK w N).pos h) ∧
    ckBad K hK w (N + 1) = ckBad K hK w N
  refine ⟨?_, ?_, ?_⟩
  · rw [ckRun_control_succ, hctl]
    simp only [prefaceControlAt, theorem8NextControl, hend]
    rw [hg]
    simp [theorem8PhaseControl]
  · intro h
    rw [prefaceOrbit_pos_step, hctl]
    simp [prefaceControlAt, theorem8Moves, theorem8RawMoves,
      theorem8GuardMoves, theorem8ZeroMoves, hend]
  · rw [ckRun_bad_succ, hctl]
    simp only [prefaceControlAt, theorem8NextFailure, hend]
    rw [hg]
    simp

private theorem prefaceBad_true_of_false {b : Bool} {P : Prop}
    (hb : b = false ↔ P) : b = true ↔ ¬ P := by
  cases b <;> simp_all

/-- The valid-length preface claim of Duris, Kralovic and Pardubska
(2020), Theorem 8. -/
theorem prefaceClaim_holds (K : ℕ) (hK : 3 ≤ K) : PrefaceClaim K hK := by
  intro w n hn hlen
  have hN : theorem8Length K n ≤ w.length := hlen.symm.le
  obtain ⟨hc, hp, hb⟩ := prefaceRun_valid_boundary K n hK w hn hlen
  refine ⟨?_, hc, ?_, ?_⟩
  · intro t ht
    exact prefaceRun_halt_none K hK w t (ht.trans hN)
  · intro h
    calc
      _ = (ckRun K hK w (theorem8Length K n)).pos h := hp h
      _ = theorem8PrefaceEndpoint K n hK h := prefaceRun_endpoint K n hK w hlen h
      _ = _ := theorem8PrefaceEndpoint_eq_phaseStart K n hK h
  · rw [hb]
    exact prefaceBad_true_of_false
      (prefaceRun_bad_false_iff K hK w (theorem8Length K n) hN)

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.prefaceRun_candidate_position
#print axioms Agafonov.MultiheadLanguage.prefaceRun_endpoint
#print axioms Agafonov.MultiheadLanguage.prefaceRun_bad_false_iff
#print axioms Agafonov.MultiheadLanguage.prefaceClaim_holds
