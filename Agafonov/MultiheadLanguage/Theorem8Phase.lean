import Agafonov.MultiheadLanguage.Theorem8Claims
import Mathlib.Data.Nat.Choose.Basic

/-!
# Local arithmetic and transition laws for a comparison phase

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. This module records the local control, movement,
and observation equations used in a comparison-phase invariant.
-/

namespace Agafonov.MultiheadLanguage

/-- Consecutive triangular offsets differ by the preceding index. -/
theorem theorem8Triangular_succ (n : ℕ) :
    theorem8Triangular (n + 1) = theorem8Triangular n + n := by
  simpa [theorem8Triangular] using Nat.triangle_succ n

/-- Every comparison phase has a positive number of candidate microsteps. -/
theorem theorem8PhaseSpeed_pos (K : ℕ) (p : Fin (K - 3)) :
    0 < theorem8PhaseSpeed K p := by
  have hp : p.val < K - 3 := p.isLt
  have hleft : p.val + 1 ≤ K - 2 := by omega
  have hright : p.val ≤ K - 3 := by omega
  have hmul : (p.val + 1) * p.val ≤ (K - 2) * (K - 3) :=
    Nat.mul_le_mul hleft hright
  have htri : theorem8Triangular (p.val + 1) ≤ (K - 2).choose 2 := by
    unfold theorem8Triangular
    rw [Nat.add_sub_cancel, Nat.choose_two_right]
    exact Nat.div_le_div_right hmul
  have hsmall : theorem8Triangular (p.val + 1) ≤ midCount K - 1 := by
    unfold midCount
    omega
  have hm : 1 ≤ midCount K := by
    unfold midCount
    omega
  unfold theorem8PhaseSpeed
  omega

private theorem phaseCandidate_val (K : ℕ) (hK : 3 ≤ K) (p : Fin (K - 3)) :
    (theorem8PhaseCandidateHead K hK p).val =
      (if p.val = 0 then K - 3 else p.val - 1) := by
  by_cases hz : p.val = 0
  · unfold theorem8PhaseCandidateHead
    simp [hz, theorem8InitialCandidateHead]
  · unfold theorem8PhaseCandidateHead
    simp [hz]

private theorem phaseControl_val (K : ℕ) (hK : 3 ≤ K) (p : Fin (K - 3)) :
    (theorem8PhaseControlHead K hK p).val =
      (if p.val = 0 then K - 2 else if p.val = 1 then K - 3 else p.val - 2) := by
  by_cases hz : p.val = 0
  · unfold theorem8PhaseControlHead
    simp [hz, theorem8InitialControlHead]
  · by_cases ho : p.val = 1
    · have hh : theorem8PhaseControlHead K hK p =
          theorem8InitialCandidateHead K hK := by
        unfold theorem8PhaseControlHead
        rw [dif_neg hz, dif_pos ho]
      calc
        _ = K - 3 := congrArg Fin.val hh
        _ = _ := by rw [if_neg hz, if_pos ho]
    · unfold theorem8PhaseControlHead
      simp [hz, ho]

/-- The two heads that exchange the candidate and control roles are distinct. -/
theorem theorem8PhaseCandidate_ne_control (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) :
    theorem8PhaseCandidateHead K hK p ≠ theorem8PhaseControlHead K hK p := by
  intro heq
  have hp : p.val < K - 3 := p.isLt
  have hv := congrArg (fun h : Fin K => h.val) heq
  rw [phaseCandidate_val, phaseControl_val] at hv
  by_cases hz : p.val = 0
  · simp only [if_pos hz] at hv
    omega
  · by_cases ho : p.val = 1
    · simp only [if_neg hz, if_pos ho] at hv
      omega
    · simp only [if_neg hz, if_neg ho] at hv
      omega

/-- An ordinary head at or after the phase index is not the candidate head. -/
theorem theorem8OrdinaryHead_ne_candidate (K : ℕ) (hK : 3 ≤ K)
    (p i : Fin (K - 3)) (hpi : p.val ≤ i.val) :
    theorem8OrdinaryHead K hK i ≠ theorem8PhaseCandidateHead K hK p := by
  intro heq
  have hi : i.val < K - 3 := i.isLt
  have hv : i.val = (theorem8PhaseCandidateHead K hK p).val :=
    congrArg (fun h : Fin K => h.val) heq
  rw [phaseCandidate_val] at hv
  by_cases hz : p.val = 0
  · rw [if_pos hz] at hv
    omega
  · rw [if_neg hz] at hv
    omega

/-- An ordinary head at or after the phase index is not the control head. -/
theorem theorem8OrdinaryHead_ne_control (K : ℕ) (hK : 3 ≤ K)
    (p i : Fin (K - 3)) (hpi : p.val ≤ i.val) :
    theorem8OrdinaryHead K hK i ≠ theorem8PhaseControlHead K hK p := by
  intro heq
  have hi : i.val < K - 3 := i.isLt
  have hv : i.val = (theorem8PhaseControlHead K hK p).val :=
    congrArg (fun h : Fin K => h.val) heq
  rw [phaseControl_val] at hv
  by_cases hz : p.val = 0
  · rw [if_pos hz] at hv
    omega
  · by_cases ho : p.val = 1
    · simp only [if_neg hz, if_pos ho] at hv
      omega
    · simp only [if_neg hz, if_neg ho] at hv
      omega

/-- The phase-control counter advances within a macrostep and resets at its end. -/
theorem theorem8NextControl_compare_micro (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hmicro : micro.val < theorem8PhaseSpeed K p) :
    theorem8NextControl K hK (.compare p micro) ends =
      if h : micro.val + 1 < theorem8PhaseSpeed K p then
        .compare p ⟨micro.val + 1, by
          exact Nat.lt_of_lt_of_le h (theorem8_phase_speed_le_period K p)⟩
      else .compare p (theorem8MicroZero K) := by
  simp [theorem8NextControl, hcontrol, hmicro]

/-- The parenthesized Boolean equality needed for the phase invariant. -/
theorem phaseNextFailure_eq (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (bad : Bool) (v : View (SigmaK K) K) (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hmicro : micro.val < theorem8PhaseSpeed K p) :
    theorem8NextFailure K hK (.compare p micro) bad v ends =
      ((bad ||
        theorem8Mismatch v (theorem8PhaseCandidateHead K hK p)
          (theorem8PhaseControlHead K hK p)
          (midCount K + p.val + 2) (midCount K + p.val + 2)) ||
        (if micro.val + 1 = theorem8PhaseSpeed K p then
          theorem8OrdinaryMismatch K hK p v else false)) := by
  simp [theorem8NextFailure, hcontrol, hmicro]

/-- The failure bit absorbs the candidate/control comparison at each microstep,
and the ordinary-head comparisons at the final microstep of a macrostep. -/
theorem theorem8NextFailure_compare_micro (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (bad : Bool) (v : View (SigmaK K) K) (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hmicro : micro.val < theorem8PhaseSpeed K p) :
    theorem8NextFailure K hK (.compare p micro) bad v ends =
      (bad ||
        theorem8Mismatch v (theorem8PhaseCandidateHead K hK p)
          (theorem8PhaseControlHead K hK p)
          (midCount K + p.val + 2) (midCount K + p.val + 2)) ||
        (if micro.val + 1 = theorem8PhaseSpeed K p then
          theorem8OrdinaryMismatch K hK p v else false) := by
  rw [phaseNextFailure_eq K hK p micro bad v ends hcontrol hmicro]
  cases (if micro.val + 1 = theorem8PhaseSpeed K p then
    theorem8OrdinaryMismatch K hK p v else false) <;> simp

/-- A mismatch observed in a run is exactly the corresponding cell mismatch. -/
theorem theorem8Mismatch_observe {K : ℕ} (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) (left right : Fin K)
    (leftTrack rightTrack : ℕ) :
    theorem8Mismatch (observe false w c) left right leftTrack rightTrack =
      decide (trackAt w (c.pos left) leftTrack ≠
        trackAt w (c.pos right) rightTrack) := by
  have hread (i : Fin K) (j : ℕ) :
      theorem8ReadTrack ((observe false w c).letters i) j =
        trackAt w (c.pos i) j := by
    change theorem8ReadTrack w[c.pos i]? j = trackAt w (c.pos i) j
    unfold trackAt
    cases w[c.pos i]? <;> rfl
  unfold theorem8Mismatch
  rw [hread left leftTrack, hread right rightTrack]

/-- The candidate head moves on every non-endmarker microstep of a comparison phase. -/
theorem theorem8CompareCandidate_moves (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hcandidate : ends (theorem8PhaseCandidateHead K hK p) = false)
    (hmicro : micro.val < theorem8PhaseSpeed K p) :
    theorem8Moves K hK (.compare p micro) ends
      (theorem8PhaseCandidateHead K hK p) = true := by
  simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
    theorem8CompareRawMoves, hcontrol, hcandidate, hmicro]

/-- The control head moves on the final microstep of a macrostep. -/
theorem theorem8CompareControl_moves (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hne : theorem8PhaseControlHead K hK p ≠ theorem8PhaseCandidateHead K hK p)
    (hlast : micro.val + 1 = theorem8PhaseSpeed K p) :
    theorem8Moves K hK (.compare p micro) ends
      (theorem8PhaseControlHead K hK p) = true := by
  have hmicro : micro.val < theorem8PhaseSpeed K p := by omega
  simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
    theorem8CompareRawMoves, hcontrol, hne, hmicro, hlast]

/-- The control head stays still before the final microstep of a macrostep. -/
theorem theorem8CompareControl_stays (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hne : theorem8PhaseControlHead K hK p ≠ theorem8PhaseCandidateHead K hK p)
    (hmicro : micro.val < theorem8PhaseSpeed K p)
    (hnotlast : micro.val + 1 ≠ theorem8PhaseSpeed K p) :
    theorem8Moves K hK (.compare p micro) ends
      (theorem8PhaseControlHead K hK p) = false := by
  simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
    theorem8CompareRawMoves, hcontrol, hne, hmicro, hnotlast]

/-- An ordinary head with index at least the phase index moves on the final
microstep of a macrostep. -/
theorem theorem8CompareOrdinary_moves (K : ℕ) (hK : 3 ≤ K)
    (p i : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hordinary : ends (theorem8OrdinaryHead K hK i) = false)
    (hmicro : micro.val < theorem8PhaseSpeed K p)
    (hlast : micro.val + 1 = theorem8PhaseSpeed K p)
    (hpi : p.val ≤ i.val) :
    theorem8Moves K hK (.compare p micro) ends
      (theorem8OrdinaryHead K hK i) = true := by
  have hneCandidate :=
    theorem8OrdinaryHead_ne_candidate K hK p i hpi
  have hneControl := theorem8OrdinaryHead_ne_control K hK p i hpi
  have hlt : (theorem8OrdinaryHead K hK i).val < K - 3 := i.isLt
  have hindex : p.val ≤ (theorem8OrdinaryHead K hK i).val := hpi
  simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
    theorem8CompareRawMoves, hcontrol, hordinary, hmicro, hlast,
    hneCandidate, hneControl, hlt, hindex]

/-- An ordinary head with index at least the phase index does not move
before the final microstep of a macrostep. -/
theorem theorem8CompareOrdinary_stays (K : ℕ) (hK : 3 ≤ K)
    (p i : Fin (K - 3)) (micro : Fin (theorem8Period K))
    (ends : Fin K → Bool)
    (hcontrol : ends (theorem8PhaseControlHead K hK p) = false)
    (hordinary : ends (theorem8OrdinaryHead K hK i) = false)
    (hmicro : micro.val < theorem8PhaseSpeed K p)
    (hnotlast : micro.val + 1 ≠ theorem8PhaseSpeed K p)
    (hpi : p.val ≤ i.val) :
    theorem8Moves K hK (.compare p micro) ends
      (theorem8OrdinaryHead K hK i) = false := by
  have hne := theorem8OrdinaryHead_ne_candidate K hK p i hpi
  simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
    theorem8CompareRawMoves, hcontrol, hordinary, hmicro, hnotlast, hne]

/-- The state decoder of one successor exposes the next comparison control. -/
theorem ckNext_control (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) :
    ((theorem8StateEquiv K).symm (ckNext K hK w c).state).1 =
      theorem8NextControl K hK
        ((theorem8StateEquiv K).symm c.state).1
        (endPattern (observe false w c)) := by
  simp [ckNext, theorem8Action]

/-- The state decoder of one successor exposes the updated failure bit. -/
theorem ckNext_bad (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) :
    ((theorem8StateEquiv K).symm (ckNext K hK w c).state).2 =
      theorem8NextFailure K hK
        ((theorem8StateEquiv K).symm c.state).1
        ((theorem8StateEquiv K).symm c.state).2
        (observe false w c) (endPattern (observe false w c)) := by
  simp [ckNext, theorem8Action]

/-- The successor position is the old position plus the scheduled move bit. -/
theorem ckNext_pos_eq (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) (i : Fin K) :
    (ckNext K hK w c).pos i =
      c.pos i +
        (theorem8Moves K hK ((theorem8StateEquiv K).symm c.state).1
          (endPattern (observe false w c)) i).toNat := rfl

/-- Consecutive orbit configurations are related by the total successor function. -/
theorem ckRun_succ (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) (t : ℕ) :
    ckRun K hK w (t + 1) = ckNext K hK w (ckRun K hK w t) := by
  simp only [ckRun, Function.iterate_succ_apply']

/-- The control decoder follows the local control transition along the orbit. -/
theorem ckRun_control_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    ckCtl K hK w (t + 1) =
      theorem8NextControl K hK (ckCtl K hK w t)
        (endPattern (observe false w (ckRun K hK w t))) := by
  change ((theorem8StateEquiv K).symm
      (ckRun K hK w (t + 1)).state).1 =
    theorem8NextControl K hK
      (((theorem8StateEquiv K).symm (ckRun K hK w t).state).1)
      (endPattern (observe false w (ckRun K hK w t)))
  rw [ckRun_succ]
  exact ckNext_control K hK w (ckRun K hK w t)

/-- The failure decoder follows the local failure transition along the orbit. -/
theorem ckRun_bad_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    ckBad K hK w (t + 1) =
      theorem8NextFailure K hK (ckCtl K hK w t) (ckBad K hK w t)
        (observe false w (ckRun K hK w t))
        (endPattern (observe false w (ckRun K hK w t))) := by
  change ((theorem8StateEquiv K).symm
      (ckRun K hK w (t + 1)).state).2 =
    theorem8NextFailure K hK
      (((theorem8StateEquiv K).symm (ckRun K hK w t).state).1)
      (((theorem8StateEquiv K).symm (ckRun K hK w t).state).2)
      (observe false w (ckRun K hK w t))
      (endPattern (observe false w (ckRun K hK w t)))
  rw [ckRun_succ]
  exact ckNext_bad K hK w (ckRun K hK w t)

/-! The arithmetic of the phase endpoints. -/

private theorem phaseTri_bound (K i : ℕ) (hi : i < K - 3) :
    theorem8Triangular (i + 1) ≤ midCount K - 1 := by
  have ha : i + 1 ≤ K - 2 := by omega
  have hb : i ≤ K - 3 := by omega
  have hm := Nat.mul_le_mul ha hb
  have ht : theorem8Triangular (i + 1) ≤ (K - 2).choose 2 := by
    unfold theorem8Triangular
    rw [Nat.add_sub_cancel, Nat.choose_two_right]
    exact Nat.div_le_div_right hm
  unfold midCount
  omega

theorem phaseCandidate_end (K n : ℕ) (p : Fin (K - 3)) :
    theorem8Start n (p.val + 1) +
      theorem8Block n * theorem8PhaseSpeed K p = theorem8Tail K n := by
  have ht := phaseTri_bound K p.val p.isLt
  have hm : 1 ≤ midCount K := by unfold midCount; omega
  have hs : theorem8PhaseSpeed K p + theorem8Triangular (p.val + 1) =
      2 * midCount K := by
    unfold theorem8PhaseSpeed
    omega
  have hcoef : 1 + theorem8Triangular (p.val + 1) +
      theorem8PhaseSpeed K p = 2 * midCount K + 1 := by omega
  calc
    _ = theorem8Block n * (1 + theorem8Triangular (p.val + 1) +
          theorem8PhaseSpeed K p) := by unfold theorem8Start; ring
    _ = theorem8Block n * (2 * midCount K + 1) :=
      congrArg (fun x : ℕ => theorem8Block n * x) hcoef
    _ = theorem8Tail K n := rfl

def phaseOrdBase (n p i : ℕ) : ℕ :=
  theorem8Block n * (p + 1 + theorem8Triangular (i + 1))

theorem phaseOrd_end_le (K n p i : ℕ) (hpi : p ≤ i) (hi : i < K - 3) :
    phaseOrdBase n p i + theorem8Block n ≤ theorem8Tail K n := by
  have ht := phaseTri_bound K i hi
  have hm : 1 ≤ midCount K := by unfold midCount; omega
  have hiT : i ≤ theorem8Triangular (i + 1) := by
    rw [theorem8Triangular_succ]
    omega
  have hc : p + 1 + theorem8Triangular (i + 1) + 1 ≤ 2 * midCount K + 1 := by
    omega
  calc
    _ = theorem8Block n * (p + 1 + theorem8Triangular (i + 1) + 1) := by
      unfold phaseOrdBase
      ring
    _ ≤ theorem8Tail K n := Nat.mul_le_mul_left (theorem8Block n) hc

private theorem phaseStart_clock (K n : ℕ) (hK : 3 ≤ K) (p : ℕ)
    (h : Fin K) (hh : h.val = K - 1) :
    theorem8PhaseStart K n hK p h = theorem8Length K n := by
  unfold theorem8PhaseStart
  rw [if_pos hh]

private theorem phaseStart_initControl (K n : ℕ) (hK : 3 ≤ K) (p : ℕ)
    (h : Fin K) (hh : h.val = K - 2) :
    theorem8PhaseStart K n hK p h =
      (if p = 0 then theorem8Tail K n else theorem8Length K n) := by
  have hn : h.val ≠ K - 1 := by omega
  unfold theorem8PhaseStart
  rw [if_neg hn, if_pos hh]

private theorem phaseStart_initCandidate (K n : ℕ) (hK : 3 ≤ K) (p : ℕ)
    (h : Fin K) (hh : h.val = K - 3) :
    theorem8PhaseStart K n hK p h =
      (if p = 0 then theorem8Block n
       else if p = 1 then theorem8Tail K n else theorem8Length K n) := by
  have hn : h.val ≠ K - 1 := by omega
  have hn' : h.val ≠ K - 2 := by omega
  unfold theorem8PhaseStart
  rw [if_neg hn, if_neg hn', if_pos hh]

private theorem phaseStart_ordinary (K n : ℕ) (hK : 3 ≤ K) (p : ℕ)
    (h : Fin K) (hh : h.val < K - 3) :
    theorem8PhaseStart K n hK p h =
      (if p ≤ h.val + 1 then
        theorem8Block n * (1 + theorem8Triangular (h.val + 1) + p)
       else if p = h.val + 2 then theorem8Tail K n else theorem8Length K n) := by
  have hn : h.val ≠ K - 1 := by omega
  have hn' : h.val ≠ K - 2 := by omega
  have hn'' : h.val ≠ K - 3 := by omega
  unfold theorem8PhaseStart
  rw [if_neg hn, if_neg hn', if_neg hn'']

theorem phaseStart_candidate_pair (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) :
    (theorem8PhaseStart K n hK p.val (theorem8PhaseCandidateHead K hK p),
     theorem8PhaseStart K n hK (p.val + 1) (theorem8PhaseCandidateHead K hK p)) =
      (theorem8Start n (p.val + 1), theorem8Tail K n) := by
  let h := theorem8PhaseCandidateHead K hK p
  change (theorem8PhaseStart K n hK p.val h,
    theorem8PhaseStart K n hK (p.val + 1) h) = _
  have hv : h.val = (if p.val = 0 then K - 3 else p.val - 1) :=
    phaseCandidate_val K hK p
  have hp : p.val < K - 3 := p.isLt
  by_cases hz : p.val = 0
  · have hh : h.val = K - 3 := hv.trans (if_pos hz)
    rw [phaseStart_initCandidate K n hK p.val h hh,
      phaseStart_initCandidate K n hK (p.val + 1) h hh]
    simp [hz, theorem8Start, theorem8Triangular]
  · have hh : h.val = p.val - 1 := hv.trans (if_neg hz)
    have hord : h.val < K - 3 := by omega
    have he : h.val + 1 = p.val := by omega
    have hle : p.val ≤ h.val + 1 := by omega
    have hnle : ¬ p.val + 1 ≤ h.val + 1 := by omega
    have htwo : p.val + 1 = h.val + 2 := by omega
    rw [phaseStart_ordinary K n hK p.val h hord,
      phaseStart_ordinary K n hK (p.val + 1) h hord,
      if_pos hle, if_neg hnle, if_pos htwo]
    simp only [theorem8Start, he, theorem8Triangular_succ p.val, Nat.add_assoc]

theorem phaseStart_control_pair (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) :
    (theorem8PhaseStart K n hK p.val (theorem8PhaseControlHead K hK p),
     theorem8PhaseStart K n hK (p.val + 1) (theorem8PhaseControlHead K hK p)) =
      (theorem8Tail K n, theorem8Length K n) := by
  let h := theorem8PhaseControlHead K hK p
  change (theorem8PhaseStart K n hK p.val h,
    theorem8PhaseStart K n hK (p.val + 1) h) = _
  have hv : h.val =
      (if p.val = 0 then K - 2 else if p.val = 1 then K - 3 else p.val - 2) :=
    phaseControl_val K hK p
  have hp : p.val < K - 3 := p.isLt
  by_cases hz : p.val = 0
  · have hh : h.val = K - 2 := hv.trans (if_pos hz)
    rw [phaseStart_initControl K n hK p.val h hh,
      phaseStart_initControl K n hK (p.val + 1) h hh]
    simp [hz]
  · by_cases ho : p.val = 1
    · have hh : h.val = K - 3 := by
        rw [if_neg hz, if_pos ho] at hv
        exact hv
      rw [phaseStart_initCandidate K n hK p.val h hh,
        phaseStart_initCandidate K n hK (p.val + 1) h hh]
      simp [ho]
    · have hh : h.val = p.val - 2 := by
        rw [if_neg hz, if_neg ho] at hv
        exact hv
      have hord : h.val < K - 3 := by omega
      have hnle : ¬ p.val ≤ h.val + 1 := by omega
      have he : p.val = h.val + 2 := by omega
      have hnle' : ¬ p.val + 1 ≤ h.val + 1 := by omega
      have hne : p.val + 1 ≠ h.val + 2 := by omega
      rw [phaseStart_ordinary K n hK p.val h hord,
        phaseStart_ordinary K n hK (p.val + 1) h hord,
        if_neg hnle, if_pos he, if_neg hnle', if_neg hne]

theorem phaseStart_ordinary_pair (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (h : Fin K) (ha : p.val ≤ h.val ∧ h.val < K - 3) :
    (theorem8PhaseStart K n hK p.val h,
     theorem8PhaseStart K n hK (p.val + 1) h) =
      (phaseOrdBase n p.val h.val, phaseOrdBase n p.val h.val + theorem8Block n) := by
  have hb : p.val ≤ h.val + 1 := by omega
  have hc : p.val + 1 ≤ h.val + 1 := by omega
  rw [phaseStart_ordinary K n hK p.val h ha.2,
    phaseStart_ordinary K n hK (p.val + 1) h ha.2,
    if_pos hb, if_pos hc]
  apply Prod.ext
  · change theorem8Block n * (1 + theorem8Triangular (h.val + 1) + p.val) =
      phaseOrdBase n p.val h.val
    unfold phaseOrdBase
    ring
  · change theorem8Block n * (1 + theorem8Triangular (h.val + 1) + (p.val + 1)) =
      phaseOrdBase n p.val h.val + theorem8Block n
    unfold phaseOrdBase
    ring

theorem phaseStart_inactive_pair (K n : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (h : Fin K)
    (hc : h ≠ theorem8PhaseCandidateHead K hK p)
    (hd : h ≠ theorem8PhaseControlHead K hK p)
    (ha : ¬ (p.val ≤ h.val ∧ h.val < K - 3)) :
    (theorem8PhaseStart K n hK p.val h,
     theorem8PhaseStart K n hK (p.val + 1) h) =
      (theorem8Length K n, theorem8Length K n) := by
  have hnc : h.val ≠ (if p.val = 0 then K - 3 else p.val - 1) := by
    intro hv
    exact hc (Fin.ext (hv.trans (phaseCandidate_val K hK p).symm))
  have hnd : h.val ≠ (if p.val = 0 then K - 2
      else if p.val = 1 then K - 3 else p.val - 2) := by
    intro hv
    exact hd (Fin.ext (hv.trans (phaseControl_val K hK p).symm))
  have hh : h.val < K := h.isLt
  by_cases hclock : h.val = K - 1
  · rw [phaseStart_clock K n hK p.val h hclock,
      phaseStart_clock K n hK (p.val + 1) h hclock]
  · by_cases hinit : h.val = K - 2
    · have hz : p.val ≠ 0 := by
        intro he
        apply hnd
        rw [if_pos he]
        exact hinit
      have hz' : p.val + 1 ≠ 0 := by omega
      rw [phaseStart_initControl K n hK p.val h hinit,
        phaseStart_initControl K n hK (p.val + 1) h hinit,
        if_neg hz, if_neg hz']
    · by_cases hinit' : h.val = K - 3
      · have hz : p.val ≠ 0 := by
          intro he
          apply hnc
          rw [if_pos he]
          exact hinit'
        have ho : p.val ≠ 1 := by
          intro he
          apply hnd
          rw [if_neg hz, if_pos he]
          exact hinit'
        have hz' : p.val + 1 ≠ 0 := by omega
        have ho' : p.val + 1 ≠ 1 := by omega
        rw [phaseStart_initCandidate K n hK p.val h hinit',
          phaseStart_initCandidate K n hK (p.val + 1) h hinit',
          if_neg hz, if_neg ho, if_neg hz', if_neg ho']
      · have hsmall : h.val < K - 3 := by omega
        have hlt : h.val < p.val := by
          by_contra hn
          exact ha ⟨by omega, hsmall⟩
        have hz : p.val ≠ 0 := by omega
        have hn : p.val ≠ h.val + 1 := by
          intro he
          apply hnc
          rw [if_neg hz]
          omega
        have hn' : p.val ≠ h.val + 2 := by
          intro he
          have ho : p.val ≠ 1 := by omega
          apply hnd
          rw [if_neg hz, if_neg ho]
          omega
        have hle : ¬ p.val ≤ h.val + 1 := by omega
        have hle' : ¬ p.val + 1 ≤ h.val + 1 := by omega
        have he' : p.val + 1 ≠ h.val + 2 := by omega
        rw [phaseStart_ordinary K n hK p.val h hsmall,
          phaseStart_ordinary K n hK (p.val + 1) h hsmall,
          if_neg hle, if_neg hn', if_neg hle', if_neg he']

#print axioms theorem8PhaseSpeed_pos
#print axioms theorem8PhaseCandidate_ne_control
#print axioms theorem8OrdinaryHead_ne_candidate
#print axioms theorem8NextControl_compare_micro
#print axioms theorem8NextFailure_compare_micro
#print axioms theorem8Mismatch_observe
#print axioms theorem8CompareCandidate_moves
#print axioms theorem8CompareControl_moves
#print axioms theorem8CompareControl_stays
#print axioms theorem8CompareOrdinary_moves
#print axioms theorem8CompareOrdinary_stays
#print axioms ckNext_control
#print axioms ckNext_bad
#print axioms ckNext_pos_eq
#print axioms ckRun_succ
#print axioms ckRun_control_succ
#print axioms ckRun_bad_succ

end Agafonov.MultiheadLanguage
