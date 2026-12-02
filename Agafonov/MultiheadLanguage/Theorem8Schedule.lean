import Agafonov.MultiheadLanguage.ChecksK
import Mathlib.Tactic.Ring

/-!
# The length-controlled schedule for the cell equations

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. This module records the zero-based head roles,
the preface endpoint, and the role changes between comparison phases.
-/

namespace Agafonov.MultiheadLanguage

/-- The length of one unscaled block. -/
def theorem8Block (n : ℕ) : ℕ := 2 * n

/-- The number of ordinary steps in one preface period. -/
def theorem8Period (K : ℕ) : ℕ := 2 * (midCount K + 1)

/-- The required input length for parameter n. -/
def theorem8Length (K n : ℕ) : ℕ := 4 * n * (midCount K + 1)

/-- The beginning of the common right-hand comparison block. -/
def theorem8Tail (K n : ℕ) : ℕ := 2 * n * (2 * midCount K + 1)

/-- The triangular offset used for the ordinary heads. -/
def theorem8Triangular (i : ℕ) : ℕ := i * (i - 1) / 2

/-- The beginning of the i-th ordinary left-hand block. -/
def theorem8Start (n i : ℕ) : ℕ :=
  theorem8Block n * (1 + theorem8Triangular i)

/-- The number of candidate moves in one macrostep of phase p. -/
def theorem8PhaseSpeed (K : ℕ) (p : Fin (K - 3)) : ℕ :=
  2 * midCount K - theorem8Triangular (p.val + 1)

/-- The clock is the last head. -/
def theorem8ClockHead (K : ℕ) (_hK : 3 ≤ K) : Fin K :=
  ⟨K - 1, by omega⟩

/-- The candidate head used before the first comparison phase. -/
def theorem8InitialCandidateHead (K : ℕ) (_hK : 3 ≤ K) : Fin K :=
  ⟨K - 3, by omega⟩

/-- The first control head used before the first comparison phase. -/
def theorem8InitialControlHead (K : ℕ) (_hK : 3 ≤ K) : Fin K :=
  ⟨K - 2, by omega⟩

/-- The ordinary head indexed by the corresponding paper index minus one. -/
def theorem8OrdinaryHead (K : ℕ) (_hK : 3 ≤ K)
    (i : Fin (K - 3)) : Fin K :=
  ⟨i.val, by omega⟩

/-- The control head at the beginning of a comparison phase. -/
def theorem8PhaseControlHead (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) : Fin K :=
  if hp : p.val = 0 then theorem8InitialControlHead K hK
  else if hp : p.val = 1 then theorem8InitialCandidateHead K hK
  else ⟨p.val - 2, by omega⟩

/-- The candidate head at the beginning of a comparison phase. -/
def theorem8PhaseCandidateHead (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) : Fin K :=
  if hp : p.val = 0 then theorem8InitialCandidateHead K hK
  else ⟨p.val - 1, by omega⟩

/-- The control head for the final, unscaled comparison. -/
def theorem8LastControlHead (K : ℕ) (hK : 3 ≤ K) : Fin K :=
  if h : K = 3 then theorem8InitialControlHead K hK
  else theorem8PhaseCandidateHead K hK ⟨K - 4, by omega⟩

/-- The candidate head for the final, unscaled comparison. -/
def theorem8LastCandidateHead (K : ℕ) (hK : 3 ≤ K) : Fin K :=
  if h : K = 3 then theorem8InitialCandidateHead K hK
  else theorem8OrdinaryHead K hK ⟨K - 4, by omega⟩

/-- The endpoint positions of the preface, expressed in the zero-based
convention of Model.lean. Every ordinary head i is at
2n(1 + T_(i+1)); the candidate is at 2n, the first control at Y,
and the clock at the right endmarker. -/
def theorem8PrefaceEndpoint (K n : ℕ) (_hK : 3 ≤ K) (h : Fin K) : ℕ :=
  if h.val = K - 1 then theorem8Length K n
  else if h.val = K - 3 then theorem8Block n
  else if h.val = K - 2 then theorem8Tail K n
  else theorem8Start n (h.val + 1)

/-- A valid input length is an even number of preface periods. -/
theorem theorem8_length_period_identity (K n : ℕ) :
    theorem8Length K n = theorem8Block n * theorem8Period K := by
  unfold theorem8Length theorem8Block theorem8Period
  ring

/-- The clock reaches the endmarker one block after the common tail begins. -/
theorem theorem8_tail_plus_block_identity (K n : ℕ) :
    theorem8Tail K n + theorem8Block n = theorem8Length K n := by
  unfold theorem8Tail theorem8Block theorem8Length
  ring

/-- No phase requires more than one preface period of candidate moves. -/
theorem theorem8_phase_speed_le_period (K : ℕ) (p : Fin (K - 3)) :
    theorem8PhaseSpeed K p ≤ theorem8Period K := by
  unfold theorem8PhaseSpeed theorem8Period theorem8Triangular
  omega

/-- The clock endpoint in the preface schedule. -/
theorem theorem8_preface_clock_position (K n : ℕ) (hK : 3 ≤ K) :
    theorem8PrefaceEndpoint K n hK (theorem8ClockHead K hK) =
      theorem8Length K n := by
  simp [theorem8PrefaceEndpoint, theorem8ClockHead]

/-- The initial candidate endpoint in the preface schedule. -/
theorem theorem8_preface_candidate_position (K n : ℕ) (hK : 3 ≤ K) :
    theorem8PrefaceEndpoint K n hK (theorem8InitialCandidateHead K hK) =
      theorem8Block n := by
  have hclock : K - 3 ≠ K - 1 := by omega
  have hcontrol : K - 3 ≠ K - 2 := by omega
  simp [theorem8PrefaceEndpoint, theorem8InitialCandidateHead, hclock]

/-- The first control endpoint in the preface schedule. -/
theorem theorem8_preface_control_position (K n : ℕ) (hK : 3 ≤ K) :
    theorem8PrefaceEndpoint K n hK (theorem8InitialControlHead K hK) =
      theorem8Tail K n := by
  have hclock : K - 2 ≠ K - 1 := by omega
  have hcand : K - 2 ≠ K - 3 := by omega
  simp [theorem8PrefaceEndpoint, theorem8InitialControlHead, hclock, hcand]

/-- The ordinary-head endpoints in the preface schedule. -/
theorem theorem8_preface_ordinary_position (K n : ℕ) (hK : 3 ≤ K)
    (i : Fin (K - 3)) :
    theorem8PrefaceEndpoint K n hK (theorem8OrdinaryHead K hK i) =
      theorem8Start n (i.val + 1) := by
  have hclock : i.val ≠ K - 1 := by omega
  have hcand : i.val ≠ K - 3 := by omega
  have hcontrol : i.val ≠ K - 2 := by omega
  simp [theorem8PrefaceEndpoint, theorem8OrdinaryHead,
    hclock, hcand, hcontrol]

/-- At a phase boundary the old candidate takes over as the next control. -/
theorem theorem8_phase_candidate_becomes_control (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (hp : p.val + 1 < K - 3) :
    theorem8PhaseCandidateHead K hK p =
      theorem8PhaseControlHead K hK ⟨p.val + 1, hp⟩ := by
  apply Fin.ext
  simp [theorem8PhaseCandidateHead, theorem8PhaseControlHead]

/-- The ordinary head indexed by the current phase becomes the next candidate. -/
theorem theorem8_phase_next_candidate (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (hp : p.val + 1 < K - 3) :
    theorem8PhaseCandidateHead K hK ⟨p.val + 1, hp⟩ =
      theorem8OrdinaryHead K hK p := by
  apply Fin.ext
  simp [theorem8PhaseCandidateHead, theorem8OrdinaryHead]

#print axioms theorem8_length_period_identity
#print axioms theorem8_tail_plus_block_identity
#print axioms theorem8_phase_speed_le_period
#print axioms theorem8_preface_clock_position
#print axioms theorem8_preface_candidate_position
#print axioms theorem8_preface_control_position
#print axioms theorem8_preface_ordinary_position
#print axioms theorem8_phase_candidate_becomes_control
#print axioms theorem8_phase_next_candidate

end Agafonov.MultiheadLanguage

