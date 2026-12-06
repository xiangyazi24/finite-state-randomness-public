module
public import Agafonov.MultiheadLanguage.Theorem8Run
@[expose] public section

/-!
# Phase claims for the cell-equation recognizer

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), Theorem 8. The run of `checksMachine` on a word of valid
length `4 n (m + 1)` consists of the preface (the clock head scans the word while the other
heads follow the periodic schedule), the `K - 3` comparison phases, and the closing comparison.
This module states the exact content of each stage as a proposition about the orbit `ckRun`;
the stages are proved separately and assembled into the language equality.

Notation: `B = 2 n` is the block length, `Y = B (2 m + 1)` the beginning of the common
right-hand block, `N = 4 n (m + 1) = Y + B` the word length, `T i = i (i - 1) / 2`.
At the beginning of phase `p` the head `h` stands at `theorem8PhaseStart K n hK p h`: an
ordinary head `h` has made `min p (h + 1)` block moves, becomes the candidate in phase
`h + 1` (it then travels to `Y`) and the control in phase `h + 2` (it then travels to `N`).
-/

namespace Agafonov.MultiheadLanguage

/-- The control part of the state of `checksMachine` at time `t`. -/
noncomputable def ckCtl (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) (t : ℕ) :
    Theorem8Control K :=
  ((theorem8StateEquiv K).symm (ckRun K hK w t).state).1

/-- The sticky failure bit at time `t`. -/
noncomputable def ckBad (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) (t : ℕ) : Bool :=
  ((theorem8StateEquiv K).symm (ckRun K hK w t).state).2

/-- The head positions at the beginning of comparison phase `p`, for `p ≤ K - 3`; phase
`K - 3` is the closing comparison. -/
def theorem8PhaseStart (K n : ℕ) (_hK : 3 ≤ K) (p : ℕ) (h : Fin K) : ℕ :=
  if h.val = K - 1 then theorem8Length K n
  else if h.val = K - 2 then (if p = 0 then theorem8Tail K n else theorem8Length K n)
  else if h.val = K - 3 then
    (if p = 0 then theorem8Block n
     else if p = 1 then theorem8Tail K n else theorem8Length K n)
  else if p ≤ h.val + 1 then
    theorem8Block n * (1 + theorem8Triangular (h.val + 1) + p)
  else if p = h.val + 2 then theorem8Tail K n
  else theorem8Length K n

/-- The control at the beginning of phase `p`: comparison phase `p`, or the closing comparison
when `p = K - 3`. -/
def theorem8PhaseControl (K : ℕ) (_hK : 3 ≤ K) (p : ℕ) : Theorem8Control K :=
  if hp : p < K - 3 then .compare ⟨p, hp⟩ (theorem8MicroZero K) else .finalCompare

/-- The cell equations checked in phase `p` (`p < K - 3`): the scaled equation of index
`p + 1`, and the unscaled equations of index `p + 1 + T (i + 1)` for the ordinary heads
`i` with `p ≤ i < K - 3`. -/
def theorem8PhaseEq (K n : ℕ) (w : List (SigmaK K)) (p : ℕ) : Prop :=
  (∀ q, q < theorem8Block n * (2 * midCount K - theorem8Triangular (p + 1)) →
    trackAt w (theorem8Block n * (1 + theorem8Triangular (p + 1)) + q) (midCount K + p + 2) =
      trackAt w (theorem8Tail K n + q / (2 * midCount K - theorem8Triangular (p + 1)))
        (midCount K + p + 2)) ∧
  (∀ i, p ≤ i → i + 3 < K → ∀ u, u < theorem8Block n →
    trackAt w (theorem8Block n * (p + 1 + theorem8Triangular (i + 1)) + u)
        (p + 2 + theorem8Triangular (i + 1)) =
      trackAt w (theorem8Tail K n + u) (p + 2 + theorem8Triangular (i + 1)))

/-- The cell equation checked by the closing comparison: the unscaled equation of index `m`. -/
def theorem8ClosingEq (K n : ℕ) (w : List (SigmaK K)) : Prop :=
  ∀ u, u < theorem8Block n →
    trackAt w (theorem8Block n * midCount K + u) (midCount K + 1) =
      trackAt w (theorem8Tail K n + u) (midCount K + 1)

/-- The preface on a word of valid length: after `N + 1` steps the machine is at the
beginning of the first comparison phase, and the failure bit records the first equation. -/
def PrefaceClaim (K : ℕ) (hK : 3 ≤ K) : Prop :=
  ∀ (w : List (SigmaK K)) (n : ℕ), 1 ≤ n → w.length = theorem8Length K n →
    (∀ t, t ≤ theorem8Length K n → (checksMachine K hK).halt (ckRun K hK w t).state = none) ∧
    ckCtl K hK w (theorem8Length K n + 1) = theorem8PhaseControl K hK 0 ∧
    (∀ h, (ckRun K hK w (theorem8Length K n + 1)).pos h = theorem8PhaseStart K n hK 0 h) ∧
    (ckBad K hK w (theorem8Length K n + 1) = true ↔
      ¬ ∀ s, s < theorem8Length K n →
        trackAt w s 0 = trackAt w (s / theorem8Period K) 1)

/-- Words whose length is not of the form `4 n (m + 1)` with `n ≥ 1` are rejected. -/
def PrefaceRejectClaim (K : ℕ) (hK : 3 ≤ K) : Prop :=
  ∀ w : List (SigmaK K), (¬ ∃ n, 1 ≤ n ∧ w.length = theorem8Length K n) →
    w ∉ language false (checksMachine K hK)

/-- One comparison phase `p < K - 3` on a word of valid length: from the beginning of the phase
the machine reaches the beginning of phase `p + 1` without halting, and the failure bit
absorbs the equations of the phase. -/
def PhaseClaim (K : ℕ) (hK : 3 ≤ K) : Prop :=
  ∀ (w : List (SigmaK K)) (n : ℕ), 1 ≤ n → w.length = theorem8Length K n →
    ∀ (τ p : ℕ), p < K - 3 → ckCtl K hK w τ = theorem8PhaseControl K hK p →
      (∀ h, (ckRun K hK w τ).pos h = theorem8PhaseStart K n hK p h) →
      ∃ τ', τ < τ' ∧
        (∀ s, τ ≤ s → s < τ' → (checksMachine K hK).halt (ckRun K hK w s).state = none) ∧
        ckCtl K hK w τ' = theorem8PhaseControl K hK (p + 1) ∧
        (∀ h, (ckRun K hK w τ').pos h = theorem8PhaseStart K n hK (p + 1) h) ∧
        (ckBad K hK w τ' = true ↔
          (ckBad K hK w τ = true ∨ ¬ theorem8PhaseEq K n w p))

/-- The closing comparison: from the beginning of phase `K - 3` the machine halts, accepting
exactly when no failure was recorded and the last equation holds. -/
def ClosingClaim (K : ℕ) (hK : 3 ≤ K) : Prop :=
  ∀ (w : List (SigmaK K)) (n : ℕ), 1 ≤ n → w.length = theorem8Length K n →
    ∀ τ : ℕ, ckCtl K hK w τ = theorem8PhaseControl K hK (K - 3) →
      (∀ h, (ckRun K hK w τ).pos h = theorem8PhaseStart K n hK (K - 3) h) →
      ∃ τ', τ < τ' ∧
        (∀ s, τ ≤ s → s < τ' → (checksMachine K hK).halt (ckRun K hK w s).state = none) ∧
        ∃ b, (checksMachine K hK).halt (ckRun K hK w τ').state = some b ∧
          (b = true ↔ (ckBad K hK w τ = false ∧ theorem8ClosingEq K n w))

end Agafonov.MultiheadLanguage
