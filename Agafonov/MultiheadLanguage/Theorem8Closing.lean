module
public import Agafonov.MultiheadLanguage.Theorem8Claims
@[expose] public section

/-!
# The final comparison stage of the cell-equation recognizer

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. The last candidate and control heads traverse the
two final blocks in lockstep. Their sticky failure bit records exactly
the final unscaled cell equation.
-/

namespace Agafonov.MultiheadLanguage

private theorem theorem8_closing_offset (K : ℕ) (hK : 3 ≤ K) :
    1 + theorem8Triangular (K - 3) + (K - 3) = midCount K := by
  have htri : theorem8Triangular (K - 3) = (K - 3).choose 2 := by
    unfold theorem8Triangular
    rw [← Nat.choose_two_right]
  have hsub : K - 2 = (K - 3) + 1 := by omega
  have hrec := Nat.choose_succ_succ' (K - 3) 1
  have hrec' : (K - 2).choose 2 =
      (K - 3).choose 2 + (K - 3) := by
    rw [hsub]
    simpa [Nat.choose_one_right, Nat.add_comm] using hrec
  unfold midCount
  rw [htri, hrec']
  omega

/-- At the closing stage the last control head is at the common tail.
This includes the exceptional three-head case. -/
private theorem theorem8_closing_control_start (K n : ℕ) (hK : 3 ≤ K) :
    theorem8PhaseStart K n hK (K - 3) (theorem8LastControlHead K hK) =
      theorem8Tail K n := by
  by_cases hthree : K = 3
  · subst K
    simp [theorem8PhaseStart, theorem8LastControlHead,
      theorem8InitialControlHead]
  · by_cases hfour : K = 4
    · subst K
      simp [theorem8PhaseStart, theorem8LastControlHead,
        theorem8PhaseCandidateHead, theorem8InitialCandidateHead]
    ·
      have hzero : K - 4 ≠ 0 := by omega
      have hhead : theorem8LastControlHead K hK =
          ⟨K - 5, by omega⟩ := by
        apply Fin.ext
        simp [theorem8LastControlHead, hthree,
          theorem8PhaseCandidateHead, hzero]
        omega
      rw [hhead]
      have hnotOne : K - 5 ≠ K - 1 := by omega
      have hnotTwo : K - 5 ≠ K - 2 := by omega
      have hnotThree : K - 5 ≠ K - 3 := by omega
      have hnotBefore : ¬ K - 3 ≤ K - 5 + 1 := by omega
      have hafter : K - 3 = K - 5 + 2 := by omega
      simp only [theorem8PhaseStart, ite_eq_right hnotOne, ite_eq_right hnotTwo,
        ite_eq_right hnotThree, ite_eq_right hnotBefore, ite_eq_left hafter]

/-- At the closing stage the last candidate is at the left endpoint
of the final unscaled block. -/
private theorem theorem8_closing_candidate_start (K n : ℕ) (hK : 3 ≤ K) :
    theorem8PhaseStart K n hK (K - 3) (theorem8LastCandidateHead K hK) =
      theorem8Block n * midCount K := by
  by_cases hthree : K = 3
  · subst K
    simp [theorem8PhaseStart, theorem8LastCandidateHead,
      theorem8InitialCandidateHead, theorem8Block, midCount]
  · have hhead : theorem8LastCandidateHead K hK =
        ⟨K - 4, by omega⟩ := by
      apply Fin.ext
      simp [theorem8LastCandidateHead, hthree, theorem8OrdinaryHead]
    rw [hhead]
    have hnotOne : K - 4 ≠ K - 1 := by omega
    have hnotTwo : K - 4 ≠ K - 2 := by omega
    have hnotThree : K - 4 ≠ K - 3 := by omega
    have hbefore : K - 3 ≤ K - 4 + 1 := by omega
    have hplus : K - 4 + 1 = K - 3 := by omega
    calc
      theorem8PhaseStart K n hK (K - 3) ⟨K - 4, by omega⟩ =
          theorem8Block n *
            (1 + theorem8Triangular (K - 3) + (K - 3)) := by
        simp only [theorem8PhaseStart, ite_eq_right hnotOne, ite_eq_right hnotTwo,
          ite_eq_right hnotThree, ite_eq_left hbefore]
        rw [hplus]
      _ = theorem8Block n * midCount K := by
        rw [theorem8_closing_offset K hK]

/-- The orbit advances by the total successor function at every time. -/
private theorem ckRun_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    ckRun K hK w (t + 1) = ckNext K hK w (ckRun K hK w t) := by
  simp only [ckRun, Function.iterate_succ_apply']

/-- The projected phase control follows the control transition table. -/
private theorem ckCtl_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    ckCtl K hK w (t + 1) =
      theorem8NextControl K hK (ckCtl K hK w t)
        (endPattern (observe false w (ckRun K hK w t))) := by
  change ((theorem8StateEquiv K).symm
    (ckRun K hK w (t + 1)).state).1 = _
  rw [ckRun_succ]
  simp [ckCtl, ckNext, theorem8Action]

/-- The sticky failure bit follows the failure transition table. -/
private theorem ckBad_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    ckBad K hK w (t + 1) =
      theorem8NextFailure K hK (ckCtl K hK w t) (ckBad K hK w t)
        (observe false w (ckRun K hK w t))
        (endPattern (observe false w (ckRun K hK w t))) := by
  change ((theorem8StateEquiv K).symm
    (ckRun K hK w (t + 1)).state).2 = _
  rw [ckRun_succ]
  simp [ckBad, ckNext, theorem8Action, ckCtl]

/-- Each head position in the orbit is updated by the prescribed
oblivious movement mask. -/
private theorem ckRun_pos_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (i : Fin K) :
    (ckRun K hK w (t + 1)).pos i =
      (ckRun K hK w t).pos i +
        (theorem8Moves K hK (ckCtl K hK w t)
          (endPattern (observe false w (ckRun K hK w t))) i).toNat := by
  rw [ckRun_succ]
  simp [ckNext, theorem8Action, ckCtl]

private theorem endPattern_false_of_pos_lt {K : ℕ}
    (w : List (SigmaK K)) (c : Config K (theorem8StateCount K))
    (i : Fin K) (hpos : c.pos i < w.length) :
    endPattern (observe false w c) i = false := by
  change (w[c.pos i]?).isNone = false
  have hne : w[c.pos i]? ≠ none := by
    intro he
    have hge := List.getElem?_eq_none_iff.mp he
    omega
  cases he : w[c.pos i]? with
  | none => exact (hne he).elim
  | some a => rfl

private theorem endPattern_true_of_pos_eq {K : ℕ}
    (w : List (SigmaK K)) (c : Config K (theorem8StateCount K))
    (i : Fin K) (hpos : c.pos i = w.length) :
    endPattern (observe false w c) i = true := by
  change (w[c.pos i]?).isNone = true
  rw [List.getElem?_eq_none (by omega)]
  rfl

private theorem checksMachine_halt_none_of_ckCtl
    (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) (t : ℕ)
    (hctl : ckCtl K hK w t = .finalCompare) :
    (checksMachine K hK).halt (ckRun K hK w t).state = none := by
  have hpair :
      (theorem8StateEquiv K).symm (ckRun K hK w t).state =
        (.finalCompare, ckBad K hK w t) := by
    apply Prod.ext
    · exact hctl
    · rfl
  have hstate :
      (ckRun K hK w t).state =
        theorem8StateEquiv K (.finalCompare, ckBad K hK w t) := by
    simpa using congrArg (theorem8StateEquiv K) hpair
  rw [hstate]
  simp [checksMachine]

private theorem checksMachine_halt_some_of_ckCtl
    (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) (t : ℕ)
    (hctl : ckCtl K hK w t = .done) :
    (checksMachine K hK).halt (ckRun K hK w t).state =
      some (Bool.not (ckBad K hK w t)) := by
  have hpair :
      (theorem8StateEquiv K).symm (ckRun K hK w t).state =
        (.done, ckBad K hK w t) := by
    apply Prod.ext
    · exact hctl
    · rfl
  have hstate :
      (ckRun K hK w t).state =
        theorem8StateEquiv K (.done, ckBad K hK w t) := by
    simpa using congrArg (theorem8StateEquiv K) hpair
  rw [hstate]
  simp [checksMachine]

private def closingMismatch (K n : ℕ) (w : List (SigmaK K)) (u : ℕ) : Prop :=
  trackAt w (theorem8Block n * midCount K + u) (midCount K + 1) ≠
    trackAt w (theorem8Tail K n + u) (midCount K + 1)

/-- The mismatch predicate at one closing microstep is exactly the
cell inequality read by the final equation. -/
private theorem closing_mismatch_view (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (n τ j : ℕ)
    (hcontrol : (ckRun K hK w (τ + j)).pos (theorem8LastControlHead K hK) =
      theorem8Tail K n + j)
    (hcandidate : (ckRun K hK w (τ + j)).pos (theorem8LastCandidateHead K hK) =
      theorem8Block n * midCount K + j) :
    theorem8Mismatch (observe false w (ckRun K hK w (τ + j)))
      (theorem8LastCandidateHead K hK) (theorem8LastControlHead K hK)
      (midCount K + 1) (midCount K + 1) = true ↔ closingMismatch K n w j := by
  have hread (i : Fin K) :
      theorem8ReadTrack ((observe false w (ckRun K hK w (τ + j))).letters i)
        (midCount K + 1) =
      trackAt w ((ckRun K hK w (τ + j)).pos i) (midCount K + 1) := by
    change theorem8ReadTrack (w[(ckRun K hK w (τ + j)).pos i]?)
      (midCount K + 1) = _
    unfold theorem8ReadTrack trackAt
    cases w[(ckRun K hK w (τ + j)).pos i]? <;> rfl
  unfold theorem8Mismatch closingMismatch
  rw [decide_eq_true_eq, hread (theorem8LastCandidateHead K hK),
    hread (theorem8LastControlHead K hK), hcandidate, hcontrol]

private def ClosingStage (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (n τ j : ℕ) : Prop :=
  ckCtl K hK w (τ + j) = .finalCompare ∧
  (ckRun K hK w (τ + j)).pos (theorem8LastControlHead K hK) =
    theorem8Tail K n + j ∧
  (ckRun K hK w (τ + j)).pos (theorem8LastCandidateHead K hK) =
    theorem8Block n * midCount K + j ∧
  (ckBad K hK w (τ + j) = true ↔
    ckBad K hK w τ = true ∨
      ∃ u, u < j ∧ closingMismatch K n w u)

/-- The two final heads advance in lockstep; the failure bit is the
initial failure bit or a mismatch among the comparisons already made. -/
private theorem closing_stage_invariant (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (n τ : ℕ)
    (hlen : w.length = theorem8Length K n)
    (hctl : ckCtl K hK w τ = theorem8PhaseControl K hK (K - 3))
    (hpos : ∀ h, (ckRun K hK w τ).pos h =
      theorem8PhaseStart K n hK (K - 3) h) :
    ∀ j, j ≤ theorem8Block n → ClosingStage K hK w n τ j := by
  have hctlStart : ckCtl K hK w τ = .finalCompare := by
    simpa [theorem8PhaseControl] using hctl
  have hcontrolStart :
      (ckRun K hK w τ).pos (theorem8LastControlHead K hK) =
        theorem8Tail K n := by
    calc
      (ckRun K hK w τ).pos (theorem8LastControlHead K hK) =
          theorem8PhaseStart K n hK (K - 3) (theorem8LastControlHead K hK) :=
        hpos _
      _ = theorem8Tail K n := theorem8_closing_control_start K n hK
  have hcandidateStart :
      (ckRun K hK w τ).pos (theorem8LastCandidateHead K hK) =
        theorem8Block n * midCount K := by
    calc
      (ckRun K hK w τ).pos (theorem8LastCandidateHead K hK) =
          theorem8PhaseStart K n hK (K - 3) (theorem8LastCandidateHead K hK) :=
        hpos _
      _ = theorem8Block n * midCount K :=
        theorem8_closing_candidate_start K n hK
  intro j
  induction j with
  | zero =>
      intro _hj
      simp [ClosingStage, hctlStart, hcontrolStart, hcandidateStart]
  | succ j ih =>
      intro hj
      have hjlt : j < theorem8Block n := by omega
      have hprev := ih (by omega)
      have hcontrolLt :
          (ckRun K hK w (τ + j)).pos (theorem8LastControlHead K hK) <
            w.length := by
        calc
          (ckRun K hK w (τ + j)).pos (theorem8LastControlHead K hK) =
              theorem8Tail K n + j := hprev.2.1
          _ < w.length := by
            calc
              theorem8Tail K n + j < theorem8Tail K n + theorem8Block n :=
                Nat.add_lt_add_left hjlt _
              _ = w.length := by
                rw [theorem8_tail_plus_block_identity, hlen]
      have hcandidateLt :
          (ckRun K hK w (τ + j)).pos (theorem8LastCandidateHead K hK) <
            w.length := by
        have hblock_le :
            theorem8Block n * midCount K ≤ theorem8Tail K n := by
          unfold theorem8Tail theorem8Block
          exact Nat.mul_le_mul_left (2 * n) (by omega)
        calc
          (ckRun K hK w (τ + j)).pos (theorem8LastCandidateHead K hK) =
              theorem8Block n * midCount K + j := hprev.2.2.1
          _ < theorem8Block n * midCount K + theorem8Block n :=
            Nat.add_lt_add_left hjlt _
          _ ≤ theorem8Tail K n + theorem8Block n :=
            add_le_add hblock_le le_rfl
          _ = w.length := by
            rw [theorem8_tail_plus_block_identity, hlen]
      have hendsControl :
          endPattern (observe false w (ckRun K hK w (τ + j)))
            (theorem8LastControlHead K hK) = false :=
        endPattern_false_of_pos_lt w (ckRun K hK w (τ + j))
          (theorem8LastControlHead K hK) hcontrolLt
      have hendsCandidate :
          endPattern (observe false w (ckRun K hK w (τ + j)))
            (theorem8LastCandidateHead K hK) = false :=
        endPattern_false_of_pos_lt w (ckRun K hK w (τ + j))
          (theorem8LastCandidateHead K hK) hcandidateLt
      have hmoveControl :
          theorem8Moves K hK .finalCompare
            (endPattern (observe false w (ckRun K hK w (τ + j))))
            (theorem8LastControlHead K hK) = true := by
        simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
          hendsControl]
      have hmoveCandidate :
          theorem8Moves K hK .finalCompare
            (endPattern (observe false w (ckRun K hK w (τ + j))))
            (theorem8LastCandidateHead K hK) = true := by
        simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
          hendsControl, hendsCandidate]
      have htime : τ + (j + 1) = (τ + j) + 1 := by omega
      have hctlNext :
          ckCtl K hK w (τ + (j + 1)) = .finalCompare := by
        rw [htime, ckCtl_succ, hprev.1]
        simp [theorem8NextControl, hendsControl]
      have hcontrolNext :
          (ckRun K hK w (τ + (j + 1))).pos (theorem8LastControlHead K hK) =
            theorem8Tail K n + (j + 1) := by
        rw [htime, ckRun_pos_succ, hprev.1, hprev.2.1, hmoveControl]
        exact Nat.add_assoc _ _ _
      have hcandidateNext :
          (ckRun K hK w (τ + (j + 1))).pos (theorem8LastCandidateHead K hK) =
            theorem8Block n * midCount K + (j + 1) := by
        rw [htime, ckRun_pos_succ, hprev.1, hprev.2.2.1, hmoveCandidate]
        exact Nat.add_assoc _ _ _
      have hmis := closing_mismatch_view K hK w n τ j hprev.2.1 hprev.2.2.1
      have hbadNext :
          (ckBad K hK w (τ + (j + 1)) = true) ↔
            (ckBad K hK w τ = true ∨
              ∃ u, u < j + 1 ∧ closingMismatch K n w u) := by
        have hstep :
            ckBad K hK w (τ + (j + 1)) =
              (ckBad K hK w (τ + j) ||
                theorem8Mismatch (observe false w (ckRun K hK w (τ + j)))
                  (theorem8LastCandidateHead K hK) (theorem8LastControlHead K hK)
                  (midCount K + 1) (midCount K + 1)) := by
          rw [htime, ckBad_succ, hprev.1]
          simp [theorem8NextFailure, hendsControl]
        rw [hstep, Bool.or_eq_true, hmis]
        constructor
        · rintro (hbad | hbad)
          · rcases hprev.2.2.2.mp hbad with hstart | ⟨u, hu, hdiff⟩
            · exact Or.inl hstart
            · exact Or.inr ⟨u, by omega, hdiff⟩
          · exact Or.inr ⟨j, Nat.lt_succ_self j, hbad⟩
        · rintro (hbad | ⟨u, hu, hbad⟩)
          · exact Or.inl (hprev.2.2.2.mpr (Or.inl hbad))
          · by_cases huj : u < j
            · exact Or.inl (hprev.2.2.2.mpr (Or.inr ⟨u, huj, hbad⟩))
            · have huEq : u = j := by omega
              subst u
              exact Or.inr hbad
      exact ⟨hctlNext, hcontrolNext, hcandidateNext, hbadNext⟩

private theorem closing_not_eq_iff (K n : ℕ) (w : List (SigmaK K)) :
    ¬ theorem8ClosingEq K n w ↔
      ∃ u, u < theorem8Block n ∧ closingMismatch K n w u := by
  constructor
  · intro hneq
    by_contra hnone
    apply hneq
    intro u hu
    by_contra hdiff
    exact hnone ⟨u, hu, hdiff⟩
  · rintro ⟨u, hu, hdiff⟩ heq
    exact hdiff (heq u hu)

/-- Negating the sticky failure bit accepts exactly when there was
no earlier failure and the current equation holds. -/
private theorem closing_acceptance_of_bad (before after : Bool) (P : Prop)
    (h : after = true ↔ before = true ∨ ¬ P) :
    Bool.not after = true ↔ before = false ∧ P := by
  classical
  cases before <;> cases after <;> simp_all

/-- Theorem 8 closing comparison: the final two heads compare exactly
the last unscaled cell equation and then enter the accepting or
rejecting halting state according to the accumulated failure bit. -/
theorem closingClaim_holds (K : ℕ) (hK : 3 ≤ K) :
    ClosingClaim K hK := by
  intro w n _hn hlen τ hctl hpos
  have hstage := closing_stage_invariant K hK w n τ hlen hctl hpos
  have hstageEnd := hstage (theorem8Block n) le_rfl
  have hcontrolEnd :
      (ckRun K hK w (τ + theorem8Block n)).pos (theorem8LastControlHead K hK) =
        w.length := by
    calc
      (ckRun K hK w (τ + theorem8Block n)).pos (theorem8LastControlHead K hK) =
          theorem8Tail K n + theorem8Block n := hstageEnd.2.1
      _ = w.length := by
        rw [theorem8_tail_plus_block_identity, hlen]
  have hendsControl :
      endPattern (observe false w (ckRun K hK w (τ + theorem8Block n)))
        (theorem8LastControlHead K hK) = true :=
    endPattern_true_of_pos_eq w (ckRun K hK w (τ + theorem8Block n))
      (theorem8LastControlHead K hK) hcontrolEnd
  have hctlDone :
      ckCtl K hK w (τ + theorem8Block n + 1) = .done := by
    rw [ckCtl_succ, hstageEnd.1]
    simp [theorem8NextControl, hendsControl]
  have hbadDone :
      ckBad K hK w (τ + theorem8Block n + 1) =
        ckBad K hK w (τ + theorem8Block n) := by
    rw [ckBad_succ, hstageEnd.1]
    simp [theorem8NextFailure, hendsControl]
  have hbadEnd :
      (ckBad K hK w (τ + theorem8Block n) = true) ↔
        (ckBad K hK w τ = true ∨ ¬ theorem8ClosingEq K n w) :=
    (hstageEnd.2.2.2).trans
      (or_congr Iff.rfl (closing_not_eq_iff K n w).symm)
  have haccept :
      Bool.not (ckBad K hK w (τ + theorem8Block n)) = true ↔
        (ckBad K hK w τ = false ∧ theorem8ClosingEq K n w) :=
    closing_acceptance_of_bad (ckBad K hK w τ)
      (ckBad K hK w (τ + theorem8Block n)) (theorem8ClosingEq K n w) hbadEnd
  refine ⟨τ + theorem8Block n + 1, ?_, ?_, ?_⟩
  · omega
  · intro s hτs hs
    let j := s - τ
    have hsEq : s = τ + j := by
      dsimp [j]
      omega
    have hj : j ≤ theorem8Block n := by
      dsimp [j]
      omega
    rw [hsEq]
    exact checksMachine_halt_none_of_ckCtl K hK w (τ + j) (hstage j hj).1
  · refine ⟨Bool.not (ckBad K hK w (τ + theorem8Block n + 1)), ?_, ?_⟩
    · exact checksMachine_halt_some_of_ckCtl K hK w
        (τ + theorem8Block n + 1) hctlDone
    · rw [hbadDone]
      exact haccept

end Agafonov.MultiheadLanguage
