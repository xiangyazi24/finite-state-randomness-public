import Agafonov.MultiheadLanguage.Theorem8Claims
import Mathlib.Tactic.Ring

/-!
# The preface of the cell-equation recognizer

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. The clock and control orbit are established through
the first arrival at the endmarker. This proves rejection of lengths
outside the prescribed positive multiples and identifies the initial
comparison endpoint.
-/

namespace Agafonov.MultiheadLanguage

theorem theorem8Period_pos (K : ℕ) : 0 < theorem8Period K := by
  unfold theorem8Period
  omega

def prefaceResidueAt (K t : ℕ) : Fin (2 * theorem8Period K) :=
  ⟨t % (2 * theorem8Period K), Nat.mod_lt _ (by
    have hp := theorem8Period_pos K
    omega)⟩

def prefaceControlAt (K t : ℕ) : Theorem8Control K :=
  .preface (decide (0 < t)) (prefaceResidueAt K t)

private noncomputable def ckPair (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) : Theorem8Control K × Bool :=
  (theorem8StateEquiv K).symm (ckRun K hK w t).state

private theorem ckRun_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    ckRun K hK w (t + 1) = ckNext K hK w (ckRun K hK w t) := by
  simp only [ckRun, Function.iterate_succ_apply']

private theorem ckPair_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    ckPair K hK w (t + 1) =
      (theorem8NextControl K hK (ckPair K hK w t).1
        (endPattern (observe false w (ckRun K hK w t))),
       theorem8NextFailure K hK (ckPair K hK w t).1
        (ckPair K hK w t).2 (observe false w (ckRun K hK w t))
        (endPattern (observe false w (ckRun K hK w t)))) := by
  unfold ckPair
  rw [ckRun_succ K hK w t]
  simp [ckNext, theorem8Action]

private theorem ckRun_pos_succ (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) (i : Fin K) :
    (ckRun K hK w (t + 1)).pos i =
      (ckRun K hK w t).pos i +
        (theorem8Moves K hK (ckPair K hK w t).1
          (endPattern (observe false w (ckRun K hK w t))) i).toNat := by
  rw [ckRun_succ]
  rfl

theorem prefaceResidueAt_succ (K t : ℕ) :
    theorem8ResidueNext K (prefaceResidueAt K t) =
      prefaceResidueAt K (t + 1) := by
  have hM : 1 < 2 * theorem8Period K := by
    have hp := theorem8Period_pos K
    omega
  have h1 : 1 % (2 * theorem8Period K) = 1 :=
    Nat.mod_eq_of_lt hM
  apply Fin.ext
  simp [theorem8ResidueNext, prefaceResidueAt, Nat.add_mod, h1]

/-- Before the clock reaches the endmarker, its position is the elapsed
time and the control is the preface residue modulo twice the period. -/
theorem prefaceClockControl (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) :
    ∀ t, t ≤ w.length →
      ckCtl K hK w t = prefaceControlAt K t ∧
      (ckRun K hK w t).pos (theorem8ClockHead K hK) = t := by
  intro t
  induction t with
  | zero =>
      intro _ht
      constructor
      · change ((theorem8StateEquiv K).symm
          (initial (checksMachine K hK)).state).1 = prefaceControlAt K 0
        simp [initial, checksMachine, prefaceControlAt, prefaceResidueAt]
      · simp [ckRun, initial]
  | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hlt : t < w.length := by omega
      have hctl : (ckPair K hK w t).1 = prefaceControlAt K t := by
        simpa [ckCtl, ckPair] using hprev.1
      have hpos : (ckRun K hK w t).pos (theorem8ClockHead K hK) < w.length := by
        rw [hprev.2]
        exact hlt
      have hend :
          endPattern (observe false w (ckRun K hK w t))
            (theorem8ClockHead K hK) = false := by
        simp [endPattern, observe, hpos]
      have hres := prefaceResidueAt_succ K t
      have hnewCtl :
          ckCtl K hK w (t + 1) = prefaceControlAt K (t + 1) := by
        change (ckPair K hK w (t + 1)).1 = _
        simp [ckPair_succ, hctl, hend, hres,
          theorem8NextControl, prefaceControlAt]
      have hmove :
          theorem8Moves K hK (ckPair K hK w t).1
            (endPattern (observe false w (ckRun K hK w t)))
            (theorem8ClockHead K hK) = true := by
        rw [hctl]
        simp [theorem8Moves, theorem8GuardMoves, theorem8RawMoves,
          theorem8PrefaceRawMoves, prefaceControlAt, hend]
      have hnewPos :
          (ckRun K hK w (t + 1)).pos (theorem8ClockHead K hK) = t + 1 := by
        simp [ckRun_pos_succ, hprev.2, hmove]
      exact ⟨hnewCtl, hnewPos⟩

/-- The preface endpoint and the initial comparison-phase endpoint use
the same positions, in the zero-based convention of the construction. -/
theorem theorem8PrefaceEndpoint_eq_phaseStart (K n : ℕ) (_hK : 3 ≤ K)
    (h : Fin K) :
    theorem8PrefaceEndpoint K n _hK h =
      theorem8PhaseStart K n _hK 0 h := by
  by_cases hclock : h.val = K - 1
  · simp [theorem8PrefaceEndpoint, theorem8PhaseStart, hclock]
  · by_cases hcand : h.val = K - 3
    · have hclock' : K - 3 ≠ K - 1 := by
        intro heq
        exact hclock (hcand.trans heq)
      have hcontrol' : K - 3 ≠ K - 2 := by
        omega
      simp [theorem8PrefaceEndpoint, theorem8PhaseStart, hcand,
        hclock', hcontrol']
    · by_cases hcontrol : h.val = K - 2
      · have hclock' : K - 2 ≠ K - 1 := by
          intro heq
          exact hclock (hcontrol.trans heq)
        have hcand' : K - 2 ≠ K - 3 := by
          intro heq
          exact hcand (hcontrol.trans heq)
        simp [theorem8PrefaceEndpoint, theorem8PhaseStart, hcontrol,
          hclock', hcand']
      · simp [theorem8PrefaceEndpoint, theorem8PhaseStart, theorem8Start,
          hclock, hcand, hcontrol]

private theorem theorem8Length_eq_period_mul (K n : ℕ) :
    theorem8Length K n = n * (2 * theorem8Period K) := by
  unfold theorem8Length theorem8Period
  ring

private theorem invalid_length_gate (K L : ℕ)
    (hbad : ¬ ∃ n, 1 ≤ n ∧ L = theorem8Length K n) :
    (decide (0 < L) && decide (L % (2 * theorem8Period K) = 0)) = false := by
  by_cases hpos : 0 < L
  · by_cases hmod : L % (2 * theorem8Period K) = 0
    · exfalso
      have hdvd : 2 * theorem8Period K ∣ L :=
        Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨n, hn⟩ := hdvd
      have hnpos : 0 < n := by
        by_contra hn'
        have hn0 : n = 0 := by omega
        rw [hn0, Nat.mul_zero] at hn
        omega
      have hlen : L = theorem8Length K n := by
        rw [theorem8Length_eq_period_mul]
        calc
          L = (2 * theorem8Period K) * n := hn
          _ = n * (2 * theorem8Period K) := Nat.mul_comm _ _
      exact hbad ⟨n, by omega, hlen⟩
    · simp [hmod]
  · have hzero : L = 0 := by omega
    subst L
    rfl

private theorem ckPair_done_from (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (L : ℕ)
    (hstart : ckPair K hK w (L + 1) = (.done, true)) :
    ∀ k, ckPair K hK w (L + 1 + k) = (.done, true) := by
  intro k
  induction k with
  | zero =>
      simpa using hstart
  | succ k ih =>
      have htime : L + 1 + (k + 1) = (L + 1 + k) + 1 := by omega
      rw [htime]
      simp only [ckPair_succ, ih, theorem8NextControl, theorem8NextFailure]

private theorem checksMachine_halt_eq (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ) :
    (checksMachine K hK).halt (ckRun K hK w t).state =
      match ckPair K hK w t with
      | (.done, bad) => some (!bad)
      | _ => none := by
  rfl

private theorem checksMachine_halt_preface (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ)
    (hctl : ckCtl K hK w t =
      .preface (decide (0 < t)) (prefaceResidueAt K t)) :
    (checksMachine K hK).halt (ckRun K hK w t).state = none := by
  have hfirst : (ckPair K hK w t).1 =
      .preface (decide (0 < t)) (prefaceResidueAt K t) := by
    simpa [ckCtl, ckPair] using hctl
  cases hpair : ckPair K hK w t with
  | mk c bad =>
      have hc : c = .preface (decide (0 < t)) (prefaceResidueAt K t) := by
        simpa [hpair] using hfirst
      simp [checksMachine_halt_eq, hpair, hc]

private theorem checksMachine_halt_false (K : ℕ) (hK : 3 ≤ K)
    (w : List (SigmaK K)) (t : ℕ)
    (hp : ckPair K hK w t = (.done, true)) :
    (checksMachine K hK).halt (ckRun K hK w t).state = some false := by
  simp [checksMachine_halt_eq, hp]

/-- Words whose length is not one of the prescribed positive multiples
are rejected by the recognizer (Duris, Kralovic and Pardubska, 2020,
Theorem 8). -/
theorem prefaceRejectClaim_holds (K : ℕ) (hK : 3 ≤ K) :
    PrefaceRejectClaim K hK := by
  intro w hbad
  have hinv := prefaceClockControl K hK w
  have hctlL := (hinv w.length le_rfl).1
  have hposL := (hinv w.length le_rfl).2
  have hpairL : ckPair K hK w w.length =
      (prefaceControlAt K w.length, ckBad K hK w w.length) := by
    apply Prod.ext
    · simpa [ckCtl, ckPair] using hctlL
    · rfl
  have hnone : w[(ckRun K hK w w.length).pos
      (theorem8ClockHead K hK)]? = none := by
    rw [hposL]
    exact List.getElem?_eq_none (by omega)
  have hend :
      endPattern (observe false w (ckRun K hK w w.length))
        (theorem8ClockHead K hK) = true := by
    simp [endPattern, observe, hnone]
  have hgate :
      (decide (0 < w.length) &&
        decide ((prefaceResidueAt K w.length).val = 0)) = false :=
    invalid_length_gate K w.length hbad
  have hdone : ckPair K hK w (w.length + 1) = (.done, true) := by
    rw [ckPair_succ, hpairL]
    simp only [prefaceControlAt, theorem8NextControl, theorem8NextFailure, hend]
    rw [hgate]
    simp
  have htail := ckPair_done_from K hK w w.length hdone
  have hno : ∀ t,
      (checksMachine K hK).halt (ckRun K hK w t).state ≠ some true := by
    intro t
    by_cases hle : t ≤ w.length
    · have hctl :
        ckCtl K hK w t =
          .preface (decide (0 < t)) (prefaceResidueAt K t) := by
        simpa [prefaceControlAt] using (hinv t hle).1
      rw [checksMachine_halt_preface K hK w t hctl]
      decide
    · let k := t - (w.length + 1)
      have htime : w.length + 1 + k = t := by
        dsimp [k]
        omega
      rw [← htime]
      have hp := htail k
      rw [checksMachine_halt_false K hK w (w.length + 1 + k) hp]
      decide
  intro hw
  obtain ⟨t, _hprefix, hacc⟩ :=
    (checksMachine_accepts_iff K hK w).mp hw
  exact hno t hacc

#print axioms theorem8PrefaceEndpoint_eq_phaseStart
#print axioms prefaceRejectClaim_holds

end Agafonov.MultiheadLanguage
