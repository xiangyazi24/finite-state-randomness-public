import Agafonov.Holzer.UnaryAlgRound
import Agafonov.Holzer.UnaryAlgFinAudit
import Agafonov.Holzer.UnaryDiagCodeEx

/-!
# A periodic execution of the unary simulation

For Holzer's Theorem 17, a one-state table whose heads all stay in place keeps
the simulated anchor at distance one. The raw relation `RdR` then resets only
the phase at each checkpoint, repeating phases one and two indefinitely.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim Agafonov.Holzer.Diag

variable {n : ℕ}

private def stayState (n m : ℕ) : St n := (initSt n).setM m

private def stayPhase : ℕ → ℕ
  | 0 => 0
  | j + 1 => j % 2 + 1

/-- The execution index determines only the phase for the stay table in the
simulation of Holzer's Theorem 17. -/
def stayTrace (n j : ℕ) : St n := stayState n (stayPhase j)

private theorem stayPhase_succ (j : ℕ) :
    (if stayPhase j = 2 then 0 else stayPhase j) + 1 = stayPhase (j + 1) := by
  cases j with
  | zero => rfl
  | succ j =>
    change (if j % 2 + 1 = 2 then 0 else j % 2 + 1) + 1 = (j + 1) % 2 + 1
    split <;> omega

private theorem stay_legal {k : ℕ} (N : ℕ) (x : Fin k → ℕ) :
    Legal N (fun _ => 1) x := by
  intro i
  constructor
  · intro h
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  · intro h
    have hv : (1 : ℕ) = 2 := congrArg Fin.val h
    omega

private theorem stay_step {N : ℕ} {t : Tab (n + 1)}
    (ha : ∀ v, t.act 0 v = some (0, fun _ => 1)) (m : ℕ) :
    (stayState n m).step N t = some (stayState n (m + 1)) := by
  have hact : t.act (stayState n m).s
      (fun h => vw N ((stayState n m).lp N ((stayState n m).f h))) =
      some (0, fun _ => 1) := ha _
  have hleg : Legal N (fun _ => 1) (fun h => (stayState n m).lp N ((stayState n m).f h)) :=
    stay_legal N _
  unfold St.step
  rw [hact]
  change (if Legal N (fun _ => 1) (fun h => (stayState n m).lp N ((stayState n m).f h))
    then _ else none) = _
  rw [if_pos hleg]
  rfl

private theorem stay_offset_le (t : Tab (n + 1)) (m : ℕ) :
    (stayState n m).e ≤ 2 * t.q + 2 := by
  change 1 ≤ 2 * t.q + 2
  omega

private theorem stay_pre_iff {N m : ℕ} {t : Tab (n + 1)} {st : St n} (hq : t.q = 1) :
    Pre N t (stayState n m) st ↔ st = stayState n (if m = 2 then 0 else m) := by
  have hPhase : (stayState n m).m = t.q + 1 ↔ m = 2 := by
    change m = t.q + 1 ↔ m = 2
    rw [hq]
  unfold Pre
  constructor
  · rintro (⟨hm, hc⟩ | ⟨hm, hst⟩)
    · rw [if_pos (hPhase.mp hm)]
      cases hc with
      | small _ => rfl
      | anchor h _ _ => exact ((not_lt_of_ge (stay_offset_le t m)) h).elim
      | jump h _ _ _ => exact ((not_lt_of_ge (stay_offset_le t m)) h).elim
    · rw [if_neg (fun h => hm (hPhase.mpr h))]
      exact hst
  · intro hst
    by_cases hm : m = 2
    · rw [if_pos hm] at hst
      subst st
      exact Or.inl ⟨hPhase.mpr hm, .small (stay_offset_le t m)⟩
    · rw [if_neg hm] at hst
      exact Or.inr ⟨fun h => hm (hPhase.mp h), hst⟩

private theorem stay_rd_iff {N : ℕ} {t : Tab (n + 1)} (hq : t.q = 1)
    (ha : ∀ v, t.act 0 v = some (0, fun _ => 1)) (m : ℕ) (r : Res n) :
    RdR N t (stayState n m) r ↔
      r = Res.cont (stayState n ((if m = 2 then 0 else m) + 1)) := by
  let m' := if m = 2 then 0 else m
  have hstep : (stayState n m').step N t = some (stayState n (m' + 1)) := stay_step ha m'
  constructor
  · intro hr
    cases hr with
    | step st₁ st₂ hpre hs =>
      have he : st₁ = stayState n m' := (stay_pre_iff hq).mp hpre
      subst st₁
      rw [hstep] at hs
      exact congrArg Res.cont (Option.some.inj hs).symm
    | accept st₁ hpre hs _ =>
      have he : st₁ = stayState n m' := (stay_pre_iff hq).mp hpre
      subst st₁
      rw [hstep] at hs
      cases hs
    | final st₁ hpre hs _ =>
      have he : st₁ = stayState n m' := (stay_pre_iff hq).mp hpre
      subst st₁
      rw [hstep] at hs
      cases hs
    | stuck _ hc =>
      cases hc with
      | stuck h _ _ => exact ((not_lt_of_ge (stay_offset_le t m)) h).elim
  · rintro rfl
    exact RdR.step _ _ ((stay_pre_iff hq).mpr rfl) hstep

private theorem stay_cfg_step {N : ℕ} {t : Tab (n + 1)}
    (ha : ∀ v, t.act 0 v = some (0, fun _ => 1)) :
    stepS N t (0, fun _ => 1) = some (0, fun _ => 1) := by
  have hact : t.act 0 (fun _ => vw N 1) = some (0, fun _ => 1) := ha _
  have hleg : Legal N (fun _ : Fin (n + 1) => 1) (fun _ => 1) := stay_legal N _
  simp only [stepS, hact, if_pos hleg, mvp]
  rfl

private theorem stay_run {N : ℕ} {t : Tab (n + 1)}
    (ha : ∀ v, t.act 0 v = some (0, fun _ => 1)) (j : ℕ) :
    runS N t (0, fun _ => 1) j = some (0, fun _ => 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (runS N t (0, fun _ => 1) j).bind (stepS N t) = _
    rw [ih, Option.bind_some, stay_cfg_step ha]

/-- The periodic execution starts with the initializer for Holzer's Theorem 17. -/
theorem stayTrace_initial (n : ℕ) : stayTrace n 0 = initSt n := rfl

/-- After the first step in the stay execution, the phase has least positive
period two (Holzer, 2002, Theorem 17). -/
theorem stayTrace_period (n : ℕ) :
    (∀ j, stayTrace n (j + 1 + 2) = stayTrace n (j + 1)) ∧
      stayTrace n 1 ≠ stayTrace n 2 := by
  refine ⟨?_, ?_⟩
  · intro j
    change stayState n ((j + 2) % 2 + 1) = stayState n (j % 2 + 1)
    rw [show (j + 2) % 2 = j % 2 by omega]
  · intro h
    have hm : (1 : ℕ) = 2 := congrArg St.m h
    omega

/-- Each state on the stay execution represents a reachable table configuration
at the corresponding time (Holzer, 2002, Theorem 17). -/
theorem stayTrace_reach (N : ℕ) {t : Tab (n + 1)}
    (ha : ∀ v, t.act 0 v = some (0, fun _ => 1)) (j : ℕ) : Reach N t (stayTrace n j) j := by
  change runS N t (0, fun _ => 1) j = some ((initSt n).cfg N)
  rw [initSt_cfg]
  exact stay_run ha j

/-- Every raw round on the stay execution must continue to the next state. The
accepting, final-state, and stuck exits are all excluded (Holzer, 2002, Theorem 17). -/
theorem stayTrace_step (N : ℕ) {t : Tab (n + 1)} (hq : t.q = 1)
    (ha : ∀ v, t.act 0 v = some (0, fun _ => 1)) (j : ℕ) (r : Res n) :
    RdR N t (stayTrace n j) r ↔ r = Res.cont (stayTrace n (j + 1)) := by
  change RdR N t (stayState n (stayPhase j)) r ↔
    r = Res.cont (stayState n (stayPhase (j + 1)))
  rw [← stayPhase_succ j]
  exact stay_rd_iff hq ha _ _

/-- The stay execution never blocks in a nonfinal state, the acceptance
condition for the diagonal construction in Holzer's Theorem 17. -/
theorem stayTable_not_blocksNon (N : ℕ) {t : Tab (n + 1)}
    (ha : ∀ v, t.act 0 v = some (0, fun _ => 1)) : ¬ BlocksNon N t := by
  rintro ⟨j, c, hr, hs, _⟩
  rw [stay_run ha j] at hr
  have hc := Option.some.inj hr
  subst c
  rw [stay_cfg_step ha] at hs
  cases hs

private def stayTable (k : ℕ) : Tab k where
  q := 1
  act := fun s _ => if s = 0 then some (0, fun _ => 1) else none
  fin := fun _ => false

private theorem stayTable_ok (k : ℕ) : TabOk (stayTable k) := by
  refine ⟨Nat.zero_lt_one, ?_, ?_⟩
  · intro s _ s' mv h
    change (if s = 0 then some (0, fun _ => (1 : Fin 3)) else none) = some (s', mv) at h
    by_cases hs : s = 0
    · rw [if_pos hs] at h
      have hzero : 0 = s' := congrArg Prod.fst (Option.some.inj h)
      change s' < 1
      omega
    · rw [if_neg hs] at h
      cases h
  · intro s hs _
    change 1 ≤ s at hs
    change (if s = 0 then some (0, fun _ : Fin k => (1 : Fin 3)) else none) = none
    rw [if_neg (by omega)]

/-- For any head count in Holzer's Theorem 17, an odd diagonal code supplies
the table hypotheses of the periodic stay execution. -/
theorem exists_stay_code (n : ℕ) :
    ∃ e, Odd e ∧ (codeTab (n + 1) e).q = 1 ∧
      ∀ v, (codeTab (n + 1) e).act 0 v = some (0, fun _ => 1) := by
  obtain ⟨e, ho, hq, ha, _⟩ := exists_code (n + 1) (stayTable (n + 1)) (stayTable_ok (n + 1))
  exact ⟨e, ho, hq, fun v => ha 0 v⟩

/-- On an admitted input the required bit is zero and every reachable round must
continue along the stationary trace (Holzer, Theorem 17). -/
theorem exists_eligible_reject_cycle (n B : ℕ) (hB : 2 ≤ B) :
    ∃ W M e, RMInv B W M (startRM n W e) ∧ MainLoopEntry n B W M e (startRM n W e) ∧
      (¬ BlocksNon (B * M) (codeTab (n + 1) e)) ∧
      ∀ j, Reach (B * M) (codeTab (n + 1) e) (stayTrace n j) j ∧
        ∀ r, RdR (B * M) (codeTab (n + 1) e) (stayTrace n j) r ↔
          r = Res.cont (stayTrace n (j + 1)) := by
  obtain ⟨e, ho, hq, ha⟩ := exists_stay_code n
  obtain ⟨W, M, hi, he⟩ := mainLoop_entry_exists n B e hB ho
  exact ⟨W, M, e, hi, he, stayTable_not_blocksNon _ ha,
    fun j => ⟨stayTrace_reach _ ha j, stayTrace_step _ hq ha j⟩⟩

#print axioms stayTrace_initial
#print axioms stayTrace_period
#print axioms stayTrace_reach
#print axioms stayTrace_step
#print axioms stayTable_not_blocksNon
#print axioms exists_stay_code
#print axioms exists_eligible_reject_cycle

end Agafonov.Holzer.Alg
