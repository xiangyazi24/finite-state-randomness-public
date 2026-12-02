import Agafonov.MultiheadLanguage.Theorem8Machine

/-!
# The run of the cell-equation recognizer

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), Theorem 8. The machine `checksMachine` has exactly one
action in every view, so its computation on a word is the orbit of a total successor function
`ckNext` on configurations. `checksMachine_accepts_iff` expresses acceptance as reaching a
halting state with value `some true` along this orbit, which is the form used by the phase
lemmas.
-/

namespace Agafonov.MultiheadLanguage

/-- The unique successor configuration of `checksMachine` on the word `w`. -/
noncomputable def ckNext (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) : Config K (theorem8StateCount K) :=
  ⟨(theorem8Action K hK c.state (observe false w c)).1,
    fun i => c.pos i + ((theorem8Action K hK c.state (observe false w c)).2 i).toNat⟩

/-- The configuration after `n` steps, from the initial configuration. -/
noncomputable def ckRun (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) (n : ℕ) :
    Config K (theorem8StateCount K) :=
  (ckNext K hK w)^[n] (initial (checksMachine K hK))

/-- The successor keeps every head inside the word, because moves are guarded by the
endmarker pattern. -/
theorem ckNext_pos_le (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K))
    (c : Config K (theorem8StateCount K)) (hc : ∀ i, c.pos i ≤ w.length) (i : Fin K) :
    (ckNext K hK w c).pos i ≤ w.length := by
  have hsafe := theorem8Moves_safe K hK ((theorem8StateEquiv K).symm c.state).1
    (endPattern (observe false w c)) i
  change c.pos i + ((theorem8Moves K hK ((theorem8StateEquiv K).symm c.state).1
    (endPattern (observe false w c)) i)).toNat ≤ w.length
  cases hm : theorem8Moves K hK ((theorem8StateEquiv K).symm c.state).1
      (endPattern (observe false w c)) i with
  | false => simpa using hc i
  | true =>
      have hend := hsafe hm
      have hlt : c.pos i < w.length := by
        by_contra hge
        have hnone : w[c.pos i]? = none := List.getElem?_eq_none (by omega)
        simp [endPattern, observe, hnone] at hend
      simpa using Nat.succ_le_of_lt hlt

/-- Every configuration of the orbit has all heads inside the word. -/
theorem ckRun_pos_le (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) (n : ℕ) (i : Fin K) :
    (ckRun K hK w n).pos i ≤ w.length := by
  induction n generalizing i with
  | zero => simp [ckRun, initial]
  | succ n ih =>
      have h : ckRun K hK w (n + 1) = ckNext K hK w (ckRun K hK w n) := by
        simp only [ckRun, Function.iterate_succ_apply']
      rw [h]
      exact ckNext_pos_le K hK w _ ih i

/-- A step of the machine is the successor function, from a non-halting state. -/
theorem checksMachine_step_iff (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K))
    (c d : Config K (theorem8StateCount K)) (hc : ∀ i, c.pos i ≤ w.length) :
    Step false (checksMachine K hK) w c d ↔
      ((checksMachine K hK).halt c.state = none ∧ d = ckNext K hK w c) := by
  constructor
  · rintro ⟨hh, a, ha, hs, hp, _⟩
    refine ⟨hh, ?_⟩
    have ha' : a = theorem8Action K hK c.state (observe false w c) :=
      Finset.mem_singleton.mp ha
    subst ha'
    cases d with
    | mk s p =>
        simp only [ckNext, Config.mk.injEq]
        refine ⟨hs, ?_⟩
        funext i
        exact hp i
  · rintro ⟨hh, rfl⟩
    refine ⟨hh, theorem8Action K hK c.state (observe false w c), Finset.mem_singleton_self _,
      rfl, fun i => rfl, ckNext_pos_le K hK w c hc⟩

/-- Acceptance is reaching a halting state with value `some true` along the orbit of `ckNext`
after only non-halting states. -/
theorem checksMachine_accepts_iff (K : ℕ) (hK : 3 ≤ K) (w : List (SigmaK K)) :
    w ∈ language false (checksMachine K hK) ↔
      ∃ n, (∀ m < n, (checksMachine K hK).halt (ckRun K hK w m).state = none) ∧
        (checksMachine K hK).halt (ckRun K hK w n).state = some true := by
  constructor
  · rintro ⟨c, hreach, hacc⟩
    have key : ∀ c, Relation.ReflTransGen (Step false (checksMachine K hK) w)
        (initial (checksMachine K hK)) c →
        ∃ n, (∀ m < n, (checksMachine K hK).halt (ckRun K hK w m).state = none) ∧
          c = ckRun K hK w n := by
      intro c hreach
      induction hreach with
      | refl => exact ⟨0, by simp, rfl⟩
      | tail _ hstep ih =>
          obtain ⟨n, hn, rfl⟩ := ih
          have hstep' := (checksMachine_step_iff K hK w _ _ (ckRun_pos_le K hK w n)).mp hstep
          refine ⟨n + 1, ?_, ?_⟩
          · intro m hm
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
            · exact hn m hlt
            · exact hstep'.1
          · rw [hstep'.2]
            simp only [ckRun, Function.iterate_succ_apply']
    obtain ⟨n, hn, rfl⟩ := key c hreach
    exact ⟨n, hn, hacc⟩
  · rintro ⟨n, hn, hacc⟩
    refine ⟨ckRun K hK w n, ?_, hacc⟩
    have key : ∀ m ≤ n, Relation.ReflTransGen (Step false (checksMachine K hK) w)
        (initial (checksMachine K hK)) (ckRun K hK w m) := by
      intro m hm
      induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
          refine Relation.ReflTransGen.tail (ih (by omega)) ?_
          rw [checksMachine_step_iff K hK w _ _ (ckRun_pos_le K hK w m)]
          refine ⟨hn m (by omega), ?_⟩
          simp only [ckRun, Function.iterate_succ_apply']
    exact key n le_rfl

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.checksMachine_step_iff
#print axioms Agafonov.MultiheadLanguage.checksMachine_accepts_iff
