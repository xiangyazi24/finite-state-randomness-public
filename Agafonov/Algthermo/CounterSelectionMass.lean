import Agafonov.Algthermo.CounterSelectionProduct
import Agafonov.Algthermo.CounterWordEntropy
import Mathlib.Tactic.Ring

/-!
# Exact mass of a counter selection product

The betting state at every machine time is determined by the selected
letters already read. The optional decision records the early snapshot
only after a silent step at that read rank.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical
noncomputable section

def selectionFlagAt {m : ℕ} (P : CounterSelector m) (x : Tape)
    (n t r : ℕ) : Option Bool :=
  if P.timing = .early ∧
      ¬ P.toCounterMachine.control.firstReadRank (prefixList x n) r t then
    some (P.decision (prefixList x r))
  else none

private theorem selectionEarly_decision {m : ℕ} (P : CounterSelector m)
    (x : Tape) {n t r : ℕ} (c : Fin P.states × (Fin m → ℕ))
    (hc : P.toCounterMachine.control.trace (prefixList x n) t=some (c,r))
    (hτ : P.timing = .early) :
    selectionRememberedDecision P c.1 (signs c.2) (selectionFlagAt P x n t r) =
      P.decision (prefixList x r) := by
  let M := P.toCounterMachine.control
  let w := prefixList x n
  have hr : r≤n := by
    have H := M.selectionTrace_rank_le_length w t c r hc
    simpa only [w,prefix_length] using H
  by_cases hf : M.firstReadRank w r t
  · have hmin : ∀ u<t, ¬ M.atSnapshot P.timing w r u := by
      rw [hτ]
      exact hf
    have hsnap : M.snapshot P.timing w r=some c :=
      M.selectionSnapshot_of_minimal P.timing w hc
        (fun H => by rw [hτ] at H; cases H) hmin
    have hD := Control.selectionDecision_of_snapshot P x hr c hsnap
    have hflag : selectionFlagAt P x n t r=none :=
      if_neg (fun H => H.2 hf)
    simp only [selectionRememberedDecision,hflag,if_pos hτ,Option.getD_none]
    exact hD.symm
  · have hflag : selectionFlagAt P x n t r=some (P.decision (prefixList x r)) :=
      if_pos ⟨hτ,hf⟩
    simp only [selectionRememberedDecision,hflag,if_pos hτ,Option.getD_some]

private theorem selectionRead_decision {m : ℕ} (P : CounterSelector m)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B)
    (x : Tape) {n t r : ℕ} (c : Fin P.states × (Fin m → ℕ))
    (hc : P.toCounterMachine.control.trace (prefixList x n) t=some (c,r))
    (hs : P.toCounterMachine.control.silent c=false) :
    selectionRememberedDecision P c.1 (signs c.2) (selectionFlagAt P x n t r) =
      P.decision (prefixList x r) := by
  by_cases hτ : P.timing = .early
  · exact selectionEarly_decision P x c hc hτ
  · let M := P.toCounterMachine.control
    let w := prefixList x n
    have hlate : P.timing = .late := by
      cases h : P.timing <;> simp_all
    have hr : r≤n := by
      have H := M.selectionTrace_rank_le_length w t c r hc
      simpa only [w,prefix_length] using H
    have hmin : ∀ u<t, ¬ M.atSnapshot P.timing w r u := by
      rw [hlate]
      exact M.selectionLate_minimal hB w hc
    have hsnap : M.snapshot P.timing w r=some c :=
      M.selectionSnapshot_of_minimal P.timing w hc (fun _ => hs) hmin
    rw [selectionRememberedDecision,if_neg hτ]
    exact (Control.selectionDecision_of_snapshot P x hr c hsnap).symm

private theorem selectionFlag_silent {m : ℕ} (P : CounterSelector m)
    (x : Tape) {n t r : ℕ} (c : Fin P.states × (Fin m → ℕ))
    (hc : P.toCounterMachine.control.trace (prefixList x n) t=some (c,r)) :
    (if P.timing = .early then
      some (selectionRememberedDecision P c.1 (signs c.2) (selectionFlagAt P x n t r))
      else none) = selectionFlagAt P x n (t+1) r := by
  have hf := P.toCounterMachine.control.not_firstReadRank_after_silent (prefixList x n) hc
  by_cases hτ : P.timing = .early
  · have H : selectionFlagAt P x n (t+1) r=some (P.decision (prefixList x r)) :=
      if_pos ⟨hτ,hf⟩
    rw [if_pos hτ,H,selectionEarly_decision P x c hc hτ]
  · have H : selectionFlagAt P x n (t+1) r=none := if_neg (fun H => hτ H.1)
    rw [if_neg hτ,H]

private theorem selectionState_succ {m : ℕ} {Q : Type}
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (x : Tape) (r : ℕ) :
    F.run F.start (selectedWord P.decision (prefixList x (r+1))) =
      if P.decision (prefixList x r) then
        F.step (F.run F.start (selectedWord P.decision (prefixList x r))) (x r)
      else F.run F.start (selectedWord P.decision (prefixList x r)) := by
  rw [selectedWord_tape_succ]
  by_cases h : P.decision (prefixList x r)=true
  · simp only [if_pos h]
    change F.machine.run F.start (selectedWord P.decision (prefixList x r)++[x r]) =
      F.step (F.machine.run F.start (selectedWord P.decision (prefixList x r))) (x r)
    exact F.machine.run_append F.start (selectedWord P.decision (prefixList x r)) [x r]
  · simp only [if_neg h,List.append_nil]

private theorem selectionTrace_silent_step {C : Type} (M : Control C)
    (w : Word) (t r : ℕ) (c d : C)
    (hc : M.trace w t = some (c,r)) (hs : M.silent c = true)
    (ha : M.advance c none = some d) :
    M.trace w (t+1) = some (d,r) := by
  simp [Control.trace,hc,hs,ha]

private theorem selectionTrace_read_step {C : Type} (M : Control C)
    (w : Word) (t r : ℕ) (c d : C) (b : Bit)
    (hc : M.trace w t = some (c,r)) (hs : M.silent c = false)
    (hb : w[r]? = some b) (ha : M.advance c (some b) = some d) :
    M.trace w (t+1) = some (d,r+1) := by
  simp [Control.trace,hc,hs,hb,ha]

private theorem selectionSnapshot_at_time {C : Type} (M : Control C)
    (τ : Timing) (w : Word) (r t : ℕ) (c : C)
    (ht : M.time τ w r = some t) (hc : M.trace w t = some (c,r)) :
    M.snapshot τ w r = some c := by
  simp [Control.snapshot,ht,hc]

private theorem selectionSnapshot_eval {C : Type} (o : Option C) (c : C)
    (h : o = some c) (g : C → ℝ) :
    (o.map g).getD 0 = g c :=
  congrArg (fun p : Option C => (p.map g).getD 0) h

/-- Every defined selector trace carries the exact finite-state
state on the letters selected before its current read rank. -/
theorem selectionGambler_annotated_trace {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B) (x : Tape) (n : ℕ) :
    ∀ (t r : ℕ) (c : Fin P.states × (Fin m → ℕ)),
      P.toCounterMachine.control.trace (prefixList x n) t=some (c,r) →
      (selectionCounterGambler P F.start F.step W).toCounterMachine.control.trace
        (prefixList x n) t =
        some (selectionLift P c
          (F.run F.start (selectedWord P.decision (prefixList x r)))
          (selectionFlagAt P x n t r),r) := by
  let G := selectionCounterGambler P F.start F.step W
  let A := G.toCounterMachine.control
  let M := P.toCounterMachine.control
  let w := prefixList x n
  let q (r : ℕ) := F.run F.start (selectedWord P.decision (prefixList x r))
  let f (t r : ℕ) := selectionFlagAt P x n t r
  change ∀ t r c,M.trace w t=some (c,r) →
    A.trace w t=some (selectionLift P c (q r) (f t r),r)
  intro t
  induction t with
  | zero =>
      intro r c hc
      have H : (M.initial,0)=(c,r) := Option.some.inj hc
      obtain ⟨hc',hr⟩ := Prod.mk.inj H
      subst c
      subst r
      have hq : q 0=F.start :=
        (congrArg (F.run F.start) (selectedWord_tape_zero P.decision x)).trans
          (F.machine.run_nil F.start)
      have hf : f 0 0=none := by
        have hfirst : M.firstReadRank w 0 0 := by
          intro u hu
          omega
        exact if_neg (fun H => H.2 hfirst)
      rw [hq,hf]
      rfl
  | succ t ih =>
      intro s d hd
      obtain ⟨c,r,hc⟩ := M.trace_exists_before w (Nat.le_succ t) hd
      have hA := ih r c hc
      let z := selectionLift P c (q r) (f t r)
      change A.trace w t=some (z,r) at hA
      have hsil : A.silent z=M.silent c :=
        selectionGambler_silent P F.start F.step W c (q r) (f t r)
      rcases M.selectionStep_cases w hc hd with ⟨hs,ha,hr⟩ | ⟨b,hs,hb,ha,hr⟩
      · subst s
        have hs' : A.silent z=true := hsil.trans hs
        have hmove : A.advance z none=some (selectionLift P d (q r) (f (t+1) r)) := by
          calc
            _ = (M.advance c none).map
                (fun e => selectionLiftStep P F.step c e (q r) (f t r) none) :=
              selectionGambler_advance P F.start F.step W c (q r) (f t r) none
            _ = _ := by
              rw [ha]
              change some (selectionLift P d (q r)
                (if P.timing = .early then
                  some (selectionRememberedDecision P c.1 (signs c.2) (f t r))
                  else none))=_
              have hflag :
                  (if P.timing = .early then
                    some (selectionRememberedDecision P c.1 (signs c.2) (f t r))
                    else none) = f (t+1) r :=
                selectionFlag_silent P x c hc
              exact congrArg (fun e : Option Bool => some (selectionLift P d (q r) e)) hflag
        exact selectionTrace_silent_step A w t r z _ hA hs' hmove
      · subst s
        have hs' : A.silent z=false := hsil.trans hs
        have hrlt : r<n := by
          obtain ⟨H,_⟩ := List.getElem?_eq_some_iff.mp hb
          rw [show w.length=n from prefix_length x n] at H
          exact H
        have hb' : w[r]?=some (x r) := by simp [w,prefixList,hrlt]
        have hbit : b=x r := Option.some.inj (hb.symm.trans hb')
        subst b
        have hkeep : selectionRememberedDecision P c.1 (signs c.2) (f t r) =
            P.decision (prefixList x r) :=
          selectionRead_decision P hB x c hc hs
        have hf : f (t+1) (r+1)=none := by
          have H := M.firstReadRank_after_read hB w hc
          exact if_neg (fun h => h.2 H)
        have hq := selectionState_succ P F x r
        have hmove : A.advance z (some (x r))=
            some (selectionLift P d (q (r+1)) (f (t+1) (r+1))) := by
          calc
            _ = (M.advance c (some (x r))).map
                (fun e => selectionLiftStep P F.step c e (q r) (f t r) (some (x r))) :=
              selectionGambler_advance P F.start F.step W c (q r) (f t r) (some (x r))
            _ = _ := by
              rw [ha,hf]
              change some (selectionLift P d
                (if selectionRememberedDecision P c.1 (signs c.2) (f t r)
                  then F.step (q r) (x r) else q r) none)=_
              rw [hkeep]
              exact congrArg (fun p => some (selectionLift P d p none)) hq.symm
        exact selectionTrace_read_step A w t r z _ (x r) hA hs' hb' hmove

/-- At the common snapshot time the product sees the selector's
configuration and the correct finite-state betting state. -/
theorem selectionGambler_snapshot {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B)
    (x : Tape) (n r : ℕ)
    (hd : P.toCounterMachine.control.Defined P.timing (prefixList x n)) (hr : r≤n) :
    ∃ (c : Fin P.states × (Fin m → ℕ)) (f : Option Bool),
      P.toCounterMachine.control.snapshot P.timing (prefixList x n) r=some c ∧
      (selectionCounterGambler P F.start F.step W).toCounterMachine.control.snapshot
        P.timing (prefixList x n) r =
        some (selectionLift P c
          (F.run F.start (selectedWord P.decision (prefixList x r))) f) := by
  let M := P.toCounterMachine.control
  let G := selectionCounterGambler P F.start F.step W
  let A := G.toCounterMachine.control
  let w := prefixList x n
  obtain ⟨t,ht,c,hc,_⟩ := M.time_spec_of_snapshot_some P.timing w r
    (hd r (by rw [prefix_length]; exact hr))
  have ht' : A.time P.timing w r=some t :=
    (selectionGambler_time P F.start F.step W P.timing w r).trans ht
  have htrace := selectionGambler_annotated_trace P F W hB x n t r c hc
  refine ⟨c,selectionFlagAt P x n t r,?_,?_⟩
  · exact selectionSnapshot_at_time M P.timing w r t c ht hc
  · exact selectionSnapshot_at_time A P.timing w r t _ ht' htrace

theorem selectionGambler_defined {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B)
    (x : Tape) (n : ℕ)
    (hd : P.toCounterMachine.control.Defined P.timing (prefixList x n)) :
    (selectionCounterGambler P F.start F.step W).toCounterMachine.control.Defined
      P.timing (prefixList x n) := by
  intro r hr
  have hrn : r≤n := by simpa only [prefix_length] using hr
  obtain ⟨c,f,_,hs⟩ := selectionGambler_snapshot P F W hB x n r hd hrn
  exact congrArg Option.isSome hs

private theorem selectionLift_bet {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    (c : Fin P.states × (Fin m → ℕ)) (q : Q) (f : Option Bool) :
    (selectionCounterGambler P F.start F.step W).bet (selectionLift P c q f).1 (signs c.2) =
      if P.keep c.1 (signs c.2) then W q else selectionFairWager := by
  change (if P.keep ((selectionAnnotationEquiv P Q).symm
      (selectionAnnotationEquiv P Q (c.1,q,f))).1 (signs c.2) then
      W ((selectionAnnotationEquiv P Q).symm
        (selectionAnnotationEquiv P Q (c.1,q,f))).2.1 else selectionFairWager) = _
  rw [Equiv.symm_apply_apply]

/-- The finite product of wagers at every input horizon has the
original selected-letter probabilities and fair omitted-letter probabilities. -/
theorem selectionGambler_wagerProduct {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B) (x : Tape) (n : ℕ)
    (hd : P.toCounterMachine.control.Defined P.timing (prefixList x n))
    (hW : ∀ q a, ((W q).weight a : ℝ)=F.wager q a) :
    (selectionCounterGambler P F.start F.step W).wordMass (prefixList x n) =
      ∏ i : Fin n, if P.decision (prefixList x i.val) then
        F.wager (F.run F.start (selectedWord P.decision (prefixList x i.val))) (x i.val)
      else (1/2 : ℝ) := by
  let G := selectionCounterGambler P F.start F.step W
  let w := prefixList x n
  let v (r : ℕ) : ℝ := if P.decision (prefixList x r) then
    F.wager (F.run F.start (selectedWord P.decision (prefixList x r))) (x r)
      else 1/2
  change G.wordMass w=∏ i : Fin n,v i.val
  have hdef : G.toCounterMachine.control.Defined G.timing w :=
    selectionGambler_defined P F W hB x n hd
  unfold CounterGambler.wordMass mass
  rw [if_pos hdef]
  calc
    _ = ∏ i : Fin w.length,v i.val := by
      apply Finset.prod_congr rfl
      intro i _
      have hr : i.val≤n :=
        (le_of_lt i.isLt).trans (le_of_eq (prefix_length x n))
      obtain ⟨c,f,hc,hg⟩ := selectionGambler_snapshot P F W hB x n i.val hd hr
      have hD := Control.selectionDecision_of_snapshot P x hr c hc
      let q := F.run F.start (selectedWord P.decision (prefixList x i.val))
      have ha : w.get i=x i.val := by simp [w,prefixList]
      change ((G.toCounterMachine.control.snapshot P.timing w i.val).map
        (fun c => ((G.bet c.1 (signs c.2)).weight (w.get i) : ℝ))).getD 0 = v i.val
      change G.toCounterMachine.control.snapshot P.timing w i.val =
        some (selectionLift P c q f) at hg
      calc
        _ = ((G.bet (selectionLift P c q f).1 (signs c.2)).weight (w.get i) : ℝ) :=
          selectionSnapshot_eval (G.toCounterMachine.control.snapshot P.timing w i.val)
            (selectionLift P c q f) hg
            (fun c => ((G.bet c.1 (signs c.2)).weight (w.get i) : ℝ))
        _ = ((if P.keep c.1 (signs c.2) then W q else selectionFairWager).weight
            (x i.val) : ℝ) :=
          congrArg₂ (fun (U : Wager) (a : Bit) => (U.weight a : ℝ))
            (selectionLift_bet P F W c q f) ha
        _ = v i.val := by
          change ((if P.keep c.1 (signs c.2) then W q else selectionFairWager).weight
            (x i.val) : ℝ) =
            (if P.decision (prefixList x i.val) then F.wager q (x i.val) else 1/2)
          rw [← hD]
          by_cases h : P.decision (prefixList x i.val)=true
          · simp only [if_pos h]
            exact hW q _
          · simp only [if_neg h]
            norm_num [selectionFairWager]
    _ = _ := congrArg (fun k : ℕ => ∏ i : Fin k,v i.val) (prefix_length x n)

private theorem selectionLetterMass_snoc (w : Word) (a : Bit) :
    fairLaw.wordMass (w++[a]) = fairLaw.wordMass w*fairLaw.prob a := by
  rw [LetterDistribution.wordMass_append,LetterDistribution.wordMass_cons,
    LetterDistribution.wordMass_nil,mul_one]

private theorem selectionFiniteMass_snoc {Q : Type}
    (F : WeightedGambler fairLaw Q) (w : Word) (a : Bit) :
    finiteMass F (w++[a])=finiteMass F w*F.wager (F.run F.start w) a := by
  unfold finiteMass
  rw [selectionLetterMass_snoc,F.capital_append]
  simp only [WeightedGambler.capital,mul_one,WeightedGambler.wager]
  ring

/-- The selected finite mass is multiplied by one half for each
omitted letter. This exact probability identity does not need
positivity or a logarithm of either mass. -/
theorem selectionGambler_mass_eq {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B) (x : Tape)
    (hd : ∀ n,P.toCounterMachine.control.Defined P.timing (prefixList x n))
    (hW : ∀ q a, ((W q).weight a : ℝ)=F.wager q a) :
    ∀ n,(selectionCounterGambler P F.start F.step W).wordMass (prefixList x n) =
      (1/2 : ℝ)^(n-(selectedWord P.decision (prefixList x n)).length)*
        finiteMass F (selectedWord P.decision (prefixList x n)) := by
  let G := selectionCounterGambler P F.start F.step W
  let u (n : ℕ) := selectedWord P.decision (prefixList x n)
  let v (r : ℕ) : ℝ := if P.decision (prefixList x r) then
    F.wager (F.run F.start (u r)) (x r) else 1/2
  have hprod (n : ℕ) : G.wordMass (prefixList x n)=∏ i : Fin n,v i.val :=
    selectionGambler_wagerProduct P F W hB x n (hd n) hW
  have hstep (n : ℕ) : G.wordMass (prefixList x (n+1))=
      G.wordMass (prefixList x n)*v n := by
    rw [hprod (n+1),hprod n]
    exact Fin.prod_univ_castSucc (fun i : Fin (n+1) => v i.val)
  intro n
  induction n with
  | zero =>
      change G.wordMass (prefixList x 0)=(1/2 : ℝ)^(0-(u 0).length)*finiteMass F (u 0)
      rw [hprod 0,show u 0=[] from selectedWord_tape_zero _ _]
      simp [finiteMass,LetterDistribution.wordMass,WeightedGambler.capital]
  | succ n ih =>
      change G.wordMass (prefixList x (n+1))=
        (1/2 : ℝ)^(n+1-(u (n+1)).length)*finiteMass F (u (n+1))
      change G.wordMass (prefixList x n)=
        (1/2 : ℝ)^(n-(u n).length)*finiteMass F (u n) at ih
      rw [hstep,ih,show u (n+1)=u n++(if P.decision (prefixList x n) then [x n] else [])
        from selectedWord_tape_succ _ _ _]
      by_cases h : P.decision (prefixList x n)=true
      · have hsub : n+1-((u n).length+1)=n-(u n).length := by omega
        simp only [v,if_pos h,List.length_append,List.length_singleton,hsub]
        rw [selectionFiniteMass_snoc]
        ring
      · have hn : (u n).length≤n := selectedWord_tape_length_le _ _ _
        have hsub : n+1-(u n).length=(n-(u n).length)+1 := by omega
        simp only [v,if_neg h,List.append_nil,hsub,pow_succ]
        ring

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.selectionGambler_annotated_trace
#print axioms Agafonov.Algthermo.Storage.selectionGambler_snapshot
#print axioms Agafonov.Algthermo.Storage.selectionGambler_defined
#print axioms Agafonov.Algthermo.Storage.selectionGambler_wagerProduct
#print axioms Agafonov.Algthermo.Storage.selectionGambler_mass_eq
