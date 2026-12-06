module
public import Agafonov.Algthermo.Pushdown.SelectionPushdownProduct
public import Agafonov.Algthermo.CounterSelectionMass
public import Agafonov.Algthermo.FiniteTurnControl
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Exact mass of the pushdown selection product (Theorem 8.2)

The betting state at every machine time is determined by the selected
letters already read. The optional decision records the early snapshot
only after a silent step at that read rank.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage

open scoped BigOperators Classical
noncomputable section

private theorem firstReadRank_after_read_unbounded {C : Type} (M : Control C)
    (w : Word) {t r : ℕ} {c : C} (hc : M.trace w t = some (c,r)) :
    M.firstReadRank w (r+1) (t+1) := by
  intro u hu
  rintro ⟨e,he,_⟩
  have H := M.trace_rank_order w (show u≤t by omega) he hc
  omega

private theorem selectionLate_minimal_unbounded {C : Type} (M : Control C)
    (w : Word) {t r : ℕ} {c : C} (hc : M.trace w t = some (c,r)) :
    ∀ u < t, ¬ M.atSnapshot .late w r u := by
  intro u hu
  rintro ⟨e,he,hs⟩
  obtain ⟨f,s,hf⟩ := M.trace_exists_before w (show u+1≤t by omega) hc
  rcases M.selectionStep_cases w he hf with ⟨htrue,_,_⟩ | ⟨_,_,_,_,hr⟩
  · rw [hs rfl] at htrue
    cases htrue
  · have H := M.trace_rank_order w (show u+1≤t by omega) hf hc
    omega

private theorem pdSelectionDecision_of_snapshot (P : PushdownSelector)
    (x : Tape) {n r : ℕ} (hr : r≤n) (c : P.toPushdown.Config)
    (hc : P.toPushdown.control.snapshot P.timing (prefixList x n) r = some c) :
    P.decision (prefixList x r) = P.keep c.state c.top := by
  unfold PushdownSelector.decision
  rw [prefix_length,Control.snapshot_window_eq P.toPushdown.control P.timing x r n r
    le_rfl hr,hc]
  rfl

def pdSelectionFlagAt (P : PushdownSelector) (x : Tape)
    (n t r : ℕ) : Option Bool :=
  if P.timing = .early ∧
      (r = 0 ∨ ¬ P.toPushdown.control.firstReadRank (prefixList x n) r t) then
    some (P.decision (prefixList x r))
  else none

private theorem pdSelectionEarly_decision (P : PushdownSelector)
    (x : Tape) {n t r : ℕ} (c : P.toPushdown.Config)
    (hc : P.toPushdown.control.trace (prefixList x n) t=some (c,r))
    (hτ : P.timing = .early) :
    pdSelectionDecision P c.state c.top (pdSelectionFlagAt P x n t r) =
      P.decision (prefixList x r) := by
  let M := P.toPushdown.control
  let w := prefixList x n
  have hr : r≤n := by
    have H := M.selectionTrace_rank_le_length w t c r hc
    simpa only [w,prefix_length] using H
  by_cases hr0 : r = 0
  · simp [pdSelectionFlagAt, hr0, hτ, pdSelectionDecision]
  by_cases hf : M.firstReadRank w r t
  · have hmin : ∀ u<t, ¬ M.atSnapshot P.timing w r u := by
      rw [hτ]
      exact hf
    have hsnap : M.snapshot P.timing w r=some c :=
      M.selectionSnapshot_of_minimal P.timing w hc
        (fun H => by rw [hτ] at H; cases H) hmin
    have hD := pdSelectionDecision_of_snapshot P x hr c hsnap
    have hflag : pdSelectionFlagAt P x n t r=none :=
      ite_eq_right (fun H => H.2.elim hr0 (fun h => h hf))
    simp only [pdSelectionDecision,hflag,ite_eq_left hτ,Option.getD_none]
    exact hD.symm
  · have hflag : pdSelectionFlagAt P x n t r=some (P.decision (prefixList x r)) :=
      ite_eq_left ⟨hτ,Or.inr hf⟩
    simp only [pdSelectionDecision,hflag,ite_eq_left hτ,Option.getD_some]

private theorem pdSelectionRead_decision (P : PushdownSelector)
    (x : Tape) {n t r : ℕ} (c : P.toPushdown.Config)
    (hc : P.toPushdown.control.trace (prefixList x n) t=some (c,r))
    (hs : P.toPushdown.control.silent c=false) :
    pdSelectionDecision P c.state c.top (pdSelectionFlagAt P x n t r) =
      P.decision (prefixList x r) := by
  by_cases hτ : P.timing = .early
  · exact pdSelectionEarly_decision P x c hc hτ
  · let M := P.toPushdown.control
    let w := prefixList x n
    have hlate : P.timing = .late := by
      cases h : P.timing <;> simp_all
    have hr : r≤n := by
      have H := M.selectionTrace_rank_le_length w t c r hc
      simpa only [w,prefix_length] using H
    have hmin : ∀ u<t, ¬ M.atSnapshot P.timing w r u := by
      rw [hlate]
      exact selectionLate_minimal_unbounded M w hc
    have hsnap : M.snapshot P.timing w r=some c :=
      M.selectionSnapshot_of_minimal P.timing w hc (fun _ => hs) hmin
    rw [pdSelectionDecision,ite_eq_right hτ]
    exact (pdSelectionDecision_of_snapshot P x hr c hsnap).symm

private theorem pdSelectionFlag_silent (P : PushdownSelector)
    (x : Tape) {n t r : ℕ} (c : P.toPushdown.Config)
    (hc : P.toPushdown.control.trace (prefixList x n) t=some (c,r)) :
    (if P.timing = .early then
      some (pdSelectionDecision P c.state c.top (pdSelectionFlagAt P x n t r))
      else none) = pdSelectionFlagAt P x n (t+1) r := by
  have hf := P.toPushdown.control.not_firstReadRank_after_silent (prefixList x n) hc
  by_cases hτ : P.timing = .early
  · have H : pdSelectionFlagAt P x n (t+1) r=some (P.decision (prefixList x r)) :=
      ite_eq_left ⟨hτ,Or.inr hf⟩
    rw [ite_eq_left hτ,H,pdSelectionEarly_decision P x c hc hτ]
  · have H : pdSelectionFlagAt P x n (t+1) r=none := ite_eq_right (fun H => hτ H.1)
    rw [ite_eq_right hτ,H]

private theorem pdSelectionState_succ {Q : Type}
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q) (x : Tape) (r : ℕ) :
    F.run F.start (selectedWord P.decision (prefixList x (r+1))) =
      if P.decision (prefixList x r) then
        F.step (F.run F.start (selectedWord P.decision (prefixList x r))) (x r)
      else F.run F.start (selectedWord P.decision (prefixList x r)) := by
  rw [selectedWord_tape_succ]
  by_cases h : P.decision (prefixList x r)=true
  · simp only [ite_eq_left h]
    change F.machine.run F.start (selectedWord P.decision (prefixList x r)++[x r]) =
      F.step (F.machine.run F.start (selectedWord P.decision (prefixList x r))) (x r)
    exact F.machine.run_append F.start (selectedWord P.decision (prefixList x r)) [x r]
  · simp only [ite_eq_right h,List.append_nil]

/-- Every defined selector trace carries the exact finite-state
state on the letters selected before its current read rank. -/
theorem pdSelectionGambler_annotated_trace {Q : Type} [Fintype Q]
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    (x : Tape) (n : ℕ) :
    ∀ (t r : ℕ) (c : P.toPushdown.Config),
      P.toPushdown.control.trace (prefixList x n) t=some (c,r) →
      (pdSelectionGambler P F.start F.step W).toPushdown.control.trace
        (prefixList x n) t =
        some (pdSelectionLift P c
          (F.run F.start (selectedWord P.decision (prefixList x r)))
          (pdSelectionFlagAt P x n t r),r) := by
  let G := pdSelectionGambler P F.start F.step W
  let A := G.toPushdown.control
  let M := P.toPushdown.control
  let w := prefixList x n
  let q (r : ℕ) := F.run F.start (selectedWord P.decision (prefixList x r))
  let f (t r : ℕ) := pdSelectionFlagAt P x n t r
  change ∀ t r c,M.trace w t=some (c,r) →
    A.trace w t=some (pdSelectionLift P c (q r) (f t r),r)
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
      have hf : f 0 0 = pdSelectionInitialFlag P := by
        change pdSelectionFlagAt P x n 0 0 = pdSelectionInitialFlag P
        unfold pdSelectionFlagAt pdSelectionInitialFlag
        by_cases hτ : P.timing = .early
        · rw [ite_eq_left ⟨hτ,Or.inl rfl⟩,ite_eq_left hτ]
          congr 1
          unfold PushdownSelector.decision
          rw [prefix_length,hτ]
          have hS : M.snapshot .early (prefixList x 0) 0 = some M.initial :=
            M.selectionSnapshot_of_minimal .early (prefixList x 0) (t:=0) rfl
              (by intro H; cases H) (by intro u hu; omega)
          rw [hS]
          rfl
        · rw [ite_eq_right (fun h => hτ h.1),ite_eq_right hτ]
      rw [hq,hf]
      rfl
  | succ t ih =>
      intro s d hd
      obtain ⟨c,r,hc⟩ := M.trace_exists_before w (Nat.le_succ t) hd
      have hA := ih r c hc
      let z := pdSelectionLift P c (q r) (f t r)
      change A.trace w t=some (z,r) at hA
      have hsil : A.silent z=M.silent c :=
        pdSelectionGambler_silent P F.start F.step W c (q r) (f t r)
      rcases M.selectionStep_cases w hc hd with ⟨hs,ha,hr⟩ | ⟨b,hs,hb,ha,hr⟩
      · subst s
        have hs' : A.silent z=true := hsil.trans hs
        have hmove : A.advance z none=some (pdSelectionLift P d (q r) (f (t+1) r)) := by
          calc
            _ = (M.advance c none).map
                (fun e => pdSelectionLiftStep P F.step c e (q r) (f t r) none) :=
              pdSelectionGambler_advance P F.start F.step W c (q r) (f t r) none
            _ = _ := by
              rw [ha]
              change some (pdSelectionLift P d (q r)
                (if P.timing = .early then
                  some (pdSelectionDecision P c.state c.top (f t r))
                  else none))=_
              have hflag :
                  (if P.timing = .early then
                    some (pdSelectionDecision P c.state c.top (f t r))
                    else none) = f (t+1) r :=
                pdSelectionFlag_silent P x c hc
              exact congrArg (fun e : Option Bool => some (pdSelectionLift P d (q r) e)) hflag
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
        have hkeep : pdSelectionDecision P c.state c.top (f t r) =
            P.decision (prefixList x r) :=
          pdSelectionRead_decision P x c hc hs
        have hf : f (t+1) (r+1)=none := by
          have H := firstReadRank_after_read_unbounded M w hc
          exact ite_eq_right (fun h => h.2.elim (by omega) (fun hn => hn H))
        have hq := pdSelectionState_succ P F x r
        have hmove : A.advance z (some (x r))=
            some (pdSelectionLift P d (q (r+1)) (f (t+1) (r+1))) := by
          calc
            _ = (M.advance c (some (x r))).map
                (fun e => pdSelectionLiftStep P F.step c e (q r) (f t r) (some (x r))) :=
              pdSelectionGambler_advance P F.start F.step W c (q r) (f t r) (some (x r))
            _ = _ := by
              rw [ha,hf]
              change some (pdSelectionLift P d
                (if pdSelectionDecision P c.state c.top (f t r)
                  then F.step (q r) (x r) else q r) none)=_
              rw [hkeep]
              exact congrArg (fun p => some (pdSelectionLift P d p none)) hq.symm
        exact selectionTrace_read_step A w t r z _ (x r) hA hs' hb' hmove

/-- At the common snapshot time the product sees the selector's
configuration and the correct finite-state betting state. -/
theorem pdSelectionGambler_snapshot {Q : Type} [Fintype Q]
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    (x : Tape) (n r : ℕ)
    (hd : P.toPushdown.control.Defined P.timing (prefixList x n)) (hr : r≤n) :
    ∃ (c : P.toPushdown.Config) (f : Option Bool),
      P.toPushdown.control.snapshot P.timing (prefixList x n) r=some c ∧
      pdSelectionDecision P c.state c.top f = P.decision (prefixList x r) ∧
      (pdSelectionGambler P F.start F.step W).toPushdown.control.snapshot
        P.timing (prefixList x n) r =
        some (pdSelectionLift P c
          (F.run F.start (selectedWord P.decision (prefixList x r))) f) := by
  let M := P.toPushdown.control
  let G := pdSelectionGambler P F.start F.step W
  let A := G.toPushdown.control
  let w := prefixList x n
  obtain ⟨t,ht,c,hc,hstable⟩ := M.time_spec_of_snapshot_some P.timing w r
    (hd r (by rw [prefix_length]; exact hr))
  have ht' : A.time P.timing w r=some t :=
    (pdSelectionGambler_time P F.start F.step W P.timing w r).trans ht
  have htrace := pdSelectionGambler_annotated_trace P F W x n t r c hc
  refine ⟨c,pdSelectionFlagAt P x n t r,?_,?_,?_⟩
  · exact selectionSnapshot_at_time M P.timing w r t c ht hc
  · by_cases he : P.timing = .early
    · exact pdSelectionEarly_decision P x c hc he
    · have hl : P.timing = .late := by
        cases hτ : P.timing <;> simp_all
      exact pdSelectionRead_decision P x c hc (hstable hl)
  · exact selectionSnapshot_at_time A P.timing w r t _ ht' htrace

theorem pdSelectionGambler_defined {Q : Type} [Fintype Q]
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    (x : Tape) (n : ℕ)
    (hd : P.toPushdown.control.Defined P.timing (prefixList x n)) :
    (pdSelectionGambler P F.start F.step W).toPushdown.control.Defined
      P.timing (prefixList x n) := by
  intro r hr
  have hrn : r≤n := by simpa only [prefix_length] using hr
  obtain ⟨c,f,_,_,hs⟩ := pdSelectionGambler_snapshot P F W x n r hd hrn
  exact congrArg Option.isSome hs

/-- The finite product of wagers at every input horizon has the
original selected-letter probabilities and fair omitted-letter probabilities. -/
theorem pdSelectionGambler_wagerProduct {Q : Type} [Fintype Q]
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    (x : Tape) (n : ℕ)
    (hd : P.toPushdown.control.Defined P.timing (prefixList x n))
    (hW : ∀ q a, ((W q).weight a : ℝ)=F.wager q a) :
    (pdSelectionGambler P F.start F.step W).wordMass (prefixList x n) =
      ∏ i : Fin n, if P.decision (prefixList x i.val) then
        F.wager (F.run F.start (selectedWord P.decision (prefixList x i.val))) (x i.val)
      else (1/2 : ℝ) := by
  let G := pdSelectionGambler P F.start F.step W
  let w := prefixList x n
  let v (r : ℕ) : ℝ := if P.decision (prefixList x r) then
    F.wager (F.run F.start (selectedWord P.decision (prefixList x r))) (x r)
      else 1/2
  change G.wordMass w=∏ i : Fin n,v i.val
  have hdef : G.toPushdown.control.Defined G.timing w :=
    pdSelectionGambler_defined P F W x n hd
  unfold PushdownGambler.wordMass mass
  rw [ite_eq_left hdef]
  calc
    _ = ∏ i : Fin w.length,v i.val := by
      apply Finset.prod_congr rfl
      intro i _
      have hr : i.val≤n :=
        (le_of_lt i.isLt).trans (le_of_eq (prefix_length x n))
      obtain ⟨c,f,_,hD,hg⟩ := pdSelectionGambler_snapshot P F W x n i.val hd hr
      let q := F.run F.start (selectedWord P.decision (prefixList x i.val))
      have ha : w.get i = x i.val :=
        List.getElem_ofFn (f := fun j : Fin n => x j) i.isLt
      change ((G.toPushdown.control.snapshot P.timing w i.val).map
        (fun c => ((G.bet c.state c.top).weight (w.get i) : ℝ))).getD 0 = v i.val
      change G.toPushdown.control.snapshot P.timing w i.val =
        some (pdSelectionLift P c q f) at hg
      calc
        _ = ((G.bet (pdSelectionLift P c q f).state (pdSelectionLift P c q f).top).weight (w.get i) : ℝ) :=
          selectionSnapshot_eval (G.toPushdown.control.snapshot P.timing w i.val)
            (pdSelectionLift P c q f) hg
            (fun c => ((G.bet c.state c.top).weight (w.get i) : ℝ))
        _ = ((if pdSelectionDecision P c.state c.top f then W q else selectionFairWager).weight
            (x i.val) : ℝ) :=
          congrArg₂ (fun (U : Wager) (a : Bit) => (U.weight a : ℝ))
            (pdSelectionGambler_bet P F.start F.step W c q f) ha
        _ = v i.val := by
          change ((if pdSelectionDecision P c.state c.top f then W q else selectionFairWager).weight
            (x i.val) : ℝ) =
            (if P.decision (prefixList x i.val) then F.wager q (x i.val) else 1/2)
          rw [hD]
          by_cases h : P.decision (prefixList x i.val)=true
          · simp only [ite_eq_left h]
            exact hW q _
          · simp only [ite_eq_right h]
            norm_num [selectionFairWager]
    _ = _ := congrArg (fun k : ℕ => ∏ i : Fin k,v i.val) (prefix_length x n)

/-- The selected finite mass is multiplied by one half for each
omitted letter. This exact probability identity does not need
positivity or a logarithm of either mass. -/
theorem pdSelectionGambler_mass_eq {Q : Type} [Fintype Q]
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    (x : Tape)
    (hd : ∀ n,P.toPushdown.control.Defined P.timing (prefixList x n))
    (hW : ∀ q a, ((W q).weight a : ℝ)=F.wager q a) :
    ∀ n,(pdSelectionGambler P F.start F.step W).wordMass (prefixList x n) =
      (1/2 : ℝ)^(n-(selectedWord P.decision (prefixList x n)).length)*
        finiteMass F (selectedWord P.decision (prefixList x n)) := by
  let G := pdSelectionGambler P F.start F.step W
  let u (n : ℕ) := selectedWord P.decision (prefixList x n)
  let v (r : ℕ) : ℝ := if P.decision (prefixList x r) then
    F.wager (F.run F.start (u r)) (x r) else 1/2
  have hprod (n : ℕ) : G.wordMass (prefixList x n)=∏ i : Fin n,v i.val :=
    pdSelectionGambler_wagerProduct P F W x n (hd n) hW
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
        simp only [v,ite_eq_left h,List.length_append,List.length_singleton,hsub]
        rw [selectionFiniteMass_snoc]
        ring
      · have hn : (u n).length≤n := selectedWord_tape_length_le _ _ _
        have hsub : n+1-(u n).length=(n-(u n).length)+1 := by omega
        simp only [v,ite_eq_right h,List.append_nil,hsub,pow_succ]
        ring

end
end Agafonov.Algthermo.Pushdown
