module
public import Agafonov.Algthermo.Heads.PairingMaskAddress
public import Agafonov.Algthermo.SelectionRanks
public import Agafonov.AdaptiveEmbedding
public import Mathlib.Data.Bool.Basic
@[expose] public section

/-!
# The three-head pairing controller

The controller of the adaptive three-head separation (§4) reads flags
at two cursors, advances on the four-cell grid and compares the data of
the last synchronized pair. Its alarm is a pre-read state used at the
following leader step.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

private abbrev PairControl := Fin 7 × (Fin 2 × Fin 2) × (Bool × Bool) × Bool

private def pairMove (a b : Fin 2) : Bool × Bool :=
  (decide (a = b ∨ a = 1), decide (a = b ∨ b = 1))

private def pairMoveHeads (m : Bool × Bool) (i : Fin 2) : Bool :=
  if i = 0 then m.1 else m.2

private theorem pairMove_both (a b : Fin 2) :
    ((pairMove a b).1 && (pairMove a b).2) = decide (a = b) := by
  fin_cases a <;> fin_cases b <;> decide

private def pairStep (s : PairControl) (u : Fin 2 → Fin 2) : PairControl × (Fin 2 → Bool) :=
  match s.1.val with
  | 0 => ((1,(u 0,0),(false,false),false), fun _ => true)
  | 1 => ((2,(s.2.1.1,u 1),(false,false),false), fun _ => true)
  | 2 => ((3,s.2.1,(false,false),false), pairMoveHeads (false,true))
  | 3 =>
    let m := pairMove s.2.1.1 s.2.1.2
    ((4,s.2.1,m,s.2.2.2 && decide (u 0 ≠ u 1)), pairMoveHeads m)
  | 4 => ((5,s.2.1,s.2.2.1,false), pairMoveHeads s.2.2.1)
  | 5 =>
    let m := s.2.2.1
    ((6,(if m.1 then u 0 else s.2.1.1, if m.2 then u 1 else s.2.1.2),m,false),
      pairMoveHeads m)
  | _ => ((3,s.2.1,(false,false),s.2.2.1.1 && s.2.2.1.2), pairMoveHeads s.2.2.1)

private def pairBet (s : PairControl) (b : Fin 2) : ℚ :=
  if s.1.val = 4 ∧ s.2.2.2 = true then (if b = 1 then 1 else 0) else 1 / 2

private def pairingMachine : AdaptiveMultiheadGambler (Fin 2) PairControl 2 where
  alphabet_card := by simp
  start := (0,(0,0),(false,false),false)
  step s u _ := pairStep s u
  bet := pairBet
  bet_nonneg s b := by
    unfold pairBet
    split
    · split <;> norm_num
    · norm_num
  bet_sum s := by
    rw [Fin.sum_univ_two]
    by_cases h : s.1.val = 4 ∧ s.2.2.2 = true <;> norm_num [pairBet,h]

private def pairPositions (i j : ℕ) : Fin 2 → ℕ :=
  fun a => if a = 0 then i else j

private theorem pairPositions_advance (i j : ℕ) (m : Bool × Bool) :
    (fun a => pairPositions i j a + (pairMoveHeads m a).toNat) =
      pairPositions (i+m.1.toNat) (j+m.2.toNat) := by
  funext a
  by_cases ha : a = 0 <;> simp [pairPositions,pairMoveHeads,ha]

private theorem pairingRun_movement (A B : ℕ → Fin 2) (j : ℕ) :
    let s := pairingRun A B j
    let m := pairMove (A s.1) (B s.2.1)
    (pairingRun A B (j+1)).1 = s.1 + m.1.toNat ∧
      (pairingRun A B (j+1)).2.1 = s.2.1 + m.2.toNat := by
  intro s m
  rw [pairingRun]
  change s.1 + (if A s.1 = B s.2.1 ∨ A s.1 = 1 then 1 else 0) = s.1 + m.1.toNat ∧
    s.2.1 + (if A s.1 = B s.2.1 ∨ B s.2.1 = 1 then 1 else 0) = s.2.1 + m.2.toNat
  constructor
  · by_cases h : A s.1 = B s.2.1 ∨ A s.1 = 1 <;> simp [m, pairMove, h]
  · by_cases h : A s.1 = B s.2.1 ∨ B s.2.1 = 1 <;> simp [m, pairMove, h]

private def roundNotice (A B : ℕ → Fin 2) (j : ℕ) : Bool :=
  if j = 0 then false else decide (pairingSync A B (j-1))

private theorem roundNotice_next (A B : ℕ → Fin 2) (j : ℕ) :
    roundNotice A B (j+1) = decide (pairingSync A B j) := by simp [roundNotice]

private theorem pairingMachine_four_steps (A B U V : ℕ → Fin 2) (j : ℕ) :
    let x := pairingTape A B U V
    let i := (pairingRun A B j).1
    let l := (pairingRun A B j).2.1
    let f := (A i,B l)
    let m := pairMove f.1 f.2
    let u := m.1.toNat
    let v := m.2.toNat
    let s := 3+4*j
    ∀ _hs : pairingMachine.run x s =
      ((3,f,(false,false),roundNotice A B j),pairPositions (4*i+2) (4*l+3)),
    pairingMachine.run x (s+1) = ((4,f,m,roundNotice A B j && decide
      (x (4*i+2) ≠ x (4*l+3))),pairPositions (4*i+2+u) (4*l+3+v)) ∧
    pairingMachine.run x (s+2) = ((5,f,m,false),pairPositions (4*i+2+2*u) (4*l+3+2*v)) ∧
    pairingMachine.run x (s+3) = ((6,(A (i+u),B (l+v)),m,false),pairPositions (4*i+2+3*u) (4*l+3+3*v)) ∧
    pairingMachine.run x (s+4) = ((3,(A (i+u),B (l+v)),(false,false),
      roundNotice A B (j+1)),pairPositions (4*(i+u)+2) (4*(l+v)+3)) := by
  intro x i l f m u v s hs
  have hadd1 : pairingMachine.run x (s+1) = ((4,f,m,roundNotice A B j && decide
      (x (4*i+2) ≠ x (4*l+3))),pairPositions (4*i+2+u) (4*l+3+v)) := by
    rw [AdaptiveMultiheadGambler.run, hs]
    change ((4,f,m,roundNotice A B j && decide (x (4*i+2) ≠ x (4*l+3))),
      fun a => pairPositions (4*i+2) (4*l+3) a + (pairMoveHeads m a).toNat) = _
    exact congrArg (fun h => (_, h)) (pairPositions_advance (4*i+2) (4*l+3) m)
  have hadd2 : pairingMachine.run x (s+2) =
      ((5,f,m,false),pairPositions (4*i+2+2*u) (4*l+3+2*v)) := by
    rw [show s+2 = s+1+1 by omega, AdaptiveMultiheadGambler.run, hadd1]
    change ((5,f,m,false), fun a => pairPositions (4*i+2+u) (4*l+3+v) a +
      (pairMoveHeads m a).toNat) = _
    rw [pairPositions_advance]
    change ((5,f,m,false),pairPositions (4*i+2+u+u) (4*l+3+v+v)) = _
    rw [show 4*i+2+u+u=4*i+2+2*u by omega, show 4*l+3+v+v=4*l+3+2*v by omega]
  have ha : (if m.1 then x (4*i+2+2*u) else A i) = A (i+u) := by
    cases h : m.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> dsimp [u] <;> rw [h]
    · simp
    · rw [show 4*i+2+2*true.toNat = 4*(i+1) by simp; omega]
      exact (pairingTape_roles A B U V (i+1)).1
  have hb : (if m.2 then x (4*l+3+2*v) else B l) = B (l+v) := by
    cases h : m.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> dsimp [v] <;> rw [h]
    · simp
    · rw [show 4*l+3+2*true.toNat = 4*(l+1)+1 by simp; omega]
      exact (pairingTape_roles A B U V (l+1)).2.1
  have hadd3 : pairingMachine.run x (s+3) = ((6,(A (i+u),B (l+v)),m,false),
      pairPositions (4*i+2+3*u) (4*l+3+3*v)) := by
    rw [show s+3 = s+2+1 by omega, AdaptiveMultiheadGambler.run, hadd2]
    change ((6,((if m.1 then x (4*i+2+2*u) else A i),
      (if m.2 then x (4*l+3+2*v) else B l)),m,false),
      fun a => pairPositions (4*i+2+2*u) (4*l+3+2*v) a +
        (pairMoveHeads m a).toNat) = _
    rw [ha,hb,pairPositions_advance]
    change ((6,(A (i+u),B (l+v)),m,false),
      pairPositions (4*i+2+2*u+u) (4*l+3+2*v+v)) = _
    rw [show 4*i+2+2*u+u=4*i+2+3*u by omega, show 4*l+3+2*v+v=4*l+3+3*v by omega]
  have hadd4 : pairingMachine.run x (s+4) = ((3,(A (i+u),B (l+v)),(false,false),
      roundNotice A B (j+1)),pairPositions (4*(i+u)+2) (4*(l+v)+3)) := by
    rw [show s+4 = s+3+1 by omega, AdaptiveMultiheadGambler.run, hadd3]
    have hnotice : (m.1 && m.2) = roundNotice A B (j+1) := by
      rw [roundNotice_next, pairMove_both]
      change decide (A i = B l) = decide (pairingSync A B j)
      exact @Bool.decide_congr (A i = B l) (pairingSync A B j) _ _ Iff.rfl
    simp only [pairingMachine, pairStep, pairPositions_advance, hnotice]
    congr 2 <;> dsimp [u,v] <;> omega
  exact ⟨hadd1,hadd2,hadd3,hadd4⟩

private theorem pairingMachine_round (A B U V : ℕ → Fin 2) (j : ℕ) :
    let x := pairingTape A B U V
    let s := pairingRun A B j
    pairingMachine.run x (3+4*j) =
      ((3,(A s.1,B s.2.1),(false,false),roundNotice A B j),
        pairPositions (4*s.1+2) (4*s.2.1+3)) := by
  induction j with
  | zero =>
    have ha := (pairingTape_roles A B U V 0).1
    have hb := (pairingTape_roles A B U V 0).2.1
    simp [pairingRun, roundNotice, pairingMachine, AdaptiveMultiheadGambler.run,
      pairStep, pairMoveHeads, ha, hb]
    funext i
    fin_cases i <;> decide
  | succ j ih =>
    have h := (pairingMachine_four_steps A B U V j ih).2.2.2
    change pairingMachine.run (pairingTape A B U V) (3+4*(j+1)) = _
    rw [show 3+4*(j+1) = 3+4*j+4 by omega]
    rw [(pairingRun_movement A B j).1, (pairingRun_movement A B j).2]
    exact h

private theorem pairingAlarm_iff (A B U V : ℕ → Fin 2) (j : ℕ) :
    let x := pairingTape A B U V
    let s := pairingRun A B (j+1)
    (roundNotice A B (j+1) && decide (x (4*s.1+2) ≠ x (4*s.2.1+3))) = true ↔
      pairingMaskTime A B (j+2) ∧ A (j+2) = 1 := by
  intro x s
  rw [Bool.and_eq_true, roundNotice_next, decide_eq_true_eq, decide_eq_true_eq]
  have he : pairingMaskTime A B (j+2) ↔
      pairingSync A B j ∧ ∃ e : ℕ, s.2.2 = 2^e := by
    constructor
    · rintro ⟨i,hi,hsi,hpow⟩
      have hij : i = j := by omega
      subst i
      exact ⟨hsi,hpow⟩
    · rintro ⟨hs,hpow⟩
      exact ⟨j,rfl,hs,hpow⟩
  rw [he, and_assoc]
  apply and_congr_right
  intro hsync
  have hsource := (pairingTape_roles A B U V s.1).2.2.1
  have hcopyCell := (pairingTape_roles A B U V s.2.1).2.2.2
  change x (4*s.1+2) = U s.1 at hsource
  change x (4*s.2.1+3) = pairingCopy A B U V s.2.1 at hcopyCell
  rw [hsource,hcopyCell]
  have hcopy := pairingCopy_of_sync A B U V j hsync
  change pairingCopy A B U V s.2.1 = U s.1 +
    (if ∃ e : ℕ, s.2.2 = 2^e then A (j+2) else 0) at hcopy
  rw [hcopy]
  by_cases hpow : ∃ e : ℕ, s.2.2 = 2^e
  · have hne : ∀ u b : Fin 2, u ≠ u + b ↔ b = 1 := by
      decide
    simp only [hpow, ite_true, true_and, hne]
  · simp [hpow]

private theorem pairingAlarm_leader (A B U V : ℕ → Fin 2) (j : ℕ) :
    let x := pairingTape A B U V
    let s := pairingRun A B j
    (roundNotice A B j && decide (x (4*s.1+2) ≠ x (4*s.2.1+3))) = true →
      x (4+4*j) = 1 := by
  intro x s h
  cases j with
  | zero => simp [roundNotice] at h
  | succ j =>
    have hone := ((pairingAlarm_iff A B U V j).mp h).2
    have haddr : 4 + 4 * (j+1) = 4 * (j+2) := by omega
    rw [haddr]
    exact (pairingTape_roles A B U V (j+2)).1.trans hone

private theorem pairingMachine_factor_alarm (A B U V : ℕ → Fin 2) (n : ℕ) :
    let x := pairingTape A B U V
    pairingMachine.factor (pairingMachine.betState x n) (x n) =
      if pairingAlarmAt A B n then 2 else 1 := by
  intro x
  by_cases h : n < 3
  · have hnone : ¬ pairingAlarmAt A B n := by
      rintro ⟨_,⟨j,hj,_,_⟩,_⟩
      omega
    rw [ite_eq_right hnone]
    interval_cases n <;> norm_num [AdaptiveMultiheadGambler.factor, AdaptiveMultiheadGambler.betState,
      AdaptiveMultiheadGambler.run, pairingMachine, pairStep, pairBet]
  · let j := (n-3)/4
    let p := (n-3)%4
    have hp : p < 4 := Nat.mod_lt _ (by decide)
    have hn : n = 3+4*j+p := by dsimp [j,p]; omega
    have hr := pairingMachine_round A B U V j
    have ha := pairingMachine_four_steps A B U V j hr
    let s := pairingRun A B j
    let alarm := roundNotice A B j && decide (x (4*s.1+2) ≠ x (4*s.2.1+3))
    have hgood : alarm = true → x (3+4*j+1) = 1 := by
      rw [show 3+4*j+1=4+4*j by omega]
      exact pairingAlarm_leader A B U V j
    have haddress : pairingAlarmAt A B (3+4*j+1) ↔ alarm = true := by
      have hmod : (3+4*j+1) % 4 = 0 := by omega
      have hdiv : (3+4*j+1) / 4 = j+1 := by omega
      simp only [pairingAlarmAt, hmod, hdiv, true_and]
      have hround (d : ℕ) :
          pairingMaskTime A B (d+1) ∧ A (d+1) = 1 ↔
            (roundNotice A B d && decide
              (x (4*(pairingRun A B d).1+2) ≠ x (4*(pairingRun A B d).2.1+3))) = true := by
        cases d with
        | zero =>
          have hsmall : ¬ pairingMaskTime A B (0+1) := by
            rintro ⟨i,hi,_,_⟩
            omega
          simp [hsmall,roundNotice]
        | succ d => exact (pairingAlarm_iff A B U V d).symm
      exact hround j
    rw [hn]
    unfold AdaptiveMultiheadGambler.factor AdaptiveMultiheadGambler.betState
    interval_cases p
    · have hrem : (3+4*j+0)%4 ≠ 0 := by omega
      rw [ite_eq_right (fun h => hrem h.1), Nat.add_zero, hr]
      norm_num [pairingMachine,pairBet]
    · rw [ha.1]
      by_cases hal : alarm = true
      · rw [ite_eq_left (haddress.mpr hal)]
        have hw := hgood hal
        simp only [alarm, Bool.and_eq_true, decide_eq_true_eq, x, s] at hal
        norm_num [pairingMachine,pairBet,hal,hw]
      · rw [ite_eq_right (fun h => hal (haddress.mp h))]
        simp only [alarm, Bool.and_eq_true, decide_eq_true_eq, x, s] at hal
        norm_num [pairingMachine,pairBet,hal]
    · have hrem : (3+4*j+2)%4 ≠ 0 := by omega
      rw [ite_eq_right (fun h => hrem h.1), ha.2.1]
      norm_num [pairingMachine,pairBet]
    · have hrem : (3+4*j+3)%4 ≠ 0 := by omega
      rw [ite_eq_right (fun h => hrem h.1), ha.2.2.1]
      norm_num [pairingMachine,pairBet]

/-- The normalized capital doubles exactly at the winning alarm cells. -/
theorem pairingTape_exists_alarm_capital :
    ∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 2),
      ∀ A B U V n, G.finiteNormalizedCapital (prefixList (pairingTape A B U V) n) =
        (2 : ℝ)^retained (pairingAlarmAt A B) n := by
  let G := reindexAdaptive pairingMachine (Fintype.equivFin PairControl)
  refine ⟨_,G,?_⟩
  intro A B U V n
  let x := pairingTape A B U V
  have he (n : ℕ) : G.finiteNormalizedCapital (prefixList x n) =
      pairingMachine.finiteNormalizedCapital (prefixList x n) := by
    unfold G AdaptiveMultiheadGambler.finiteNormalizedCapital AdaptiveMultiheadGambler.finiteFactors
    rw [reindexAdaptive_trace]
  change G.finiteNormalizedCapital (prefixList x n) = _
  rw [he]
  induction n with
  | zero => simp [retained, prefixList, AdaptiveMultiheadGambler.finiteNormalizedCapital_nil]
  | succ n ih =>
    rw [AdaptiveMultiheadGambler.prefixList_snoc',pairingMachine.finiteNormalizedCapital_snoc,
      pairingMachine.finiteBetState_prefix,ih,pairingMachine_factor_alarm A B U V,retained_succ]
    by_cases h : pairingAlarmAt A B n <;> simp [h,pow_succ]

/-- One finite three-head gambler never loses on any realization of the
pairing tape, including tapes on which only finitely many pairs occur. -/
theorem pairingTape_exists_monotone_capital :
    ∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 2),
      ∀ A B U V, Monotone (fun n => G.finiteNormalizedCapital
        (prefixList (pairingTape A B U V) n)) := by
  obtain ⟨q,G,hG⟩ := pairingTape_exists_alarm_capital
  refine ⟨q,G,?_⟩
  intro A B U V
  apply monotone_nat_of_le_succ
  intro n
  rw [hG,hG,retained_succ]
  by_cases h : pairingAlarmAt A B n
  · rw [ite_eq_left h,pow_succ]
    nlinarith only [show 0 ≤ (2 : ℝ)^retained (pairingAlarmAt A B) n by positivity]
  · rw [ite_eq_right h,Nat.add_zero]

end
end Agafonov.Algthermo.Heads
