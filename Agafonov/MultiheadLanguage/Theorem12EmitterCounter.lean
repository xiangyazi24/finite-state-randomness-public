import Agafonov.MultiheadLanguage.Theorem12Emitter
import Mathlib.Algebra.Order.Ring.Int

/-!
# Signed affine counter commands

Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12,
Claims 13–14 and repaired Lemma 16 (E11).

The affine driver executes the existing signed one-head unit
counter with its scanning head stationary during each unit call.
All intermediate signed values are between the initial and
requested values, so every call respects the digit bound.
-/

namespace Agafonov.MultiheadLanguage
namespace TwelveEmitter

noncomputable section

abbrev CounterState (B : ℕ) := Bool × TwelveDigitState B

def counterEntry (B : ℕ) (plus : Bool) (high : Fin (B+1)) (neg : Bool) :
    CounterState B :=
  (plus,high,neg,TwelveDigitMode.entry plus)

def counterSeed (B : ℕ) : CounterState B :=
  counterEntry B true 0 false

def counterFlag {B : ℕ} (a : CounterState B) : Bool :=
  match a.2.2.2 with
  | .done z => z
  | _ => false

def counterValue {B : ℕ} (n : ℕ) (a : CounterState B) (p : ℕ) : ℤ :=
  twelveCounterValue n a.2.1.val p a.2.2.1

def counterTarget (B : ℕ) : Target (CounterState B) where
  prepare := fun a v =>
    (a.1,a.2.1,a.2.2.1,TwelveDigitMode.done (decide (a.2.1.val = 0 ∧ v = .left)))
  beginUnit := fun a => counterEntry B a.1 a.2.1 a.2.2.1
  tick := fun a v => (twelveDigitTick a.2 v).map fun z => ((a.1,z.1),z.2)

/-- The unit counter uses exactly the finite digit control (Claim 13). -/
private theorem twelveUnitCounter_size (B : ℕ) :
    (twelveUnitCounter B).size = Fintype.card (TwelveDigitState B) := rfl

private def decode (B : ℕ) (i : Fin (twelveUnitCounter B).size) : TwelveDigitState B :=
  (Fintype.equivFin (TwelveDigitState B)).symm i

private theorem decode_entry (B : ℕ) (plus : Bool) (high : Fin (B+1)) (neg : Bool) :
    decode B ((twelveUnitCounter B).entry plus high neg) =
      (high,neg,TwelveDigitMode.entry plus) := by
  change (Fintype.equivFin (TwelveDigitState B)).symm
    (Fintype.equivFin (TwelveDigitState B) (high,neg,TwelveDigitMode.entry plus)) = _
  exact Equiv.symm_apply_apply _ _

/-- The encoded table exposes the vector tick of a routine. -/
private theorem routine_table_eq {S : Type} [Fintype S] {k : ℕ}
    (s : S) (accepts : S → Bool)
    (tick : S → (Fin k → TwoWaySymbol Unit) →
      Option (S × (Fin k → TwoWayDir)))
    (i : Fin (Fintype.card S)) (v : TwoWayView Unit k) :
    (twelveRoutineMachine s accepts tick).table i v =
      (match tick ((Fintype.equivFin S).symm i) v.letters with
      | none => (∅ : Finset (TwoWayAction (Fintype.card S) k))
      | some (j, m) => {(Fintype.equivFin S j, m)}) := by
  classical
  rfl

/-- For a one-head routine, lift the scalar move to a constant
movement vector only after inspecting the scalar tick. -/
private theorem scalar_routine_table {S : Type} [Fintype S]
    (s : S) (accepts : S → Bool)
    (tick : S → TwoWaySymbol Unit → Option (S × TwoWayDir))
    (i : Fin (Fintype.card S)) (v : TwoWayView Unit 1) :
    (twelveRoutineMachine (k := 1) s accepts
      (fun u w => (tick u (w 0)).map (fun z => (z.1, fun _ => z.2)))).table i v =
      (match tick ((Fintype.equivFin S).symm i) (v.letters 0) with
      | none => (∅ : Finset (TwoWayAction (Fintype.card S) 1))
      | some (j, m) => {(Fintype.equivFin S j, fun _ : Fin 1 => m)}) := by
  rw [routine_table_eq]
  cases tick ((Fintype.equivFin S).symm i) (v.letters 0) with
  | none => rfl
  | some z =>
      rcases z with ⟨j, m⟩
      rfl

/-- Claim 13: expose a unit-counter table entry at a cardinal-indexed
control. The scalar tick result is supplied before comparing the
empty or singleton action tables. -/
private theorem counter_table_eq (B : ℕ)
    (i : Fin (Fintype.card (TwelveDigitState B))) (v : TwoWayView Unit 1)
    (o : Option (TwelveDigitState B × TwoWayDir))
    (ho : twelveDigitTick ((Fintype.equivFin (TwelveDigitState B)).symm i)
      (v.letters 0) = o) :
    (twelveUnitCounter B).machine.table (Fin.cast (twelveUnitCounter_size B).symm i) v =
      (match o with
      | none => (∅ : Finset (TwoWayAction (twelveUnitCounter B).size 1))
      | some (j, m) =>
          {(Fin.cast (twelveUnitCounter_size B).symm
            (Fintype.equivFin (TwelveDigitState B) j), fun _ : Fin 1 => m)}) := by
  let s : TwelveDigitState B := (0, false, .entry true)
  let accepts : TwelveDigitState B → Bool := fun u =>
    match u.2.2 with
    | .done _ => true
    | _ => false
  have hi : Fin.cast (twelveUnitCounter_size B).symm i = i := Fin.ext rfl
  have htable :
      (twelveUnitCounter B).machine.table (Fin.cast (twelveUnitCounter_size B).symm i) v =
        (twelveRoutineMachine (k := 1) s accepts
          (fun u w => (twelveDigitTick u (w 0)).map
            (fun z => (z.1, fun _ => z.2)))).table i v := by
    calc
      _ = (twelveUnitCounter B).machine.table i v :=
        congrArg (fun j : Fin (twelveUnitCounter B).size =>
          (twelveUnitCounter B).machine.table j v) hi
      _ = _ := by
        with_unfolding_all rfl
  have hs := scalar_routine_table s accepts (@twelveDigitTick B) i v
  rw [ho] at hs
  cases o with
  | none =>
      exact htable.trans hs
  | some z =>
      rcases z with ⟨j,m⟩
      have hj : Fin.cast (twelveUnitCounter_size B).symm
          (Fintype.equivFin (TwelveDigitState B) j) =
          Fintype.equivFin (TwelveDigitState B) j := Fin.ext rfl
      change (twelveUnitCounter B).machine.table
          (Fin.cast (twelveUnitCounter_size B).symm i) v =
        ({(Fin.cast (twelveUnitCounter_size B).symm
            (Fintype.equivFin (TwelveDigitState B) j), fun _ : Fin 1 => m)} :
          Finset (TwoWayAction (twelveUnitCounter B).size 1))
      rw [hj]
      exact htable.trans hs

/-- Decode a genuine step of the existing one-head counter as a
step of its abstract unit-operation relation. -/
private theorem counter_decode_step (B n : ℕ) (plus : Bool)
    (c d : Config 1 (twelveUnitCounter B).size)
    (h : TwoWayStep false (twelveUnitCounter B).machine (List.replicate n ()) c d) :
    UnitStep (counterTarget B) n ((plus,decode B c.state),c.pos 0)
      ((plus,decode B d.state),d.pos 0) := by
  rcases h with ⟨hc,a,ha,hd,hm,hr⟩
  have hc' : c.pos 0 ≤ n+1 := by
    simpa only [List.length_replicate] using hc 0
  have hr' : d.pos 0 ≤ n+1 := by
    simpa only [List.length_replicate] using hr 0
  let i : Fin (Fintype.card (TwelveDigitState B)) :=
    Fin.cast (twelveUnitCounter_size B) c.state
  have hi : Fin.cast (twelveUnitCounter_size B).symm i = c.state := Fin.ext rfl
  have hdi : (Fintype.equivFin (TwelveDigitState B)).symm i = decode B c.state := by
    have he : i = c.state := Fin.ext rfl
    unfold decode
    exact congrArg (Fintype.equivFin (TwelveDigitState B)).symm he
  have htick (o : Option (TwelveDigitState B × TwoWayDir))
      (ho : twelveDigitTick (decode B c.state)
        (twoWayLetter (List.replicate n ()) (c.pos 0)) = o) :
      twelveDigitTick ((Fintype.equivFin (TwelveDigitState B)).symm i)
        ((twoWayObserve false (List.replicate n ()) c).letters 0) = o := by
    change twelveDigitTick ((Fintype.equivFin (TwelveDigitState B)).symm i)
      (twoWayLetter (List.replicate n ()) (c.pos 0)) = o
    rw [hdi]
    exact ho
  cases ht : twelveDigitTick (decode B c.state)
      (twoWayLetter (List.replicate n ()) (c.pos 0)) with
  | none =>
      have htable := counter_table_eq B i (twoWayObserve false (List.replicate n ()) c)
        none (htick none ht)
      rw [hi] at htable
      rw [htable] at ha
      simp at ha
  | some z =>
      rcases z with ⟨t,m⟩
      have htable := counter_table_eq B i (twoWayObserve false (List.replicate n ()) c)
        (some (t,m)) (htick (some (t,m)) ht)
      rw [hi] at htable
      rw [htable] at ha
      change a ∈ ({(Fin.cast (twelveUnitCounter_size B).symm
        (Fintype.equivFin (TwelveDigitState B) t), fun _ : Fin 1 => m)} :
        Finset (TwoWayAction (twelveUnitCounter B).size 1)) at ha
      have hj : Fin.cast (twelveUnitCounter_size B).symm
          (Fintype.equivFin (TwelveDigitState B) t) =
          Fintype.equivFin (TwelveDigitState B) t := Fin.ext rfl
      rw [hj] at ha
      have hae := Finset.mem_singleton.mp ha
      have hstate : d.state = Fintype.equivFin (TwelveDigitState B) t := by
        rw [hd, hae]
      have hdec : decode B d.state = t := by
        unfold decode
        rw [hstate, Equiv.symm_apply_apply]
      have hmove : TwoWayMoveAt m (c.pos 0) (d.pos 0) := by
        have H := hm 0
        rw [hae] at H
        exact H
      refine ⟨hc',hr',m,?_,hmove⟩
      change (twelveDigitTick (decode B c.state)
        (twoWayLetter (List.replicate n ()) (c.pos 0))).map
        (fun z => ((plus,z.1),z.2)) = some ((plus,decode B d.state),m)
      rw [ht,hdec]
      rfl

private theorem counter_stop (B : ℕ) (i : Fin (twelveUnitCounter B).size)
    (h : (twelveUnitCounter B).machine.final i = true) (v : TwoWaySymbol Unit) :
    twelveDigitTick (decode B i) v = none := by
  change (match (decode B i).2.2 with
    | .done _ => true
    | _ => false) = true at h
  generalize hm : (decode B i).2.2 = mode at h
  cases mode with
  | entry _ => cases h
  | grow => cases h
  | shrink => cases h
  | carry => cases h
  | borrow => cases h
  | inspect => cases h
  | done _ => simp [twelveDigitTick, hm]

private theorem reach_bound {q : ℕ} (A : TwoWayMachine Unit 1 q)
    (n : ℕ) {c d : Config 1 q}
    (h : Relation.ReflTransGen (TwoWayStep false A (List.replicate n ())) c d)
    (hc : c.pos 0 ≤ n+1) : d.pos 0 ≤ n+1 := by
  cases h with
  | refl => exact hc
  | tail _ hs =>
      obtain ⟨_,_,_,_,_,hb⟩ := hs
      simpa only [List.length_replicate] using hb 0

def advance (plus : Bool) (z : ℤ) (j : ℕ) : ℤ :=
  if plus then z+(j : ℤ) else z-(j : ℤ)

private theorem advance_zero (plus : Bool) (z : ℤ) :
    advance plus z 0 = z := by
  cases plus <;> simp [advance]

private theorem advance_succ (plus : Bool) (z : ℤ) (j : ℕ) :
    advance plus z (j+1) =
      (if plus then advance plus z j + 1 else advance plus z j - 1) := by
  cases plus with
  | false =>
      change z - ((j+1 : ℕ) : ℤ) = z - (j : ℤ) - 1
      omega
  | true =>
      change z + ((j+1 : ℕ) : ℤ) = z + (j : ℤ) + 1
      omega

private theorem counter_abs (n high p : ℕ) (neg : Bool) :
    (twelveCounterValue n high p neg).natAbs = high*(n+2)+p := by
  cases neg with
  | false => rfl
  | true =>
      change (-((high * (n + 2) + p : ℕ) : ℤ)).natAbs = high * (n + 2) + p
      exact Int.natAbs_neg ((high * (n + 2) + p : ℕ) : ℤ)

private theorem counter_zero (n high p : ℕ) (neg : Bool) :
    (high = 0 ∧ p = 0) ↔ twelveCounterValue n high p neg = 0 := by
  constructor
  · rintro ⟨rfl,rfl⟩
    cases neg <;> simp [twelveCounterValue]
  · intro h
    have hh := congrArg Int.natAbs h
    rw [counter_abs] at hh
    change high*(n+2)+p = 0 at hh
    have hm : high*(n+2) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hm with hhigh | hn
    · exact ⟨hhigh,by omega⟩
    · omega

private theorem abs_interval (z : ℤ) (c : ℕ) :
    z.natAbs ≤ c ↔ -(c : ℤ) ≤ z ∧ z ≤ (c : ℤ) := by
  constructor
  · intro h
    have hh : z ≤ (z.natAbs : ℤ) := Int.le_natAbs
    have hl : -z ≤ ((-z).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at hl
    omega
  · rintro ⟨hl,hh⟩
    by_cases hz : 0 ≤ z
    · have he : z = (z.natAbs : ℤ) := Int.eq_natAbs_of_nonneg hz
      omega
    · have he : -z = ((-z).natAbs : ℤ) :=
        Int.eq_natAbs_of_nonneg (by omega)
      rw [Int.natAbs_neg] at he
      omega

/-- Every prefix of a sequence of equally directed signed unit
commands stays within the capacity if its endpoints do. -/
private theorem prefix_capacity (plus : Bool) (z : ℤ) (amount j cap : ℕ)
    (hz : z.natAbs ≤ cap) (ht : (advance plus z amount).natAbs ≤ cap)
    (hj : j ≤ amount) : (advance plus z j).natAbs ≤ cap := by
  obtain ⟨hzl,hzh⟩ := (abs_interval z cap).1 hz
  obtain ⟨htl,hth⟩ := (abs_interval (advance plus z amount) cap).1 ht
  apply (abs_interval (advance plus z j) cap).2
  cases plus with
  | false =>
      change -(cap : ℤ) ≤ z - (amount : ℤ) at htl
      change z - (amount : ℤ) ≤ (cap : ℤ) at hth
      change -(cap : ℤ) ≤ z - (j : ℤ) ∧ z - (j : ℤ) ≤ (cap : ℤ)
      omega
  | true =>
      change -(cap : ℤ) ≤ z + (amount : ℤ) at htl
      change z + (amount : ℤ) ≤ (cap : ℤ) at hth
      change -(cap : ℤ) ≤ z + (j : ℤ) ∧ z + (j : ℤ) ≤ (cap : ℤ)
      omega

private theorem unit_counter (B n : ℕ) (plus : Bool) (a : CounterState B) (p : ℕ)
    (hp : p ≤ n+1) (ha : a.1 = plus)
    (hcap : (advance plus (counterValue n a p) 1).natAbs ≤ B*(n+2)+n+1) :
    ∃ b q, b.1 = plus ∧ counterValue n b q = advance plus (counterValue n a p) 1 ∧
      (counterFlag b = true ↔ counterValue n b q = 0) ∧ q ≤ n+1 ∧
      Relation.ReflTransGen (UnitStep (counterTarget B) n)
        ((counterTarget B).beginUnit a,p) (b,q) ∧
      (counterTarget B).tick b (twoWayLetter (List.replicate n ()) q) = none := by
  have hone : twelveUnitCommand.exactAt n 1 := by
    simp [twelveUnitCommand, TwelveAffine.exactAt]
  have hc := (twelveUnitCounter_correct B).2 n 1 hone a.2.1 a.2.2.1 plus p hp
  obtain ⟨d,hd,hval,hzero,_⟩ := hc hcap
  let b : CounterState B := (plus,decode B d.state)
  have hv : counterValue n b (d.pos 0) = advance plus (counterValue n a p) 1 := hval
  have hf : counterFlag b = true ↔ counterValue n b (d.pos 0) = 0 := by
    rw [hv]
    exact hzero
  have hb : d.pos 0 ≤ n+1 :=
    reach_bound (twelveUnitCounter B).machine n hd.1 (by
      change (if (0 : Fin 1) = 0 then p else 0) ≤ n+1
      exact hp)
  have hr := Relation.ReflTransGen.lift
    (fun c : Config 1 (twelveUnitCounter B).size => ((plus,decode B c.state),c.pos 0))
    (counter_decode_step B n plus) hd.1
  change Relation.ReflTransGen (UnitStep (counterTarget B) n)
    ((plus,decode B ((twelveUnitCounter B).entry plus a.2.1 a.2.2.1)),p)
    (b,d.pos 0) at hr
  rw [decode_entry] at hr
  refine ⟨b,d.pos 0,rfl,hv,hf,hb,?_,?_⟩
  · change Relation.ReflTransGen (UnitStep (counterTarget B) n)
      ((a.1,a.2.1,a.2.2.1,TwelveDigitMode.entry a.1),p) (b,d.pos 0)
    rw [ha]
    exact hr
  · have ht := counter_stop B d.state hd.2.2
        (twoWayLetter (List.replicate n ()) (d.pos 0))
    change (twelveDigitTick (decode B d.state)
      (twoWayLetter (List.replicate n ()) (d.pos 0))).map
      (fun z => ((plus,z.1),z.2)) = none
    rw [ht]
    rfl

/-- The bounded signed counter with its independent scanning head. -/
def affineCounter (E : TwelveAffine) (B : ℕ) : TwelveCounterProgram B 1 where
  size := Fintype.card (State E (CounterState B))
  machine := machine E (counterTarget B) false (counterSeed B)
  entry := fun plus high neg => Fintype.equivFin (State E (CounterState B))
    (Phase.launch,counterEntry B plus high neg)
  high := fun i => ((Fintype.equivFin (State E (CounterState B))).symm i).2.2.1
  negative := fun i => ((Fintype.equivFin (State E (CounterState B))).symm i).2.2.2.1
  zeroTest := fun i => counterFlag ((Fintype.equivFin (State E (CounterState B))).symm i).2

/-- Repaired Lemma 16: execute exactly the certified affine number
of equally directed signed unit commands, reset the scanning head,
and test zero on the represented result. -/
theorem affineCounter_correct (E : TwelveAffine) (B : ℕ) :
    TwelveCounterCorrect (affineCounter E B) E := by
  constructor
  · exact twelveRoutineMachine_det (k := 2) (Phase.launch,counterSeed B) accept
      (vectorTick E (counterTarget B) false)
  · intro n amount he high neg plus p hp
    dsimp only
    intro hcap
    let z := twelveCounterValue n high.val p neg
    let cap := B*(n+2)+n+1
    change (advance plus z amount).natAbs ≤ cap at hcap
    have hz : z.natAbs ≤ cap := by
      change (twelveCounterValue n high.val p neg).natAbs ≤ B*(n+2)+n+1
      rw [counter_abs]
      have hm := Nat.mul_le_mul_right (n+2) (Nat.le_of_lt_succ high.isLt)
      omega
    let Inv : ℕ → CounterState B → ℕ → Prop := fun j a q =>
      a.1 = plus ∧ counterValue n a q = advance plus z j ∧
        (counterFlag a = true ↔ advance plus z j = 0)
    have hunit : ∀ j < amount, ∀ a q, Inv j a q → q ≤ n+1 →
        ∃ b u, Inv (j+1) b u ∧ u ≤ n+1 ∧
          Relation.ReflTransGen (UnitStep (counterTarget B) n)
            ((counterTarget B).beginUnit a,q) (b,u) ∧
          (counterTarget B).tick b (twoWayLetter (List.replicate n ()) u) = none := by
      intro j hj a q ha hq
      have hval : counterValue n a q = advance plus z j := ha.2.1
      have hstep : advance plus (counterValue n a q) 1 = advance plus z (j+1) := by
        calc
          advance plus (counterValue n a q) 1 =
              advance plus (advance plus z j) 1 :=
            congrArg (fun t : ℤ => advance plus t 1) hval
          _ = advance plus z (j+1) := (advance_succ plus z j).symm
      have hbnd : (advance plus (counterValue n a q) 1).natAbs ≤ B*(n+2)+n+1 := by
        rw [hstep]
        exact prefix_capacity plus z amount (j+1) cap hz hcap (by omega)
      obtain ⟨b,u,hplus,hv,hzero,hu,hr,ht⟩ :=
        unit_counter B n plus a q hq ha.1 hbnd
      rw [hstep] at hv
      refine ⟨b,u,⟨hplus,hv,?_⟩,hu,hr,ht⟩
      rw [← hv]
      exact hzero
    let a := counterEntry B plus high neg
    have hi : Inv 0 ((counterTarget B).prepare a
        (twoWayLetter (List.replicate n ()) p)) p := by
      refine ⟨rfl,?_,?_⟩
      · change z = advance plus z 0
        exact (advance_zero plus z).symm
      · change decide (high.val = 0 ∧ twoWayLetter (List.replicate n ()) p = .left) =
          true ↔ advance plus z 0 = 0
        rw [decide_eq_true_eq,twelveUnaryLetter_left_iff,advance_zero]
        exact counter_zero n high.val p neg
    obtain ⟨b,q,hb,_hq,hr⟩ :=
      run E (counterTarget B) false (counterSeed B) n amount Inv hunit a p hp he hi
    have hentry : (fun i : Fin 2 => if i = 0 then p else 0) = coordinates false p 0 := by
      funext i
      fin_cases i <;> rfl
    refine ⟨config false (Phase.done,b) q 0,?_,?_,?_,?_⟩
    · change TwelveRoutineHalts (machine E (counterTarget B) false (counterSeed B)) n
        ⟨Fintype.equivFin (State E (CounterState B)) (Phase.launch,a),
          fun i => if i = 0 then p else 0⟩ (config false (Phase.done,b) q 0)
      rw [hentry]
      exact hr
    · change twelveCounterValue n
        (((Fintype.equivFin (State E (CounterState B))).symm
          (Fintype.equivFin (State E (CounterState B)) (Phase.done,b))).2.2.1.val) q
        (((Fintype.equivFin (State E (CounterState B))).symm
          (Fintype.equivFin (State E (CounterState B)) (Phase.done,b))).2.2.2.1) =
          advance plus z amount
      rw [Equiv.symm_apply_apply]
      exact hb.2.1
    · change counterFlag ((Fintype.equivFin (State E (CounterState B))).symm
        (Fintype.equivFin (State E (CounterState B)) (Phase.done,b))).2 = true ↔
          advance plus z amount = 0
      rw [Equiv.symm_apply_apply]
      exact hb.2.2
    · intro i hi'
      fin_cases i
      · exact (hi' rfl).elim
      · rfl

end
end TwelveEmitter

/-- The affine emitter for signed counters. -/
theorem twelveAffineCounter_holds (E : TwelveAffine) (B : ℕ) :
    ∃ P : TwelveCounterProgram B 1, TwelveCounterCorrect P E :=
  ⟨TwelveEmitter.affineCounter E B, TwelveEmitter.affineCounter_correct E B⟩

/-- Theorem 12, repaired Lemma 16 and E11: both frozen affine
emitter contracts, using two physical heads in each case. -/
theorem twelveAffineEmitterStatement_holds : twelveAffineEmitterStatement :=
  fun E => ⟨twelveAffineProbe_holds E, twelveAffineCounter_holds E⟩

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.affineCounter_correct
#print axioms Agafonov.MultiheadLanguage.twelveAffineCounter_holds
#print axioms Agafonov.MultiheadLanguage.twelveAffineEmitterStatement_holds
