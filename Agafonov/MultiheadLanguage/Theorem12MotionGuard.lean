import Agafonov.MultiheadLanguage.Theorem12MotionCountdown

/-!
# Physical unary guard selection

Theorem 12, JCSS 114 (2020), repaired Lemma 15. A complete
finite family of guard controls is evaluated by a single
marker-controlled scan. The head then returns to the left
marker; the finite control retains the selected descriptor.
The empty word is tagged separately.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

inductive TwelveGuardMotionMode
  | launch
  | scan (seen : Bool)
  | rewind (seen : Bool)
  | done (seen : Bool)
  deriving DecidableEq, Fintype

abbrev TwelveGuardMotionState (U : TwelveUnaryControl) :=
  Fin U.size × TwelveGuardMotionMode

private def guardMotionMoves (d : TwoWayDir) : Fin 3 → TwoWayDir :=
  ![d,TwoWayDir.stay,TwoWayDir.stay]

private def guardMotionTick (U : TwelveUnaryControl)
    (a : TwelveGuardMotionState U) (v : Fin 3 → TwoWaySymbol Unit) :
    Option (TwelveGuardMotionState U × (Fin 3 → TwoWayDir)) :=
  match a.2 with
  | .launch => some ((U.start,.scan false),guardMotionMoves .right)
  | .scan seen =>
      if v 0 = .right then
        some ((a.1,.rewind seen),guardMotionMoves .stay)
      else some ((U.tick a.1,.scan true),guardMotionMoves .right)
  | .rewind seen =>
      if v 0 = .left then
        some ((a.1,.done seen),guardMotionMoves .stay)
      else some (a,guardMotionMoves .left)
  | .done _ => none

private def guardMotionAccept (U : TwelveUnaryControl) (a : TwelveGuardMotionState U) : Bool :=
  match a.2 with
  | .done _ => true
  | _ => false

/-- The marker scan uses no data observations and no input-length
parameter in its finite transition table. -/
def twelveGuardMotionMachine (U : TwelveUnaryControl) :
    TwoWayMachine Unit 3 (Fintype.card (TwelveGuardMotionState U)) :=
  twelveRoutineMachine (U.start,.launch) (guardMotionAccept U) (guardMotionTick U)

/-- The guard automaton's retained state after a completed scan. -/
def twelveGuardMotionControl (U : TwelveUnaryControl)
    (s : Fin (Fintype.card (TwelveGuardMotionState U))) : Fin U.size :=
  ((Fintype.equivFin (TwelveGuardMotionState U)).symm s).1

/-- The empty tag is true only in the completed state of a scan
that encountered no ordinary cell. -/
def twelveGuardMotionEmpty (U : TwelveUnaryControl)
    (s : Fin (Fintype.card (TwelveGuardMotionState U))) : Bool :=
  match ((Fintype.equivFin (TwelveGuardMotionState U)).symm s).2 with
  | .done false => true
  | _ => false

private def guardMotionConfig (U : TwelveUnaryControl)
    (a : TwelveGuardMotionState U) (p : ℕ) :
    Config 3 (Fintype.card (TwelveGuardMotionState U)) :=
  twelveRoutineConfig a (twelveMotionCoordinates p 0 0)

private abbrev GuardMotionReach (U : TwelveUnaryControl) (n : ℕ)
    (a : TwelveGuardMotionState U) (p : ℕ)
    (b : TwelveGuardMotionState U) (r : ℕ) : Prop :=
  Relation.ReflTransGen (TwoWayStep false (twelveGuardMotionMachine U)
    (List.replicate n ())) (guardMotionConfig U a p) (guardMotionConfig U b r)

private theorem guardMotion_step (U : TwelveUnaryControl) (n : ℕ)
    (a b : TwelveGuardMotionState U) (p r : ℕ) (m : TwoWayDir)
    (hp : p ≤ n+1) (hr : r ≤ n+1)
    (ht : guardMotionTick U a
      (fun j => twoWayLetter (List.replicate n ()) (twelveMotionCoordinates p 0 0 j)) =
        some (b,guardMotionMoves m))
    (hm : TwoWayMoveAt m p r) :
    TwoWayStep false (twelveGuardMotionMachine U) (List.replicate n ())
      (guardMotionConfig U a p) (guardMotionConfig U b r) := by
  apply twelveRoutineMachine_step (U.start,TwelveGuardMotionMode.launch)
    (guardMotionAccept U) (guardMotionTick U) n a b
    (twelveMotionCoordinates p 0 0) (twelveMotionCoordinates r 0 0)
    (guardMotionMoves m)
  · intro j
    fin_cases j
    · exact hp
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · intro j
    fin_cases j
    · exact hr
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact ht
  · intro j
    fin_cases j
    · exact hm
    · rfl
    · rfl

private def guardSeen (t : ℕ) : Bool := decide (0 < t)

private theorem guardMotion_scan (U : TwelveUnaryControl) (n : ℕ) :
    ∀ t ≤ n, GuardMotionReach U n (U.start,.scan false) 1
      (U.state t,.scan (guardSeen t)) (t+1) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact Relation.ReflTransGen.refl
  | succ t ih =>
      intro ht
      have ht' : t ≤ n := by omega
      have hp : t+1 ≤ n+1 := by omega
      have hr : t+1+1 ≤ n+1 := by omega
      have hn : twoWayLetter (List.replicate n ()) (t+1) ≠ .right := by
        intro he
        have H := (twelveUnaryLetter_right_iff n (t+1) hp).mp he
        omega
      have hseen : guardSeen (t+1) = true := by
        simp [guardSeen]
      have hs := guardMotion_step U n (U.state t,.scan (guardSeen t))
        (U.state (t+1),.scan (guardSeen (t+1))) (t+1) (t+1+1)
        .right hp hr (by
          change (if twoWayLetter (List.replicate n ()) (t+1) = .right then
              some ((U.state t,TwelveGuardMotionMode.rewind (guardSeen t)),
                guardMotionMoves .stay)
            else some ((U.tick (U.state t),TwelveGuardMotionMode.scan true),
                guardMotionMoves .right)) =
              some ((U.state (t+1),TwelveGuardMotionMode.scan (guardSeen (t+1))),
                guardMotionMoves .right)
          rw [if_neg hn,hseen]; rfl) rfl
      exact (ih ht').tail hs

private theorem guardMotion_rewind (U : TwelveUnaryControl) (n : ℕ)
    (a : Fin U.size) (b : Bool) :
    ∀ p ≤ n+1, GuardMotionReach U n (a,.rewind b) p (a,.done b) 0 := by
  intro p
  induction p with
  | zero =>
      intro hp
      exact Relation.ReflTransGen.single
        (guardMotion_step U n (a,.rewind b) (a,.done b)
          0 0 .stay hp hp rfl rfl)
  | succ p ih =>
      intro hp
      have hb : p ≤ n+1 := by omega
      have hn : twoWayLetter (List.replicate n ()) (p+1) ≠ .left := by
        intro he
        have H := (twelveUnaryLetter_left_iff n (p+1)).mp he
        omega
      have hs := guardMotion_step U n (a,.rewind b) (a,.rewind b)
        (p+1) p .left hp hb (by
          change (if twoWayLetter (List.replicate n ()) (p+1) = .left then
            some ((a,TwelveGuardMotionMode.done b),guardMotionMoves .stay)
            else some ((a,TwelveGuardMotionMode.rewind b),guardMotionMoves .left)) = _
          rw [if_neg hn]) rfl
      exact Relation.ReflTransGen.head hs (ih hb)

/-- On every unary tape, the physical guard scan terminates at
three left markers and stores exactly the state after n ordinary
letters. In particular the markers never tick the unary control. -/
theorem twelveGuardMotion_correct (U : TwelveUnaryControl) :
    TwoWayDeterministic (twelveGuardMotionMachine U) ∧
    ∀ n, ∃ c, TwelveRoutineHalts (twelveGuardMotionMachine U) n
        (twoWayInitial (twelveGuardMotionMachine U)) c ∧
      (∀ j,c.pos j=0) ∧
      twelveGuardMotionControl U c.state = U.state n ∧
      (twelveGuardMotionEmpty U c.state = true ↔ n=0) := by
  refine ⟨twelveRoutineMachine_det _ _ _,?_⟩
  intro n
  have hzero : 0 ≤ n+1 := Nat.zero_le _
  have hone : 1 ≤ n+1 := Nat.succ_le_succ (Nat.zero_le _)
  have hlaunch := guardMotion_step U n (U.start,.launch) (U.start,.scan false)
    0 1 .right hzero hone rfl rfl
  have hscan := guardMotion_scan U n n le_rfl
  have hm := (twelveUnaryLetter_right_iff n (n+1) le_rfl).mpr rfl
  have hs := guardMotion_step U n (U.state n,.scan (guardSeen n))
    (U.state n,.rewind (guardSeen n)) (n+1) (n+1)
    .stay le_rfl le_rfl (by
      change (if twoWayLetter (List.replicate n ()) (n+1) = .right then
          some ((U.state n,TwelveGuardMotionMode.rewind (guardSeen n)),guardMotionMoves .stay)
        else some ((U.tick (U.state n),TwelveGuardMotionMode.scan true),guardMotionMoves .right)) = _
      rw [if_pos hm]) rfl
  let c := guardMotionConfig U (U.state n,.done (guardSeen n)) 0
  have hreach : Relation.ReflTransGen (TwoWayStep false (twelveGuardMotionMachine U)
      (List.replicate n ())) (guardMotionConfig U (U.start,.launch) 0) c :=
    Relation.ReflTransGen.head hlaunch ((hscan.tail hs).trans
      (guardMotion_rewind U n (U.state n) (guardSeen n) (n+1) le_rfl))
  have hinit : twoWayInitial (twelveGuardMotionMachine U) =
      guardMotionConfig U (U.start,.launch) 0 := by
    change Config.mk (Fintype.equivFin (TwelveGuardMotionState U) (U.start,.launch))
      (fun _ : Fin 3 => 0) =
        Config.mk (Fintype.equivFin (TwelveGuardMotionState U) (U.start,.launch))
          (twelveMotionCoordinates 0 0 0)
    apply congrArg (Config.mk (Fintype.equivFin (TwelveGuardMotionState U) (U.start,.launch)))
    funext j
    fin_cases j <;> rfl
  refine ⟨c,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [hinit]
    exact hreach
  · exact twelveRoutineMachine_terminal (U.start,TwelveGuardMotionMode.launch)
      (guardMotionAccept U) (guardMotionTick U) n
      (U.state n,.done (guardSeen n)) (twelveMotionCoordinates 0 0 0) (fun _ => rfl)
  · change guardMotionAccept U ((Fintype.equivFin (TwelveGuardMotionState U)).symm
      (Fintype.equivFin (TwelveGuardMotionState U) (U.state n,.done (guardSeen n)))) = true
    rw [Equiv.symm_apply_apply]; rfl
  · intro j
    fin_cases j <;> rfl
  · change ((Fintype.equivFin (TwelveGuardMotionState U)).symm
      (Fintype.equivFin (TwelveGuardMotionState U) (U.state n,.done (guardSeen n)))).1 = U.state n
    rw [Equiv.symm_apply_apply]
  · unfold twelveGuardMotionEmpty
    change (match ((Fintype.equivFin (TwelveGuardMotionState U)).symm
        (Fintype.equivFin (TwelveGuardMotionState U) (U.state n,.done (guardSeen n)))).2 with
      | .done false => true
      | _ => false) = true ↔ n=0
    rw [Equiv.symm_apply_apply]
    cases n with
    | zero => simp [guardSeen]
    | succ n =>
        have he : guardSeen (n+1) = true := by simp [guardSeen]
        rw [he]
        simp

/-- The initial physical scan of a complete descriptor family
returns a valid descriptor for every positive length, and a
separate empty-word tag at length zero. -/
theorem twelveMotion_guard_exists {α : Type} {h q : ℕ}
    (A : Machine α h q) (a : α) (D : List (TwelveDescriptor h q))
    (hD : TwelveCertificateFamily A a D) :
    ∃ G : TwelveGuardSelector D,
      TwoWayDeterministic (twelveGuardMotionMachine G.control) ∧
      ∀ n, ∃ c,
        TwelveRoutineHalts (twelveGuardMotionMachine G.control) n
          (twoWayInitial (twelveGuardMotionMachine G.control)) c ∧
        (∀ i,c.pos i=0) ∧
        (twelveGuardMotionEmpty G.control c.state = true ↔ n=0) ∧
        (1 ≤ n → ∃ i : Fin D.length,
          G.select (twelveGuardMotionControl G.control c.state) = some i ∧
          (D[i.val]'i.isLt).guard.holds n ∧ (D[i.val]'i.isLt).valid A a n) := by
  obtain ⟨G,hG⟩ := twelve_guard_selector D
  have hg := twelveGuardMotion_correct G.control
  refine ⟨G,hg.1,?_⟩
  intro n
  obtain ⟨c,hc,hpos,hstate,hempty⟩ := hg.2 n
  refine ⟨c,hc,hpos,hempty,?_⟩
  intro hn
  obtain ⟨d,hd,hguard⟩ := hD.1 n hn
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hd
  have hex : ∃ i : Fin D.length, (D[i.val]'i.isLt).guard.holds n := by
    refine ⟨⟨j,hj⟩,?_⟩
    rw [he]
    exact hguard
  obtain ⟨i,hi⟩ := (hG n).2 hex
  have hg' := (hG n).1 i hi
  refine ⟨i,?_,hg',hD.2 _ (List.getElem_mem i.isLt) n hn hg'⟩
  rw [hstate]
  exact hi

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveGuardMotion_correct
#print axioms Agafonov.MultiheadLanguage.twelveMotion_guard_exists
