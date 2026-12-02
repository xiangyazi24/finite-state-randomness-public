import Agafonov.MultiheadLanguage.Theorem12MotionCountdown
import Agafonov.MultiheadLanguage.Theorem12EmitterCounter

/-!
# Physical time increment and capacity

Theorem 12, JCSS 114 (2020), Claims 13–14. A signed counter
whose value is a natural number has the required unsigned
high/low magnitude, regardless of the sign chosen at zero.
A unit counter call can increment the physical time while both
other heads stay. The descriptor partition bounds all local times.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

/-- Nonnegative represented values have the exact unsigned
magnitude. This also covers either sign at zero. -/
theorem twelveMotion_counter_magnitude (n high pos t : ℕ) (neg : Bool)
    (hv : twelveCounterValue n high pos neg = (t : ℤ)) :
    high*(n+2)+pos=t := by
  cases neg with
  | false =>
      change ((high*(n+2)+pos : ℕ) : ℤ) = (t : ℤ) at hv
      exact_mod_cast hv
  | true =>
      change -((high*(n+2)+pos : ℕ) : ℤ) = (t : ℤ) at hv
      omega

/-- Every interval in a partition ends within its common horizon. -/
theorem twelveMotion_interval_bound {h : ℕ} (H S : ℕ)
    (ps : List (TwelveInterval h)) (hp : TwelvePartition H S ps)
    (p : TwelveInterval h) (hm : p ∈ ps) :
    p.start+p.duration ≤ H := by
  induction ps generalizing S with
  | nil => simp at hm
  | cons a ps ih =>
      obtain ⟨hs,_,hb,ht⟩ := hp
      rcases List.mem_cons.mp hm with he | he
      · subst p
        rw [hs]
        exact hb
      · exact ih (S+a.duration) ht he

/-- The fixed horizon high-digit capacity suffices for every
local time of each phase in a valid descriptor. -/
theorem twelveMotion_phase_capacity {α : Type} {h q : ℕ}
    (A : Machine α h q) (a : α) (n : ℕ)
    (d : TwelveDescriptor h q) (hd : d.valid A a n)
    (p : TwelvePhaseCode h q) (hp : p ∈ d.phases)
    (t : ℕ) (ht : t ≤ p.duration.value n) :
    t ≤ (q*(h+1)+1)*(n+2)+n+1 := by
  have hm : p.interval n ∈ d.phases.map (fun z => z.interval n) :=
    List.mem_map_of_mem hp
  have H := twelveMotion_interval_bound (TwelveHorizon q h n) 0
    (d.phases.map (fun z => z.interval n)) hd.2.1 (p.interval n) hm
  change p.start.value n+p.duration.value n ≤ TwelveHorizon q h n at H
  exact (show t ≤ TwelveHorizon q h n by omega).trans
    (twelve_horizon_capacity q h n)

/-- The one-head time counter uses physical head zero. -/
def twelveMotionTimeHead : Fin 1 ↪ Fin 3 where
  toFun _ := 0
  inj' := fun _ _ _ => Subsingleton.elim _ _

/-- The lifted unit counter can be called with either auxiliary
coordinate already occupied. -/
def twelveMotionIncrementMachine (B : ℕ) :
    TwoWayMachine Unit 3 (twelveUnitCounter B).size :=
  twelveLiftRoutine twelveMotionTimeHead (twelveUnitCounter B).machine

private theorem motionTime_expand {s : ℕ} (c : Config 1 s) (y z : ℕ) :
    twelveExpandConfig twelveMotionTimeHead (twelveMotionCoordinates 0 y z) c =
      ⟨c.state,twelveMotionCoordinates (c.pos 0) y z⟩ := by
  have hp : twelvePlace twelveMotionTimeHead c.pos (twelveMotionCoordinates 0 y z) =
      twelveMotionCoordinates (c.pos 0) y z := by
    funext i
    fin_cases i
    · exact twelve_place_hit twelveMotionTimeHead c.pos
        (twelveMotionCoordinates 0 y z) 0
    · apply twelve_place_miss
      rintro ⟨j,hj⟩
      change (0 : Fin 3) = 1 at hj
      exact (by decide : (0 : Fin 3) ≠ 1) hj
    · apply twelve_place_miss
      rintro ⟨j,hj⟩
      change (0 : Fin 3) = 2 at hj
      exact (by decide : (0 : Fin 3) ≠ 2) hj
  exact congrArg (Config.mk c.state) hp

/-- A real terminating call increments local time by one and
preserves both auxiliary head positions. The updated high digit
is read from the finite exit label. -/
theorem twelveMotion_increment (B n t : ℕ) (g : Fin (B+1)) (x y z : ℕ)
    (hx : x ≤ n+1) (hy : y ≤ n+1) (hz : z ≤ n+1)
    (ht : g.val*(n+2)+x=t) (hc : t+1 ≤ B*(n+2)+n+1) :
    let P := twelveUnitCounter B
    TwoWayDeterministic (twelveMotionIncrementMachine B) ∧
    ∃ d, TwelveRoutineHalts (twelveMotionIncrementMachine B) n
        ⟨P.entry true g false,twelveMotionCoordinates x y z⟩ d ∧
      (P.high d.state).val*(n+2)+d.pos 0=t+1 ∧
      d.pos 0 ≤ n+1 ∧ d.pos 1=y ∧ d.pos 2=z := by
  let P := twelveUnitCounter B
  have hP : TwelveCounterCorrect P twelveUnitCommand := twelveUnitCounter_correct B
  refine ⟨twelve_lift_routine_det twelveMotionTimeHead P.machine hP.1,?_⟩
  have he : twelveUnitCommand.exactAt n 1 := by
    simp [TwelveAffine.exactAt,twelveUnitCommand]
  have hv : twelveCounterValue n g.val x false = (t : ℤ) := by
    change ((g.val*(n+2)+x : ℕ) : ℤ) = (t : ℤ)
    exact_mod_cast ht
  have hcast : ((t+1 : ℕ) : ℤ) = (t : ℤ)+1 := by simp
  have H := hP.2 n 1 he g false true x hx
  rw [hv] at H
  have hcap : ((t : ℤ)+1).natAbs ≤ B*(n+2)+n+1 := by
    rw [← hcast,Int.natAbs_natCast]
    exact hc
  obtain ⟨c,hr,hv',_,_⟩ := H hcap
  have hv'' : twelveCounterValue n (P.high c.state).val (c.pos 0)
      (P.negative c.state) = ((t+1 : ℕ) : ℤ) := by
    rw [hcast]
    exact hv'
  have hcp : c.pos 0 ≤ n+1 := by
    have hreach := hr.1
    cases hreach with
    | refl => exact hx
    | tail _ hs =>
        obtain ⟨_,_,_,_,_,hb⟩ := hs
        rw [List.length_replicate] at hb
        exact hb 0
  let tape := List.replicate n ()
  have htape : tape.length = n := List.length_replicate
  let u : Config 1 P.size := ⟨P.entry true g false,fun i => if i=0 then x else 0⟩
  have hr' : TwelveRoutineHalts P.machine tape.length u c := by
    rw [htape]
    exact hr
  have hb : ∀ i, twelveMotionCoordinates 0 y z i ≤ tape.length+1 := by
    rw [htape]
    intro i
    fin_cases i
    · exact Nat.zero_le _
    · exact hy
    · exact hz
  have hl := twelve_lift_call twelveMotionTimeHead P.machine tape
    (twelveMotionCoordinates 0 y z) hb hr'
  have hstart : twelveExpandConfig twelveMotionTimeHead (twelveMotionCoordinates 0 y z) u =
      ⟨P.entry true g false,twelveMotionCoordinates x y z⟩ :=
    motionTime_expand u y z
  let d : Config 3 P.size := ⟨c.state,twelveMotionCoordinates (c.pos 0) y z⟩
  have hend : twelveExpandConfig twelveMotionTimeHead (twelveMotionCoordinates 0 y z) c = d :=
    motionTime_expand c y z
  rw [hstart,hend] at hl
  refine ⟨d,hl,?_,hcp,rfl,rfl⟩
  exact twelveMotion_counter_magnitude n (P.high c.state).val (c.pos 0)
    (t+1) (P.negative c.state) hv''

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveMotion_counter_magnitude
#print axioms Agafonov.MultiheadLanguage.twelveMotion_interval_bound
#print axioms Agafonov.MultiheadLanguage.twelveMotion_phase_capacity
#print axioms Agafonov.MultiheadLanguage.twelveMotion_increment
