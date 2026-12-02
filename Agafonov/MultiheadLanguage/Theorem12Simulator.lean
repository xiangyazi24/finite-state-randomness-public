import Agafonov.MultiheadLanguage.Theorem12SimulatorPhases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
/-!
# Physical routine calls and independent finite registers
Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12.
A marker-only routine may use any specified subset of the three
physical heads. Its other heads stay, and the proof preserves the
actual finite computation, not merely its endpoints. Finite data
registers may be attached to a deterministic marker controller
without changing the physical motion or the first terminal time.
-/
namespace Agafonov.MultiheadLanguage
noncomputable section
variable {α : Type} {k l q : ℕ}
/-- Theorem 12: Erase the ordinary data while retaining both marker symbols. -/
def twelveEraseSymbol : TwoWaySymbol α → TwoWaySymbol Unit
  | .left => .left
  | .data _ => .data ()
  | .right => .right
private theorem twelve_erase_left (s : TwoWaySymbol α) :
    twelveEraseSymbol s = .left ↔ s = .left := by
  cases s <;> simp [twelveEraseSymbol]
private theorem twelve_erase_right (s : TwoWaySymbol α) :
    twelveEraseSymbol s = .right ↔ s = .right := by
  cases s <;> simp [twelveEraseSymbol]
/-- Marker erasure commutes with observation at any tape coordinate. -/
theorem twelve_erase_letter (w : List α) (p : ℕ) :
    twelveEraseSymbol (twoWayLetter w p) =
      twoWayLetter (List.replicate w.length ()) p := by
  cases p with
  | zero => rfl
  | succ p =>
      by_cases hp : p < w.length
      · have hp' : p < (List.replicate w.length ()).length := by
          simpa only [List.length_replicate] using hp
        have hw : w[p]? = some (w[p]'hp) := getElem?_pos w p hp
        have hu : (List.replicate w.length ())[p]? = some () := by
          calc
            _ = some ((List.replicate w.length ())[p]'hp') :=
              getElem?_pos (List.replicate w.length ()) p hp'
            _ = some () := congrArg some (Subsingleton.elim _ _)
        simp only [twoWayLetter, hw, hu, twelveEraseSymbol]
      · have hn : w.length ≤ p := Nat.le_of_not_gt hp
        have hn' : (List.replicate w.length ()).length ≤ p := by
          simpa only [List.length_replicate] using hn
        have hw : w[p]? = none := List.getElem?_eq_none_iff.mpr hn
        have hu : (List.replicate w.length ())[p]? = none :=
          List.getElem?_eq_none_iff.mpr hn'
        simp only [twoWayLetter, hw, hu, twelveEraseSymbol]
/-- Theorem 12: A routine observes only its selected heads and only marker status. -/
def twelveProjectView (e : Fin k ↪ Fin l) (v : TwoWayView α l) :
    TwoWayView Unit k :=
  ⟨fun i => twelveEraseSymbol (v.letters (e i)), fun _ _ => false⟩
def twelveProjectConfig (e : Fin k ↪ Fin l) (c : Config l q) : Config k q :=
  ⟨c.state, fun i => c.pos (e i)⟩
/-- Projecting an observation is the unary observation on the selected heads. -/
theorem twelve_project_observe (e : Fin k ↪ Fin l) (w : List α)
    (c : Config l q) :
    twelveProjectView e (twoWayObserve false w c) =
      twoWayObserve false (List.replicate w.length ()) (twelveProjectConfig e c) := by
  have he : (fun i => twelveEraseSymbol (twoWayLetter w (c.pos (e i)))) =
      (fun i => twoWayLetter (List.replicate w.length ()) (c.pos (e i))) :=
    funext (fun i => twelve_erase_letter w (c.pos (e i)))
  change TwoWayView.mk (fun i => twelveEraseSymbol (twoWayLetter w (c.pos (e i))))
      (fun _ _ => false) =
    TwoWayView.mk (fun i => twoWayLetter (List.replicate w.length ()) (c.pos (e i)))
      (fun _ _ => false)
  rw [he]
/-- Theorem 12: Place a routine's vector in the selected coordinates, preserving
the supplied values in all unselected coordinates. -/
def twelvePlace {X : Type} (e : Fin k ↪ Fin l) (u : Fin k → X) (v : Fin l → X) :
    Fin l → X := by
  classical
  exact fun i => if he : ∃ j, e j = i then u (Classical.choose he) else v i
/-- Placing a vector returns its prescribed value at every selected coordinate. -/
@[simp] theorem twelve_place_hit {X : Type} (e : Fin k ↪ Fin l)
    (u : Fin k → X) (v : Fin l → X) (i : Fin k) :
    twelvePlace e u v (e i) = u i := by
  classical
  have he : ∃ j, e j = e i := ⟨i, rfl⟩
  unfold twelvePlace
  rw [dif_pos he, e.injective (Classical.choose_spec he)]
/-- Theorem 12: Placing a vector preserves the old value outside the embedding image. -/
theorem twelve_place_miss {X : Type} (e : Fin k ↪ Fin l)
    (u : Fin k → X) (v : Fin l → X) (i : Fin l)
    (hi : ¬ ∃ j, e j = i) :
    twelvePlace e u v i = v i := by
  classical
  unfold twelvePlace
  rw [dif_neg hi]
def twelveExpandConfig (e : Fin k ↪ Fin l) (p : Fin l → ℕ)
    (c : Config k q) : Config l q :=
  ⟨c.state, twelvePlace e c.pos p⟩
/-- Theorem 12: Expansion followed by projection recovers the original configuration. -/
@[simp] theorem twelve_project_expand (e : Fin k ↪ Fin l) (p : Fin l → ℕ)
    (c : Config k q) : twelveProjectConfig e (twelveExpandConfig e p c) = c := by
  cases c with
  | mk s r =>
      have he : (fun i => twelvePlace e r p (e i)) = r :=
        funext (twelve_place_hit e r p)
      change Config.mk s (fun i => twelvePlace e r p (e i)) = Config.mk s r
      rw [he]
def twelveLiftAction (e : Fin k ↪ Fin l) (a : TwoWayAction q k) : TwoWayAction q l :=
  (a.1, twelvePlace e a.2 (fun _ => .stay))
/-- Theorem 12: Compile a marker routine on the selected heads. The state set is
unchanged and the transition table has no input-length parameter. -/
def twelveLiftRoutine (e : Fin k ↪ Fin l) (A : TwoWayMachine Unit k q) :
    TwoWayMachine α l q := by
  classical
  exact {
    start := A.start
    final := A.final
    table := fun s v => (A.table s (twelveProjectView e v)).image (twelveLiftAction e) }
private theorem twelve_lift_legal (e : Fin k ↪ Fin l) (v : TwoWayView α l)
    (a : TwoWayAction q k) :
    TwoWayActionLegal v (twelveLiftAction e a) →
      TwoWayActionLegal (twelveProjectView e v) a := by
  intro ha i
  have hi := ha (e i)
  change ((v.letters (e i) = .left → twelvePlace e a.2 (fun _ => .stay) (e i) ≠ .left) ∧
    (v.letters (e i) = .right → twelvePlace e a.2 (fun _ => .stay) (e i) ≠ .right)) at hi
  rw [twelve_place_hit] at hi
  exact ⟨fun he => hi.1 ((twelve_erase_left _).mp he),
    fun he => hi.2 ((twelve_erase_right _).mp he)⟩
/-- Determinism is retained on every view, including unreachable views. -/
theorem twelve_lift_routine_det (e : Fin k ↪ Fin l) (A : TwoWayMachine Unit k q)
    (hA : TwoWayDeterministic A) :
    TwoWayDeterministic (twelveLiftRoutine (α := α) e A) := by
  classical
  intro s v a b ha hb
  obtain ⟨ha, hal⟩ := (twoWay_mem_legalActions _ _ _ _).mp ha
  obtain ⟨hb, hbl⟩ := (twoWay_mem_legalActions _ _ _ _).mp hb
  change a ∈ (A.table s (twelveProjectView e v)).image (twelveLiftAction e) at ha
  change b ∈ (A.table s (twelveProjectView e v)).image (twelveLiftAction e) at hb
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  have hu' := (twoWay_mem_legalActions A s (twelveProjectView e v) u).mpr
    ⟨hu, twelve_lift_legal e v u hal⟩
  have hz' := (twoWay_mem_legalActions A s (twelveProjectView e v) z).mpr
    ⟨hz, twelve_lift_legal e v z hbl⟩
  rw [hA s (twelveProjectView e v) u z hu' hz']
/-- Theorem 12: Every physical step projects to a step of the marker routine. -/
theorem twelve_lift_step_project (e : Fin k ↪ Fin l) (A : TwoWayMachine Unit k q)
    (w : List α) {c d : Config l q}
    (hs : TwoWayStep false (twelveLiftRoutine e A) w c d) :
    TwoWayStep false A (List.replicate w.length ())
      (twelveProjectConfig e c) (twelveProjectConfig e d) := by
  classical
  obtain ⟨hc, a, ha, hstate, hm, hd⟩ := hs
  change a ∈ (A.table c.state (twelveProjectView e (twoWayObserve false w c))).image
    (twelveLiftAction e) at ha
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
  rw [twelve_project_observe e w c] at hz
  refine ⟨?_, z, hz, hstate, ?_, ?_⟩
  · intro i
    change c.pos (e i) ≤ (List.replicate w.length ()).length + 1
    simpa only [List.length_replicate] using hc (e i)
  · intro i
    have hi := hm (e i)
    change TwoWayMoveAt (twelvePlace e z.2 (fun _ => .stay) (e i))
      (c.pos (e i)) (d.pos (e i)) at hi
    rw [twelve_place_hit] at hi
    exact hi
  · intro i
    change d.pos (e i) ≤ (List.replicate w.length ()).length + 1
    simpa only [List.length_replicate] using hd (e i)
private theorem twelve_expand_bound (e : Fin k ↪ Fin l) (p : Fin l → ℕ)
    (c : Config k q) (N : ℕ) (hp : ∀ i, p i ≤ N) (hc : ∀ i, c.pos i ≤ N) :
    ∀ i, (twelveExpandConfig e p c).pos i ≤ N := by
  intro i
  change twelvePlace e c.pos p i ≤ N
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [twelve_place_hit]
    exact hc j
  · rw [twelve_place_miss e c.pos p i hi]
    exact hp i
/-- Theorem 12: Every legal routine step lifts to the actual input tape, with
unselected heads kept stationary. -/
theorem twelve_lift_step_expand (e : Fin k ↪ Fin l) (A : TwoWayMachine Unit k q)
    (w : List α) (p : Fin l → ℕ) (hp : ∀ i, p i ≤ w.length + 1)
    {c d : Config k q}
    (hs : TwoWayStep false A (List.replicate w.length ()) c d) :
    TwoWayStep false (twelveLiftRoutine e A) w
      (twelveExpandConfig e p c) (twelveExpandConfig e p d) := by
  classical
  obtain ⟨hc, a, ha, hstate, hm, hd⟩ := hs
  rw [List.length_replicate] at hc hd
  refine ⟨twelve_expand_bound e p c _ hp hc, twelveLiftAction e a, ?_,
    hstate, ?_, twelve_expand_bound e p d _ hp hd⟩
  · change twelveLiftAction e a ∈
      (A.table c.state (twelveProjectView e (twoWayObserve false w
        (twelveExpandConfig e p c)))).image (twelveLiftAction e)
    rw [twelve_project_observe, twelve_project_expand]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · intro i
    change TwoWayMoveAt (twelvePlace e a.2 (fun _ => .stay) i)
      (twelvePlace e c.pos p i) (twelvePlace e d.pos p i)
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      simp only [twelve_place_hit]
      exact hm j
    · rw [twelve_place_miss e a.2 _ i hi, twelve_place_miss e c.pos p i hi,
        twelve_place_miss e d.pos p i hi]
      rfl
/-- Theorem 12: The lifted routine realizes an entire finite call, not just
one movement or one asserted endpoint. -/
theorem twelve_lift_reach (e : Fin k ↪ Fin l) (A : TwoWayMachine Unit k q)
    (w : List α) (p : Fin l → ℕ) (hp : ∀ i, p i ≤ w.length + 1)
    {c d : Config k q}
    (hr : Relation.ReflTransGen (TwoWayStep false A (List.replicate w.length ())) c d) :
    Relation.ReflTransGen (TwoWayStep false (twelveLiftRoutine e A) w)
      (twelveExpandConfig e p c) (twelveExpandConfig e p d) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (twelve_lift_step_expand e A w p hp hs)
/-- Theorem 12: A successful marker routine call on any subset of the physical
heads has the same exit control, and preserves the unused heads. -/
theorem twelve_lift_call (e : Fin k ↪ Fin l) (A : TwoWayMachine Unit k q)
    (w : List α) (p : Fin l → ℕ) (hp : ∀ i, p i ≤ w.length + 1)
    {c d : Config k q} (hr : TwelveRoutineHalts A w.length c d) :
    Relation.ReflTransGen (TwoWayStep false (twelveLiftRoutine e A) w)
        (twelveExpandConfig e p c) (twelveExpandConfig e p d) ∧
      TwoWayTerminal false (twelveLiftRoutine e A) w (twelveExpandConfig e p d) ∧
      (twelveLiftRoutine (α := α) e A).final (twelveExpandConfig e p d).state = true := by
  refine ⟨twelve_lift_reach e A w p hp hr.1, ?_, hr.2.2⟩
  intro z hz
  have hs := twelve_lift_step_project e A w hz
  rw [twelve_project_expand] at hs
  exact hr.2.1 _ hs
/-! ### Finite data registers over a marker-only controller -/
/-- Theorem 12: A view retaining exactly the marker information of all heads. -/
def twelveMarkerView (v : TwoWayView α k) : TwoWayView Unit k :=
  ⟨fun i => twelveEraseSymbol (v.letters i), fun _ _ => false⟩
private theorem twelve_marker_observe (w : List α) (c : Config k q) :
    twelveMarkerView (twoWayObserve false w c) =
      twoWayObserve false (List.replicate w.length ()) c := by
  have he : (fun i => twelveEraseSymbol (twoWayLetter w (c.pos i))) =
      (fun i => twoWayLetter (List.replicate w.length ()) (c.pos i)) :=
    funext (fun i => twelve_erase_letter w (c.pos i))
  change TwoWayView.mk (fun i => twelveEraseSymbol (twoWayLetter w (c.pos i)))
      (fun _ _ => false) =
    TwoWayView.mk (fun i => twoWayLetter (List.replicate w.length ()) (c.pos i))
      (fun _ _ => false)
  rw [he]
section Registers
variable {R : Type} [Fintype R]
/-- A finite payload update may inspect the real input view, but
the motion action and motion-control state come from the unary table. -/
def twelveRegisterAction
    (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (c : Fin q × R) (v : TwoWayView α k) (a : TwoWayAction q k) :
    TwoWayAction (Fintype.card (Fin q × R)) k :=
  (Fintype.equivFin (Fin q × R) (a.1, update c.1 c.2 v a), a.2)
/-- Store finite data registers in product control. The accepting bit
may depend on the registers; neither movement nor termination does. -/
def twelveRegisterMachine (A : TwoWayMachine Unit k q) (r : R)
    (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (accept : Fin q → R → Bool) :
    TwoWayMachine α k (Fintype.card (Fin q × R)) := by
  classical
  exact {
    start := Fintype.equivFin (Fin q × R) (A.start, r)
    final := fun s => let z := (Fintype.equivFin (Fin q × R)).symm s
      accept z.1 z.2
    table := fun s v =>
      let z := (Fintype.equivFin (Fin q × R)).symm s
      (A.table z.1 (twelveMarkerView v)).image (twelveRegisterAction update z v) }
def twelveRegisterProjection (c : Config k (Fintype.card (Fin q × R))) : Config k q :=
  ⟨((Fintype.equivFin (Fin q × R)).symm c.state).1, c.pos⟩
private theorem twelve_register_legal
    (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (c : Fin q × R) (v : TwoWayView α k) (a : TwoWayAction q k)
    (ha : TwoWayActionLegal v (twelveRegisterAction update c v a)) :
    TwoWayActionLegal (twelveMarkerView v) a := by
  intro i
  exact ⟨fun he => (ha i).1 ((twelve_erase_left _).mp he),
    fun he => (ha i).2 ((twelve_erase_right _).mp he)⟩
/-- The product of a deterministic marker controller and a finite
register update has at most one legal action in every view. -/
theorem twelve_register_det (A : TwoWayMachine Unit k q) (hA : TwoWayDeterministic A)
    (r : R) (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (accept : Fin q → R → Bool) :
    TwoWayDeterministic (twelveRegisterMachine A r update accept) := by
  classical
  intro s v a b ha hb
  obtain ⟨ha, hal⟩ := (twoWay_mem_legalActions _ _ _ _).mp ha
  obtain ⟨hb, hbl⟩ := (twoWay_mem_legalActions _ _ _ _).mp hb
  let z := (Fintype.equivFin (Fin q × R)).symm s
  change a ∈ (A.table z.1 (twelveMarkerView v)).image
    (twelveRegisterAction update z v) at ha
  change b ∈ (A.table z.1 (twelveMarkerView v)).image
    (twelveRegisterAction update z v) at hb
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hb
  have hlegal := (twoWay_mem_legalActions A z.1 (twelveMarkerView v) u).mpr
    ⟨hu, twelve_register_legal update z v u hal⟩
  have hlegal' := (twoWay_mem_legalActions A z.1 (twelveMarkerView v) u').mpr
    ⟨hu', twelve_register_legal update z v u' hbl⟩
  rw [hA _ _ _ _ hlegal hlegal']
/-- Theorem 12: Every real step of the register machine projects to a marker step. -/
theorem twelve_register_step_project (A : TwoWayMachine Unit k q)
    (r : R) (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (accept : Fin q → R → Bool) (w : List α)
    {c d : Config k (Fintype.card (Fin q × R))}
    (hs : TwoWayStep false (twelveRegisterMachine A r update accept) w c d) :
    TwoWayStep false A (List.replicate w.length ())
      (twelveRegisterProjection (q := q) (R := R) c)
      (twelveRegisterProjection (q := q) (R := R) d) := by
  classical
  obtain ⟨hc, a, ha, hstate, hm, hd⟩ := hs
  let z := (Fintype.equivFin (Fin q × R)).symm c.state
  change a ∈ (A.table z.1 (twelveMarkerView (twoWayObserve false w c))).image
    (twelveRegisterAction update z (twoWayObserve false w c)) at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  have hview : twelveMarkerView (twoWayObserve false w c) =
      twoWayObserve false (List.replicate w.length ())
        (twelveRegisterProjection (q := q) (R := R) c) :=
    twelve_marker_observe w c
  rw [hview] at hb
  refine ⟨?_, b, hb, ?_, hm, ?_⟩
  · intro i
    change c.pos i ≤ (List.replicate w.length ()).length + 1
    simpa only [List.length_replicate] using hc i
  · have he := congrArg (fun s => ((Fintype.equivFin (Fin q × R)).symm s).1) hstate
    simpa only [twelveRegisterProjection, twelveRegisterAction, Equiv.symm_apply_apply] using he
  · intro i
    change d.pos i ≤ (List.replicate w.length ()).length + 1
    simpa only [List.length_replicate] using hd i
/-- Theorem 12: Every marker step from the projected configuration lifts to a real
step with the specified data-register update. -/
theorem twelve_register_step_lift (A : TwoWayMachine Unit k q)
    (r : R) (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (accept : Fin q → R → Bool) (w : List α)
    (c : Config k (Fintype.card (Fin q × R))) {d : Config k q}
    (hs : TwoWayStep false A (List.replicate w.length ())
      (twelveRegisterProjection (q := q) (R := R) c) d) :
    ∃ e, TwoWayStep false (twelveRegisterMachine A r update accept) w c e ∧
      twelveRegisterProjection (q := q) (R := R) e = d := by
  classical
  obtain ⟨hc, b, hb, hstate, hm, hd⟩ := hs
  let z := (Fintype.equivFin (Fin q × R)).symm c.state
  let a := twelveRegisterAction update z (twoWayObserve false w c) b
  refine ⟨⟨a.1, d.pos⟩, ?_, ?_⟩
  · refine ⟨?_, a, ?_, rfl, hm, ?_⟩
    · intro i
      have hi := hc i
      change c.pos i ≤ (List.replicate w.length ()).length + 1 at hi
      simpa only [List.length_replicate] using hi
    · change a ∈ (A.table z.1 (twelveMarkerView (twoWayObserve false w c))).image
        (twelveRegisterAction update z (twoWayObserve false w c))
      apply Finset.mem_image.mpr
      refine ⟨b, ?_, rfl⟩
      rw [twelve_marker_observe]
      exact hb
    · intro i
      simpa only [List.length_replicate] using hd i
  · have he : ((Fintype.equivFin (Fin q × R)).symm a.1).1 = d.state := by
      change ((Fintype.equivFin (Fin q × R)).symm
        (Fintype.equivFin (Fin q × R) (b.1, update z.1 z.2 (twoWayObserve false w c) b))).1 =
          d.state
      rw [Equiv.symm_apply_apply]
      exact hstate.symm
    change Config.mk ((Fintype.equivFin (Fin q × R)).symm a.1).1 d.pos = d
    rw [he]
/-- Theorem 12: Terminal status depends only on the motion controller, not on the
registers or the accepting outcome. -/
theorem twelve_register_terminal (A : TwoWayMachine Unit k q)
    (r : R) (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (accept : Fin q → R → Bool) (w : List α)
    (c : Config k (Fintype.card (Fin q × R))) :
    TwoWayTerminal false (twelveRegisterMachine A r update accept) w c ↔
      TwoWayTerminal false A (List.replicate w.length ())
        (twelveRegisterProjection (q := q) (R := R) c) := by
  constructor
  · intro ht d hd
    obtain ⟨e, he, _⟩ := twelve_register_step_lift A r update accept w c hd
    exact ht e he
  · intro ht d hd
    exact ht _ (twelve_register_step_project A r update accept w hd)
/-- Theorem 12: Projection respects all padded times, including terminal padding. -/
theorem twelve_register_padded (A : TwoWayMachine Unit k q)
    (r : R) (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (accept : Fin q → R → Bool) (w : List α) (t : ℕ)
    (c : Config k (Fintype.card (Fin q × R)))
    (hc : TwoWayPaddedReach false (twelveRegisterMachine A r update accept) w t c) :
    TwoWayPaddedReach false A (List.replicate w.length ()) t
      (twelveRegisterProjection (q := q) (R := R) c) := by
  induction t generalizing c with
  | zero =>
      change c = twoWayInitial (twelveRegisterMachine A r update accept) at hc
      subst c
      change Config.mk ((Fintype.equivFin (Fin q × R)).symm
        (Fintype.equivFin (Fin q × R) (A.start, r))).1 (fun _ : Fin k => 0) =
          twoWayInitial A
      rw [Equiv.symm_apply_apply, twoWayInitial]
  | succ t ih =>
      obtain ⟨d, hd, hs⟩ := hc
      change ∃ e : Config k q,
        TwoWayPaddedReach false A (List.replicate w.length ()) t e ∧
          (TwoWayStep false A (List.replicate w.length ()) e
              (twelveRegisterProjection (q := q) (R := R) c) ∨
            (twelveRegisterProjection (q := q) (R := R) c = e ∧
              TwoWayTerminal false A (List.replicate w.length ()) e))
      refine ⟨twelveRegisterProjection (q := q) (R := R) d, ih d hd, ?_⟩
      rcases hs with hs | ⟨he, ht⟩
      · exact Or.inl (twelve_register_step_project A r update accept w hs)
      · apply Or.inr
        exact ⟨congrArg (twelveRegisterProjection (q := q) (R := R)) he,
          (twelve_register_terminal A r update accept w d).mp ht⟩
end Registers
private theorem twelve_unit_word (w : List Unit) : w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases a
      change () :: w = () :: List.replicate w.length ()
      exact congrArg (List.cons ()) ih
/-- Theorem 12: Deterministic marker-only motion is uniformly timed in the sense
of the frozen predicate: same length means exactly the same unary word. -/
theorem twelve_unary_uniform (A : TwoWayMachine Unit k q) (hA : TwoWayDeterministic A) :
    TwoWayUniformDuration false A := by
  classical
  let c (n t : ℕ) := Classical.choose
    (twoWayPaddedReach_exists false A (List.replicate n ()) t)
  have hc (n t : ℕ) : TwoWayPaddedReach false A (List.replicate n ()) t (c n t) :=
    Classical.choose_spec (twoWayPaddedReach_exists false A (List.replicate n ()) t)
  refine ⟨⟨fun n t i => (c n t).pos i, ?_⟩, ?_⟩
  · intro w t d hd i
    have he : TwoWayPaddedReach false A (List.replicate w.length ()) t d := by
      rw [← twelve_unit_word w]
      exact hd
    exact congrArg (fun z : Config k q => z.pos i)
      (twelve_padded_unique A hA _ t d _ he (hc w.length t))
  · intro w v hl t d e hd he
    have hw : w = v :=
      (twelve_unit_word w).trans (by rw [hl, ← twelve_unit_word v])
    subst v
    rw [twelve_padded_unique A hA w t d e hd he]
/-- Theorem 12: Uniform duration and full positional independence are inherited
by the finite register machine over a deterministic unary controller. -/
theorem twelve_register_uniform {R : Type} [Fintype R]
    (A : TwoWayMachine Unit k q) (hA : TwoWayDeterministic A)
    (r : R) (update : Fin q → R → TwoWayView α k → TwoWayAction q k → R)
    (accept : Fin q → R → Bool) :
    TwoWayUniformDuration false (twelveRegisterMachine A r update accept) := by
  have hU := twelve_unary_uniform A hA
  obtain ⟨f, hf⟩ := hU.1
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro w t c hc i
    have hp := twelve_register_padded A r update accept w t c hc
    have he := hf _ t _ hp i
    rw [List.length_replicate] at he
    exact he
  · intro w v hl t c d hc hd
    have hc' := twelve_register_padded A r update accept w t c hc
    have hd' := twelve_register_padded A r update accept v t d hd
    have hlen : (List.replicate w.length ()).length = (List.replicate v.length ()).length := by
      simpa only [List.length_replicate] using hl
    exact (twelve_register_terminal A r update accept w c).trans
      ((hU.2 _ _ hlen t _ _ hc' hd').trans
        (twelve_register_terminal A r update accept v d).symm)
/-! ### Sequencing actual routine calls -/
section Calls
variable {S : Type} [Fintype S] {sz : S → ℕ}
abbrev TwelveCallLabel (sz : S → ℕ) := Sigma (fun s => Fin (sz s))
def twelveCallAction (s : S) (a : TwoWayAction (sz s) k) :
    TwoWayAction (Fintype.card (TwelveCallLabel sz)) k :=
  (Fintype.equivFin (TwelveCallLabel sz) ⟨s, a.1⟩, a.2)
def twelveCallTable (P : (s : S) → TwoWayMachine Unit k (sz s))
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (u : TwelveCallLabel sz) (v : TwoWayView Unit k) :
    Finset (TwoWayAction (Fintype.card (TwelveCallLabel sz)) k) := by
  classical
  let actions := (P u.1).legalActions u.2 v
  exact if actions.Nonempty then actions.image (twelveCallAction u.1)
    else match cont u with
      | none => ∅
      | some z => {(Fintype.equivFin (TwelveCallLabel sz) z, fun _ => .stay)}
/-- Theorem 12: A finite collection of local routines, with a finite exit
dispatch table. Dispatch is a genuine stationary transition,
and is enabled only when the local routine cannot move. -/
def twelveCallMachine (P : (s : S) → TwoWayMachine Unit k (sz s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool) :
    TwoWayMachine Unit k (Fintype.card (TwelveCallLabel sz)) where
  start := Fintype.equivFin (TwelveCallLabel sz) entry
  final := fun i => answer ((Fintype.equivFin (TwelveCallLabel sz)).symm i)
  table := fun i v =>
    twelveCallTable P cont ((Fintype.equivFin (TwelveCallLabel sz)).symm i) v
def twelveCallConfig (s : S) (c : Config k (sz s)) :
    Config k (Fintype.card (TwelveCallLabel sz)) :=
  ⟨Fintype.equivFin (TwelveCallLabel sz) ⟨s, c.state⟩, c.pos⟩
/-- Deterministic local routines and deterministic exit dispatch
give a deterministic physical machine, even for a cyclic call graph. -/
theorem twelve_call_det (P : (s : S) → TwoWayMachine Unit k (sz s))
    (hP : ∀ s, TwoWayDeterministic (P s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool) :
    TwoWayDeterministic (twelveCallMachine P entry cont answer) := by
  classical
  intro i v a b ha hb
  have ha' := ((twoWay_mem_legalActions _ _ _ _).mp ha).1
  have hb' := ((twoWay_mem_legalActions _ _ _ _).mp hb).1
  let u := (Fintype.equivFin (TwelveCallLabel sz)).symm i
  let actions := (P u.1).legalActions u.2 v
  change a ∈ (if actions.Nonempty then actions.image (twelveCallAction u.1)
    else match cont u with
      | none => ∅
      | some z => {(Fintype.equivFin (TwelveCallLabel sz) z, fun _ => .stay)}) at ha'
  change b ∈ (if actions.Nonempty then actions.image (twelveCallAction u.1)
    else match cont u with
      | none => ∅
      | some z => {(Fintype.equivFin (TwelveCallLabel sz) z, fun _ => .stay)}) at hb'
  by_cases hn : actions.Nonempty
  · rw [if_pos hn] at ha' hb'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
    rw [hP u.1 u.2 v x y hx hy]
  · rw [if_neg hn] at ha' hb'
    cases he : cont u with
    | none => rw [he] at ha'; simp at ha'
    | some z =>
        rw [he] at ha' hb'
        exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm
/-- Theorem 12: Every actual local transition is also an actual transition of
the call machine with its current routine label. -/
theorem twelve_call_step (P : (s : S) → TwoWayMachine Unit k (sz s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool) (w : List Unit) (s : S)
    {c d : Config k (sz s)} (hs : TwoWayStep false (P s) w c d) :
    TwoWayStep false (twelveCallMachine P entry cont answer) w
      (twelveCallConfig s c) (twelveCallConfig s d) := by
  classical
  obtain ⟨hc, a, ha, hstate, hm, hd⟩ :=
    (twoWayStep_iff_legal false (P s) w c d).mp hs
  refine ⟨hc, twelveCallAction s a, ?_, ?_, hm, hd⟩
  · change twelveCallAction s a ∈ twelveCallTable P cont
      ((Fintype.equivFin (TwelveCallLabel sz)).symm
        (Fintype.equivFin (TwelveCallLabel sz) ⟨s,c.state⟩))
      (twoWayObserve false w c)
    rw [Equiv.symm_apply_apply]
    have hn : ((P s).legalActions c.state (twoWayObserve false w c)).Nonempty := ⟨a, ha⟩
    change twelveCallAction s a ∈
      (if ((P s).legalActions c.state (twoWayObserve false w c)).Nonempty then
        ((P s).legalActions c.state (twoWayObserve false w c)).image (twelveCallAction s)
      else match cont ⟨s,c.state⟩ with
        | none => ∅
        | some z => {(Fintype.equivFin (TwelveCallLabel sz) z, fun _ => .stay)})
    rw [if_pos hn]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  · exact congrArg (fun j : Fin (sz s) =>
      Fintype.equivFin (TwelveCallLabel sz) ⟨s,j⟩) hstate
/-- Theorem 12: Each finite local call path is a path of the tagged call machine. -/
theorem twelve_call_reach (P : (s : S) → TwoWayMachine Unit k (sz s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool) (w : List Unit) (s : S)
    {c d : Config k (sz s)}
    (hr : Relation.ReflTransGen (TwoWayStep false (P s) w) c d) :
    Relation.ReflTransGen (TwoWayStep false (twelveCallMachine P entry cont answer) w)
      (twelveCallConfig s c) (twelveCallConfig s d) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (twelve_call_step P entry cont answer w s hs)
/-- Theorem 12: A legal action at a bounded unary configuration has an actual
successor. This is needed when using deadlock to return from a call. -/
private theorem twelve_legal_successor (A : TwoWayMachine Unit k q)
    (n : ℕ) (c : Config k q) (hc : ∀ i, c.pos i ≤ n + 1)
    (a : TwoWayAction q k)
    (ha : a ∈ A.legalActions c.state (twoWayObserve false (List.replicate n ()) c)) :
    ∃ d, TwoWayStep false A (List.replicate n ()) c d := by
  let p (i : Fin k) := match a.2 i with
    | .left => c.pos i - 1
    | .stay => c.pos i
    | .right => c.pos i + 1
  have hlegal := ((twoWay_mem_legalActions A _ _ a).mp ha).2
  have hleft (i : Fin k) (hm : a.2 i = .left) : 0 < c.pos i := by
    by_contra hn
    have hz : c.pos i = 0 := by omega
    have hv : (twoWayObserve false (List.replicate n ()) c).letters i = .left :=
      (twelveUnaryLetter_left_iff n (c.pos i)).mpr hz
    exact (hlegal i).1 hv hm
  have hright (i : Fin k) (hm : a.2 i = .right) : c.pos i < n + 1 := by
    by_contra hn
    have hz : c.pos i = n + 1 := by have hi := hc i; omega
    have hv : (twoWayObserve false (List.replicate n ()) c).letters i = .right :=
      (twelveUnaryLetter_right_iff n (c.pos i) (hc i)).mpr hz
    exact (hlegal i).2 hv hm
  refine ⟨⟨a.1,p⟩, (twoWayStep_iff_legal false A _ c _).mpr
    ⟨?_, a, ha, rfl, ?_, ?_⟩⟩
  · intro i
    simpa only [List.length_replicate] using hc i
  · intro i
    change TwoWayMoveAt (a.2 i) (c.pos i) (p i)
    cases he : a.2 i with
    | left =>
        have hp : 1 ≤ c.pos i := Nat.succ_le_of_lt (hleft i he)
        change c.pos i = p i + 1
        simp only [p, he]
        exact (Nat.sub_add_cancel hp).symm
    | stay => simp [p, he, TwoWayMoveAt]
    | right => simp [p, he, TwoWayMoveAt]
  · intro i
    change p i ≤ (List.replicate n ()).length + 1
    rw [List.length_replicate]
    cases he : a.2 i with
    | left =>
        change (match a.2 i with
          | .left => c.pos i - 1
          | .stay => c.pos i
          | .right => c.pos i + 1) ≤ n + 1
        rw [he]
        exact (Nat.sub_le _ _).trans (hc i)
    | stay => simpa only [p, he] using hc i
    | right =>
        have hp : c.pos i < n + 1 := hright i he
        simp only [p, he]
        exact Nat.succ_le_of_lt hp
/-- A successful local return is a single stationary dispatch to
the selected next routine and entry state. -/
theorem twelve_call_return (P : (s : S) → TwoWayMachine Unit k (sz s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool) (n : ℕ) (s : S) (c : Config k (sz s))
    (hc : ∀ i, c.pos i ≤ n + 1)
    (ht : TwoWayTerminal false (P s) (List.replicate n ()) c)
    (z : TwelveCallLabel sz) (hz : cont ⟨s,c.state⟩ = some z) :
    TwoWayStep false (twelveCallMachine P entry cont answer) (List.replicate n ())
      (twelveCallConfig s c) (twelveCallConfig z.1 ⟨z.2,c.pos⟩) := by
  classical
  have hn : ¬ ((P s).legalActions c.state (twoWayObserve false (List.replicate n ()) c)).Nonempty := by
    rintro ⟨a, ha⟩
    obtain ⟨d, hd⟩ := twelve_legal_successor (P s) n c hc a ha
    exact ht d hd
  have hb : ∀ i, c.pos i ≤ (List.replicate n ()).length + 1 := by
    intro i
    simpa only [List.length_replicate] using hc i
  refine ⟨hb, (Fintype.equivFin (TwelveCallLabel sz) z, fun _ => .stay),
    ?_, rfl, fun _ => rfl, hb⟩
  change (Fintype.equivFin (TwelveCallLabel sz) z, fun _ => .stay) ∈
    twelveCallTable P cont ((Fintype.equivFin (TwelveCallLabel sz)).symm
      (Fintype.equivFin (TwelveCallLabel sz) ⟨s,c.state⟩))
      (twoWayObserve false (List.replicate n ()) c)
  rw [Equiv.symm_apply_apply]
  unfold twelveCallTable
  rw [if_neg hn, hz]
  exact Finset.mem_singleton_self _
end Calls

/-! ### The ordered physical events determine the register payload -/
section EventExecution
variable {R : Type} [Fintype R]
def twelveRegisterConfig (c : Config k q) (r : R) :
    Config k (Fintype.card (Fin q × R)) :=
  ⟨Fintype.equivFin (Fin q × R) (c.state,r), c.pos⟩
/-- Theorem 12: The register projection recovers the original controller configuration. -/
@[simp] theorem twelve_register_project_config (c : Config k q) (r : R) :
    twelveRegisterProjection (q := q) (R := R) (twelveRegisterConfig c r) = c := by
  change Config.mk ((Fintype.equivFin (Fin q × R)).symm
    (Fintype.equivFin (Fin q × R) (c.state,r))).1 c.pos = c
  rw [Equiv.symm_apply_apply]
/-- Theorem 12: Lift a step with its exact data payload update. -/
theorem twelve_payload_step (B : TwoWayMachine Unit k q) (r : R)
    (upd : Fin q → R → TwoWayView α k → R) (answer : Fin q → R → Bool)
    (w : List α) (c d : Config k q) (x : R)
    (hs : TwoWayStep false B (List.replicate w.length ()) c d) :
    TwoWayStep false (twelveRegisterMachine B r (fun s y v _ => upd s y v) answer) w
      (twelveRegisterConfig c x)
      (twelveRegisterConfig d (upd c.state x (twoWayObserve false w c))) := by
  classical
  obtain ⟨hc,b,hb,hstate,hm,hd⟩ := hs
  let v := twoWayObserve false w c
  let a := twelveRegisterAction (fun s y z _ => upd s y z) (c.state,x) v b
  rw [List.length_replicate] at hc hd
  refine ⟨hc,a,?_,?_,hm,hd⟩
  · let z := (Fintype.equivFin (Fin q × R)).symm
        (Fintype.equivFin (Fin q × R) (c.state,x))
    change a ∈ (B.table z.1 (twelveMarkerView v)).image
      (twelveRegisterAction (fun s y u _ => upd s y u) z v)
    have hz : z = (c.state,x) := Equiv.symm_apply_apply _ _
    rw [hz]
    apply Finset.mem_image.mpr
    refine ⟨b, ?_, rfl⟩
    change b ∈ B.table c.state (twelveMarkerView (twoWayObserve false w c))
    rw [twelve_marker_observe]
    exact hb
  · exact congrArg (fun j : Fin q => Fintype.equivFin (Fin q × R)
      (j,upd c.state x v)) hstate
end EventExecution
/-- Theorem 12: An entire annotated marker-controller path lifts to a physical
path with the event fold as its finite register payload. -/
theorem twelve_event_path_lift {h q s : ℕ} [Fintype α]
    (A : Machine α h q) (B : TwoWayMachine Unit 3 s)
    (instr : Fin s → TwelveMotionInstruction h)
    (r : TwelveRegisters α h q) (answer : Fin s → TwelveRegisters α h q → Bool)
    (w : List α) {c d : Config 3 s} {es : List (TwelveReadEvent α h)}
    (hp : TwelveEventPath B w instr c es d) (x : TwelveRegisters α h q) :
    Relation.ReflTransGen (TwoWayStep false
      (twelveRegisterMachine B r
        (fun j y v _ => twelveEventUpdate A y (twelveObservedEvent (instr j) v)) answer) w)
      (twelveRegisterConfig c x)
      (twelveRegisterConfig d (es.foldl (twelveEventUpdate A) x)) := by
  induction hp with
  | nil => exact Relation.ReflTransGen.refl
  | @tail d e es _ hs ih =>
      rw [List.foldl_append]
      exact ih.tail (twelve_payload_step B r
        (fun j y v => twelveEventUpdate A y (twelveObservedEvent (instr j) v))
        answer w d e (es.foldl (twelveEventUpdate A) x) hs)
/-- Theorem 12: The physical motion certificate is sufficient for the unchanged
simulator goal. This proves language equivalence and full uniform
duration; constructing the certificate is a separate obligation. -/
theorem twelve_simulation_of_motion {h q : ℕ} [Fintype α]
    (A : Machine α h q) (a : α) (D : List (TwelveDescriptor h q))
    (W : TwelveMotionWitness α D) : TwelveSimulationGoal A a D := by
  classical
  intro hA hD hcert
  let r : TwelveRegisters α h q := (A.start,fun _ => none)
  let upd (j : Fin W.size) (y : TwelveRegisters α h q) (v : TwoWayView α 3)
      (_z : TwoWayAction W.size 3) :=
    twelveEventUpdate A y (twelveObservedEvent (W.instruction j) v)
  let answer (j : Fin W.size) (y : TwelveRegisters α h q) : Bool :=
    if W.emptyTag j then decide (Accepts false A []) else decide (A.halt y.1 = some true)
  let B := twelveRegisterMachine W.machine r upd answer
  have hB : TwoWayDeterministic B := twelve_register_det W.machine W.deterministic r upd answer
  refine ⟨_, B, hB, twelve_register_uniform W.machine W.deterministic r upd answer, ?_⟩
  ext w
  change TwoWayAccepts false B w ↔ Accepts false A w
  obtain ⟨es,c,hp,ht,he,hseq⟩ := W.realizes w
  let z := es.foldl (twelveEventUpdate A) r
  let d := twelveRegisterConfig c z
  have hr : Relation.ReflTransGen (TwoWayStep false B w) (twoWayInitial B) d :=
    twelve_event_path_lift A W.machine W.instruction r answer w hp r
  have hterminal : TwoWayTerminal false B w d := by
    apply (twelve_register_terminal W.machine r upd answer w d).mpr
    change TwoWayTerminal false W.machine (List.replicate w.length ())
      (twelveRegisterProjection (q := W.size) (R := TwelveRegisters α h q)
        (twelveRegisterConfig c z))
    rw [twelve_register_project_config]
    exact ht
  have hbit : B.final d.state = true ↔ Accepts false A w := by
    change answer ((Fintype.equivFin (Fin W.size × TwelveRegisters α h q)).symm
      (Fintype.equivFin (Fin W.size × TwelveRegisters α h q) (c.state,z))).1
      ((Fintype.equivFin (Fin W.size × TwelveRegisters α h q)).symm
      (Fintype.equivFin (Fin W.size × TwelveRegisters α h q) (c.state,z))).2 = true ↔ _
    rw [Equiv.symm_apply_apply]
    change (if W.emptyTag c.state then decide (Accepts false A [])
      else decide (A.halt z.1 = some true)) = true ↔ _
    by_cases hw : w = []
    · rw [if_pos (he.mpr hw), hw, decide_eq_true_iff]
    · rw [if_neg (fun h => hw (he.mp h)), decide_eq_true_iff]
      obtain ⟨desc,hm,hg,hes⟩ := hseq (List.length_pos_iff.mpr hw)
      change A.halt ((es.foldl (twelveEventUpdate A) r).1) = some true ↔ _
      rw [twelve_event_filter_effect, hes]
      exact twelve_descriptor_events_decision A hA hD a w desc
        (hcert.2 desc hm w.length (List.length_pos_iff.mpr hw) hg)
  constructor
  · rintro ⟨e,her,ha,het⟩
    have eq := twelve_terminal_unique B hB w her hr het hterminal
    rw [eq] at ha
    exact hbit.mp ha
  · intro ha
    exact ⟨d,hr,hbit.mpr ha,hterminal⟩

/-- Theorem 12: The remaining construction obligation concerns only the finite
motion program and its read-event schedule. -/
def twelveMotionCompilerStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (h q : ℕ) (A : Machine α h q) (a : α),
    1 ≤ h → ∀ D : List (TwelveDescriptor h q),
      Deterministic A → DataIndependent false A → TwelveCertificateFamily A a D →
        Nonempty (TwelveMotionWitness α D)
/-- The physical event compiler implies the frozen simulator statement. -/
theorem twelve_simulator_of_motion_compiler (hM : twelveMotionCompilerStatement) :
    twelveSimulatorStatement := by
  intro α inst h q A a hh D hA hD hcert
  letI : Fintype α := inst
  obtain ⟨W⟩ := hM α inst h q A a hh D hA hD hcert
  exact twelve_simulation_of_motion A a D W hA hD hcert

end
end Agafonov.MultiheadLanguage
#print axioms Agafonov.MultiheadLanguage.twelve_simulation_of_motion
#print axioms Agafonov.MultiheadLanguage.twelve_simulator_of_motion_compiler
