module
public import Agafonov.Holzer.MarkerCounterArithmetic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# The odd-sum square-root schedule

Holzer (2002), Theorem 26, and Petersen (1998), Lemma 1.
The square update is i^2 + 2*i + 1. Four right-distance counters
are used; the fifth physical head is stationary. The schedule reads
only marker statuses.
-/

namespace Agafonov.Holzer

/-- Finite control phases for the odd-sum square-root computation. -/
inductive MarkerSquarePhase where
  | precheck
  | precheckOne
  | resetM
  | resetT
  | resetX
  | resetY
  | initializeM
  | initializeY
  | round
  | roundCheck
  | addOneConsume
  | addOneRestore
  | addTwoConsume
  | addTwoRestore
  | incrementY
  | incrementYCheck
  | success
  | failure
  deriving DecidableEq

/-- The finite set of all constructors of MarkerSquarePhase. -/
instance : Fintype MarkerSquarePhase where
  elems := {.precheck, .precheckOne, .resetM, .resetT, .resetX,
    .resetY, .initializeM, .initializeY, .round, .roundCheck,
    .addOneConsume, .addOneRestore, .addTwoConsume, .addTwoRestore, .incrementY,
    .incrementYCheck, .success, .failure}
  complete := by
    intro x
    cases x <;> simp

/-- A stationary move of all five physical heads. -/
def markerSquareStay : BpMotion 5 := fun _ => .stay

/-- A move of one physical head, with every other head stationary. -/
def markerSquareMove (i : Fin 5) (d : HolzerDir) : BpMotion 5 :=
  fun j => if j = i then d else .stay

/-- A rightward marker sweep, with one stationary step at Right. -/
def markerSquareSweep (loop next : MarkerSquarePhase) (i : Fin 5)
    (v : MarkerView 5) : Option (MarkerSquarePhase × BpMotion 5) :=
  if v i = .right then some (next, markerSquareStay)
  else some (loop, markerSquareMove i .right)

/-- The marker-only phase table for adding successive odd numbers. -/
def markerSquarePlan : MarkerPlan MarkerSquarePhase 5 :=
  fun e v =>
    match e with
    | .precheck =>
        if v 0 = .right then some (.failure, markerSquareStay)
        else some (.precheckOne, markerSquareMove 0 .right)
    | .precheckOne =>
        if v 0 = .right then some (.failure, markerSquareStay)
        else some (.resetM, markerSquareMove 0 .right)
    | .resetM => markerSquareSweep .resetM .resetT 0 v
    | .resetT => markerSquareSweep .resetT .resetX 1 v
    | .resetX => markerSquareSweep .resetX .resetY 2 v
    | .resetY => markerSquareSweep .resetY .initializeM 3 v
    | .initializeM => some (.initializeY, markerSquareMove 0 .left)
    | .initializeY => some (.round, markerSquareMove 3 .left)
    | .round => some (.roundCheck, markerSquareMove 3 .left)
    | .roundCheck =>
        if v 3 = .left then
          some (.success, markerSquareMove 3 .right)
        else
          some (.addOneConsume, markerSquareMove 3 .right)
    | .addOneConsume =>
        markerAddConsume false .addOneConsume .addOneRestore .failure v
    | .addOneRestore =>
        markerAddRestore false .addOneRestore .addTwoConsume .failure v
    | .addTwoConsume =>
        markerAddConsume false .addTwoConsume .addTwoRestore .failure v
    | .addTwoRestore =>
        markerAddRestore false .addTwoRestore .incrementY .failure v
    | .incrementY => some (.incrementYCheck, markerSquareMove 3 .left)
    | .incrementYCheck =>
        if v 3 = .left then
          some (.failure, markerSquareStay)
        else
          some (.round, markerSquareMove 0 .left)
    | .success => none
    | .failure => none

/-- The phase table has a singleton data register: no letter is used
to decide a phase transition or a counter motion. -/
def markerSquareTable : MarkerPhaseTable MarkerSquarePhase Unit 5 where
  start := .precheck
  initData := ()
  terminal := fun e => decide (e = .success ∨ e = .failure)
  plan := markerSquarePlan
  update := fun _ _ _ => ()
  accept := fun e _ => decide (e = .success)

/-- The terminal gate in the generic phase-table interface changes
nothing: the plan already has empty terminal rows. -/
theorem markerSquare_rule_eq :
    markerSquareTable.rule = markerSquarePlan := by
  funext e v
  cases e <;> rfl

/-- A square-search state in logical register order M,T,X,Y,spare. -/
def markerSquareState (e : MarkerSquarePhase) (m t x y spare : ℕ) :
    MarkerState MarkerSquarePhase 5 :=
  markerCounterState e false m t x y spare

/-- The first addition restores M and T before the second addition. -/
theorem markerSquare_addOne_spec :
    MarkerAddSpec markerSquarePlan false
      .addOneConsume .addOneRestore .addTwoConsume .failure := by
  constructor <;> intro v <;> rfl

/-- The second addition restores M and T before the odd increment. -/
theorem markerSquare_addTwo_spec :
    MarkerAddSpec markerSquarePlan false
      .addTwoConsume .addTwoRestore .incrementY .failure := by
  constructor <;> intro v <;> rfl

private theorem marker_square_step_stay {E : Type} {P : MarkerPlan E 5}
    {n : ℕ} {e f : E} {p : Fin 5 → ℕ}
    (hplan : P e (fun j => markerStatusAt n (p j)) =
      some (f, markerSquareStay))
    (hp : ∀ j, p j ≤ n+1) :
    MarkerStep n P (e,p) (f,p) := by
  refine ⟨markerSquareStay,hplan,?_⟩
  intro j
  exact ⟨hp j, by simp [markerSquareStay, HolzerOffset]⟩

private theorem marker_square_step_left {E : Type} {P : MarkerPlan E 5}
    {n : ℕ} {e f : E} {i : Fin 5} {p q : Fin 5 → ℕ}
    (hplan : P e (fun j => markerStatusAt n (p j)) =
      some (f, markerSquareMove i .left))
    (hpi : q i = p i + 1)
    (hq : ∀ j, j ≠ i → q j = p j)
    (hp : ∀ j, p j ≤ n+1)
    (hguard : p i ≤ n) :
    MarkerStep n P (e,p) (f,q) := by
  refine ⟨markerSquareMove i .left,hplan,?_⟩
  intro j
  change q j ≤ n+1 ∧ (q j : ℤ) + HolzerOffset (markerSquareMove i .left j) = (p j : ℤ)
  by_cases hj : j=i
  · subst j
    constructor
    · omega
    · (simp [markerSquareMove,HolzerOffset]; omega)
  · rw [hq j hj]
    exact ⟨hp j,by simp [markerSquareMove,hj,HolzerOffset]⟩

private theorem marker_square_step_right {E : Type} {P : MarkerPlan E 5}
    {n : ℕ} {e f : E} {i : Fin 5} {p q : Fin 5 → ℕ}
    (hplan : P e (fun j => markerStatusAt n (p j)) =
      some (f, markerSquareMove i .right))
    (hpi : q i + 1 = p i)
    (hq : ∀ j, j ≠ i → q j = p j)
    (hp : ∀ j, p j ≤ n+1) :
    MarkerStep n P (e,p) (f,q) := by
  refine ⟨markerSquareMove i .right,hplan,?_⟩
  intro j
  change q j ≤ n+1 ∧ (q j : ℤ) + HolzerOffset (markerSquareMove i .right j) = (p j : ℤ)
  by_cases hj : j=i
  · subst j
    have hb := hp i
    constructor
    · omega
    · (simp [markerSquareMove,HolzerOffset]; omega)
  · rw [hq j hj]
    exact ⟨hp j,by simp [markerSquareMove,hj,HolzerOffset]⟩

/-- A counter is cleared by a rightward sweep in exactly d+1 steps.
The proof inducts on the number d of consumed ordinary positions. -/
theorem marker_square_sweep_right_path {E : Type} (P : MarkerPlan E 5)
    (loop next : E) (i : Fin 5)
    (hsweep : ∀ v, P loop v =
      if v i = .right then some (next,markerSquareStay)
      else some (loop,markerSquareMove i .right))
    {n d : ℕ} (hd : d≤n) (p : Fin 5 → ℕ)
    (hpi : p i=d) (hp : ∀ j, p j≤n+1) :
    MarkerTimed (MarkerStep n P) (loop,p) (d+1)
      (next,Function.update p i 0) := by
  induction d generalizing p with
  | zero =>
      have hupdate : Function.update p i 0 = p := by
        funext j
        by_cases hj : j=i
        · subst j
          simp [hpi]
        · simp [Function.update,hj]
      have hr : markerStatusAt n (p i) = .right :=
        (marker_status_right n (p i)).mpr hpi
      have hplan : P loop (fun j => markerStatusAt n (p j)) =
          some (next,markerSquareStay) := by
        rw [hsweep]
        rw [ite_eq_left hr]
      rw [hupdate]
      exact marker_timed_single (marker_square_step_stay hplan hp)
  | succ d ih =>
      let p' : Fin 5 → ℕ := Function.update p i d
      have hpi' : p' i=d := by simp [p']
      have hp' : ∀ j, p' j≤n+1 := by
        intro j
        by_cases hj : j=i
        · subst j
          rw [hpi']
          omega
        · have hv : p' j=p j := by simp [p',hj]
          rw [hv]
          exact hp j
      have hr : markerStatusAt n (p i) ≠ .right := fun h => by
        have he := (marker_status_right n (p i)).mp h
        omega
      have hplan : P loop (fun j => markerStatusAt n (p j)) =
          some (loop,markerSquareMove i .right) := by
        rw [hsweep]
        rw [ite_eq_right hr]
      have hpiq : p' i+1=p i := by rw [hpi',hpi]
      have hq : ∀ j, j≠i → p' j=p j := by
        intro j hj
        simp [p',hj]
      have hstep := marker_square_step_right hplan hpiq hq hp
      have htail := ih (by omega) p' hpi' hp'
      have hend : Function.update p' i 0=Function.update p i 0 := by
        funext j
        by_cases hj : j=i <;> simp [p',Function.update,hj]
      have hpath := marker_timed_append (marker_timed_single hstep) htail
      have htime : 1+(d+1)=d+1+1 := by omega
      rw [htime,hend] at hpath
      exact hpath

/-- Bounds in logical register order (Petersen, Lemma 1). -/
theorem marker_square_bound {n m t x y s : ℕ}
    (hm : m≤n+1) (ht : t≤n+1) (hx : x≤n+1) (hy : y≤n+1) (hs : s≤n+1) :
    ∀ j : Fin 5, markerArrange false m t x y s j ≤ n+1 := by
  intro j
  fin_cases j <;> first | exact hm | exact ht | exact hx | exact hy | exact hs

/-- A guarded base-counter move with the other counters fixed (Theorem 26). -/
theorem marker_square_m_step {n m m' t x y s : ℕ}
    {e f : MarkerSquarePhase} {d : HolzerDir}
    (h : markerSquarePlan e (markerCounterView n false m t x y s) =
      some (f,markerSquareMove 0 d))
    (hm : m'≤n+1 ∧ (m' : ℤ) + HolzerOffset d = (m : ℤ))
    (ht : t≤n+1) (hx : x≤n+1) (hy : y≤n+1) (hs : s≤n+1) :
    MarkerStep n markerSquarePlan (markerSquareState e m t x y s)
      (markerSquareState f m' t x y s) := by
  have he : markerSquareMove 0 d = markerArrange false d .stay .stay .stay .stay := by
    funext j
    fin_cases j <;> rfl
  rw [he] at h
  exact marker_counter_step h hm ⟨ht,by simp [HolzerOffset]⟩
    ⟨hx,by simp [HolzerOffset]⟩ ⟨hy,by simp [HolzerOffset]⟩ hs

/-- A guarded sum-counter move with all other counters fixed (Theorem 26). -/
theorem marker_square_y_step {n m t x y y' s : ℕ}
    {e f : MarkerSquarePhase} {d : HolzerDir}
    (h : markerSquarePlan e (markerCounterView n false m t x y s) =
      some (f,markerSquareMove 3 d))
    (hm : m≤n+1) (ht : t≤n+1) (hx : x≤n+1)
    (hy : y'≤n+1 ∧ (y' : ℤ) + HolzerOffset d = (y : ℤ)) (hs : s≤n+1) :
    MarkerStep n markerSquarePlan (markerSquareState e m t x y s)
      (markerSquareState f m t x y' s) := by
  have he : markerSquareMove 3 d = markerArrange false .stay .stay .stay d .stay := by
    funext j
    fin_cases j <;> rfl
  rw [he] at h
  exact marker_counter_step h ⟨hm,by simp [HolzerOffset]⟩
    ⟨ht,by simp [HolzerOffset]⟩ ⟨hx,by simp [HolzerOffset]⟩ hy hs

/-- A stationary phase change in register order (Theorem 26). -/
theorem marker_square_stay_step {n m t x y s : ℕ} {e f : MarkerSquarePhase}
    (h : markerSquarePlan e (markerCounterView n false m t x y s) =
      some (f,markerSquareStay))
    (hm : m≤n+1) (ht : t≤n+1) (hx : x≤n+1) (hy : y≤n+1) (hs : s≤n+1) :
    MarkerStep n markerSquarePlan (markerSquareState e m t x y s)
      (markerSquareState f m t x y s) :=
  marker_square_step_stay h (marker_square_bound hm ht hx hy hs)

private theorem square_le_self {i : ℕ} (hi : 1≤i) : i≤i*i := by
  have h := Nat.mul_le_mul_left i hi
  rw [Nat.mul_one] at h
  exact h

private theorem square_succ_expand (i : ℕ) : (i+1)*(i+1)=i*i+2*i+1 := by
  ring

/-- The first round probe restores Y and selects success exactly when
the current square already equals the input length. -/
theorem marker_square_round_probe {n i s : ℕ}
    (hi : i≤n) (hsq : i*i≤n) (hs : s≤n+1) :
    (i*i=n ∧ MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) s) 2
      (markerSquareState .success i 0 0 (i*i) s)) ∨
    (i*i<n ∧ MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) s) 2
      (markerSquareState .addOneConsume i 0 0 (i*i) s)) := by
  have hstep : MarkerStep n markerSquarePlan
      (markerSquareState .round i 0 0 (i*i) s)
      (markerSquareState .roundCheck i 0 0 (i*i+1) s) := by
    apply marker_square_y_step (d := .left)
    · rfl
    · omega
    · omega
    · omega
    · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
    · exact hs
  have hback (f : MarkerSquarePhase)
      (h : markerSquarePlan .roundCheck (markerCounterView n false i 0 0 (i*i+1) s) =
        some (f,markerSquareMove 3 .right)) :
      MarkerTimed (MarkerStep n markerSquarePlan)
        (markerSquareState .round i 0 0 (i*i) s) 2
        (markerSquareState f i 0 0 (i*i) s) := by
    have hstep' : MarkerStep n markerSquarePlan
        (markerSquareState .roundCheck i 0 0 (i*i+1) s)
        (markerSquareState f i 0 0 (i*i) s) := by
      apply marker_square_y_step (d := .right) h
      · omega
      · omega
      · omega
      · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
      · exact hs
    exact marker_timed_append (marker_timed_single hstep) (marker_timed_single hstep')
  by_cases heq : i*i=n
  · refine Or.inl ⟨heq,hback .success ?_⟩
    change (if markerStatusAt n (i*i+1) = .left then _ else _) = _
    rw [ite_eq_left ((marker_status_left n (i*i+1)).mpr (by omega))]
  · refine Or.inr ⟨by omega,hback .addOneConsume ?_⟩
    have hn : markerStatusAt n (i*i+1) ≠ .left := fun h => by
      have hh := (marker_status_left n (i*i+1)).mp h
      omega
    change (if markerStatusAt n (i*i+1) = .left then _ else _) = _
    rw [ite_eq_right hn]

/-- A successful odd-sum round computes the next square and increments
the base counter. The exact duration is 4*i+8 real unit steps. -/
theorem marker_square_round_continue {n i s : ℕ}
    (hi : 1≤i) (hnext : (i+1)*(i+1)≤n) (hs : s≤n+1) :
    MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) s) (4*i+8)
      (markerSquareState .round (i+1) 0 0 ((i+1)*(i+1)) s) := by
  have hnext' : i*i+2*i+1≤n := by
    rw [← square_succ_expand]
    exact hnext
  have hil := square_le_self hi
  have hin : i≤n := by omega
  have hsq : i*i<n := by omega
  rcases marker_square_round_probe hin hsq.le hs with ⟨heq,_⟩ | ⟨_,hprobe⟩
  · omega
  have hadd1 := marker_addBase_success markerSquare_addOne_spec
    (n := n) (m := i) (x := 0) (y := i*i) (s := s)
    hin (by omega) hs (by omega)
  have hadd2 := marker_addBase_success markerSquare_addTwo_spec
    (n := n) (m := i) (x := 0) (y := i*i+i) (s := s)
    hin (by omega) hs (by omega)
  have hsum : i*i+i+i=i*i+2*i := by omega
  rw [hsum] at hadd2
  have hstepY : MarkerStep n markerSquarePlan
      (markerSquareState .incrementY i 0 0 (i*i+2*i) s)
      (markerSquareState .incrementYCheck i 0 0 (i*i+2*i+1) s) := by
    apply marker_square_y_step (d := .left)
    · rfl
    · omega
    · omega
    · omega
    · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
    · exact hs
  have hstepM : MarkerStep n markerSquarePlan
      (markerSquareState .incrementYCheck i 0 0 (i*i+2*i+1) s)
      (markerSquareState .round (i+1) 0 0 (i*i+2*i+1) s) := by
    apply marker_square_m_step (d := .left)
    · have hn : markerStatusAt n (i*i+2*i+1) ≠ .left := fun h => by
        have hh := (marker_status_left n (i*i+2*i+1)).mp h
        omega
      change (if markerStatusAt n (i*i+2*i+1) = .left then _ else _) = _
      rw [ite_eq_right hn]
    · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
    · omega
    · omega
    · omega
    · exact hs
  have hpath := marker_timed_append
    (marker_timed_append (marker_timed_append (marker_timed_append hprobe hadd1) hadd2)
      (marker_timed_single hstepY)) (marker_timed_single hstepM)
  have htime : 2+(2*i+2)+(2*i+2)+1+1=4*i+8 := by omega
  rw [htime,← square_succ_expand i] at hpath
  exact hpath

/-- If the next square is too large, a round reaches a blocked
failure phase. Overflow in either addition is detected by the
supplier's sentinel branch; the remaining case reaches Left on Y. -/
theorem marker_square_round_fail {n i s : ℕ}
    (hi : 1≤i) (hsq : i*i<n) (hnext : n<(i+1)*(i+1))
    (hs : s≤n+1) :
    ∃ t z, MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) s) t z ∧ z.1=.failure := by
  have hil := square_le_self hi
  have hin : i≤n := by omega
  have hnext' : n<i*i+2*i+1 := by
    rw [← square_succ_expand]
    exact hnext
  rcases marker_square_round_probe hin hsq.le hs with ⟨heq,_⟩ | ⟨_,hprobe⟩
  · omega
  by_cases hover1 : n < i*i+i
  · have hadd := marker_addBase_overflow markerSquare_addOne_spec
      (n := n) (m := i) (x := 0) (y := i*i) (s := s)
      hin (by omega) hs hsq.le hover1
    exact ⟨_,_,marker_timed_append hprobe hadd,rfl⟩
  · have hfirst : i*i+i≤n := by omega
    have hadd1 := marker_addBase_success markerSquare_addOne_spec
      (n := n) (m := i) (x := 0) (y := i*i) (s := s)
      hin (by omega) hs hfirst
    by_cases hover2 : n < i*i+2*i
    · have hadd2 := marker_addBase_overflow markerSquare_addTwo_spec
        (n := n) (m := i) (x := 0) (y := i*i+i) (s := s)
        hin (by omega) hs hfirst (by omega)
      exact ⟨_,_,marker_timed_append (marker_timed_append hprobe hadd1) hadd2,rfl⟩
    · have heq : n=i*i+2*i := by omega
      have hadd2 := marker_addBase_success markerSquare_addTwo_spec
        (n := n) (m := i) (x := 0) (y := i*i+i) (s := s)
        hin (by omega) hs (by omega)
      have hsum : i*i+i+i=i*i+2*i := by omega
      rw [hsum] at hadd2
      have hstepY : MarkerStep n markerSquarePlan
          (markerSquareState .incrementY i 0 0 (i*i+2*i) s)
          (markerSquareState .incrementYCheck i 0 0 (i*i+2*i+1) s) := by
        apply marker_square_y_step (d := .left)
        · rfl
        · omega
        · omega
        · omega
        · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
        · exact hs
      have hstepF : MarkerStep n markerSquarePlan
          (markerSquareState .incrementYCheck i 0 0 (i*i+2*i+1) s)
          (markerSquareState .failure i 0 0 (i*i+2*i+1) s) := by
        apply marker_square_stay_step
        · change (if markerStatusAt n (i*i+2*i+1) = .left then _ else _) = _
          rw [ite_eq_left ((marker_status_left n _).mpr (by omega))]
        · omega
        · omega
        · omega
        · omega
        · exact hs
      exact ⟨_,_,marker_timed_append (marker_timed_append
        (marker_timed_append (marker_timed_append hprobe hadd1) hadd2)
        (marker_timed_single hstepY)) (marker_timed_single hstepF),rfl⟩

/-- The one-round dichotomy: success at the current square,
a successful next round, or a blocked failure before the next square. -/
theorem marker_square_round_cases {n i s : ℕ}
    (hi : 1≤i) (hin : i≤n) (hsq : i*i≤n) (hs : s≤n+1) :
    (i*i=n ∧ MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) s) 2
      (markerSquareState .success i 0 0 (i*i) s)) ∨
    ((i+1)*(i+1)≤n ∧ MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) s) (4*i+8)
      (markerSquareState .round (i+1) 0 0 ((i+1)*(i+1)) s)) ∨
    (n<(i+1)*(i+1) ∧ ∃ t z, MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) s) t z ∧ z.1=.failure) := by
  by_cases heq : i*i=n
  · rcases marker_square_round_probe hin hsq hs with
      ⟨_,hpath⟩ | ⟨hlt,_⟩
    · exact Or.inl ⟨heq,hpath⟩
    · omega
  · have hlt : i*i<n := by omega
    by_cases hnext : (i+1)*(i+1)≤n
    · exact Or.inr (Or.inl ⟨hnext,marker_square_round_continue hi hnext hs⟩)
    · have hlarge : n<(i+1)*(i+1) := by omega
      exact Or.inr (Or.inr ⟨hlarge,marker_square_round_fail hi hlt hlarge hs⟩)

/-- Between consecutive squares there is no other square. -/
theorem marker_square_no_root_of_gap {n i : ℕ}
    (_hi : 1≤i) (hsq : i*i<n) (hnext : n<(i+1)*(i+1)) :
    ¬ ∃ m, 2≤m ∧ n=m*m := by
  rintro ⟨m,hm,heq⟩
  by_cases hmi : m≤i
  · have hle : m*m≤i*i := Nat.mul_le_mul hmi hmi
    omega
  · have him : i+1≤m := by omega
    have hle : (i+1)*(i+1)≤m*m := Nat.mul_le_mul him him
    omega


end Agafonov.Holzer
