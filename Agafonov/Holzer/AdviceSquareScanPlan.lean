module
public import Agafonov.Holzer.MarkerSquareRoot
public import Mathlib.Tactic.DeriveFintype
@[expose] public section

/-! # A length-only square scanner
Holzer (2002), Theorem 26. The square-root phase is embedded verbatim.
The four active physical heads are M,T,X,A; the fifth never moves.
The read phase indexed by h is the stationary command execution. -/
namespace Agafonov.Holzer

/-- Finite control of the scanner (Holzer, Theorem 26). -/
inductive AdviceScanPhase (h : ℕ) where
  | root (e : MarkerSquarePhase)
  | copyConsume
  | copyRestore
  | read (i : Fin (h+1))
  | advance
  | check
  | done
  deriving DecidableEq, Fintype

/-- The read phase after j bits of the current block. -/
def adviceScanRead (h j : ℕ) (hj : j≤h) : AdviceScanPhase h :=
  .read ⟨j,Nat.lt_succ_of_le hj⟩

/-- All motion depends only on the markers and the finite phase.
A full block is executed even if its final read lands on Right. -/
def adviceScanPlan (h : ℕ) : MarkerPlan (AdviceScanPhase h) 5 :=
  fun e v =>
    match e with
    | .root e =>
        match markerSquareTable.rule e v with
        | some (f,m) => some (.root f,m)
        | none =>
            if e=.success then some (.copyConsume,markerStill false)
            else none
    | .copyConsume =>
        markerAddConsume true .copyConsume .copyRestore (.root .failure) v
    | .copyRestore =>
        markerAddRestore true .copyRestore (adviceScanRead h 0 (Nat.zero_le h)) (.root .failure) v
    | .read i =>
        if hi : i.val<h then
          if v 3=.right then some (.done,markerStill false)
          else some (.read ⟨i.val+1,by omega⟩,
            markerArrange false .stay .stay .stay .right .stay)
        else some (.advance,markerStill false)
    | .advance => some (.check,markerArrange false .stay .stay .right .stay .stay)
    | .check =>
        if v 2=.right then some (.copyConsume,markerStill false)
        else some (adviceScanRead h 0 (Nat.zero_le h),markerStill false)
    | .done => none

/-- Root failure and completed scan are the only terminal phases. -/
def adviceScanTerminal {h : ℕ} : AdviceScanPhase h → Bool
  | .root .failure => true
  | .done => true
  | _ => false

/-- A data overlay leaves the marker schedule unchanged. Only the
completed-scan phase can accept; root rejection never accepts. -/
def adviceScanTable (h : ℕ) {D : Type} (init : D)
    (update : AdviceScanPhase h → D → HolzerView Bool 5 → D)
    (accept : D → Bool) : MarkerPhaseTable (AdviceScanPhase h) D 5 where
  start := .root .precheck
  initData := init
  terminal := adviceScanTerminal
  plan := adviceScanPlan h
  update := update
  accept := fun e d => if e=.done then accept d else false

/-- The terminal gate does not change the schedule (Theorem 26). -/
theorem adviceScan_rule_eq (h : ℕ) {D : Type} (init : D)
    (update : AdviceScanPhase h → D → HolzerView Bool 5 → D) (accept : D → Bool) :
    (adviceScanTable h init update accept).rule=adviceScanPlan h := by
  funext e v
  cases e with
  | root e => cases e <;> rfl
  | _ => rfl

/-- Right distances in the physical order M,T,X,A,spare. -/
abbrev adviceScanState {h : ℕ} (e : AdviceScanPhase h) (m t x a s : ℕ) :
    MarkerState (AdviceScanPhase h) 5 :=
  markerCounterState e false m t x a s

/-- Embed an abstract root-finder state without moving a head. -/
def adviceScanEmbed (h : ℕ) (z : MarkerState MarkerSquarePhase 5) :
    MarkerState (AdviceScanPhase h) 5 := (.root z.1,z.2)

/-- Every step of the frozen square-root run is an actual scanner step.
In particular success is only changed after entry to its phase. -/
theorem adviceScan_root_lift (h n : ℕ) {x z : MarkerState MarkerSquarePhase 5} {t : ℕ}
    (hp : MarkerTimed (MarkerStep n markerSquareTable.rule) x t z) :
    MarkerTimed (MarkerStep n (adviceScanPlan h)) (adviceScanEmbed h x) t (adviceScanEmbed h z) := by
  induction t generalizing z with
  | zero =>
      change z=x at hp
      subst z
      rfl
  | succ t ih =>
      obtain ⟨u,hu,m,hm,hb⟩ := hp
      refine ⟨adviceScanEmbed h u,ih hu,m,?_,hb⟩
      change (match markerSquareTable.rule u.1 (fun i => markerStatusAt n (u.2 i)) with
        | some (f,l) => some (AdviceScanPhase.root f,l)
        | none => if u.1=.success then some (.copyConsume,markerStill false) else none) =
        some (.root z.1,m)
      rw [hm]

/-- The scanner starts at exactly the lifted real root start. -/
theorem adviceScan_start_eq (h n : ℕ) {D : Type} (init : D)
    (update : AdviceScanPhase h → D → HolzerView Bool 5 → D) (accept : D → Bool) :
    markerStart (adviceScanTable h init update accept) n =
      adviceScanEmbed h (markerStart markerSquareTable n) := rfl

/-- The indicated single scheduled transition (Holzer, Theorem 26). -/
theorem scan_root_success_step (h : ℕ) {n m : ℕ} (hm : m≤n) :
    MarkerStep n (adviceScanPlan h)
      (adviceScanState (.root .success) m 0 0 n n)
      (adviceScanState .copyConsume m 0 0 n n) := by
  apply marker_counter_stay
  · rfl
  · omega
  · omega
  · omega
  · omega
  · omega

/-- Copy the stored root into the physical X register and restore M,T.
The role swap uses the existing AddBase proof without moving A.
There are exactly 2m+2 real steps, including both phase changes. -/
theorem adviceScan_copy_path (h : ℕ) {n m a : ℕ} (hm : m≤n) (ha : a≤n+1) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState .copyConsume m 0 0 a n) (2*m+2)
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 m a n) := by
  have hs : MarkerAddSpec (adviceScanPlan h) true .copyConsume .copyRestore
      (adviceScanRead h 0 (Nat.zero_le h)) (.root .failure) := by
    constructor <;> intro v <;> rfl
  have hp := marker_addBase_success hs (n := n) (m := m)
    (x := a) (y := 0) (s := n) hm ha (by omega) (by omega : 0+m≤n)
  change MarkerTimed (MarkerStep n (adviceScanPlan h))
    (adviceScanState .copyConsume m 0 0 a n) (2*m+2)
    (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 (0+m) a n) at hp
  rw [Nat.zero_add] at hp
  exact hp

/-- The indicated single scheduled transition (Holzer, Theorem 26). -/
theorem scan_read_step {h n m x a j : ℕ}
    (hj : j<h) (hm : m≤n) (hx : x≤n) (ha : 0<a) (han : a≤n) :
    MarkerStep n (adviceScanPlan h)
      (adviceScanState (adviceScanRead h j hj.le) m 0 x a n)
      (adviceScanState (adviceScanRead h (j+1) (by omega)) m 0 x (a-1) n) := by
  apply marker_counter_step (b := false) (dm := .stay) (dt := .stay)
    (dx := .stay) (dy := .right)
  · have hr : markerStatusAt n a ≠ .right :=
      fun he => (Nat.ne_of_gt ha) ((marker_status_right n a).mp he)
    change (if hi : j<h then (if markerStatusAt n a=.right then _ else _) else _) = _
    rw [dite_eq_left hj,ite_eq_right hr]
    simp [adviceScanRead]
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
  · omega

/-- The exact read prefix: after k reads A has moved k cells, X has
not moved, and the phase counts j+k bits. No letter value is tested. -/
theorem adviceScan_read_path {h n m x a j k : ℕ}
    (hj : j+k≤h) (hk : k≤a) (hm : m≤n) (hx : x≤n) (ha : a≤n) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState (adviceScanRead h j (by omega)) m 0 x a n) k
      (adviceScanState (adviceScanRead h (j+k) hj) m 0 x (a-k) n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hp := ih (by omega) (by omega)
      have hs := scan_read_step (h := h) (n := n) (m := m) (x := x)
        (a := a-k) (j := j+k) (by omega) hm hx (by omega) (by omega)
      have he : a-k-1=a-(k+1) := by omega
      rw [he] at hs
      exact ⟨_,hp,hs⟩

/-- The indicated single scheduled transition (Holzer, Theorem 26). -/
theorem scan_execute_step (h : ℕ) {n m x a : ℕ}
    (hm : m≤n) (hx : x≤n) (ha : a≤n) :
    MarkerStep n (adviceScanPlan h)
      (adviceScanState (adviceScanRead h h le_rfl) m 0 x a n)
      (adviceScanState .advance m 0 x a n) := by
  apply marker_counter_stay
  · change (if hi : h<h then _ else _) = _
    rw [dite_eq_right (Nat.lt_irrefl h)]
  · omega
  · omega
  · omega
  · omega
  · omega

/-- The indicated single scheduled transition (Holzer, Theorem 26). -/
theorem scan_advance_step (h : ℕ) {n m x a : ℕ}
    (hm : m≤n) (hx : x≤n) (hpos : 0<x) (ha : a≤n) :
    MarkerStep n (adviceScanPlan h)
      (adviceScanState .advance m 0 x a n)
      (adviceScanState .check m 0 (x-1) a n) := by
  apply marker_counter_step (b := false) (dm := .stay) (dt := .stay)
    (dx := .right) (dy := .stay)
  · rfl
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · omega

/-- Cyclic right-distance update after a complete command. -/
def adviceScanNext (m x : ℕ) : ℕ := if x=1 then m else x-1

/-- Duration of a complete command, including the optional row reset. -/
def adviceScanCost (h m x : ℕ) : ℕ := h+3+(if x=1 then 2*m+2 else 0)

/-- The next cyclic distance is ordinary for every ordinary input distance. -/
theorem adviceScan_next_bound {m x : ℕ} (hx : 0<x) (hxm : x≤m) :
    0<adviceScanNext m x ∧ adviceScanNext m x≤m := by
  unfold adviceScanNext
  split <;> omega

/-- The indicated single scheduled transition (Holzer, Theorem 26). -/
theorem scan_check_wrap (h : ℕ) {n m a : ℕ} (hm : m≤n) (ha : a≤n) :
    MarkerStep n (adviceScanPlan h)
      (adviceScanState .check m 0 0 a n)
      (adviceScanState .copyConsume m 0 0 a n) := by
  apply marker_counter_stay
  · have hx0 := (marker_status_right n 0).mpr rfl
    simp [adviceScanPlan, markerCounterView, markerArrange, markerVec, hx0]
  · omega
  · omega
  · omega
  · omega
  · omega

/-- The indicated single scheduled transition (Holzer, Theorem 26). -/
theorem scan_check_nowrap (h : ℕ) {n m x a : ℕ}
    (hm : m≤n) (hx : x≤n) (hp : 0<x) (ha : a≤n) :
    MarkerStep n (adviceScanPlan h)
      (adviceScanState .check m 0 x a n)
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x a n) := by
  apply marker_counter_stay
  · change (if markerStatusAt n x=.right then _ else _) = _
    rw [ite_eq_right (fun he => (Nat.ne_of_gt hp) ((marker_status_right n x).mp he))]
  · omega
  · omega
  · omega
  · omega
  · omega

/-- A complete block first performs one stationary execution with
X at the original data cell, then advances X, then checks for commit.
The wrap case executes the full copy routine even at end of input. -/
theorem adviceScan_command_tail (h : ℕ) {n m x a : ℕ}
    (hm : m≤n) (hx : 0<x) (hxm : x≤m) (ha : a≤n) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState (adviceScanRead h h le_rfl) m 0 x a n)
      (3+(if x=1 then 2*m+2 else 0))
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 (adviceScanNext m x) a n) := by
  have he := scan_execute_step h hm (by omega : x≤n) ha
  have hv := scan_advance_step h hm (by omega : x≤n) hx ha
  have hp := marker_timed_append (marker_timed_single he) (marker_timed_single hv)
  by_cases hwrap : x=1
  · subst x
    have hc := scan_check_wrap h hm ha
    have hcopy := adviceScan_copy_path h hm (by omega : a≤n+1)
    rw [ite_eq_left rfl,adviceScanNext,ite_eq_left rfl]
    have hp3 : MarkerTimed (MarkerStep n (adviceScanPlan h))
        (adviceScanState (adviceScanRead h h le_rfl) m 0 1 a n) 3
        (adviceScanState .copyConsume m 0 0 a n) := by
      simpa using marker_timed_append hp (marker_timed_single hc)
    exact marker_timed_append hp3 hcopy
  · have hc := scan_check_nowrap h hm (by omega : x-1≤n) (by omega : 0<x-1) ha
    rw [ite_eq_right hwrap,adviceScanNext,ite_eq_right hwrap]
    have hp3 : MarkerTimed (MarkerStep n (adviceScanPlan h))
        (adviceScanState (adviceScanRead h h le_rfl) m 0 x a n) 3
        (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 (x-1) a n) := by
      simpa using marker_timed_append hp (marker_timed_single hc)
    exact hp3

/-- One complete command consumes exactly h ordinary bits and one data
column, with an exact marker-only duration (Holzer, Theorem 26). -/
theorem adviceScan_command_path {h n m x a : ℕ}
    (hm : m≤n) (hx : 0<x) (hxm : x≤m) (ha : a≤n) (hb : h≤a) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x a n)
      (adviceScanCost h m x)
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 (adviceScanNext m x) (a-h) n) := by
  have hp0 := adviceScan_read_path (h := h) (n := n) (m := m)
    (x := x) (a := a) (j := 0) (k := h) (by omega) hb hm (by omega) ha
  have hp : MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x a n) h
      (adviceScanState (adviceScanRead h h le_rfl) m 0 x (a-h) n) := by
    simpa only [Nat.zero_add] using hp0
  have htail := adviceScan_command_tail h (n := n) (m := m) (x := x) (a := a-h)
    hm hx hxm (by omega)
  have hpath := marker_timed_append hp htail
  change MarkerTimed (MarkerStep n (adviceScanPlan h)) _
    (h+(3+(if x=1 then 2*m+2 else 0))) _ at hpath
  unfold adviceScanCost
  rw [Nat.add_assoc]
  exact hpath

/-- Exact duration of b successive complete commands, starting at X=x. -/
def adviceScanTicks (h m : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | b+1,x => adviceScanCost h m x+adviceScanTicks h m b (adviceScanNext m x)

/-- The X distance after b successive complete commands. -/
def adviceScanAfter (m : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | b+1,x => adviceScanAfter m b (adviceScanNext m x)

/-- All complete-command boundaries have an ordinary data coordinate. -/
theorem adviceScan_after_bound {m x : ℕ} (b : ℕ) (hx : 0<x) (hm : x≤m) :
    0<adviceScanAfter m b x ∧ adviceScanAfter m b x≤m := by
  induction b generalizing x with
  | zero => exact ⟨hx,hm⟩
  | succ b ih =>
      obtain ⟨hp,hl⟩ := adviceScan_next_bound hx hm
      exact ih hp hl

/-- The exact positions and time at every complete-command boundary.
The proof consumes one complete command and applies induction to the
remaining number, not to a possibly data-dependent stopping time. -/
theorem adviceScan_prefix {h n m x a : ℕ} (b : ℕ)
    (hm : m≤n) (hx : 0<x) (hxm : x≤m) (ha : a≤n) (hb : b*h≤a) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x a n)
      (adviceScanTicks h m b x)
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0
        (adviceScanAfter m b x) (a-b*h) n) := by
  induction b generalizing x a with
  | zero =>
      change adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x (a-0*h) n =
        adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x a n
      rw [Nat.zero_mul,Nat.sub_zero]
  | succ b ih =>
      have hb' : b*h+h≤a := by rw [Nat.succ_mul] at hb; exact hb
      have hp := adviceScan_command_path (h := h) (n := n) (m := m) (x := x) (a := a) hm hx hxm ha (by omega)
      obtain ⟨hxp,hxl⟩ := adviceScan_next_bound hx hxm
      have htail := ih (x := adviceScanNext m x) (a := a-h) hxp hxl (by omega : a-h≤n) (by omega : b*h≤a-h)
      have hpath := marker_timed_append hp htail
      have he : a-h-b*h=a-(b+1)*h := by rw [Nat.succ_mul]; omega
      rw [he] at hpath
      exact hpath

/-- The indicated single scheduled transition (Holzer, Theorem 26). -/
theorem scan_stop_step {h n m x j : ℕ}
    (hj : j<h) (hm : m≤n) (hx : x≤n) :
    MarkerStep n (adviceScanPlan h)
      (adviceScanState (adviceScanRead h j hj.le) m 0 x 0 n)
      (adviceScanState .done m 0 x 0 n) := by
  apply marker_counter_stay
  · change (if hi : j<h then (if markerStatusAt n 0=.right then _ else _) else _) = _
    rw [dite_eq_left hj,ite_eq_left ((marker_status_right n 0).mpr rfl)]
  · omega
  · omega
  · omega
  · omega
  · omega

/-- A final incomplete block is discarded, including the case of zero
remaining bits. No command or commit is performed on this suffix. -/
theorem adviceScan_tail {h n m x a : ℕ}
    (hm : m≤n) (hx : x≤n) (ha : a≤n) (hr : a<h) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x a n)
      (a+1) (adviceScanState .done m 0 x 0 n) := by
  have hp0 := adviceScan_read_path (h := h) (n := n) (m := m)
    (x := x) (a := a) (j := 0) (k := a) (by omega) le_rfl hm hx ha
  have hp : MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 x a n) a
      (adviceScanState (adviceScanRead h a (Nat.le_of_lt hr)) m 0 x 0 n) := by
    simpa only [Nat.zero_add,Nat.sub_self] using hp0
  exact marker_timed_append hp (marker_timed_single (scan_stop_step hr hm hx))

/-- Root success followed by the first suffix setup, starting at the
real initial state. A was already at physical cell one. -/
theorem adviceScan_ready (h : ℕ) {n m : ℕ}
    (hm : 2≤m) (hn : n=m*m) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanEmbed h (markerStart markerSquareTable n))
      (6*n+6*m+1+(2*m+2))
      (adviceScanState (adviceScanRead h 0 (Nat.zero_le h)) m 0 m n n) := by
  have hml : m≤n := by
    have hh := Nat.mul_le_mul_left m (show 1≤m by omega)
    rw [Nat.mul_one,← hn] at hh
    exact hh
  have hp := adviceScan_root_lift h n (marker_square_success_run hm hn)
  rw [← hn] at hp
  have hs := scan_root_success_step h hml
  have hc := adviceScan_copy_path h hml (by omega : n≤n+1)
  exact marker_timed_append (marker_timed_append hp (marker_timed_single hs)) hc

/-- On a square, the complete scan has an explicit duration. The
recurrence counts every reset, including a reset after the last block. -/
def adviceScanTotalTime (h n m : ℕ) : ℕ :=
  6*n+6*m+1+(2*m+2)+adviceScanTicks h m (n/h) m+(n%h+1)

/-- The terminal endpoint for every square of side at least two.
The phase is data independent and A is at Right (Theorem 26). -/
theorem adviceScan_square_run {h n m : ℕ} (hh : 0<h) (hm : 2≤m) (hn : n=m*m) :
    MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanEmbed h (markerStart markerSquareTable n)) (adviceScanTotalTime h n m)
      (adviceScanState .done m 0 (adviceScanAfter m (n/h) m) 0 n) := by
  have hml : m≤n := by
    have hb := Nat.mul_le_mul_left m (show 1≤m by omega)
    rw [Nat.mul_one,← hn] at hb
    exact hb
  have hdiv := Nat.div_mul_le_self n h
  have hrem := Nat.mod_lt n hh
  have hsum : n/h*h+n%h=n := by
    rw [Nat.mul_comm (n/h) h]
    exact Nat.div_add_mod n h
  have hp := adviceScan_ready h hm hn
  have hs := adviceScan_prefix (h := h) (n := n) (m := m) (x := m) (a := n)
    (n/h) hml (by omega) le_rfl le_rfl hdiv
  have he : n-n/h*h=n%h := by omega
  rw [he] at hs
  have hx := (adviceScan_after_bound (n/h) (show 0<m by omega) (le_rfl : m≤m)).2
  have ht := adviceScan_tail (h := h) (n := n) (m := m)
    (x := adviceScanAfter m (n/h) m) (a := n%h)
    hml (hx.trans hml) (by omega) hrem
  exact marker_timed_append (marker_timed_append hp hs) ht

/-- On a nonsquare (including zero and one), the lifted root failure
is a terminal scanner failure without entering the command loop. -/
theorem adviceScan_nonsquare_run (h n : ℕ)
    (hn : ¬ ∃ m : ℕ, 2≤m ∧ n=m*m) :
    ∃ T z, MarkerTimed (MarkerStep n (adviceScanPlan h))
      (adviceScanEmbed h (markerStart markerSquareTable n)) T z ∧
      z.1=.root .failure := by
  obtain ⟨T,z,hp,ht,hiff,_⟩ := marker_square_terminal_run n
  have hf : z.1=.failure := by
    have he : z.1=.success ∨ z.1=.failure := of_decide_eq_true ht
    exact he.resolve_left (fun hs => hn (hiff.mp hs))
  exact ⟨T,adviceScanEmbed h z,adviceScan_root_lift h n hp,congrArg AdviceScanPhase.root hf⟩

/-- A terminal trace for every length, for any finite data overlay.
The data update is not used to establish termination (Theorem 26). -/
theorem adviceScan_terminal_run {h : ℕ} (hh : 0<h) {D : Type} (init : D)
    (update : AdviceScanPhase h → D → HolzerView Bool 5 → D) (accept : D → Bool) (n : ℕ) :
    ∃ T z, MarkerTimed (MarkerStep n (adviceScanTable h init update accept).rule)
      (markerStart (adviceScanTable h init update accept) n) T z ∧
      (adviceScanTable h init update accept).terminal z.1=true := by
  rw [adviceScan_rule_eq,adviceScan_start_eq]
  by_cases hs : ∃ m : ℕ, 2≤m ∧ n=m*m
  · obtain ⟨m,hm,hn⟩ := hs
    exact ⟨_,_,adviceScan_square_run hh hm hn,rfl⟩
  · obtain ⟨T,z,hp,hz⟩ := adviceScan_nonsquare_run h n hs
    refine ⟨T,z,hp,?_⟩
    change adviceScanTerminal z.1=true
    rw [hz]
    rfl

/-- Every finite data overlay of the scanner is globally deterministic
and satisfies both trajectory properties (Holzer, Theorem 26). -/
theorem adviceScan_machine_holds {h : ℕ} (hh : 0<h) {D : Type} [Fintype D] (init : D)
    (update : AdviceScanPhase h → D → HolzerView Bool 5 → D) (accept : D → Bool) :
    HolzerDeterministic (adviceScanTable h init update accept).machine.instruction ∧
    HolzerU (HolzerUniformExecution (adviceScanTable h init update accept).machine) ∧
    HolzerF (HolzerUniformExecution (adviceScanTable h init update accept).machine) :=
  marker_phase_holds _ (adviceScan_terminal_run hh init update accept)

end Agafonov.Holzer

