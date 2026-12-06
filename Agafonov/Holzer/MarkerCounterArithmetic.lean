module
public import Agafonov.Holzer.MarkerPhaseTables
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Timed single-head arithmetic

Holzer (2002), Theorem 26; Petersen (1998), Lemma 1.
The usable right distances are 0 through N. Distance N+1 is
the overflow sentinel, not a usable arithmetic value.
-/

namespace Agafonov.Holzer

/-- At distance zero, and only there, the right marker is observed. -/
theorem marker_status_right (n d : ℕ) :
    markerStatusAt n d = .right ↔ d = 0 := by
  by_cases h : d = 0
  · simp [markerStatusAt,h]
  · by_cases h' : d = n+1 <;> simp [markerStatusAt,h,h']

/-- The left marker detects the sentinel exactly, including N=0. -/
theorem marker_status_left (n d : ℕ) :
    markerStatusAt n d = .left ↔ d = n+1 := by
  by_cases h : d = 0
  · simp [markerStatusAt,h]
  · by_cases h' : d = n+1 <;> simp [markerStatusAt,h,h']

/-- Five physical heads, in order M,T,X,Y,spare, with a finite
role-swap bit for the two product counters. The fifth never moves
during the arithmetic fragments (Petersen, Lemma 1). -/
def markerVec {α : Type} (m t x y s : α) (i : Fin 5) : α :=
  if i = 0 then m else if i = 1 then t else
  if i = 2 then x else if i = 3 then y else s

def markerArrange {α : Type} (swap : Bool) (m t x y s : α) : Fin 5 → α :=
  if swap then markerVec m t y x s else markerVec m t x y s

def markerX (swap : Bool) : Fin 5 := if swap then 3 else 2
def markerY (swap : Bool) : Fin 5 := if swap then 2 else 3

def markerCounterState {E : Type} (e : E) (swap : Bool)
    (m t x y s : ℕ) : MarkerState E 5 :=
  (e,markerArrange swap m t x y s)

def markerCounterView (n : ℕ) (swap : Bool) (m t x y s : ℕ) :
    MarkerView 5 :=
  fun i => markerStatusAt n (markerArrange swap m t x y s i)

def markerStill (swap : Bool) : BpMotion 5 :=
  markerArrange swap .stay .stay .stay .stay .stay

@[simp] theorem marker_obs_m (n : ℕ) (b : Bool) (m t x y s : ℕ) :
    markerCounterView n b m t x y s 0 = markerStatusAt n m := by
  cases b <;> rfl

@[simp] theorem marker_obs_t (n : ℕ) (b : Bool) (m t x y s : ℕ) :
    markerCounterView n b m t x y s 1 = markerStatusAt n t := by
  cases b <;> rfl

@[simp] theorem marker_obs_x (n : ℕ) (b : Bool) (m t x y s : ℕ) :
    markerCounterView n b m t x y s (markerX b) = markerStatusAt n x := by
  cases b <;> rfl

@[simp] theorem marker_obs_y (n : ℕ) (b : Bool) (m t x y s : ℕ) :
    markerCounterView n b m t x y s (markerY b) = markerStatusAt n y := by
  cases b <;> rfl

/-- Exchanging roles does not move a physical head. -/
theorem marker_counter_swap {E : Type} (e : E) (b : Bool)
    (m t x y s : ℕ) :
    markerCounterState e (!b) m t y x s = markerCounterState e b m t x y s := by
  cases b <;> rfl

/-- A guarded simultaneous counter update lifts to an exact unit step.
The hypotheses are the five signed-coordinate equations, in role order;
only the four active registers may change (Petersen, Lemma 1). -/
theorem marker_counter_step {E : Type} {n : ℕ} {P : MarkerPlan E 5}
    {e f : E} {b : Bool} {m t x y s m' t' x' y' : ℕ}
    {dm dt dx dy : HolzerDir}
    (h : P e (markerCounterView n b m t x y s) =
      some (f,markerArrange b dm dt dx dy .stay))
    (hm : m' ≤ n+1 ∧ (m' : ℤ) + HolzerOffset dm = (m : ℤ))
    (ht : t' ≤ n+1 ∧ (t' : ℤ) + HolzerOffset dt = (t : ℤ))
    (hx : x' ≤ n+1 ∧ (x' : ℤ) + HolzerOffset dx = (x : ℤ))
    (hy : y' ≤ n+1 ∧ (y' : ℤ) + HolzerOffset dy = (y : ℤ))
    (hs : s ≤ n+1) :
    MarkerStep n P (markerCounterState e b m t x y s)
      (markerCounterState f b m' t' x' y' s) := by
  refine ⟨markerArrange b dm dt dx dy .stay,h,?_⟩
  have hsp : s ≤ n+1 ∧ (s : ℤ) + HolzerOffset .stay = (s : ℤ) :=
    ⟨hs,by simp [HolzerOffset]⟩
  cases b <;> intro i <;> fin_cases i <;>
    first | exact hm | exact ht | exact hx | exact hy | exact hsp

/-- A phase change without physical motion counts as one real step. -/
theorem marker_counter_stay {E : Type} {n : ℕ} {P : MarkerPlan E 5}
    {e f : E} {b : Bool} {m t x y s : ℕ}
    (h : P e (markerCounterView n b m t x y s) = some (f,markerStill b))
    (hm : m ≤ n+1) (ht : t ≤ n+1) (hx : x ≤ n+1) (hy : y ≤ n+1)
    (hs : s ≤ n+1) :
    MarkerStep n P (markerCounterState e b m t x y s)
      (markerCounterState f b m t x y s) :=
  marker_counter_step h ⟨hm,by simp [HolzerOffset]⟩
    ⟨ht,by simp [HolzerOffset]⟩ ⟨hx,by simp [HolzerOffset]⟩
    ⟨hy,by simp [HolzerOffset]⟩ hs

/-- Consume one unit of M, accumulating a copy in T and a sum in Y.
The sentinel check precedes the zero check, so an overflow on the
last increment is still reported (Petersen, Lemma 1). -/
def markerAddConsume {E : Type} (b : Bool) (consume restore overflow : E)
    (v : MarkerView 5) : Option (E × BpMotion 5) :=
  if v (markerY b) = .left then some (overflow,markerStill b)
  else if v 0 = .right then some (restore,markerStill b)
  else if v 1 = .left then some (overflow,markerStill b)
  else some (consume,markerArrange b .right .left .stay .left .stay)

/-- Restore M by consuming T. An invalid outward move is never emitted. -/
def markerAddRestore {E : Type} (b : Bool) (restore done overflow : E)
    (v : MarkerView 5) : Option (E × BpMotion 5) :=
  if v 1 = .right then some (done,markerStill b)
  else if v 0 = .left then some (overflow,markerStill b)
  else some (restore,markerArrange b .left .right .stay .stay .stay)

/-- A local interface for AddBase that can be instantiated inside
any larger finite phase table; the continuations are finite labels. -/
def MarkerAddSpec {E : Type} (P : MarkerPlan E 5) (b : Bool)
    (consume restore done overflow : E) : Prop :=
  (∀ v, P consume v = markerAddConsume b consume restore overflow v) ∧
  (∀ v, P restore v = markerAddRestore b restore done overflow v)

private theorem marker_add_consume_path {E : Type} {P : MarkerPlan E 5}
    {b : Bool} {c r d f : E} (h : MarkerAddSpec P b c r d f)
    {n m x y s : ℕ} (hm : m ≤ n) (hx : x ≤ n+1) (hs : s ≤ n+1)
    (j : ℕ) (hj : j ≤ m) (hyj : y+j ≤ n+1) :
    MarkerTimed (MarkerStep n P) (markerCounterState c b m 0 x y s) j
      (markerCounterState c b (m-j) j x (y+j) s) := by
  induction j with
  | zero => simp [MarkerTimed]
  | succ j ih =>
      have hp := ih (by omega) (by omega)
      refine ⟨_,hp,?_⟩
      apply marker_counter_step (dm := .right) (dt := .left)
        (dx := .stay) (dy := .left)
      · rw [h.1]
        have hy : markerStatusAt n (y+j) ≠ .left :=
          fun he => by have hh := (marker_status_left n (y+j)).mp he; omega
        have hmr : markerStatusAt n (m-j) ≠ .right :=
          fun he => by have hh := (marker_status_right n (m-j)).mp he; omega
        have ht : markerStatusAt n j ≠ .left :=
          fun he => by have hh := (marker_status_left n j).mp he; omega
        simp [markerAddConsume,hy,hmr,ht]
      · constructor <;> (try simp only [HolzerOffset]) <;> omega
      · constructor <;> (try simp only [HolzerOffset]) <;> omega
      · exact ⟨hx,by simp [HolzerOffset]⟩
      · constructor <;> (try simp only [HolzerOffset]) <;> omega
      · exact hs

private theorem marker_add_restore_path {E : Type} {P : MarkerPlan E 5}
    {b : Bool} {c r d f : E} (h : MarkerAddSpec P b c r d f)
    {n m x y s : ℕ} (hm : m ≤ n) (hx : x ≤ n+1) (hy : y ≤ n+1)
    (hs : s ≤ n+1) (j : ℕ) (hj : j ≤ m) :
    MarkerTimed (MarkerStep n P) (markerCounterState r b 0 m x y s) j
      (markerCounterState r b j (m-j) x y s) := by
  induction j with
  | zero => simp [MarkerTimed]
  | succ j ih =>
      have hp := ih (by omega)
      refine ⟨_,hp,?_⟩
      apply marker_counter_step (dm := .left) (dt := .right)
        (dx := .stay) (dy := .stay)
      · rw [h.2]
        have ht : markerStatusAt n (m-j) ≠ .right :=
          fun he => by have hh := (marker_status_right n (m-j)).mp he; omega
        have hml : markerStatusAt n j ≠ .left :=
          fun he => by have hh := (marker_status_left n j).mp he; omega
        simp [markerAddRestore,ht,hml]
      · constructor <;> (try simp only [HolzerOffset]) <;> omega
      · constructor <;> (try simp only [HolzerOffset]) <;> omega
      · exact ⟨hx,by simp [HolzerOffset]⟩
      · exact ⟨hy,by simp [HolzerOffset]⟩
      · exact hs

/-- Exact AddBase success contract. Entry (m,0,x,y), exit
(m,0,x,y+m); the spare stays fixed. There are m consuming steps,
one phase change, m restoring steps and one return step. -/
theorem marker_addBase_success {E : Type} {P : MarkerPlan E 5}
    {b : Bool} {c r d f : E} (h : MarkerAddSpec P b c r d f)
    {n m x y s : ℕ} (hm : m ≤ n) (hx : x ≤ n+1) (hs : s ≤ n+1)
    (hy : y+m ≤ n) :
    MarkerTimed (MarkerStep n P) (markerCounterState c b m 0 x y s) (2*m+2)
      (markerCounterState d b m 0 x (y+m) s) := by
  have hc : MarkerTimed (MarkerStep n P) (markerCounterState c b m 0 x y s) m
      (markerCounterState c b 0 m x (y+m) s) := by
    have hp := marker_add_consume_path h hm hx hs m (Nat.le_refl m)
      (by omega : y+m ≤ n+1)
    rw [Nat.sub_self] at hp
    exact hp
  have hcr : MarkerStep n P (markerCounterState c b 0 m x (y+m) s)
      (markerCounterState r b 0 m x (y+m) s) := by
    apply marker_counter_stay
    · rw [h.1]
      have hn : markerStatusAt n (y+m) ≠ .left :=
        fun he => by have hh := (marker_status_left n (y+m)).mp he; omega
      simp [markerAddConsume,hn,marker_status_right]
    · omega
    · omega
    · exact hx
    · omega
    · exact hs
  have hr : MarkerTimed (MarkerStep n P) (markerCounterState r b 0 m x (y+m) s) m
      (markerCounterState r b m 0 x (y+m) s) := by
    have hp := marker_add_restore_path h hm hx (by omega : y+m ≤ n+1) hs m (Nat.le_refl m)
    rw [Nat.sub_self] at hp
    exact hp
  have hrd : MarkerStep n P (markerCounterState r b m 0 x (y+m) s)
      (markerCounterState d b m 0 x (y+m) s) := by
    apply marker_counter_stay
    · rw [h.2]
      simp [markerAddRestore,marker_status_right]
    · omega
    · omega
    · exact hx
    · omega
    · exact hs
  have hp := marker_timed_append
    (marker_timed_append (marker_timed_append hc (marker_timed_single hcr)) hr)
    (marker_timed_single hrd)
  have he : m+1+m+1 = 2*m+2 := by omega
  rw [he] at hp
  exact hp

/-- Exact AddBase overflow contract. The first sentinel is reached
after j=N+1-y increments. The next step returns overflow without
restoring M; the endpoint retains the partially consumed base. -/
theorem marker_addBase_overflow {E : Type} {P : MarkerPlan E 5}
    {b : Bool} {c r d f : E} (h : MarkerAddSpec P b c r d f)
    {n m x y s : ℕ} (hm : m ≤ n) (hx : x ≤ n+1) (hs : s ≤ n+1)
    (hy : y ≤ n) (hover : n < y+m) :
    MarkerTimed (MarkerStep n P) (markerCounterState c b m 0 x y s) (n+1-y+1)
      (markerCounterState f b (m-(n+1-y)) (n+1-y) x (n+1) s) := by
  let j := n+1-y
  have hj : j ≤ m := by dsimp [j]; omega
  have he : y+j = n+1 := by dsimp [j]; omega
  have hp := marker_add_consume_path h hm hx hs j hj (by omega : y+j ≤ n+1)
  rw [he] at hp
  have hf : MarkerStep n P (markerCounterState c b (m-j) j x (n+1) s)
      (markerCounterState f b (m-j) j x (n+1) s) := by
    apply marker_counter_stay
    · rw [h.1]
      simp [markerAddConsume,marker_status_left]
    · omega
    · omega
    · exact hx
    · omega
    · exact hs
  exact marker_timed_append hp (marker_timed_single hf)

/-- The outer multiplication loop consumes X one unit at a time.
Its zero branch returns in one stationary step. -/
def markerMulRule {E : Type} (b : Bool) (consume done : E)
    (v : MarkerView 5) : Option (E × BpMotion 5) :=
  if v (markerX b) = .right then some (done,markerStill b)
  else some (consume,markerArrange b .stay .stay .right .stay .stay)

def MarkerMulSpec {E : Type} (P : MarkerPlan E 5) (b : Bool)
    (loop consume restore done overflow : E) : Prop :=
  (∀ v, P loop v = markerMulRule b consume done v) ∧
    MarkerAddSpec P b consume restore loop overflow

private theorem marker_mul_enter {E : Type} {P : MarkerPlan E 5}
    {b : Bool} {l c r d f : E} (h : MarkerMulSpec P b l c r d f)
    {n m x y s : ℕ} (hm : m ≤ n) (hx : x+1 ≤ n+1) (hy : y ≤ n)
    (hs : s ≤ n+1) :
    MarkerStep n P (markerCounterState l b m 0 (x+1) y s)
      (markerCounterState c b m 0 x y s) := by
  apply marker_counter_step (dm := .stay) (dt := .stay)
    (dx := .right) (dy := .stay)
  · rw [h.1]
    have hn : markerStatusAt n (x+1) ≠ .right :=
      fun he => by have hh := (marker_status_right n (x+1)).mp he; omega
    simp [markerMulRule,hn]
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · constructor <;> (try simp only [HolzerOffset]) <;> omega
  · exact ⟨by omega,by simp [HolzerOffset]⟩
  · exact hs

/-- Multiply-accumulate without overflow. The invariant at outer
boundary a is (M,T,X,Y)=(m,0,x-a,y+a*m).
The exact success duration is x*(2*m+3)+1. -/
theorem marker_multiply_success {E : Type} {P : MarkerPlan E 5}
    {b : Bool} {l c r d f : E} (h : MarkerMulSpec P b l c r d f)
    {n m s : ℕ} (hm : m ≤ n) (hs : s ≤ n+1)
    (x y : ℕ) (hx : x ≤ n+1) (hy : y+x*m ≤ n) :
    MarkerTimed (MarkerStep n P) (markerCounterState l b m 0 x y s)
      (x*(2*m+3)+1) (markerCounterState d b m 0 0 (y+x*m) s) := by
  induction x generalizing y with
  | zero =>
      have hz : y ≤ n := by simpa using hy
      have hp : MarkerStep n P (markerCounterState l b m 0 0 y s)
          (markerCounterState d b m 0 0 y s) := by
        apply marker_counter_stay
        · rw [h.1]
          simp [markerMulRule,marker_status_right]
        · omega
        · omega
        · omega
        · omega
        · exact hs
      simpa using marker_timed_single hp
  | succ x ih =>
      have hb : y+m+x*m ≤ n := by rw [Nat.succ_mul] at hy; omega
      have henter := marker_mul_enter h hm hx (by omega : y ≤ n) hs
      have hadd := marker_addBase_success h.2 hm (by omega : x ≤ n+1) hs
        (by omega : y+m ≤ n)
      have hrec := ih (y+m) (by omega) hb
      have hp := marker_timed_append
        (marker_timed_append (marker_timed_single henter) hadd) hrec
      have ht : 1+(2*m+2)+(x*(2*m+3)+1) = (x+1)*(2*m+3)+1 := by ring
      have hy' : y+m+x*m = y+(x+1)*m := by ring
      rw [ht,hy'] at hp
      exact hp

/-- Multiplication overflow. After a complete additions and b'
increments of the next addition, Y reaches exactly N+1. The remaining
operand and partially consumed base are specified, as is the time.
No restoration is asserted on this branch (Petersen, Lemma 1). -/
theorem marker_multiply_overflow {E : Type} {P : MarkerPlan E 5}
    {b : Bool} {l c r d f : E} (h : MarkerMulSpec P b l c r d f)
    {n m s : ℕ} (hm : m ≤ n) (hs : s ≤ n+1)
    (x y : ℕ) (hx : x ≤ n+1) (hy : y ≤ n) (hover : n < y+x*m) :
    ∃ a j : ℕ, a < x ∧ 0 < j ∧ j ≤ m ∧ y+a*m+j = n+1 ∧
      MarkerTimed (MarkerStep n P) (markerCounterState l b m 0 x y s)
        (a*(2*m+3)+j+2)
        (markerCounterState f b (m-j) j (x-a-1) (n+1) s) := by
  induction x generalizing y with
  | zero => simp at hover; omega
  | succ x ih =>
      have henter := marker_mul_enter h hm hx hy hs
      by_cases hsmall : y+m ≤ n
      · have hrest : n < y+m+x*m := by rw [Nat.succ_mul] at hover; omega
        have hadd := marker_addBase_success h.2 hm (by omega : x ≤ n+1) hs hsmall
        obtain ⟨a,j,ha,hj,hjm,he,hp⟩ := ih (y+m) (by omega) hsmall hrest
        refine ⟨a+1,j,by omega,hj,hjm,?_,?_⟩
        · calc
            y+(a+1)*m+j = y+m+a*m+j := by ring
            _ = n+1 := he
        · have hpath := marker_timed_append
            (marker_timed_append (marker_timed_single henter) hadd) hp
          have ht : 1+(2*m+2)+(a*(2*m+3)+j+2) =
              (a+1)*(2*m+3)+j+2 := by ring
          have hxx : x+1-(a+1)-1 = x-a-1 := by omega
          rw [ht] at hpath
          rw [hxx]
          exact hpath
      · let j := n+1-y
        have hj : 0 < j := by dsimp [j]; omega
        have hjm : j ≤ m := by dsimp [j]; omega
        have he : y+j = n+1 := by dsimp [j]; omega
        have hp := marker_addBase_overflow h.2 hm (by omega : x ≤ n+1) hs hy
          (by omega : n < y+m)
        refine ⟨0,j,by omega,hj,hjm,?_,?_⟩
        · simp only [Nat.zero_mul,Nat.add_zero]
          exact he
        · have hpath := marker_timed_append (marker_timed_single henter) hp
          change MarkerTimed (MarkerStep n P) (markerCounterState l b m 0 (x+1) y s)
            (1+(j+1)) (markerCounterState f b (m-j) j x (n+1) s) at hpath
          have ht : 0*(2*m+3)+j+2 = 1+(j+1) := by omega
          have hxx : x+1-0-1 = x := by omega
          rw [ht,hxx]
          exact hpath


end Agafonov.Holzer
