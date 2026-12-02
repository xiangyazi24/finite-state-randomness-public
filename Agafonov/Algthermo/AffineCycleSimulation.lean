import Agafonov.Algthermo.AffineCycleBuffers
import Mathlib.Logic.Function.Basic

/-!
# Exact finite cycle simulation and fair macro multipliers

The microstep register contains the already consumed leader letters.
For each fixed slower code, backward summation over the leader word
therefore uses the pre-read betting table. The resulting macro table
is total on every finite boundary state and every macro letter.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

noncomputable section

/-- The leader register stores just the letters preceding a phase. -/
def affineCycleRegister {A : Type*} {L : ℕ}
    (w : Fin L → A) (blank : A) (u : ℕ) : Fin L → A :=
  fun j => if j.val < u then w j else blank

/-- Writing the current leader letter advances its register by one phase. -/
theorem affineCycleRegister_update {A : Type*} {L : ℕ}
    (w : Fin L → A) (blank : A) (u : Fin L) :
    Function.update (affineCycleRegister w blank u.val) u (w u) =
      affineCycleRegister w blank (u.val+1) := by
  funext j
  by_cases hj : j = u
  · subst j
    simp [affineCycleRegister]
  · rw [Function.update_of_ne hj]
    change (if j.val < u.val then w j else blank) =
      (if j.val < u.val+1 then w j else blank)
    have hne : j.val ≠ u.val := fun E => hj (Fin.ext E)
    have hlt : j.val < u.val+1 ↔ j.val < u.val := by omega
    by_cases h : j.val < u.val
    · have hnext : j.val < u.val+1 := hlt.mpr h
      rw [if_pos h, if_pos hnext]
    · have hnext : ¬ j.val < u.val+1 := fun H => h (hlt.mp H)
      rw [if_neg h, if_neg hnext]

/-- Sequential finite execution in the order of a leader word. -/
def affineCycleRun {b : ℕ} {Q Side : Type*}
    (advance : Q → Side → Fin b → Q) :
    (n : ℕ) → Q → (Fin n → Side) → (Fin n → Fin b) → Q
  | 0, state, _, _ => state
  | n+1, state, side, word =>
      affineCycleRun advance n (advance state (side 0) (word 0))
        (fun j => side j.succ) (fun j => word j.succ)

/-- A finite trace determines both its last state and its capital
product, including the case of zero initial or intermediate capital. -/
theorem affineCycleRun_factor_trace {b : ℕ} {Q Side : Type*}
    (advance : Q → Side → Fin b → Q) (factor : Q → Fin b → ℚ) :
    ∀ (n : ℕ) (st : ℕ → Q) (side : ℕ → Side)
      (word : ℕ → Fin b) (cap : ℕ → ℝ),
      (∀ j < n, st (j+1) = advance (st j) (side j) (word j)) →
      (∀ j < n, cap (j+1) = cap j * (factor (st j) (word j) : ℝ)) →
      affineCycleRun advance n (st 0)
        (fun j => side j.val) (fun j => word j.val) = st n ∧
      cap n = cap 0 * (cycleFactor advance factor n (st 0)
        (fun j => side j.val) (fun j => word j.val) : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro st side word cap _ _
      constructor
      · rfl
      · change cap 0 = cap 0 * ((1 : ℚ) : ℝ)
        simp
  | succ n ih =>
      intro st side word cap hs hc
      have H := ih (fun j => st (j+1)) (fun j => side (j+1))
        (fun j => word (j+1)) (fun j => cap (j+1))
        (fun j hj => hs (j+1) (by omega))
        (fun j hj => hc (j+1) (by omega))
      have hfirst : st 1 = advance (st 0) (side 0) (word 0) :=
        hs 0 (Nat.zero_lt_succ n)
      have hfirstCap : cap 1 = cap 0 * (factor (st 0) (word 0) : ℝ) :=
        hc 0 (Nat.zero_lt_succ n)
      have htailState :
          affineCycleRun advance n (st 1)
            (fun j => side (j.val+1)) (fun j => word (j.val+1)) =
              st (n+1) := H.1
      have htailCapital :
          cap (n+1) = cap 1 *
            (cycleFactor advance factor n (st 1)
              (fun j => side (j.val+1)) (fun j => word (j.val+1)) : ℝ) :=
        H.2
      constructor
      · change affineCycleRun advance n
          (advance (st 0) (side 0) (word 0))
          (fun j => side (j.val+1)) (fun j => word (j.val+1)) =
            st (n+1)
        rw [← hfirst]
        exact htailState
      · change cap (n+1) = cap 0 *
          ((factor (st 0) (word 0) * cycleFactor advance factor n
            (advance (st 0) (side 0) (word 0))
            (fun j => side (j.val+1)) (fun j => word (j.val+1)) : ℚ) : ℝ)
        rw [← hfirst, Rat.cast_mul, htailCapital, hfirstCap]
        ring

/-- The simulated microstate contains the betting state and the register. -/
abbrev AffineCycleMicroState (b q L : ℕ) :=
  Fin q × (Fin L → Fin b)

/-- A microstep side input supplies the phase and a total observation
map from the leader register and the current letter. -/
abbrev AffineCycleMicroInput (b k L : ℕ) :=
  Fin L × ((Fin L → Fin b) → Fin b → Fin k → Fin b)

/-- The microstep transition preserves the original betting transition. -/
def affineCycleAdvance {b t q k L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (state : AffineCycleMicroState b q L)
    (side : AffineCycleMicroInput b k L) (a : Fin b) :
    AffineCycleMicroState b q L :=
  (G.nextBet state.1 (side.2 state.2 a) a,
    Function.update state.2 side.1 a)

/-- The current multiplier depends only on the pre-read betting state. -/
def affineCycleRationalFactor {b t q k L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (state : AffineCycleMicroState b q L) (a : Fin b) : ℚ :=
  (b : ℚ) * G.bet state.1 a

/-- Fix the side code and the old histories for all phases of a cycle. -/
def affineCycleSymbols {b k m L : ℕ}
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (M : AffineCycleMemory b S) (z : AffineCycleSideCode b S)
    (u : Fin L) : AffineCycleMicroInput b k L :=
  (u, fun seen a => affineCycleRead S blank M z u seen a)

/-- A macro letter contains its distinct slower words and leader word. -/
abbrev AffineCycleLetter {k m L : ℕ} (b : ℕ)
    (S : AffineCycleSchedule k m L) :=
  AffineCycleSideCode b S × (Fin L → Fin b)

/-- All macro-boundary states form a finite product of finite memories. -/
abbrev AffineCycleBoundary {k m L : ℕ} (b q : ℕ)
    (S : AffineCycleSchedule k m L) :=
  Fin q × AffineCycleMemory b S

/-- The boundary transition of the total finite macro table. -/
def affineCycleTableNext {b t q k m L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (state : AffineCycleBoundary b q S) (z : AffineCycleLetter b S) :
    AffineCycleBoundary b q S :=
  ((affineCycleRun (affineCycleAdvance G) L
      (state.1,fun _ => blank) (affineCycleSymbols S blank state.2 z.1) z.2).1,
    affineCycleMemoryNext S blank state.2 z.1 z.2)

/-- The rational multiplier for one complete macro step. -/
def affineCycleTableFactor {b t q k m L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (state : AffineCycleBoundary b q S) (z : AffineCycleLetter b S) : ℚ :=
  cycleFactor (affineCycleAdvance G) (affineCycleRationalFactor G)
    L (state.1,fun _ => blank) (affineCycleSymbols S blank state.2 z.1) z.2

/-- Every macro multiplier is nonnegative, on all boundary states. -/
theorem affineCycleTableFactor_nonneg {b t q k m L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (state : AffineCycleBoundary b q S) (z : AffineCycleLetter b S) :
    0 ≤ affineCycleTableFactor G S blank state z := by
  exact cycleFactor_nonneg (affineCycleAdvance G)
    (affineCycleRationalFactor G) (fun st a => rationalFactor_nonneg G st.1 a)
    L (state.1,fun _ => blank) (affineCycleSymbols S blank state.2 z.1) z.2

/-- Backward summation gives exact macro fairness for every boundary
state, even one not reachable on any real tape. -/
theorem affineCycleTableFactor_sum {b t q k m L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (state : AffineCycleBoundary b q S) :
    (∑ z : AffineCycleLetter b S, affineCycleTableFactor G S blank state z) =
      (Fintype.card (AffineCycleLetter b S) : ℚ) := by
  classical
  exact cycleFactor_encoded_sum (affineCycleAdvance G)
    (affineCycleRationalFactor G) (fun st => rationalFactor_fair G st.1)
    L (state.1,fun _ => blank) (affineCycleSymbols S blank state.2)

/-- The actual macro letter at a cycle boundary. -/
def affineCycleLetterAt {b k m L : ℕ} (S : AffineCycleSchedule k m L)
    (x : ℕ → Fin b) (v : ℕ) : AffineCycleLetter b S :=
  (affineCycleSideWord S x v,affineCycleLeaderWord x m L v)

/-- The actual boundary memory and betting state. -/
def affineCycleBoundaryAt {b t q k m L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (S : AffineCycleSchedule k m L) (x : ℕ → Fin b) (v : ℕ) :
    AffineCycleBoundary b q S :=
  (G.betState x (m+v*L),affineCycleMemoryAt S x v)

/-- Exact realization of a complete physical cycle by the total macro
table. Both the next boundary state and the normalized capital agree.
The position hypothesis is supplied by the autonomous clock. -/
theorem affineCycleTable_realization {b t q k m L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (S : AffineCycleSchedule k m L) (hL : 0 < L) (blank : Fin b)
    (x : ℕ → Fin b)
    (hpos : ∀ (v : ℕ) (u : Fin L) (i : Fin k),
      G.position (m+v*L+u.val) i = v*S.stride i+S.offset u i)
    (v : ℕ) :
    affineCycleTableNext G S blank (affineCycleBoundaryAt G S x v)
      (affineCycleLetterAt S x v) = affineCycleBoundaryAt G S x (v+1) ∧
    G.normalizedCapital x (m+(v+1)*L) =
      G.normalizedCapital x (m+v*L) *
        (affineCycleTableFactor G S blank (affineCycleBoundaryAt G S x v)
          (affineCycleLetterAt S x v) : ℝ) := by
  let N := m+v*L
  let W := affineCycleLeaderWord x m L v
  let M := affineCycleMemoryAt S x v
  let z := affineCycleSideWord S x v
  let st : ℕ → AffineCycleMicroState b q L := fun n =>
    (G.betState x (N+n),affineCycleRegister W blank n)
  let input : ℕ → AffineCycleMicroInput b k L := fun n =>
    if hn : n < L then affineCycleSymbols S blank M z ⟨n,hn⟩
    else affineCycleSymbols S blank M z ⟨0,hL⟩
  let word : ℕ → Fin b := fun n => x (N+n)
  let cap : ℕ → ℝ := fun n => G.normalizedCapital x (N+n)
  have hstep (n : ℕ) (hn : n < L) :
      st (n+1) = affineCycleAdvance G (st n) (input n) (word n) := by
    let u : Fin L := ⟨n,hn⟩
    have hi : input n = affineCycleSymbols S blank M z u := dif_pos hn
    have ha : word n = W u := by
      change x (m+v*L+n) = x (v*L+m+n)
      exact congrArg x (by omega)
    have hseen (j : Fin L) (hj : j.val < u.val) :
        affineCycleRegister W blank n j = affineCycleLeaderWord x m L v j := by
      exact if_pos hj
    have hobs :
        affineCycleRead S blank M z u (affineCycleRegister W blank n) (W u) =
          (fun i => x (G.position (N+n) i)) := by
      funext i
      calc
        _ = x (v*S.stride i+S.offset u i) :=
          affineCycleRead_tape S blank x v u
            (affineCycleRegister W blank n) hseen i
        _ = _ := congrArg x (hpos v u i).symm
    rw [hi,ha]
    apply Prod.ext
    · change G.betState x (N+(n+1)) =
        G.nextBet (G.betState x (N+n))
          (affineCycleRead S blank M z u (affineCycleRegister W blank n) (W u))
          (W u)
      calc
        G.betState x (N+(n+1)) =
            G.nextBet (G.betState x (N+n))
              (fun i => x (G.position (N+n) i)) (word n) := rfl
        _ = G.nextBet (G.betState x (N+n))
              (affineCycleRead S blank M z u (affineCycleRegister W blank n) (W u))
              (W u) := by rw [hobs, ← ha]
    · exact (affineCycleRegister_update W blank u).symm
  have hcap (n : ℕ) (_hn : n < L) :
      cap (n+1) = cap n * (affineCycleRationalFactor G (st n) (word n) : ℝ) := by
    change G.normalizedCapital x (N+n) *
        G.factor (G.betState x (N+n)) (x (N+n)) =
      G.normalizedCapital x (N+n) *
        (((b : ℚ)*G.bet (G.betState x (N+n)) (x (N+n)) : ℚ) : ℝ)
    rw [MultiheadGambler.factor,Fintype.card_fin,Rat.cast_mul,Rat.cast_natCast]
  have H := affineCycleRun_factor_trace (affineCycleAdvance G)
    (affineCycleRationalFactor G) L st input word cap hstep hcap
  have hinput : (fun j : Fin L => input j.val) =
      affineCycleSymbols S blank M z := by
    funext j
    exact dif_pos j.isLt
  have hword : (fun j : Fin L => word j.val) = W := by
    funext j
    change x (m+v*L+j.val) = x (v*L+m+j.val)
    exact congrArg x (by omega)
  have hstart : st 0 = (G.betState x N,fun _ => blank) := by
    apply Prod.ext
    · rfl
    · funext j
      change (if j.val < 0 then W j else blank) = blank
      exact if_neg (Nat.not_lt_zero _)
  rw [hinput,hword,hstart] at H
  have htime : m+(v+1)*L = N+L := by
    dsimp [N]
    rw [Nat.succ_mul,Nat.add_assoc]
  constructor
  · apply Prod.ext
    · change (affineCycleRun (affineCycleAdvance G) L
          (G.betState x N,fun _ => blank)
          (affineCycleSymbols S blank M z) W).1 =
        G.betState x (m+(v+1)*L)
      rw [htime]
      exact congrArg Prod.fst H.1
    · exact affineCycleMemoryNext_tape S blank x v
  · rw [htime]
    exact H.2

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.affineCycleRegister_update
#print axioms Agafonov.Algthermo.affineCycleRun_factor_trace
#print axioms Agafonov.Algthermo.affineCycleTableFactor_nonneg
#print axioms Agafonov.Algthermo.affineCycleTableFactor_sum
#print axioms Agafonov.Algthermo.affineCycleTable_realization
