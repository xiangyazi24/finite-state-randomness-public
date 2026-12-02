import Agafonov.MultiheadLanguage.ChecksK
import Agafonov.MultiheadLanguage.Oblivious
import Agafonov.MultiheadLanguage.Theorem8Schedule
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# The oblivious finite control for the cell-equation recognizer

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. The state is a finite schedule control paired with
a sticky failure bit. The projected control and all head movements
depend only on the phase counters and endmarker pattern.
-/

namespace Agafonov.MultiheadLanguage

inductive Theorem8Control (K : ℕ) where
  | preface (started : Bool) (residue : Fin (2 * theorem8Period K))
  | compare (phase : Fin (K - 3)) (micro : Fin (theorem8Period K))
  | finalCompare
  | done
  deriving DecidableEq

def theorem8ControlSumEquiv (K : ℕ) :
    Theorem8Control K ≃
      (Bool × Fin (2 * theorem8Period K)) ⊕
        ((Fin (K - 3) × Fin (theorem8Period K)) ⊕ (Unit ⊕ Unit)) where
  toFun
    | .preface started residue => Sum.inl (started, residue)
    | .compare phase micro => Sum.inr (Sum.inl (phase, micro))
    | .finalCompare => Sum.inr (Sum.inr (Sum.inl ()))
    | .done => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (started, residue) => .preface started residue
    | Sum.inr (Sum.inl (phase, micro)) => .compare phase micro
    | Sum.inr (Sum.inr (Sum.inl _)) => .finalCompare
    | Sum.inr (Sum.inr (Sum.inr _)) => .done
  left_inv := by
    intro c
    cases c <;> rfl
  right_inv := by
    intro c
    cases c with
    | inl p =>
        cases p
        rfl
    | inr p =>
        cases p with
        | inl p =>
            cases p
            rfl
        | inr p =>
            cases p with
            | inl u =>
                cases u
                rfl
            | inr u =>
                cases u
                rfl

instance theorem8ControlFinite (K : ℕ) : Finite (Theorem8Control K) :=
  Finite.of_equiv _ (theorem8ControlSumEquiv K).symm

noncomputable instance theorem8ControlFintype (K : ℕ) :
    Fintype (Theorem8Control K) :=
  Fintype.ofFinite _

noncomputable def theorem8ControlCount (K : ℕ) : ℕ :=
  Fintype.card (Theorem8Control K)

noncomputable def theorem8ControlEquiv (K : ℕ) :
    Theorem8Control K ≃ Fin (theorem8ControlCount K) :=
  Fintype.equivFin (Theorem8Control K)

noncomputable def theorem8StateCount (K : ℕ) : ℕ :=
  Fintype.card (Theorem8Control K × Bool)

noncomputable def theorem8StateEquiv (K : ℕ) :
    (Theorem8Control K × Bool) ≃ Fin (theorem8StateCount K) :=
  Fintype.equivFin (Theorem8Control K × Bool)

def theorem8ResidueNext (K : ℕ)
    (r : Fin (2 * theorem8Period K)) : Fin (2 * theorem8Period K) :=
  ⟨(r.val + 1) % (2 * theorem8Period K), Nat.mod_lt _ (by
    have hp : 0 < theorem8Period K := by
      unfold theorem8Period
      omega
    omega)⟩

def theorem8MicroZero (K : ℕ) : Fin (theorem8Period K) :=
  ⟨0, by
    unfold theorem8Period
    omega⟩

def theorem8ZeroMoves (K : ℕ) : Fin K → Bool := fun _ => false

def theorem8GuardMoves {K : ℕ} (ends raw : Fin K → Bool) : Fin K → Bool :=
  fun i => raw i && !ends i

def theorem8PrefaceRawMoves (K : ℕ) (hK : 3 ≤ K)
    (r : Fin (2 * theorem8Period K)) : Fin K → Bool :=
  fun h =>
    if h = theorem8ClockHead K hK then true
    else if h = theorem8InitialCandidateHead K hK then
      decide (r.val % theorem8Period K = theorem8Period K - 1)
    else if h = theorem8InitialControlHead K hK then
      decide (r.val % theorem8Period K < 2 * midCount K + 1)
    else if h.val < K - 3 then
      decide (r.val % theorem8Period K <
        1 + (h.val + 1) * h.val / 2)
    else false

def theorem8CompareRawMoves (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (micro : Fin (theorem8Period K)) :
    Fin K → Bool :=
  fun h =>
    if h = theorem8PhaseCandidateHead K hK p then true
    else if micro.val + 1 = theorem8PhaseSpeed K p then
      if h = theorem8PhaseControlHead K hK p then true
      else if h.val < K - 3 then decide (p.val ≤ h.val)
      else false
    else false

def theorem8RawMoves (K : ℕ) (hK : 3 ≤ K) :
    Theorem8Control K → (Fin K → Bool) → (Fin K → Bool)
  | .preface _ r, ends =>
      if ends (theorem8ClockHead K hK) then theorem8ZeroMoves K
      else theorem8PrefaceRawMoves K hK r
  | .compare p micro, ends =>
      if ends (theorem8PhaseControlHead K hK p) then theorem8ZeroMoves K
      else if micro.val < theorem8PhaseSpeed K p then
        theorem8CompareRawMoves K hK p micro
      else theorem8ZeroMoves K
  | .finalCompare, ends =>
      if ends (theorem8LastControlHead K hK) then theorem8ZeroMoves K
      else fun h =>
        decide (h = theorem8LastControlHead K hK ∨
          h = theorem8LastCandidateHead K hK)
  | .done, _ => theorem8ZeroMoves K

def theorem8Moves (K : ℕ) (hK : 3 ≤ K)
    (c : Theorem8Control K) (ends : Fin K → Bool) : Fin K → Bool :=
  theorem8GuardMoves ends (theorem8RawMoves K hK c ends)

def theorem8ReadTrack {K : ℕ} (a : Option (SigmaK K)) (i : ℕ) : Fin 3 :=
  match a with
  | none => 2
  | some c => track c i

def theorem8Mismatch {K : ℕ} (v : View (SigmaK K) K)
    (left right : Fin K) (leftTrack rightTrack : ℕ) : Bool :=
  decide (theorem8ReadTrack (v.letters left) leftTrack ≠
    theorem8ReadTrack (v.letters right) rightTrack)

def theorem8OrdinaryMismatch (K : ℕ) (hK : 3 ≤ K)
    (p : Fin (K - 3)) (v : View (SigmaK K) K) : Bool :=
  decide (∃ i : Fin (K - 3), p.val ≤ i.val ∧
    theorem8Mismatch v (theorem8OrdinaryHead K hK i)
      (theorem8PhaseControlHead K hK p)
      (p.val + 2 + (i.val + 1) * i.val / 2)
      (p.val + 2 + (i.val + 1) * i.val / 2) = true)

def theorem8NextControl (K : ℕ) (hK : 3 ≤ K) :
    Theorem8Control K → (Fin K → Bool) → Theorem8Control K
  | .preface started residue, ends =>
      if ends (theorem8ClockHead K hK) then
        if started && decide (residue.val = 0) then
          if hp : 0 < K - 3 then .compare ⟨0, hp⟩ (theorem8MicroZero K)
          else .finalCompare
        else .done
      else .preface true (theorem8ResidueNext K residue)
  | .compare p micro, ends =>
      if ends (theorem8PhaseControlHead K hK p) then
        if hp : p.val + 1 < K - 3 then
          .compare ⟨p.val + 1, hp⟩ (theorem8MicroZero K)
        else .finalCompare
      else if micro.val < theorem8PhaseSpeed K p then
        if hm : micro.val + 1 < theorem8PhaseSpeed K p then
          .compare p ⟨micro.val + 1, by
            exact Nat.lt_of_lt_of_le hm (theorem8_phase_speed_le_period K p)⟩
        else .compare p (theorem8MicroZero K)
      else .done
  | .finalCompare, ends =>
      if ends (theorem8LastControlHead K hK) then .done else .finalCompare
  | .done, _ => .done

def theorem8NextFailure (K : ℕ) (hK : 3 ≤ K)
    (c : Theorem8Control K) (bad : Bool) (v : View (SigmaK K) K)
    (ends : Fin K → Bool) : Bool :=
  match c with
  | .preface started residue =>
      if ends (theorem8ClockHead K hK) then
        if started && decide (residue.val = 0) then bad else true
      else
        bad || theorem8Mismatch v (theorem8ClockHead K hK)
          (theorem8InitialCandidateHead K hK) 0 1
  | .compare p micro =>
      if ends (theorem8PhaseControlHead K hK p) then bad
      else if micro.val < theorem8PhaseSpeed K p then
        bad ||
          theorem8Mismatch v (theorem8PhaseCandidateHead K hK p)
            (theorem8PhaseControlHead K hK p)
            (midCount K + p.val + 2) (midCount K + p.val + 2) ||
          (if micro.val + 1 = theorem8PhaseSpeed K p then
            theorem8OrdinaryMismatch K hK p v else false)
      else true
  | .finalCompare =>
      if ends (theorem8LastControlHead K hK) then bad
      else bad || theorem8Mismatch v (theorem8LastCandidateHead K hK)
        (theorem8LastControlHead K hK) (midCount K + 1) (midCount K + 1)
  | .done => bad

noncomputable def theorem8Action (K : ℕ) (hK : 3 ≤ K)
    (s : Fin (theorem8StateCount K)) (v : View (SigmaK K) K) :
    Action (theorem8StateCount K) K :=
  let old := (theorem8StateEquiv K).symm s
  let ends := endPattern v
  (theorem8StateEquiv K
    (theorem8NextControl K hK old.1 ends,
      theorem8NextFailure K hK old.1 old.2 v ends),
    theorem8Moves K hK old.1 ends)

/-- The finite-state recognizer. Its control schedule never reads a
track symbol; the symbols only update the sticky failure bit. -/
noncomputable def checksMachine (K : ℕ) (hK : 3 ≤ K) :
    Machine (SigmaK K) K (theorem8StateCount K) where
  start := theorem8StateEquiv K
    (.preface false ⟨0, by
      have hp : 0 < 2 * theorem8Period K := by
        have hc : 0 < theorem8Period K := by
          unfold theorem8Period
          omega
        omega
      omega⟩, false)
  halt := fun s =>
    match (theorem8StateEquiv K).symm s with
    | (.done, bad) => some (!bad)
    | _ => none
  delta := fun s v => {theorem8Action K hK s v}

noncomputable def theorem8ControlProjection (K : ℕ)
    (s : Fin (theorem8StateCount K)) : Fin (theorem8ControlCount K) :=
  theorem8ControlEquiv K ((theorem8StateEquiv K).symm s).1

noncomputable def theorem8LastProjection (K : ℕ)
    (c : Fin (theorem8ControlCount K)) : Bool :=
  match (theorem8ControlEquiv K).symm c with
  | .done => true
  | _ => false

noncomputable def theorem8NextProjection (K : ℕ) (hK : 3 ≤ K)
    (c : Fin (theorem8ControlCount K)) (ends : Fin K → Bool) :
    Fin (theorem8ControlCount K) :=
  theorem8ControlEquiv K
    (theorem8NextControl K hK ((theorem8ControlEquiv K).symm c) ends)

noncomputable def theorem8MoveProjection (K : ℕ) (hK : 3 ≤ K)
    (c : Fin (theorem8ControlCount K)) (ends : Fin K → Bool) : Fin K → Bool :=
  theorem8Moves K hK ((theorem8ControlEquiv K).symm c) ends

/-- The transition table has exactly one action in every view. -/
theorem checksMachine_deterministic (K : ℕ) (hK : 3 ≤ K) :
    Deterministic (checksMachine K hK) := by
  intro s v a b ha hb
  change a ∈ ({theorem8Action K hK s v} :
    Finset (Action (theorem8StateCount K) K)) at ha
  change b ∈ ({theorem8Action K hK s v} :
    Finset (Action (theorem8StateCount K) K)) at hb
  exact (Finset.mem_singleton.mp ha).trans
    (Finset.mem_singleton.mp hb).symm

theorem theorem8Moves_safe (K : ℕ) (hK : 3 ≤ K)
    (c : Theorem8Control K) (ends : Fin K → Bool) (i : Fin K)
    (hm : theorem8Moves K hK c ends i = true) : ends i = false := by
  cases he : ends i with
  | false => rfl
  | true => simp [theorem8Moves, theorem8GuardMoves, he] at hm

/-- The machine is oblivious: its projected phase, counters, and
moving heads depend only on the phase counters and endmarker pattern. -/
theorem checksMachine_oblivious (K : ℕ) (hK : 3 ≤ K) :
    Oblivious (checksMachine K hK) := by
  refine ⟨theorem8ControlCount K, theorem8ControlProjection K,
    theorem8LastProjection K, theorem8NextProjection K hK,
    theorem8MoveProjection K hK, ?_, ?_, ?_, ?_⟩
  · intro s
    cases hp : (theorem8StateEquiv K).symm s with
    | mk c bad =>
      cases c <;>
        simp [checksMachine, theorem8ControlProjection,
          theorem8LastProjection, hp]
  · intro s v a _hhalt ha
    have ha' : a = theorem8Action K hK s v := by
      exact Finset.mem_singleton.mp (by
        simpa [checksMachine] using ha)
    subst a
    constructor
    · simp [theorem8Action, theorem8ControlProjection,
        theorem8NextProjection]
    · simp [theorem8Action, theorem8MoveProjection,
        theorem8ControlProjection]
  · intro s v _hhalt
    simp [checksMachine]
  · intro s v i _hhalt hm
    have hm' :
        theorem8Moves K hK ((theorem8StateEquiv K).symm s).1
          (endPattern v) i = true := by
      simpa [theorem8MoveProjection, theorem8ControlProjection] using hm
    exact theorem8Moves_safe K hK _ _ _ hm'

/-- The construction has the deterministic and oblivious structural
properties required by the upper-bound argument. -/
theorem checksMachine_structure (K : ℕ) (hK : 3 ≤ K) :
    Deterministic (checksMachine K hK) ∧ Oblivious (checksMachine K hK) :=
  ⟨checksMachine_deterministic K hK, checksMachine_oblivious K hK⟩

#print axioms checksMachine_deterministic
#print axioms checksMachine_oblivious
#print axioms checksMachine_structure

end Agafonov.MultiheadLanguage
