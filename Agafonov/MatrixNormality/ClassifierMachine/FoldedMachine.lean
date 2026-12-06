module
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedTape
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Sequential scans of folded work tapes

A source step is performed by a finite sequence of scans, alternating with
returns to the origin. No numerical head position is stored in the finite
control. The recorder stores only a fixed finite summary of the emitted
word; such a summary suffices for bounded-length Boolean classifier results.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM Cfg)
open scoped Classical

/-- A finite recorder of a write-only output stream. -/
structure OutputRecorder (R : Type) where
  empty : R
  append : R → Bool → R

/-- Lift the recorder to whole emitted words. -/
def OutputRecorder.record {R : Type} (r : OutputRecorder R) (w : List Bool) : R :=
  w.foldl r.append r.empty

/-- A single optional emission updates the recorder. -/
def OutputRecorder.emit {R : Type} (r : OutputRecorder R) (z : R)
    (b : Option Bool) : R := b.elim z (r.append z)

/-- Recording a completed action agrees with appending its optional emission. -/
theorem record_append_emit {R : Type} (r : OutputRecorder R) (w : List Bool)
    (b : Option Bool) :
    r.record (w ++ b.toList) = r.emit (r.record w) b := by
  cases b <;> simp [OutputRecorder.record, OutputRecorder.emit, List.foldl_append]

/-- The read tuple is gradually populated by visiting all virtual heads.
Scan indices range over one more than the number of virtual tapes; the last
index signals completion. -/
inductive FoldedPhase (k : ℕ) (Q R : Type)
  | boot
  | ready (q : Option Q) (out : R)
  | seekRead (q : Q) (out : R) (i : Fin (k + 1)) (reads : Fin k → Option Bool)
  | homeRead (q : Q) (out : R) (i : Fin (k + 1)) (reads : Fin k → Option Bool)
  | seekWrite (q : Q) (out : R) (i : Fin (k + 1)) (reads : Fin k → Option Bool)
  | place (q : Q) (out : R) (i : Fin k) (reads : Fin k → Option Bool) (neg : Bool)
  | homeWrite (q : Q) (out : R) (i : Fin (k + 1)) (reads : Fin k → Option Bool)

noncomputable instance (k : ℕ) (Q R : Type) [Fintype Q] [Fintype R] :
    Fintype (FoldedPhase k Q R) := by
  classical
  let ready := (Finset.univ : Finset (Option Q × R)).image
    (fun p => FoldedPhase.ready (k := k) p.1 p.2)
  let scan := (Finset.univ : Finset (Q × R × Fin (k + 1) × (Fin k → Option Bool)))
  let seekRead := scan.image (fun p => FoldedPhase.seekRead p.1 p.2.1 p.2.2.1 p.2.2.2)
  let homeRead := scan.image (fun p => FoldedPhase.homeRead p.1 p.2.1 p.2.2.1 p.2.2.2)
  let seekWrite := scan.image (fun p => FoldedPhase.seekWrite p.1 p.2.1 p.2.2.1 p.2.2.2)
  let place := (Finset.univ : Finset (Q × R × Fin k × (Fin k → Option Bool) × Bool)).image
    (fun p => FoldedPhase.place p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  let homeWrite := scan.image (fun p => FoldedPhase.homeWrite p.1 p.2.1 p.2.2.1 p.2.2.2)
  refine ⟨{.boot} ∪ (ready ∪ (seekRead ∪ (homeRead ∪ (seekWrite ∪ (place ∪ homeWrite))))), ?_⟩
  intro q
  simp only [ready, seekRead, homeRead, seekWrite, place, homeWrite, scan,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  cases q with
  | boot => exact Or.inl rfl
  | ready q out => exact Or.inr (Or.inl ⟨(q, out), rfl⟩)
  | seekRead q out i reads => exact Or.inr (Or.inr (Or.inl ⟨(q, out, i, reads), rfl⟩))
  | homeRead q out i reads =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(q, out, i, reads), rfl⟩)))
  | seekWrite q out i reads =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(q, out, i, reads), rfl⟩))))
  | place q out i reads neg =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(q, out, i, reads, neg), rfl⟩)))))
  | homeWrite q out i reads =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(q, out, i, reads), rfl⟩)))))

abbrev FoldedAction (k : ℕ) (Q R : Type) :=
  Holzer.Logspace.Action (FoldedRow k) (FoldedPhase k Q R)

/-- Advancing a virtual scan without moving the input head. -/
def foldedAction {k : ℕ} {Q R : Type} (q : FoldedPhase k Q R)
    (b : FoldedRow k) (m : Move) : FoldedAction k Q R :=
  ⟨q, b, .stay, m⟩

/-- The deterministic physical transition, expressed as an optional action.
The only halting phase is the boundary corresponding to a halted source.
At this boundary the output recorder supplies the final result. -/
noncomputable def foldedTransition {k : ℕ} {Q R : Type}
    (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R)
    (q : FoldedPhase k Q R) (inp : InputSymbol) (b : FoldedRow k) :
    Option (FoldedAction k Q R) :=
  match q with
  | .boot =>
    -- The source position is initially one; the target starts at zero.
    some ⟨.ready (some tm.q₀) rec.empty, FoldedRow.initial k, .right, .stay⟩
  | .ready none _ => none
  | .ready (some s) out =>
    some (foldedAction (.seekRead s out 0 (fun _ => none)) b .stay)
  | .seekRead s out i reads =>
    if hi : i.val < k then
      let j : Fin k := ⟨i.val, hi⟩
      match b.marker j with
      | none => some (foldedAction (.seekRead s out i reads) b .right)
      | some neg =>
        let reads' := Function.update reads j (b.symbol j neg)
        some (foldedAction (.homeRead s out i reads') b .stay)
    else some (foldedAction (.seekWrite s out 0 reads) b .stay)
  | .homeRead s out i reads =>
    if b.origin then
      some (foldedAction (.seekRead s out (i + 1) reads) b .stay)
    else some (foldedAction (.homeRead s out i reads) b .left)
  | .seekWrite s out i reads =>
    let a := tm.tr s (sourceInputSymbol inp) reads
    if hi : i.val < k then
      let j : Fin k := ⟨i.val, hi⟩
      match b.marker j with
      | none => some (foldedAction (.seekWrite s out i reads) b .right)
      | some neg =>
        let motion := foldedMotion b.origin neg (a.workTapes j).2
        some (foldedAction (.place s out j reads motion.2)
          (b.remove j neg (a.workTapes j).1) motion.1)
    else
      some ⟨.ready a.state (rec.emit out a.output), b,
        sourceMove a.inputTape, .stay⟩
  | .place s out i reads neg =>
    some (foldedAction (.homeWrite s out i.castSucc reads) (b.install i neg) .stay)
  | .homeWrite s out i reads =>
    if b.origin then
      some (foldedAction (.seekWrite s out (i + 1) reads) b .stay)
    else some (foldedAction (.homeWrite s out i reads) b .left)

/-- An absent transition becomes an empty finite set, and an available
transition becomes a singleton set. -/
def foldedTable {k : ℕ} {Q R : Type} :
    Option (FoldedAction k Q R) → Finset (FoldedAction k Q R)
  | none => ∅
  | some a => {a}

/-- The source TM and the recorder give an actual finite target machine. -/
noncomputable def foldedMachine {k : ℕ} {Q R : Type} [Fintype Q] [Fintype R]
    (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R) (accept : R → Bool) :
    Machine where
  Γ := FoldedRow k
  Q := FoldedPhase k Q R
  blank := FoldedRow.blank k
  start := .boot
  transition q inp b := foldedTable (foldedTransition tm rec q inp b)
  accept q := match q with
    | .ready none out => accept out
    | _ => false

/-- The constructed finite machine is deterministic. -/
theorem foldedMachine_deterministic {k : ℕ} {Q R : Type}
    [Fintype Q] [Fintype R] (tm : MultiTapeTM k Bool Q)
    (rec : OutputRecorder R) (accept : R → Bool) :
    (foldedMachine tm rec accept).Deterministic := by
  intro q inp b a ha a' ha'
  change a ∈ foldedTable (foldedTransition tm rec q inp b) at ha
  change a' ∈ foldedTable (foldedTransition tm rec q inp b) at ha'
  cases h : foldedTransition tm rec q inp b with
  | none =>
    simp only [h, foldedTable] at ha
    exact (Finset.notMem_empty (α := FoldedAction k Q R) a ha).elim
  | some u =>
    simp only [h, foldedTable] at ha ha'
    have h₁ : a = u := Finset.mem_singleton.mp ha
    have h₂ : a' = u := Finset.mem_singleton.mp ha'
    exact h₁.trans h₂.symm

/-- A physical boundary encodes a whole source configuration and the
finite recording of its output. -/
noncomputable def foldedBoundary {k : ℕ} {Q R : Type} {w : List Bool}
    (rec : OutputRecorder R) (c : Cfg k Bool Q w) :
    Holzer.Logspace.Configuration (FoldedRow k) (FoldedPhase k Q R) :=
  ⟨.ready c.state (rec.record c.output), c.inputPos.val, 0, foldedTape c⟩

/-- The halted boundary has no successor. -/
theorem foldedBoundary_terminal {k : ℕ} {Q R : Type} [Fintype Q] [Fintype R]
    (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R)
    (accept : R → Bool) {w : List Bool} (c : Cfg k Bool Q w)
    (h : c.Halted) :
    (foldedMachine tm rec accept).Terminal w (foldedBoundary rec c) := by
  intro d hd
  obtain ⟨a, ha, _⟩ := hd
  change a ∈ foldedTable (foldedTransition tm rec
    (.ready c.state (rec.record c.output)) (readInput w c.inputPos.val)
    (foldedTape c 0)) at ha
  have hs : c.state = none := h
  simp only [hs, foldedTransition, foldedTable] at ha
  exact Finset.notMem_empty (α := FoldedAction k Q R) a ha

end Agafonov.MatrixNormality.ClassifierMachine
