import Agafonov.Holzer.UniformIndexedArithmetic

/-!
# Logarithmic-time reductions to monotone accessibility

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, Lemmas 7 and 14. The reduction convention is the
polynomial-growth symbol predicate of Buss (1987), Sections 2–3.
-/

namespace Agafonov.Holzer

open Logspace

/-- A deterministic finite-control random-access machine for the symbol
predicate of a reduction (Buss, Sections 2–3). The index tape starts
blank and a query reads the input at the binary address written there.
The queried output index is initially on a separate ordinary tape. -/
structure HolzerLogtimeMachine where
  control : ℕ
  alphabet : ℕ
  tapes : ℕ
  start : Option Bool → Fin control
  accept : Fin control → Bool
  query : Fin control → Bool
  next : Fin control → (Fin (tapes + 2) → Option (Bool ⊕ Fin alphabet)) →
    Option (Option Bool) →
    Option (Fin control ×
      (Fin (tapes + 2) → Option (Bool ⊕ Fin alphabet) × Move))

/-- One head and a semi-infinite tape for each work track in the Buss model. -/
structure HolzerLogtimeConfig (M : HolzerLogtimeMachine) where
  state : Fin M.control
  head : Fin (M.tapes + 2) → ℕ
  cells : Fin (M.tapes + 2) → ℕ → Option (Bool ⊕ Fin M.alphabet)

/-- Read the finite binary address up to the first non-bit symbol.
The finite support bound is only an evaluator bound on cells that
can have been written by actual preceding steps. -/
private def holzerLogtimeAddress (t : ℕ) (cell : ℕ → Option (Bool ⊕ Fin g)) : ℕ :=
  ((List.range (t + 1)).map cell |>.takeWhile (fun x => match x with
    | some (.inl _) => true
    | _ => false)).foldl (fun n x => match x with
      | some (.inl b) => 2 * n + b.toNat
      | _ => n) 0

/-- Initial work tapes for the symbol predicate, with the binary output
address on tape one and the random-access address on tape zero. -/
private def holzerLogtimeInitial (M : HolzerLogtimeMachine) (address : List Bool)
    (candidate : Option Bool) : HolzerLogtimeConfig M :=
  ⟨M.start candidate, fun _ => 0, fun i p =>
    if i.val = 1 then address[p]?.map Sum.inl else none⟩

/-- Evaluate the actual local instruction of a random-access machine. -/
private def holzerLogtimeAction (M : HolzerLogtimeMachine) (w : List Bool)
    (t : ℕ) (c : HolzerLogtimeConfig M) :=
  M.next c.state (fun i => c.cells i (c.head i))
    (if M.query c.state then some w[holzerLogtimeAddress t (c.cells 0)]? else none)

/-- Execute exactly the indicated number of local instructions. -/
private def holzerLogtimeRun (M : HolzerLogtimeMachine) (w address : List Bool)
    (candidate : Option Bool) : ℕ → Option (HolzerLogtimeConfig M)
  | 0 => some (holzerLogtimeInitial M address candidate)
  | t + 1 => (holzerLogtimeRun M w address candidate t).bind fun c =>
    (holzerLogtimeAction M w t c).map fun (s, a) =>
      ⟨s, fun i => (a i).2.apply (c.head i),
        fun i => Function.update (c.cells i) (c.head i) (a i).1⟩

/-- Buss reduction functions have polynomial output length and a
logarithmic-time random-access predicate for each output symbol,
including the blank past the end of the output. -/
def HolzerDLogtimeReduction (f : List Bool → List Bool) : Prop :=
  ∃ (M : HolzerLogtimeMachine) (C e K : ℕ), 0 < C ∧ 0 < K ∧
    (∀ w, (f w).length ≤ C * (w.length + 1)^e) ∧
    ∀ w address candidate, ∃ t c,
      t ≤ K * (Nat.log 2 (w.length + address.length + 2) + 1) ∧
      holzerLogtimeRun M w address candidate t = some c ∧
      holzerLogtimeAction M w t c = none ∧
      (M.accept c.state = true ↔
        (f w)[address.foldl (fun n b => 2 * n + b.toNat) 0]? = candidate)

/-- Lemma 7 with both graph languages fixed and completeness under
the output-symbol reduction convention of the cited source. -/
def HolzerLogtimeLemmaSevenStatement : Prop :=
  ∀ det, HolzerLayerGap det ∈ HolzerUniformClass Bool 2 det true ∧
    HolzerLayerGap det ∈ (if det then LogspaceL else LogspaceNL) ∧
    ∀ A ∈ (if det then LogspaceL else LogspaceNL),
      ∃ f, HolzerDLogtimeReduction f ∧ HolzerReduces f A (HolzerLayerGap det)

/-- Lemma 14 on the same encodings that satisfy Lemma 7. -/
def HolzerSharedAccessibilityLemmaFourteenStatement : Prop :=
  ∀ det, HolzerLayerGap det ∈ HolzerNuClass Bool 1 det false

end Agafonov.Holzer
