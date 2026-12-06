module
public import Agafonov.Closing.Holzer2.ReachabilityCounting
public import Agafonov.Closing.Holzer2.UnaryNfaCode
public import Agafonov.Holzer.SubsetKernel
public import Agafonov.Holzer.UnaryTransport
@[expose] public section

/-!
# The numbered configuration graph of a unary head automaton

Numerical vertices store the source state followed by the position digits.
The destination state and the signed position changes determine the only
candidate table action for an edge. A target vertex is accepting if its
state is final and every table action is disabled.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open scoped BigOperators

noncomputable section

local instance unaryGraphDirectionFintype : Fintype HolzerDir := unaryNfaDirFintype

/-- Indices of the actual configurations, with one state field and one
position field per head. -/
abbrev UnaryNfaVertex (k q n : ℕ) := Fin (layerGapConfigCount k q n)

/-- Recover the bounded configuration at a vertex. -/
def unaryNfaConfig {k q n : ℕ} (v : UnaryNfaVertex k q n) : HolzerConfig k q n :=
  (layerGapConfigEquiv k q n).symm v

/-- The state field is a quotient by the positional place value. -/
theorem unaryNfaConfig_state {k q n : ℕ} (v : UnaryNfaVertex k q n) :
    (unaryNfaConfig v).state.val = v.val / (n + 2) ^ k :=
  layerGapConfigEquiv_state v

/-- A position field is the corresponding radix digit of the low part. -/
theorem unaryNfaConfig_pos {k q n : ℕ} (v : UnaryNfaVertex k q n) (i : Fin k) :
    ((unaryNfaConfig v).pos i).val = ((v.val % (n + 2) ^ k) / (n + 2) ^ i.val) % (n + 2) :=
  layerGapConfigEquiv_pos v i

/-- The numerical start vertex uses the repository's first-cell convention. -/
def unaryNfaStart {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (n : ℕ) :
    UnaryNfaVertex k q n :=
  layerGapConfigEquiv k q n (HolzerInitial M.start)

/-- The start state's digit and every initial position digit. -/
theorem unaryNfaStart_fields {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (n : ℕ) :
    (unaryNfaStart M n).val =
      (∑ i : Fin k, (n + 2) ^ i.val) + (n + 2) ^ k * M.start.val := by
  rw [unaryNfaStart, layerGapConfigEquiv_val]
  simp [headRadixValue, HolzerInitial]

/-- The unary marked view is computed from position digits and length. -/
def unaryNfaView {k q n : ℕ} (v : UnaryNfaVertex k q n) : HolzerView (Fin 1) k :=
  fun i =>
    let p := ((unaryNfaConfig v).pos i).val
    if p = 0 then .left else if p = n + 1 then .right else .letter 0

/-- The numerical inspection returns the original unary marked view. -/
theorem unaryNfaView_eq {k q : ℕ} (w : List (Fin 1)) (v : UnaryNfaVertex k q w.length) :
    unaryNfaView v = HolzerObserve w (unaryNfaConfig v) := by
  funext i
  let p := (unaryNfaConfig v).pos i
  change (if p.val = 0 then .left else if p.val = w.length + 1 then .right else .letter 0) =
    HolzerRead w p
  unfold HolzerRead
  by_cases hl : p.val = 0
  · rw [ite_eq_left hl, dite_eq_left hl]
  · rw [ite_eq_right hl, dite_eq_right hl]
    by_cases hr : p.val = w.length + 1
    · rw [ite_eq_left hr, dite_eq_left hr]
    · rw [ite_eq_right hr, dite_eq_right hr]
      exact congrArg HolzerTapeSym.letter (Subsingleton.elim _ _)

/-- Recover the movement candidate from the two coordinates. The edge
test separately checks that the displacement has absolute value at most one. -/
def unaryNfaDirection (p q : ℕ) : HolzerDir :=
  if q < p then .left else if p < q then .right else .stay

private theorem unaryNfaDirection_of_offset {p q : ℕ} {m : HolzerDir}
    (h : (q : ℤ) = (p : ℤ) + HolzerOffset m) : unaryNfaDirection p q = m := by
  cases m with
  | left =>
    simp only [HolzerOffset] at h
    rw [unaryNfaDirection, ite_eq_left (show q < p by omega)]
  | stay =>
    simp only [HolzerOffset, add_zero] at h
    rw [unaryNfaDirection, ite_eq_right (show ¬ q < p by omega), ite_eq_right (show ¬ p < q by omega)]
  | right =>
    simp only [HolzerOffset] at h
    rw [unaryNfaDirection, ite_eq_right (show ¬ q < p by omega), ite_eq_left (show p < q by omega)]

/-- Test the table entry and the legality of its motion at the numbered
source vertex. -/
def unaryNfaEnabled {k q n : ℕ} (M : HolzerMachine (Fin 1) k q)
    (u : UnaryNfaVertex k q n) (a : HolzerAction k q) : Bool :=
  decide (a ∈ M.instruction (unaryNfaConfig u).state (unaryNfaView u)) &&
    decide (∀ i : Fin k, (unaryNfaView u i = .left → a.2 i ≠ .left) ∧
      (unaryNfaView u i = .right → a.2 i ≠ .right))

/-- The executable action check matches the effective source instruction. -/
theorem unaryNfaEnabled_iff {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (w : List (Fin 1))
    (u : UnaryNfaVertex k q w.length) (a : HolzerAction k q) :
    unaryNfaEnabled M u a = true ↔
      HolzerEnabled M.instruction (unaryNfaConfig u).state (HolzerObserve w (unaryNfaConfig u)) a := by
  simp only [unaryNfaEnabled, Bool.and_eq_true_iff, decide_eq_true_iff, unaryNfaView_eq w u,
    HolzerEnabled, HolzerLegal]

/-- The unique candidate action associated with a pair of vertices. -/
def unaryNfaEdgeAction {k q n : ℕ} (u v : UnaryNfaVertex k q n) : HolzerAction k q :=
  ((unaryNfaConfig v).state, fun i =>
    unaryNfaDirection ((unaryNfaConfig u).pos i).val ((unaryNfaConfig v).pos i).val)

/-- The numerical edge test needs only one candidate table entry. -/
def unaryNfaEdge {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (n : ℕ)
    (u v : UnaryNfaVertex k q n) : Bool :=
  let a := unaryNfaEdgeAction u v
  unaryNfaEnabled M u a && decide (∀ i : Fin k,
    Int.ofNat ((unaryNfaConfig v).pos i).val =
      Int.ofNat ((unaryNfaConfig u).pos i).val + HolzerOffset (a.2 i))

/-- An edge is precisely one legal source-table transition. -/
theorem unaryNfaEdge_iff {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (w : List (Fin 1))
    (u v : UnaryNfaVertex k q w.length) :
    unaryNfaEdge M w.length u v = true ↔
      ∃ a, HolzerLocalStep M.instruction w (unaryNfaConfig u) a (unaryNfaConfig v) := by
  simp only [unaryNfaEdge, Bool.and_eq_true_iff, decide_eq_true_iff, unaryNfaEnabled_iff M w]
  constructor
  · rintro ⟨hen, hmove⟩
    exact ⟨unaryNfaEdgeAction u v, hen, rfl, hmove⟩
  · rintro ⟨a, hen, hs, hp⟩
    have he : unaryNfaEdgeAction u v = a :=
      Prod.ext hs (funext fun i => unaryNfaDirection_of_offset (hp i))
    rw [he]
    exact ⟨hen, hp⟩

/-- Check that a vertex is final and has no enabled action. The action
enumeration has one state digit and one ternary direction digit per head. -/
def unaryNfaAcceptQuery {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (n : ℕ)
    (u : UnaryNfaVertex k q n) : Bool :=
  decide ((unaryNfaConfig u).state ∈ M.final) &&
    !((layerGapAllActions k q).any (unaryNfaEnabled M u))

/-- The final query implements blocked-final acceptance at every time. -/
theorem unaryNfaAcceptQuery_iff {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (w : List (Fin 1)) (t : ℕ) (u : UnaryNfaVertex k q w.length) :
    unaryNfaAcceptQuery M w.length u = true ↔
      (unaryNfaConfig u).state ∈ M.final ∧
        HolzerBlocked (HolzerUniformExecution M) w t (unaryNfaConfig u) := by
  have hany : (layerGapAllActions k q).any (unaryNfaEnabled M u) = true ↔
      ∃ a, HolzerEnabled M.instruction (unaryNfaConfig u).state
        (HolzerObserve w (unaryNfaConfig u)) a := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨a, _, ha⟩
      exact ⟨a, (unaryNfaEnabled_iff M w u a).mp ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, layerGapAllActions_mem a, (unaryNfaEnabled_iff M w u a).mpr ha⟩
  have hblocked := holzerBlocked_iff_no_action (E := HolzerUniformExecution M) (w := w) (t := t)
    (unaryNfaConfig u) M.instruction rfl
  rw [unaryNfaAcceptQuery, Bool.and_eq_true_iff, decide_eq_true_iff, hblocked, ← hany]
  exact and_congr_right (fun _ => by cases (layerGapAllActions k q).any (unaryNfaEnabled M u) <;> simp)

private theorem unaryNfaStep_iff {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (w : List (Fin 1)) (t : ℕ) (u v : UnaryNfaVertex k q w.length) :
    unaryNfaEdge M w.length u v = true ↔
      HolzerStep (HolzerUniformExecution M) w t (unaryNfaConfig u) (unaryNfaConfig v) :=
  (unaryNfaEdge_iff M w u v).trans (holzerUStep_iff M w t _ _).symm

private theorem unaryNfaRun_path {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (w : List (Fin 1)) (t : ℕ) (c : HolzerConfig k q w.length)
    (h : HolzerRun (HolzerUniformExecution M) w t c) :
    CountReach (unaryNfaEdge M w.length) (unaryNfaStart M w.length) t
      (layerGapConfigEquiv k q w.length c) := by
  induction t generalizing c with
  | zero =>
    change c = HolzerInitial M.start at h
    subst c
    exact .zero
  | succ t ih =>
    obtain ⟨d, hd, hs⟩ := h
    refine .step (ih d hd) (.inr ?_)
    apply (unaryNfaStep_iff M w t _ _).mpr
    simpa only [unaryNfaConfig, Equiv.symm_apply_apply] using hs

/-- The bounded-path certificate represents an actual uniform run of
length at most the path counter. Stationary padding steps do not change
the source run. -/
theorem unaryNfaPath_iff {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (w : List (Fin 1)) (t : ℕ) (v : UnaryNfaVertex k q w.length) :
    CountReach (unaryNfaEdge M w.length) (unaryNfaStart M w.length) t v ↔
      ∃ m, m ≤ t ∧ HolzerRun (HolzerUniformExecution M) w m (unaryNfaConfig v) := by
  constructor
  · intro h
    induction h with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      change unaryNfaConfig (unaryNfaStart M w.length) = HolzerInitial M.start
      simp only [unaryNfaConfig, unaryNfaStart, Equiv.symm_apply_apply]
    | @step t a b _ he ih =>
      obtain ⟨m, hmt, hr⟩ := ih
      rcases he with rfl | he
      · exact ⟨m, by omega, hr⟩
      · have hs := (unaryNfaStep_iff M w m a b).mp he
        exact ⟨m + 1, by omega, unaryNfaConfig a, hr, hs⟩
  · rintro ⟨m, hmt, hm⟩
    apply countReach_mono hmt
    simpa only [unaryNfaConfig, Equiv.apply_symm_apply] using
      unaryNfaRun_path M w m (unaryNfaConfig v) hm

/-- The streaming counting certificate holds exactly when the
source automaton has no accepting run on the given unary word. -/
theorem unaryNfaReject_iff {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (w : List (Fin 1)) :
    (∃ acc, ReachCountRun (unaryNfaEdge M w.length) (unaryNfaStart M w.length)
        (layerGapConfigCount k q w.length) acc ∧
      ReachMarkScan (unaryNfaEdge M w.length) (unaryNfaStart M w.length)
        (layerGapConfigCount k q w.length) (unaryNfaAcceptQuery M w.length)
        (layerGapConfigCount k q w.length) acc false) ↔ ¬ HolzerUniformAccepts M w := by
  rw [reachCountReject_iff]
  apply not_congr
  constructor
  · rintro ⟨v, t, hp, hq⟩
    obtain ⟨m, _, hm⟩ := (unaryNfaPath_iff M w t v).mp hp
    obtain ⟨hf, hb⟩ := (unaryNfaAcceptQuery_iff M w m v).mp hq
    exact ⟨m, unaryNfaConfig v, ⟨hm, hb⟩, hf⟩
  · rintro ⟨t, c, ⟨hr, hb⟩, hf⟩
    let v := layerGapConfigEquiv k q w.length c
    refine ⟨v, t, unaryNfaRun_path M w t c hr, (unaryNfaAcceptQuery_iff M w t v).mpr ?_⟩
    simpa only [v, unaryNfaConfig, Equiv.symm_apply_apply] using And.intro hf hb

/-- The decoded table uses at most one more state than its numerical code. -/
theorem unaryNfaDecode_state_bound (k code : ℕ) : (unaryNfaDecode k code).1 ≤ code + 1 := by
  have h := Nat.unpair_left_le code
  simp only [unaryNfaDecode]
  split
  · exact h.trans (Nat.le_succ code)
  · exact Nat.succ_le_succ (Nat.zero_le code)

/-- Numerical configuration indices for the decoded table fit in the
displayed polynomial bound in the code and input length. -/
theorem unaryNfaDecode_vertex_bound (k code n : ℕ) :
    layerGapConfigCount k (unaryNfaDecode k code).1 n ≤ (code + 1) * (n + 2) ^ k :=
  Nat.mul_le_mul_right _ (unaryNfaDecode_state_bound k code)

/-- The number of candidates tested for a blocked configuration. -/
theorem unaryNfaDecode_action_bound (k code : ℕ) :
    (layerGapAllActions k (unaryNfaDecode k code).1).length ≤ (code + 1) * 3 ^ k := by
  rw [layerGapAllActions, List.length_ofFn]
  exact Nat.mul_le_mul_right _ (unaryNfaDecode_state_bound k code)

/-- Ternary field of a marked unary observation. -/
def unaryNfaViewDigit : HolzerTapeSym (Fin 1) → Fin 3
  | .left => 0
  | .letter _ => 1
  | .right => 2

/-- Ternary field of an elementary motion. -/
def unaryNfaMotionDigit : HolzerDir → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

/-- Bit offset of a transition in the decoded table mask. The initial
`q` bits are reserved for final states. -/
def unaryNfaTableAddress {k q : ℕ} (s : Fin q) (view : HolzerView (Fin 1) k)
    (a : HolzerAction k q) : ℕ :=
  let row := headRadixValue 3 (fun i => unaryNfaViewDigit (view i)) + 3 ^ k * s.val
  let action := headRadixValue 3 (fun i => unaryNfaMotionDigit (a.2 i)) + 3 ^ k * a.1.val
  q + (action + (q * 3 ^ k) * row)

/-- Decoded action membership is a numerical mask bit test. A zero state
field selects the default rejecting machine. -/
theorem unaryNfaDecode_instruction_iff (k code : ℕ)
    (s : Fin (unaryNfaDecode k code).1) (view : HolzerView (Fin 1) k)
    (a : HolzerAction k (unaryNfaDecode k code).1) :
    a ∈ (unaryNfaDecode k code).2.instruction s view ↔
      0 < (Nat.unpair code).1 ∧
        (Nat.unpair (Nat.unpair code).2).2 / 2 ^ (unaryNfaTableAddress s view a) % 2 = 1 := by
  let mask := (Nat.unpair (Nat.unpair code).2).2
  let lookup (D : Σ q, HolzerMachine (Fin 1) k q) : Prop :=
    ∀ (s : Fin D.1) (a : HolzerAction k D.1),
      a ∈ D.2.instruction s view ↔
        0 < (Nat.unpair code).1 ∧ mask / 2 ^ unaryNfaTableAddress s view a % 2 = 1
  have h : lookup (unaryNfaDecode k code) := by
    simp only [unaryNfaDecode]
    split
    · rename_i hq
      intro s a
      change a ∈ Finset.univ.filter (fun m => mask / 2 ^ unaryNfaTableAddress s view m % 2 = 1) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq]
    · rename_i hq
      intro s a
      change a ∈ (∅ : Finset (HolzerAction k 1)) ↔ _
      simp [hq]
  exact h s a

/-- A final-state lookup uses the mask bit at the state number itself. -/
theorem unaryNfaDecode_state_mem_iff (k code : ℕ) (s : Fin (unaryNfaDecode k code).1) :
    s ∈ (unaryNfaDecode k code).2.final ↔ 0 < (Nat.unpair code).1 ∧
      (Nat.unpair (Nat.unpair code).2).2 / 2 ^ s.val % 2 = 1 := by
  let mask := (Nat.unpair (Nat.unpair code).2).2
  let lookup (D : Σ q, HolzerMachine (Fin 1) k q) : Prop :=
    ∀ s : Fin D.1, s ∈ D.2.final ↔ 0 < (Nat.unpair code).1 ∧ mask / 2 ^ s.val % 2 = 1
  have h : lookup (unaryNfaDecode k code) := by
    simp only [unaryNfaDecode]
    split
    · rename_i hq
      intro s
      change s ∈ Finset.univ.filter (fun j => mask / 2 ^ j.val % 2 = 1) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq]
    · rename_i hq
      intro s
      change s ∈ (∅ : Finset (Fin 1)) ↔ _
      simp [hq]
  exact h s

/-- A word in the diagonal supplies its supported exponent and a
streaming rejection certificate for the table decoded at that exponent. -/
theorem unaryNfaDiagonal_counting_iff (k : ℕ) (w : List (Fin 1)) :
    w ∈ unaryNfaDiagonal k ↔
      ∃ e, w.length = 2 ^ e ∧
        let source := unaryNfaDecode k e
        let N := layerGapConfigCount k source.1 w.length
        let edge := unaryNfaEdge source.2 w.length
        let start := unaryNfaStart source.2 w.length
        let target := unaryNfaAcceptQuery source.2 w.length
        ∃ acc, ReachCountRun edge start N acc ∧ ReachMarkScan edge start N target N acc false := by
  constructor
  · rintro ⟨e, he, hr⟩
    exact ⟨e, he, (unaryNfaReject_iff (unaryNfaDecode k e).2 w).mpr hr⟩
  · rintro ⟨e, he, hr⟩
    exact ⟨e, he, (unaryNfaReject_iff (unaryNfaDecode k e).2 w).mp hr⟩


end

end Agafonov.Closing.Holzer2
