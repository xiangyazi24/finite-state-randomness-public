import Agafonov.Holzer.GenPackLayers
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace Agafonov.Holzer

open scoped Classical

noncomputable section

/-- The marked alphabet is finite, with two distinguished markers
(Holzer, §2 and Lemma 20). -/
def holzerPackTapeEquiv (α : Type) :
    Option (Option α) ≃ HolzerTapeSym α where
  toFun
    | none => .left
    | some none => .right
    | some (some a) => .letter a
  invFun
    | .left => none
    | .right => some none
    | .letter a => some (some a)
  left_inv := by
    intro s
    rcases s with _ | s
    · rfl
    · cases s <;> rfl
  right_inv := by
    intro s
    cases s <;> rfl

@[reducible] def holzerPackTapeFintype (α : Type) [Fintype α] :
    Fintype (HolzerTapeSym α) :=
  Fintype.ofEquiv (Option (Option α)) (holzerPackTapeEquiv α)

/-- The shared slots consist of a rejecting sink, one marked-letter
buffer, or a slot of the simulated program (Holzer, Lemma 20). -/
abbrev HolzerPackState (α : Type) (b : ℕ) :=
  Option (HolzerTapeSym α ⊕ Fin b)

def holzerPackReady {α : Type} {b : ℕ} : HolzerPackState α b :=
  some (.inl .left)

def holzerPackActive {α : Type} {b : ℕ} (s : Fin b) : HolzerPackState α b :=
  some (.inr s)

/-- One validator test uses two symbol queries. Unary predicates ignore
the remembered component. Binary predicates compare one component
from each of the two cells (Holzer, Lemma 20). -/
structure HolzerPackCheck (α : Type) (N k : ℕ) where
  first : Fin N
  second : Fin N
  remember : HolzerTupleAlphabet α k → HolzerTapeSym α
  holds : HolzerTapeSym α → HolzerTupleAlphabet α k → Prop

def holzerPackCheckPass {α : Type} {N k : ℕ}
    (x : Fin N → HolzerTupleAlphabet α k) (c : HolzerPackCheck α N k) : Prop :=
  c.holds (c.remember (x c.first)) (x c.second)

def holzerPackCheckRead {α : Type} {N k b : ℕ}
    (c : HolzerPackCheck α N k) :
    HolzerPackLayer (HolzerTupleAlphabet α k) N (HolzerPackState α b)
  | some (.inl _) => .query c.first (fun v => some (.inl (c.remember v)))
  | s => .relay s

def holzerPackCheckVerify {α : Type} {N k b : ℕ}
    (c : HolzerPackCheck α N k) :
    HolzerPackLayer (HolzerTupleAlphabet α k) N (HolzerPackState α b) := by
  classical
  exact fun s => match s with
    | some (.inl m) =>
        .query c.second (fun v => if c.holds m v then holzerPackReady else none)
    | _ => .relay s

/-- A successful test restores the ready slot; failure reaches the sink. -/
theorem holzerPackCheckPath {α : Type} {N k b : ℕ}
    (x : Fin N → HolzerTupleAlphabet α k) (c : HolzerPackCheck α N k)
    (r : HolzerPackState α b) :
    holzerPackPath x [holzerPackCheckRead c, holzerPackCheckVerify c]
      holzerPackReady r ↔
      r = (if holzerPackCheckPass x c then holzerPackReady else none) := by
  classical
  constructor
  · rintro ⟨u, hu, v, hv, hr⟩
    change u = some (.inl (c.remember (x c.first))) at hu
    subst u
    change v = (if holzerPackCheckPass x c then holzerPackReady else none) at hv
    change r = v at hr
    exact hr.trans hv
  · intro hr
    exact ⟨some (.inl (c.remember (x c.first))), rfl, r, hr, rfl⟩

def holzerPackTestLayers {α : Type} {N k b : ℕ} :
    List (HolzerPackCheck α N k) →
      List (HolzerPackLayer (HolzerTupleAlphabet α k) N (HolzerPackState α b))
  | [] => []
  | c :: cs =>
      [holzerPackCheckRead c, holzerPackCheckVerify c] ++ holzerPackTestLayers cs

theorem holzerPackTestLayers_length {α : Type} {N k b : ℕ}
    (cs : List (HolzerPackCheck α N k)) :
    (holzerPackTestLayers (b := b) cs).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [holzerPackTestLayers, List.length_append,
        List.length_cons, List.length_nil, ih]
      omega

theorem holzerPackTestLayers_none {α : Type} {N k b : ℕ}
    (x : Fin N → HolzerTupleAlphabet α k) (cs : List (HolzerPackCheck α N k))
    (r : HolzerPackState α b) :
    holzerPackPath x (holzerPackTestLayers cs) none r ↔ r = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      constructor
      · rintro ⟨u, hu, v, hv, hr⟩
        change u = none at hu
        subst u
        change v = none at hv
        subst v
        exact ih.mp hr
      · intro hr
        exact ⟨none, rfl, none, rfl, ih.mpr hr⟩

/-- Sequential checks compute conjunction with a sticky rejection. -/
theorem holzerPackTestLayers_ready {α : Type} {N k b : ℕ}
    (x : Fin N → HolzerTupleAlphabet α k) (cs : List (HolzerPackCheck α N k))
    (r : HolzerPackState α b) :
    holzerPackPath x (holzerPackTestLayers cs) holzerPackReady r ↔
      r = (if ∀ c ∈ cs, holzerPackCheckPass x c then holzerPackReady else none) := by
  classical
  induction cs with
  | nil => simp [holzerPackTestLayers, holzerPackPath]
  | cons c cs ih =>
      rw [holzerPackTestLayers, holzerPackPath_append]
      by_cases hc : holzerPackCheckPass x c
      · have he : (∀ d ∈ c :: cs, holzerPackCheckPass x d) ↔
            ∀ d ∈ cs, holzerPackCheckPass x d := by
          constructor
          · intro h d hd
            exact h d (List.mem_cons_of_mem _ hd)
          · intro h d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · exact hc
            · exact h d hd
        simp only [holzerPackCheckPath, if_pos hc, exists_eq_left, he]
        exact ih
      · have ha : ¬ ∀ d ∈ c :: cs, holzerPackCheckPass x d :=
          fun h => hc (h c (List.mem_cons_self ..))
        simp only [holzerPackCheckPath, if_neg hc, exists_eq_left, if_neg ha]
        exact holzerPackTestLayers_none x cs r

theorem holzerPackTestLayers_det {α : Type} {N k b : ℕ}
    (cs : List (HolzerPackCheck α N k))
    (f : HolzerPackLayer (HolzerTupleAlphabet α k) N (HolzerPackState α b))
    (hf : f ∈ holzerPackTestLayers cs) (s : HolzerPackState α b) :
    holzerPackLayerDet (f s) := by
  induction cs with
  | nil => simp [holzerPackTestLayers] at hf
  | cons c cs ih =>
      rw [holzerPackTestLayers, List.mem_append] at hf
      rcases hf with hf | hf
      · simp at hf
        rcases hf with rfl | rfl
        · cases s with
          | none => trivial
          | some s => cases s <;> trivial
        · cases s with
          | none => trivial
          | some s => cases s <;> trivial
      · exact ih hf

def holzerPackBaseCheck {α : Type} {n k : ℕ} (hk : 0 < k)
    (p : Fin (n + 2)) : HolzerPackCheck α ((n + 2) ^ k) k :=
  ⟨holzerPackBase hk p, holzerPackBase hk p, fun _ => .left,
    fun _ v => holzerPackBaseOK hk p v⟩

def holzerPackPairCheck {α : Type} {n k : ℕ} (hk : 0 < k)
    (p : Fin ((n + 2) ^ k) × Fin k) :
    HolzerPackCheck α ((n + 2) ^ k) k :=
  ⟨p.1, holzerPackBase hk
      (HolzerPackingDigit (n + 2) (Nat.succ_pos (n + 1)) p.1.val p.2.val),
    fun v => v p.2, fun m v => m = v (holzerPackFirst hk)⟩

/-- All base tests, then all cell-component consistency tests. -/
def holzerPackChecks {α : Type} (n : ℕ) {k : ℕ} (hk : 0 < k) :
    List (HolzerPackCheck α ((n + 2) ^ k) k) :=
  List.ofFn (fun p : Fin (n + 2) => holzerPackBaseCheck hk p) ++
    List.ofFn (fun i => holzerPackPairCheck hk
      ((Fintype.equivFin (Fin ((n + 2) ^ k) × Fin k)).symm i))

theorem holzerPackChecks_length {α : Type} (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (holzerPackChecks (α := α) n hk).length = n + 2 + (n + 2) ^ k * k := by
  simp [holzerPackChecks, Fintype.card_prod]
  ring

/-- Passing every listed test is exactly the semantic format condition. -/
theorem holzerPackChecks_format {α : Type} {n k : ℕ} (hk : 0 < k)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k) :
    (∀ c ∈ holzerPackChecks n hk, holzerPackCheckPass x c) ↔
      HolzerPackFormat hk x := by
  constructor
  · intro h
    constructor
    · intro p
      have hm : holzerPackBaseCheck (α := α) hk p ∈ holzerPackChecks n hk := by
        unfold holzerPackChecks
        exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨p, rfl⟩))
      exact h _ hm
    · intro j r
      have hm : holzerPackPairCheck (α := α) hk (j, r) ∈ holzerPackChecks n hk := by
        unfold holzerPackChecks
        apply List.mem_append.mpr
        right
        apply List.mem_ofFn.mpr
        refine ⟨Fintype.equivFin _ (j, r), ?_⟩
        rw [Equiv.symm_apply_apply]
      exact h _ hm
  · intro hf c hc
    unfold holzerPackChecks at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      exact hf.1 p
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact hf.2 _ _

#print axioms holzerPackCheckPath
#print axioms holzerPackTestLayers_length
#print axioms holzerPackTestLayers_none
#print axioms holzerPackTestLayers_ready
#print axioms holzerPackTestLayers_det
#print axioms holzerPackChecks_length
#print axioms holzerPackChecks_format

end

end Agafonov.Holzer
