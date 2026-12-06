module
public import Agafonov.Holzer.ArbitraryDagWidth
public import Mathlib.Data.Finset.Sort
@[expose] public section

/-!
# Exact path-length frontiers of acyclic branching programs

Holzer (2002), Lemma 12 and Corollary 11. Counting all vertices
reachable at each exact time, rather than just the first time a vertex
is reachable, allows a width-preserving layered simulation. Terminal
outcomes require two additional persistent slots.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

/-- All graph vertices reachable in exactly (t) edges, with no input fixed. -/
def pathFrontier {n : ℕ} (B : HolzerDagProgram n) (t : ℕ) : Finset (Fin B.size) := by
  classical
  exact Finset.univ.filter (holzerDagReachAt B t)

/-- Frontier membership is exact-length graph reachability from the source. -/
theorem mem_pathFrontier {n : ℕ} (B : HolzerDagProgram n) (t : ℕ) (v : Fin B.size) :
    v ∈ pathFrontier B t ↔ holzerDagReachAt B t v := by
  classical
  simp [pathFrontier]

/-- The increasing enumeration of the shortest-distance frontier at level `t`. -/
def frontierOrder {n : ℕ} (B : HolzerDagProgram n) (t : ℕ) :
    Fin (pathFrontier B t).card ≃o pathFrontier B t :=
  (pathFrontier B t).orderIsoOfFin rfl

/-- The rejecting slot of the frontier program. -/
def rejectSlot (W : ℕ) : Fin (W+2) := ⟨0, by omega⟩
/-- The accepting slot of the frontier program. -/
def acceptSlot (W : ℕ) : Fin (W+2) := ⟨1, by omega⟩

/-- The slot of a vertex at level `t`: its rank in the frontier plus two, or the rejecting slot. -/
def frontierEncode {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (t : ℕ) (v : Fin B.size) : Fin (W+2) := by
  classical
  exact if hv : v ∈ pathFrontier B t then
    ⟨((frontierOrder B t).symm ⟨v,hv⟩).val + 2, by
      have := ((frontierOrder B t).symm ⟨v,hv⟩).isLt
      have := hw t
      omega⟩
    else rejectSlot W

/-- The frontier vertex stored in a slot at level `t`, if any. -/
def frontierDecode {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (t : ℕ) (s : Fin (W+2)) : Option (pathFrontier B t) :=
  if h : 2 ≤ s.val ∧ s.val - 2 < (pathFrontier B t).card then
    some (frontierOrder B t ⟨s.val - 2, h.2⟩)
  else none

private theorem decode_encode {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (t : ℕ) (v : Fin B.size) (hv : v ∈ pathFrontier B t) :
    frontierDecode B W t (frontierEncode B W hw t v) = some ⟨v,hv⟩ := by
  classical
  unfold frontierEncode
  rw [dite_eq_left hv]
  unfold frontierDecode
  have he : 2 ≤ ((frontierOrder B t).symm ⟨v,hv⟩).val + 2 ∧
      ((frontierOrder B t).symm ⟨v,hv⟩).val + 2 - 2 < (pathFrontier B t).card := by
    have := ((frontierOrder B t).symm ⟨v,hv⟩).isLt
    omega
  rw [dite_eq_left he]
  congr 1
  have hind : (⟨((frontierOrder B t).symm ⟨v,hv⟩).val + 2 - 2, he.2⟩ :
      Fin (pathFrontier B t).card) = (frontierOrder B t).symm ⟨v,hv⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hind, OrderIso.apply_symm_apply]

private theorem encode_ne_accept {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (t : ℕ) (v : Fin B.size) (hv : v ∈ pathFrontier B t) :
    frontierEncode B W hw t v ≠ acceptSlot W := by
  classical
  unfold frontierEncode
  rw [dite_eq_left hv]
  intro he
  have h := congrArg Fin.val he
  change _ + 2 = 1 at h
  omega

private theorem encode_ne_reject {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (t : ℕ) (v : Fin B.size) (hv : v ∈ pathFrontier B t) :
    frontierEncode B W hw t v ≠ rejectSlot W := by
  classical
  unfold frontierEncode
  rw [dite_eq_left hv]
  intro he
  have h := congrArg Fin.val he
  change _ + 2 = 0 at h
  omega

/-- The layered node simulating a frontier vertex, with successors encoded at the next level. -/
def activeNode {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (t : ℕ) (v : Fin B.size) : HolzerBranchNode n (W+2) :=
  match B.nodes v with
  | .query i l r => .query i (frontierEncode B W hw (t+1) l) (frontierEncode B W hw (t+1) r)
  | .split l r => .split (frontierEncode B W hw (t+1) l) (frontierEncode B W hw (t+1) r)
  | .relay a => .relay (frontierEncode B W hw (t+1) a)
  | .accept => .relay (acceptSlot W)
  | .reject => .relay (rejectSlot W)

/-- The node of slot `s` at level `t` of the frontier program. -/
def frontierNode {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (t : ℕ) (s : Fin (W+2)) : HolzerBranchNode n (W+2) :=
  if s = acceptSlot W then .relay s
  else match frontierDecode B W t s with
    | some v => activeNode B W hw t v
    | none => .relay (rejectSlot W)

/-- A time-indexed simulation of a DAG with frontier bound W and path-length
bound d, with two additional slots to store terminal outcomes. -/
def frontierLayered {n : ℕ} (B : HolzerDagProgram n) (W d : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) : HolzerLayeredProgram n :=
  ⟨W+2, d+1, frontierEncode B W hw 0 B.start, {acceptSlot W},
    fun t s => frontierNode B W hw t.val s⟩

private theorem frontierNode_encode {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (t : ℕ) (v : Fin B.size) (hv : v ∈ pathFrontier B t) :
    frontierNode B W hw t (frontierEncode B W hw t v) = activeNode B W hw t v := by
  rw [frontierNode, ite_eq_right (encode_ne_accept B W hw t v hv),
    decode_encode B W hw t v hv]

private theorem frontierNode_accept {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) (t : ℕ) :
    frontierNode B W hw t (acceptSlot W) = .relay (acceptSlot W) := by
  simp [frontierNode]

private theorem frontierNode_reject {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) (t : ℕ) :
    frontierNode B W hw t (rejectSlot W) = .relay (rejectSlot W) := by
  unfold frontierNode
  rw [ite_eq_right (show rejectSlot W ≠ acceptSlot W by
    intro h
    have he := congrArg Fin.val h
    change 0 = 1 at he
    omega)]
  simp [frontierDecode, rejectSlot]

private theorem dagStep_edge {n : ℕ} (B : HolzerDagProgram n) (x : Fin n → Bool)
    (u v : Fin B.size) (h : HolzerDagStep B x u v) : HolzerDagEdge B u v := by
  unfold HolzerDagStep at h
  unfold HolzerDagEdge
  generalize B.nodes u = nd at h ⊢
  cases nd with
  | query i l r =>
    cases hx : x i
    · exact Or.inl (by simpa [hx] using h)
    · exact Or.inr (by simpa [hx] using h)
  | split l r | relay a | accept | reject => exact h

private theorem successor_frontier {n : ℕ} (B : HolzerDagProgram n)
    (t : ℕ) {u v : Fin B.size} (hu : u ∈ pathFrontier B t)
    (he : HolzerDagEdge B u v) :
    v ∈ pathFrontier B (t+1) :=
  (mem_pathFrontier B _ _).mpr ⟨u,(mem_pathFrontier B _ _).mp hu,he⟩

private theorem active_step {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) (x : Fin n → Bool)
    (t : ℕ) (u v : Fin B.size) (h : HolzerDagStep B x u v) :
    HolzerBranchStep x (activeNode B W hw t u) (frontierEncode B W hw (t+1) v) := by
  unfold HolzerDagStep at h
  unfold activeNode
  generalize B.nodes u = nd at h ⊢
  cases nd with
  | query i l r =>
    cases hx : x i
    · have he : v = l := by simpa [hx] using h
      subst v
      simp [HolzerBranchStep, hx]
    · have he : v = r := by simpa [hx] using h
      subst v
      simp [HolzerBranchStep, hx]
  | split l r =>
    rcases h with he | he
    · subst v
      exact Or.inl rfl
    · subst v
      exact Or.inr rfl
  | relay a =>
    change v = a at h
    subst v
    rfl
  | accept => exact h.elim
  | reject => exact h.elim

private theorem active_step_cases {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) (x : Fin n → Bool)
    (t : ℕ) (u : Fin B.size) (s : Fin (W+2))
    (h : HolzerBranchStep x (activeNode B W hw t u) s) :
    (s = acceptSlot W ∧ B.nodes u = .accept) ∨
    s = rejectSlot W ∨
    ∃ v, HolzerDagStep B x u v ∧ s = frontierEncode B W hw (t+1) v := by
  unfold activeNode at h
  unfold HolzerDagStep
  generalize B.nodes u = nd at h ⊢
  cases nd with
  | query i l r =>
    right
    right
    cases hx : x i
    · exact ⟨l, by simp [hx], by simpa [HolzerBranchStep, hx] using h⟩
    · exact ⟨r, by simp [hx], by simpa [HolzerBranchStep, hx] using h⟩
  | split l r =>
    right
    right
    change s = frontierEncode B W hw (t+1) l ∨ s = frontierEncode B W hw (t+1) r at h
    rcases h with hl | hr
    · exact ⟨l, Or.inl rfl, hl⟩
    · exact ⟨r, Or.inr rfl, hr⟩
  | relay a =>
    exact Or.inr (Or.inr ⟨a, rfl, h⟩)
  | accept =>
    exact Or.inl ⟨h,rfl⟩
  | reject =>
    exact Or.inr (Or.inl h)

private theorem frontierLayered_sound {n : ℕ} (B : HolzerDagProgram n) (W d : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) (x : Fin n → Bool)
    (t : ℕ) (s : Fin (W+2)) (hr : HolzerBPReach (frontierLayered B W d hw) x t s) :
    (s = acceptSlot W ∧ HolzerDagAccepts B x) ∨
    s = rejectSlot W ∨
    ∃ v, v ∈ pathFrontier B t ∧
      Relation.ReflTransGen (HolzerDagStep B x) B.start v ∧ s = frontierEncode B W hw t v := by
  induction t generalizing s with
  | zero =>
    right
    right
    exact ⟨B.start,(mem_pathFrontier B _ _).mpr rfl,.refl,hr⟩
  | succ t ih =>
    obtain ⟨_ht,u,hu,hstep⟩ := hr
    change HolzerBranchStep x (frontierNode B W hw t u) s at hstep
    rcases ih u hu with ⟨he,ha⟩ | he | ⟨v,hv,hpath,he⟩
    · subst u
      rw [frontierNode_accept] at hstep
      exact Or.inl ⟨hstep,ha⟩
    · subst u
      rw [frontierNode_reject] at hstep
      exact Or.inr (Or.inl hstep)
    · subst u
      rw [frontierNode_encode B W hw t v hv] at hstep
      rcases active_step_cases B W hw x t v s hstep with ⟨he,ha⟩ | he | ⟨z,hz,he⟩
      · exact Or.inl ⟨he,⟨v,hpath,ha⟩⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨z,successor_frontier B t hv (dagStep_edge B x v z hz),
          hpath.tail hz,he⟩)

private theorem frontierLayered_complete {n : ℕ} (B : HolzerDagProgram n) (W d : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (hd : ∀ t v, holzerDagReachAt B t v → t ≤ d)
    (x : Fin n → Bool) (v : Fin B.size)
    (hpath : Relation.ReflTransGen (HolzerDagStep B x) B.start v) :
    ∃ t, v ∈ pathFrontier B t ∧
      HolzerBPReach (frontierLayered B W d hw) x t (frontierEncode B W hw t v) := by
  induction hpath with
  | refl => exact ⟨0,(mem_pathFrontier B _ _).mpr rfl,rfl⟩
  | @tail u v _ hstep ih =>
    obtain ⟨t,hu,hr⟩ := ih
    have hv := successor_frontier B t hu (dagStep_edge B x u v hstep)
    have ht := hd (t+1) v ((mem_pathFrontier B _ _).mp hv)
    refine ⟨t+1,hv,?_⟩
    refine ⟨by change t < d+1; omega,_,hr,?_⟩
    change HolzerBranchStep x (frontierNode B W hw t (frontierEncode B W hw t u))
      (frontierEncode B W hw (t+1) v)
    rw [frontierNode_encode B W hw t u hu]
    exact active_step B W hw x t u v hstep

private theorem accept_persistent {n : ℕ} (B : HolzerDagProgram n) (W d : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) (x : Fin n → Bool)
    (t r : ℕ) (htr : t ≤ r) (hr : r ≤ d+1)
    (h : HolzerBPReach (frontierLayered B W d hw) x t (acceptSlot W)) :
    HolzerBPReach (frontierLayered B W d hw) x r (acceptSlot W) := by
  induction r with
  | zero =>
    have he : t = 0 := by omega
    simpa [he] using h
  | succ r ih =>
    by_cases he : t = r+1
    · simpa [he] using h
    · have hp := ih (by omega) (by omega)
      refine ⟨by change r < d+1; omega,_,hp,?_⟩
      change HolzerBranchStep x (frontierNode B W hw r (acceptSlot W)) (acceptSlot W)
      rw [frontierNode_accept]
      rfl

/-- The layered simulation has the same language as the original DAG. -/
theorem frontierLayered_accepts {n : ℕ} (B : HolzerDagProgram n) (W d : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (hd : ∀ t v, holzerDagReachAt B t v → t ≤ d)
    (x : Fin n → Bool) :
    HolzerBPAccepts (frontierLayered B W d hw) x ↔ HolzerDagAccepts B x := by
  constructor
  · rintro ⟨s,hs,ha⟩
    change s ∈ ({acceptSlot W} : Finset (Fin (W+2))) at ha
    have he := Finset.mem_singleton.mp ha
    subst s
    rcases frontierLayered_sound B W d hw x (d+1) (acceptSlot W) hs with h | h | ⟨v,hv,_,_⟩
    · exact h.2
    · have he := congrArg Fin.val h
      change 1 = 0 at he
      omega
    · have ht := hd (d+1) v ((mem_pathFrontier B _ _).mp hv)
      omega
  · rintro ⟨v,hv,ha⟩
    obtain ⟨t,ht,hr⟩ := frontierLayered_complete B W d hw hd x v hv
    have ht' := hd t v ((mem_pathFrontier B _ _).mp ht)
    have hp : HolzerBPReach (frontierLayered B W d hw) x (t+1) (acceptSlot W) := by
      refine ⟨by change t < d+1; omega,_,hr,?_⟩
      change HolzerBranchStep x (frontierNode B W hw t (frontierEncode B W hw t v)) (acceptSlot W)
      rw [frontierNode_encode B W hw t v ht]
      simp [activeNode, ha, HolzerBranchStep]
    refine ⟨acceptSlot W,accept_persistent B W d hw x (t+1) (d+1) (by omega) le_rfl hp,?_⟩
    exact Finset.mem_singleton_self _

private theorem active_ne_split {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (hdet : HolzerDagDeterministic B) (t : ℕ) (v : Fin B.size)
    (a b : Fin (W+2)) : activeNode B W hw t v ≠ .split a b := by
  unfold activeNode
  have h := hdet v
  generalize B.nodes v = nd at h ⊢
  cases nd <;> first | exact h.elim | (intro he; cases he)

private theorem frontierNode_ne_split {n : ℕ} (B : HolzerDagProgram n) (W : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W)
    (hdet : HolzerDagDeterministic B) (t : ℕ) (s a b : Fin (W+2)) :
    frontierNode B W hw t s ≠ .split a b := by
  by_cases hs : s = acceptSlot W
  · rw [frontierNode, ite_eq_left hs]
    intro he
    cases he
  · rw [frontierNode, ite_eq_right hs]
    generalize frontierDecode B W t s = ov
    cases ov with
    | none =>
      intro he
      cases he
    | some v => exact active_ne_split B W hw hdet t v.val a b

/-- The simulation introduces no existential choices at deterministic vertices. -/
theorem frontierLayered_det {n : ℕ} (B : HolzerDagProgram n) (W d : ℕ)
    (hw : ∀ t, (pathFrontier B t).card ≤ W) (hdet : HolzerDagDeterministic B) :
    HolzerBPDeterministic (frontierLayered B W d hw) := by
  intro t s
  have hne (a b : Fin (frontierLayered B W d hw).width) :
      (frontierLayered B W d hw).nodes t s ≠ .split a b :=
    frontierNode_ne_split B W hw hdet t.val s a b
  generalize (frontierLayered B W d hw).nodes t s = nd at hne ⊢
  cases nd with
  | split a b => exact (hne a b rfl).elim
  | query i a b => exact True.intro
  | relay a => exact True.intro

end

end Agafonov.Closing.Holzer3
