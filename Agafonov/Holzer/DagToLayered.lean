module
public import Agafonov.Holzer.ComplexityStatement
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Ordered branching programs as layered branching programs

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Theorem 13.

An ordered program of size m is scheduled in m layers of width m.
Only the node whose index equals the current layer executes its
original instruction. All other slots wait, and both terminal
outcomes wait forever. The accepting slots are precisely the
original accepting nodes.

The two reachability invariants are that every layered prefix
projects to a DAG path, and every reachable DAG node can be reached
at the layer numbered by that node. The latter uses strict increase
along every actual DAG edge. Together with terminal waiting these
invariants give exact acceptance at depth exhaustion.
-/

namespace Agafonov.Holzer

private def dagActive {n : ℕ} (B : HolzerDagProgram n) (s : Fin B.size) :
    HolzerBranchNode n B.size :=
  match B.nodes s with
  | .query i l r => .query i l r
  | .split l r => .split l r
  | .relay a => .relay a
  | .accept => .relay s
  | .reject => .relay s

private def dagLayerNode {n : ℕ} (B : HolzerDagProgram n)
    (t s : Fin B.size) : HolzerBranchNode n B.size :=
  if t = s then dagActive B s else .relay s

/-- Theorem 13: schedule each original node exactly once, preserving
the full node set as the slots of every layer. -/
private noncomputable def dagLayered {n : ℕ} (B : HolzerDagProgram n) :
    HolzerLayeredProgram n := by
  classical
  exact {
    width := B.size
    depth := B.size
    start := B.start
    final := Finset.univ.filter (fun s => B.nodes s = .accept)
    nodes := dagLayerNode B }

private theorem dagLayered_accept_slot {n : ℕ} (B : HolzerDagProgram n)
    (s : Fin B.size) :
    s ∈ (dagLayered B).final ↔ B.nodes s = .accept := by
  classical
  change s ∈ Finset.univ.filter (fun v : Fin B.size => B.nodes v = .accept) ↔
    B.nodes s = .accept
  simp

/-- A step selected by the input is one of the possible DAG edges
(Theorem 13). -/
private theorem dagStep_edge {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (u v : Fin B.size)
    (h : HolzerDagStep B x u v) : HolzerDagEdge B u v := by
  unfold HolzerDagStep at h
  unfold HolzerDagEdge
  generalize B.nodes u = nd at h ⊢
  cases nd with
  | query i l r =>
      change v = (if x i then r else l) at h
      split at h
      · exact Or.inr h
      · exact Or.inl h
  | split l r => exact h
  | relay a => exact h
  | accept => exact h
  | reject => exact h

private theorem dagStep_lt {n : ℕ} (B : HolzerDagProgram n)
    (ho : HolzerDagOrdered B) (x : Fin n → Bool) (u v : Fin B.size)
    (h : HolzerDagStep B x u v) : u.val < v.val :=
  ho u v (dagStep_edge B x u v h)

private theorem dagActive_step {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (u v : Fin B.size)
    (h : HolzerDagStep B x u v) :
    HolzerBranchStep x (dagActive B u) v := by
  unfold HolzerDagStep at h
  unfold dagActive
  generalize B.nodes u = nd at h ⊢
  cases nd with
  | query i l r => exact h
  | split l r => exact h
  | relay a => exact h
  | accept => exact False.elim h
  | reject => exact False.elim h

private theorem dagActive_sound {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (u v : Fin B.size)
    (h : HolzerBranchStep x (dagActive B u) v) :
    v = u ∨ HolzerDagStep B x u v := by
  unfold dagActive at h
  unfold HolzerDagStep
  generalize B.nodes u = nd at h ⊢
  cases nd with
  | query i l r => exact Or.inr h
  | split l r => exact Or.inr h
  | relay a => exact Or.inr h
  | accept => exact Or.inl h
  | reject => exact Or.inl h

private theorem dagLayerStep_sound {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (t u v : Fin B.size)
    (h : HolzerBranchStep x (dagLayerNode B t u) v) :
    v = u ∨ HolzerDagStep B x u v := by
  unfold dagLayerNode at h
  split at h
  · exact dagActive_sound B x u v h
  · exact Or.inl h

/-- Soundness of every scheduled prefix: removing waiting steps
leaves a DAG path from the original start (Theorem 13). -/
private theorem dagLayered_sound {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (t : ℕ) (s : Fin B.size)
    (h : HolzerBPReach (dagLayered B) x t s) :
    Relation.ReflTransGen (HolzerDagStep B x) B.start s := by
  induction t generalizing s with
  | zero =>
      change s = B.start at h
      subst s
      exact Relation.ReflTransGen.refl
  | succ t ih =>
      change ∃ (ht : t < B.size) (u : Fin B.size),
        HolzerBPReach (dagLayered B) x t u ∧
          HolzerBranchStep x (dagLayerNode B ⟨t,ht⟩ u) s at h
      obtain ⟨ht,u,hu,hs⟩ := h
      have hp := ih u hu
      rcases dagLayerStep_sound B x ⟨t,ht⟩ u s hs with he | he
      · rw [he]
        exact hp
      · exact hp.tail he

/-- A nonterminal slot can wait until its scheduled layer, while
either terminal slot can wait through every remaining layer
(Theorem 13). No assumption about the input assignment is needed. -/
private theorem dagLayered_wait {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (s : Fin B.size) (t u : ℕ)
    (htu : t ≤ u) (hu : u ≤ B.size)
    (hw : u ≤ s.val ∨ (B.nodes s = .accept ∨ B.nodes s = .reject))
    (hr : HolzerBPReach (dagLayered B) x t s) :
    HolzerBPReach (dagLayered B) x u s := by
  induction u with
  | zero =>
      have he : t = 0 := by omega
      subst t
      exact hr
  | succ u ih =>
      by_cases he : t = u+1
      · rw [← he]
        exact hr
      · have htu' : t ≤ u := by omega
        have hlt : u < B.size := hu
        have hw' : u ≤ s.val ∨ (B.nodes s = .accept ∨ B.nodes s = .reject) := by
          rcases hw with hs | hs
          · exact Or.inl (Nat.le_trans (Nat.le_succ u) hs)
          · exact Or.inr hs
        have hp := ih htu' (Nat.le_of_lt hlt) hw'
        refine ⟨hlt,s,hp,?_⟩
        change HolzerBranchStep x (dagLayerNode B ⟨u,hlt⟩ s) s
        by_cases hmatch : (⟨u,hlt⟩ : Fin B.size) = s
        · rcases hw with hle | hterm
          · have hval : u = s.val :=
              congrArg (fun v : Fin B.size => v.val) hmatch
            exact (show False by omega).elim
          · rcases hterm with ha | ha
            · simp only [dagLayerNode, ite_eq_left hmatch, dagActive, ha, HolzerBranchStep]
            · simp only [dagLayerNode, ite_eq_left hmatch, dagActive, ha, HolzerBranchStep]
        · simp only [dagLayerNode, ite_eq_right hmatch, HolzerBranchStep]

/-- Execute a real DAG edge precisely at the source's numbered layer
(Theorem 13). -/
private theorem dagLayered_step_at {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (u v : Fin B.size)
    (h : HolzerDagStep B x u v)
    (hr : HolzerBPReach (dagLayered B) x u.val u) :
    HolzerBPReach (dagLayered B) x (u.val+1) v := by
  refine ⟨u.isLt,u,hr,?_⟩
  change HolzerBranchStep x (dagLayerNode B ⟨u.val,u.isLt⟩ u) v
  have he : (⟨u.val,u.isLt⟩ : Fin B.size) = u := Fin.ext rfl
  rw [dagLayerNode, ite_eq_left he]
  exact dagActive_step B x u v h

/-- Completeness at the node's own layer. Each actual edge strictly
increases the index, so the target has not missed its scheduled
instruction (Theorem 13). -/
private theorem dagLayered_reach_at {n : ℕ} (B : HolzerDagProgram n)
    (ho : HolzerDagOrdered B) (x : Fin n → Bool) (s : Fin B.size)
    (h : Relation.ReflTransGen (HolzerDagStep B x) B.start s) :
    HolzerBPReach (dagLayered B) x s.val s := by
  induction h with
  | refl =>
      exact dagLayered_wait B x B.start 0 B.start.val (Nat.zero_le _)
        (Nat.le_of_lt B.start.isLt) (Or.inl le_rfl) rfl
  | @tail u v _ hs ih =>
      have huv := dagStep_lt B ho x u v hs
      have hp := dagLayered_step_at B x u v hs ih
      exact dagLayered_wait B x v (u.val+1) v.val (Nat.succ_le_of_lt huv)
        (Nat.le_of_lt v.isLt) (Or.inl le_rfl) hp

/-- Exact acceptance after all m scheduled layers, including when
the start node is already terminal (Theorem 13). -/
private theorem dagLayered_accepts {n : ℕ} (B : HolzerDagProgram n)
    (ho : HolzerDagOrdered B) (x : Fin n → Bool) :
    HolzerBPAccepts (dagLayered B) x ↔ HolzerDagAccepts B x := by
  constructor
  · rintro ⟨s,hs,ha⟩
    exact ⟨s,dagLayered_sound B x B.size s hs,
      (dagLayered_accept_slot B s).mp ha⟩
  · rintro ⟨s,hs,ha⟩
    have hp := dagLayered_reach_at B ho x s hs
    have hreach := dagLayered_wait B x s s.val B.size (Nat.le_of_lt s.isLt)
      le_rfl (Or.inr (Or.inl ha)) hp
    exact ⟨s,hreach,(dagLayered_accept_slot B s).mpr ha⟩

private theorem dagLayerNode_ne_split {n : ℕ} (B : HolzerDagProgram n)
    (hd : HolzerDagDeterministic B) (t s : Fin B.size) (a b : Fin B.size) :
    dagLayerNode B t s ≠ .split a b := by
  unfold dagLayerNode
  split
  · unfold dagActive
    have hs := hd s
    generalize B.nodes s = nd at hs ⊢
    cases nd <;> first | exact hs.elim | (intro h; cases h)
  · intro h
    cases h

/-- Scheduling adds only relays and hence preserves determinism
at every slot, reachable or not (Theorem 13). -/
private theorem dagLayered_det {n : ℕ} (B : HolzerDagProgram n)
    (hd : HolzerDagDeterministic B) : HolzerBPDeterministic (dagLayered B) := by
  intro t s
  have hn : (dagLayered B).nodes t s = dagLayerNode B t s := rfl
  rw [hn]
  have hne := dagLayerNode_ne_split B hd t s
  generalize dagLayerNode B t s = z at hne ⊢
  cases z with
  | split a b => exact (hne a b rfl).elim
  | query i l r => exact True.intro
  | relay a => exact True.intro

/-- Theorem 13, DAG-to-layered direction. A polynomial-size family
gives a positive width exponent and polynomial depth with constants
uniform in the input length. Waiting does not require an input
variable, so the construction also covers the empty word. -/
theorem HolzerDagToLayeredStatement_holds : HolzerDagToLayeredStatement := by
  intro det L hL
  obtain ⟨B,C,e,hB,hLang⟩ := hL
  have hp : 0 < (2 : ℕ)^e := Nat.pow_pos (by decide)
  refine ⟨e+1,Nat.succ_pos e,?_⟩
  refine ⟨Nat.succ_pos e,fun n => dagLayered (B n),C+1,(C+1)*2^e,e,
    Nat.succ_pos C,Nat.mul_pos (Nat.succ_pos C) hp,?_,?_⟩
  · intro n
    have hm : (B n).size ≤ C*(n+2)^e := (hB n).1
    refine ⟨?_,?_,?_⟩
    · change (B n).size ≤ (C+1)*(n+2)^(e+1)
      calc
        (B n).size ≤ C*(n+2)^e := hm
        _ ≤ (C+1)*(n+2)^e := Nat.mul_le_mul_right _ (Nat.le_succ C)
        _ ≤ (C+1)*(n+2)^(e+1) := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_of_le (by omega : 1 < n+2) (Nat.le_succ e))
    · change (B n).size ≤ (C+1)*2^e*(n+1)^e
      calc
        (B n).size ≤ C*(n+2)^e := hm
        _ ≤ (C+1)*(2*(n+1))^e := Nat.mul_le_mul (Nat.le_succ C)
          (Nat.pow_le_pow_left (by omega : n+2 ≤ 2*(n+1)) e)
        _ = (C+1)*2^e*(n+1)^e := by rw [mul_pow, ← Nat.mul_assoc]
    · intro hd
      exact dagLayered_det (B n) ((hB n).2.2 hd)
  · intro w
    exact (hLang w).trans
      (dagLayered_accepts (B w.length) (hB w.length).2.1 (HolzerBPInput w)).symm

end Agafonov.Holzer
