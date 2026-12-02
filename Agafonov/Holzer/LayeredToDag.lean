import Agafonov.Holzer.ComplexityStatement

/-!
# From layered branching programs to ordered acyclic programs

Holzer, Multi-head finite automata: data-independent versus
data-dependent computations, TCS 286 (2002), Theorem 13.
The node in layer t and slot s is numbered t * width + s.
Only the last layer contains terminal nodes. This construction
also handles programs of depth zero and inputs of length zero.
-/

namespace Agafonov.Holzer

private theorem dag_width_pos {n : ℕ} (B : HolzerLayeredProgram n) :
    0 < B.width :=
  Nat.zero_lt_of_lt B.start.isLt

private def dagIndex {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    Fin ((B.depth+1)*B.width) := by
  refine ⟨t*B.width+s.val,?_⟩
  have hs := s.isLt
  have hm : (t+1)*B.width ≤ (B.depth+1)*B.width :=
    Nat.mul_le_mul_right B.width (Nat.succ_le_succ ht)
  rw [Nat.succ_mul] at hm
  omega

private def dagLayer {n : ℕ} (B : HolzerLayeredProgram n)
    (v : Fin ((B.depth+1)*B.width)) : ℕ :=
  v.val/B.width

private def dagSlot {n : ℕ} (B : HolzerLayeredProgram n)
    (v : Fin ((B.depth+1)*B.width)) : Fin B.width :=
  ⟨v.val%B.width,Nat.mod_lt _ (dag_width_pos B)⟩

private theorem dag_layer_le {n : ℕ} (B : HolzerLayeredProgram n)
    (v : Fin ((B.depth+1)*B.width)) : dagLayer B v ≤ B.depth := by
  have h := (Nat.div_lt_iff_lt_mul (dag_width_pos B)).mpr v.isLt
  exact Nat.le_of_lt_succ h

private theorem dag_layer_index {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    dagLayer B (dagIndex B t ht s) = t := by
  change (t*B.width+s.val)/B.width = t
  rw [Nat.add_comm (t*B.width) s.val,
    Nat.add_mul_div_right s.val t (dag_width_pos B),
    Nat.div_eq_of_lt s.isLt,Nat.zero_add]

private theorem dag_slot_index {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    dagSlot B (dagIndex B t ht s) = s := by
  apply Fin.ext
  exact Nat.mul_add_mod_of_lt s.isLt

private theorem dag_index_decode {n : ℕ} (B : HolzerLayeredProgram n)
    (v : Fin ((B.depth+1)*B.width)) :
    dagIndex B (dagLayer B v) (dag_layer_le B v) (dagSlot B v) = v :=
  Fin.ext (Nat.div_add_mod' v.val B.width)

private theorem dag_index_surj {n : ℕ} (B : HolzerLayeredProgram n)
    (v : Fin ((B.depth+1)*B.width)) :
    ∃ (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width),
      v = dagIndex B t ht s :=
  ⟨dagLayer B v,dag_layer_le B v,dagSlot B v,(dag_index_decode B v).symm⟩

private theorem dag_index_lt {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t < B.depth) (s r : Fin B.width) :
    dagIndex B t (Nat.le_of_lt ht) s <
      dagIndex B (t+1) (Nat.succ_le_of_lt ht) r := by
  change t*B.width+s.val < (t+1)*B.width+r.val
  have hs := s.isLt
  rw [Nat.succ_mul]
  omega

/-- Relocate all targets of an adjacent-layer node into the next
layer of the acyclic program (Holzer, Theorem 13). -/
private def dagPromote {n b c : ℕ} (enc : Fin b → Fin c) :
    HolzerBranchNode n b → HolzerDagNode n c
  | .query i l r => .query i (enc l) (enc r)
  | .split l r => .split (enc l) (enc r)
  | .relay r => .relay (enc r)

private def dagNodeAt {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (s : Fin B.width) :
    HolzerDagNode n ((B.depth+1)*B.width) :=
  if h : t < B.depth then
    dagPromote (dagIndex B (t+1) (Nat.succ_le_of_lt h)) (B.nodes ⟨t,h⟩ s)
  else if s ∈ B.final then .accept else .reject

/-- The layer-major ordered program has exactly one slot for each
layer and original slot, including the last layer (Theorem 13). -/
def holzerLayeredDag {n : ℕ} (B : HolzerLayeredProgram n) :
    HolzerDagProgram n where
  size := (B.depth+1)*B.width
  start := dagIndex B 0 (Nat.zero_le _) B.start
  nodes v := dagNodeAt B (dagLayer B v) (dagSlot B v)

private theorem dag_node_nonterminal {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t ≤ B.depth) (h : t < B.depth) (s : Fin B.width) :
    (holzerLayeredDag B).nodes (dagIndex B t ht s) =
      dagPromote (dagIndex B (t+1) (Nat.succ_le_of_lt h))
        (B.nodes ⟨t,h⟩ s) := by
  change dagNodeAt B (dagLayer B (dagIndex B t ht s))
    (dagSlot B (dagIndex B t ht s)) = _
  rw [dag_layer_index,dag_slot_index]
  simp only [dagNodeAt,dif_pos h]

private theorem dag_node_terminal {n : ℕ} (B : HolzerLayeredProgram n)
    (s : Fin B.width) :
    (holzerLayeredDag B).nodes (dagIndex B B.depth le_rfl s) =
      (if s ∈ B.final then HolzerDagNode.accept else HolzerDagNode.reject) := by
  change dagNodeAt B (dagLayer B (dagIndex B B.depth le_rfl s))
    (dagSlot B (dagIndex B B.depth le_rfl s)) = _
  rw [dag_layer_index,dag_slot_index]
  simp only [dagNodeAt,dif_neg (Nat.lt_irrefl B.depth)]
  rfl

private theorem dag_promote_edge {n b : ℕ} (D : HolzerDagProgram n)
    (enc : Fin b → Fin D.size) (z : HolzerBranchNode n b)
    (u v : Fin D.size) (hn : D.nodes u = dagPromote enc z)
    (he : HolzerDagEdge D u v) : ∃ s, v = enc s := by
  unfold HolzerDagEdge at he
  rw [hn] at he
  cases z with
  | query i l r =>
      have hh : v = enc l ∨ v = enc r := he
      rcases hh with hl | hr
      · exact ⟨l,hl⟩
      · exact ⟨r,hr⟩
  | split l r =>
      have hh : v = enc l ∨ v = enc r := he
      rcases hh with hl | hr
      · exact ⟨l,hl⟩
      · exact ⟨r,hr⟩
  | relay s =>
      exact ⟨s,he⟩

private theorem dag_promote_step {n b : ℕ} (D : HolzerDagProgram n)
    (enc : Fin b → Fin D.size) (z : HolzerBranchNode n b)
    (x : Fin n → Bool) (u v : Fin D.size)
    (hn : D.nodes u = dagPromote enc z) :
    HolzerDagStep D x u v ↔
      ∃ s, v = enc s ∧ HolzerBranchStep x z s := by
  unfold HolzerDagStep
  rw [hn]
  cases z with
  | query i l r =>
      have hm : (if x i then enc r else enc l) = enc (if x i then r else l) := by
        cases x i with
        | false => rfl
        | true => rfl
      change (v = (if x i then enc r else enc l)) ↔
        ∃ s, v = enc s ∧ s = (if x i then r else l)
      rw [hm]
      constructor
      · intro he
        exact ⟨_,he,rfl⟩
      · rintro ⟨s,hs,he⟩
        exact hs.trans (congrArg enc he)
  | split l r =>
      constructor
      · intro he
        have hh : v = enc l ∨ v = enc r := he
        rcases hh with hl | hr
        · exact ⟨l,hl,Or.inl rfl⟩
        · exact ⟨r,hr,Or.inr rfl⟩
      · rintro ⟨s,hs,he⟩
        have hh : s = l ∨ s = r := he
        rcases hh with hl | hr
        · exact Or.inl (hs.trans (congrArg enc hl))
        · exact Or.inr (hs.trans (congrArg enc hr))
  | relay r =>
      constructor
      · intro he
        exact ⟨r,he,rfl⟩
      · rintro ⟨s,hs,he⟩
        exact hs.trans (congrArg enc (show s = r from he))

private theorem dag_promote_det {n b c : ℕ} (enc : Fin b → Fin c)
    (z : HolzerBranchNode n b)
    (h : match z with | .split _ _ => False | _ => True) :
    (match dagPromote enc z with | .split _ _ => False | _ => True) := by
  cases z with
  | query i l r => exact True.intro
  | split l r => exact h
  | relay s => exact True.intro

private theorem dag_promote_not_accept {n b c : ℕ} (enc : Fin b → Fin c)
    (z : HolzerBranchNode n b) : dagPromote enc z ≠ .accept := by
  cases z with
  | query i l r =>
      intro h
      cases h
  | split l r =>
      intro h
      cases h
  | relay s =>
      intro h
      cases h

private theorem dag_terminal_no_edge {n : ℕ} (B : HolzerLayeredProgram n)
    (s : Fin B.width) (v : Fin (holzerLayeredDag B).size) :
    ¬ HolzerDagEdge (holzerLayeredDag B) (dagIndex B B.depth le_rfl s) v := by
  intro he
  unfold HolzerDagEdge at he
  rw [dag_node_terminal] at he
  by_cases hs : s ∈ B.final
  · simp only [if_pos hs] at he
  · simp only [if_neg hs] at he

private theorem dag_terminal_no_step {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (s : Fin B.width) (v : Fin (holzerLayeredDag B).size) :
    ¬ HolzerDagStep (holzerLayeredDag B) x (dagIndex B B.depth le_rfl s) v := by
  intro he
  unfold HolzerDagStep at he
  rw [dag_node_terminal] at he
  by_cases hs : s ∈ B.final
  · simp only [if_pos hs] at he
  · simp only [if_neg hs] at he

/-- Every possible edge strictly increases the layer-major index
(Holzer, Theorem 13). -/
theorem holzerLayeredDag_ordered {n : ℕ} (B : HolzerLayeredProgram n) :
    HolzerDagOrdered (holzerLayeredDag B) := by
  intro u v he
  obtain ⟨t,ht,s,hu⟩ := dag_index_surj B u
  rw [hu] at he ⊢
  by_cases h : t < B.depth
  · obtain ⟨r,hr⟩ := dag_promote_edge (holzerLayeredDag B)
      (dagIndex B (t+1) (Nat.succ_le_of_lt h)) (B.nodes ⟨t,h⟩ s)
      _ v (dag_node_nonterminal B t ht h s) he
    rw [hr]
    exact dag_index_lt B t h s r
  · have ht' : t = B.depth := by omega
    subst t
    exact (dag_terminal_no_edge B s v he).elim

/-- Determinism is preserved, including unreachable slots and
terminal nodes (Holzer, Theorem 13). -/
theorem holzerLayeredDag_deterministic {n : ℕ} (B : HolzerLayeredProgram n)
    (hd : HolzerBPDeterministic B) :
    HolzerDagDeterministic (holzerLayeredDag B) := by
  intro v
  obtain ⟨t,ht,s,hv⟩ := dag_index_surj B v
  rw [hv]
  by_cases h : t < B.depth
  · rw [dag_node_nonterminal B t ht h s]
    have hs := hd ⟨t,h⟩ s
    generalize B.nodes ⟨t,h⟩ s = z at hs ⊢
    cases z with
    | query i l r => exact True.intro
    | split l r => exact hs.elim
    | relay a => exact True.intro
  · have ht' : t = B.depth := by omega
    subst t
    rw [dag_node_terminal]
    by_cases hs : s ∈ B.final
    · rw [if_pos hs]
      exact True.intro
    · rw [if_neg hs]
      exact True.intro

private theorem dag_step_at {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ B.depth) (h : t < B.depth)
    (s : Fin B.width) (v : Fin (holzerLayeredDag B).size) :
    HolzerDagStep (holzerLayeredDag B) x (dagIndex B t ht s) v ↔
      ∃ r, v = dagIndex B (t+1) (Nat.succ_le_of_lt h) r ∧
        HolzerBranchStep x (B.nodes ⟨t,h⟩ s) r :=
  dag_promote_step (holzerLayeredDag B)
    (dagIndex B (t+1) (Nat.succ_le_of_lt h)) (B.nodes ⟨t,h⟩ s)
    x _ v (dag_node_nonterminal B t ht h s)

private theorem dag_step_target {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ B.depth)
    (s : Fin B.width) (v : Fin (holzerLayeredDag B).size)
    (he : HolzerDagStep (holzerLayeredDag B) x (dagIndex B t ht s) v) :
    ∃ (h : t < B.depth) (r : Fin B.width),
      v = dagIndex B (t+1) (Nat.succ_le_of_lt h) r ∧
      HolzerBranchStep x (B.nodes ⟨t,h⟩ s) r := by
  by_cases h : t < B.depth
  · obtain ⟨r,hr,hs⟩ := (dag_step_at B x t ht h s v).mp he
    exact ⟨h,r,hr,hs⟩
  · have ht' : t = B.depth := by omega
    subst t
    exact (dag_terminal_no_step B x s v he).elim

private theorem dag_reach_of_layer {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (t : ℕ) :
    ∀ (ht : t ≤ B.depth) (s : Fin B.width), HolzerBPReach B x t s →
      Relation.ReflTransGen (HolzerDagStep (holzerLayeredDag B) x)
        (holzerLayeredDag B).start (dagIndex B t ht s) := by
  induction t with
  | zero =>
      intro ht s hs
      have he : s = B.start := hs
      subst s
      exact Relation.ReflTransGen.refl
  | succ t ih =>
      intro ht s hs
      obtain ⟨h,r,hr,he⟩ := hs
      have hreach := ih (Nat.le_of_lt h) r hr
      have hstep := (dag_step_at B x t (Nat.le_of_lt h) h r
        (dagIndex B (t+1) ht s)).mpr ⟨s,rfl,he⟩
      exact hreach.tail hstep

private theorem dag_reach_unpack {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) {v : Fin (holzerLayeredDag B).size}
    (hv : Relation.ReflTransGen (HolzerDagStep (holzerLayeredDag B) x)
      (holzerLayeredDag B).start v) :
    ∃ (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width),
      v = dagIndex B t ht s ∧ HolzerBPReach B x t s := by
  induction hv with
  | refl =>
      exact ⟨0,Nat.zero_le _,B.start,rfl,rfl⟩
  | @tail u v _ he ih =>
      obtain ⟨t,ht,s,hu,hs⟩ := ih
      rw [hu] at he
      obtain ⟨h,r,hr,hstep⟩ := dag_step_target B x t ht s v he
      exact ⟨t+1,Nat.succ_le_of_lt h,r,hr,⟨h,s,hs,hstep⟩⟩

private theorem dag_reach_iff {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    Relation.ReflTransGen (HolzerDagStep (holzerLayeredDag B) x)
      (holzerLayeredDag B).start (dagIndex B t ht s) ↔ HolzerBPReach B x t s := by
  constructor
  · intro he
    obtain ⟨u,hu,r,hi,hr⟩ := dag_reach_unpack B x he
    have htu : t = u := by
      have h := congrArg (dagLayer B) hi
      rw [dag_layer_index,dag_layer_index] at h
      exact h
    have hsr : s = r := by
      have h := congrArg (dagSlot B) hi
      rw [dag_slot_index,dag_slot_index] at h
      exact h
    subst u
    subst r
    exact hr
  · exact dag_reach_of_layer B x t ht s

private theorem dag_accept_at {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    (holzerLayeredDag B).nodes (dagIndex B t ht s) = .accept ↔
      t = B.depth ∧ s ∈ B.final := by
  by_cases h : t < B.depth
  · rw [dag_node_nonterminal B t ht h s]
    constructor
    · intro he
      exact (dag_promote_not_accept _ _ he).elim
    · intro he
      exact (Nat.ne_of_lt h he.1).elim
  · have ht' : t = B.depth := by omega
    subst t
    rw [dag_node_terminal]
    by_cases hs : s ∈ B.final
    · rw [if_pos hs]
      exact ⟨fun _ => ⟨rfl,hs⟩,fun _ => rfl⟩
    · rw [if_neg hs]
      constructor
      · intro he
        cases he
      · intro he
        exact (hs he.2).elim

/-- An assignment is accepted precisely when an accepting last-layer
slot is reachable. Each direction preserves the actual input queries
(Holzer, Theorem 13). -/
theorem holzerLayeredDag_accepts {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) :
    HolzerDagAccepts (holzerLayeredDag B) x ↔ HolzerBPAccepts B x := by
  constructor
  · rintro ⟨v,hv,ha⟩
    obtain ⟨t,ht,s,he,hs⟩ := dag_reach_unpack B x hv
    rw [he] at ha
    obtain ⟨ht',hf⟩ := (dag_accept_at B t ht s).mp ha
    subst t
    exact ⟨s,hs,hf⟩
  · rintro ⟨s,hs,hf⟩
    refine ⟨dagIndex B B.depth le_rfl s,?_,?_⟩
    · exact (dag_reach_iff B x B.depth le_rfl s).mpr hs
    · exact (dag_accept_at B B.depth le_rfl s).mpr ⟨rfl,hf⟩

private theorem dag_size_bound {n : ℕ} (B : HolzerLayeredProgram n)
    (C D k e : ℕ)
    (hw : B.width ≤ C*(n+2)^k) (hd : B.depth ≤ D*(n+1)^e) :
    (holzerLayeredDag B).size ≤ (C*(D+1))*(n+2)^(k+e) := by
  change (B.depth+1)*B.width ≤ (C*(D+1))*(n+2)^(k+e)
  have hp : (n+1)^e ≤ (n+2)^e :=
    Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) e
  have hone : 1 ≤ (n+2)^e := Nat.one_le_pow e (n+2) (by omega)
  have hdepth : B.depth+1 ≤ (D+1)*(n+2)^e := calc
    _ ≤ D*(n+1)^e+1 := Nat.add_le_add hd le_rfl
    _ ≤ D*(n+2)^e+(n+2)^e := Nat.add_le_add (Nat.mul_le_mul_left D hp) hone
    _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  calc
    _ ≤ ((D+1)*(n+2)^e)*(C*(n+2)^k) := Nat.mul_le_mul hdepth hw
    _ = _ := by rw [pow_add]; ac_rfl

/-- Holzer, Theorem 13, layered-to-acyclic direction: polynomial
width and depth give polynomial size, without changing the
determinism flag or the language. -/
theorem HolzerLayeredToDagStatement_holds : HolzerLayeredToDagStatement := by
  intro k det L hL
  obtain ⟨_hk,B,C,D,e,_hC,_hD,hbounds,hL⟩ := hL
  refine ⟨fun n => holzerLayeredDag (B n),C*(D+1),k+e,?_,?_⟩
  · intro n
    obtain ⟨hw,hd,hdet⟩ := hbounds n
    refine ⟨dag_size_bound (B n) C D k e hw hd,
      holzerLayeredDag_ordered (B n),?_⟩
    intro h
    exact holzerLayeredDag_deterministic (B n) (hdet h)
  · intro w
    exact (hL w).trans (holzerLayeredDag_accepts (B w.length) (HolzerBPInput w)).symm

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerLayeredDag_ordered
#print axioms Agafonov.Holzer.holzerLayeredDag_deterministic
#print axioms Agafonov.Holzer.holzerLayeredDag_accepts
#print axioms Agafonov.Holzer.HolzerLayeredToDagStatement_holds
