import Agafonov.Holzer.ComplexityStatement
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Projection completeness of ordered graph accessibility

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, Lemma 7
and the reduction used in Corollary 15.

An ordered DAG with s nodes is represented by an (s+2)-vertex
adjacency matrix. The extra vertices are a source and an accepting
sink. Every matrix entry is a Boolean constant or a signed input
variable. Substitution into a layered program preserves width, depth
and determinism; the square matrix expansion has polynomial length.
-/

namespace Agafonov.Holzer

/-- Lemma 7: one coordinate of a Boolean projection. A true sign
means a positive literal and a false sign means its negation. -/
inductive HolzerGapLiteral (n : ℕ) where
  | const (b : Bool)
  | literal (i : Fin n) (positive : Bool)

/-- Evaluate a projection coordinate on an assignment. -/
def HolzerGapLiteral.eval {n : ℕ} (x : Fin n → Bool) :
    HolzerGapLiteral n → Bool
  | .const b => b
  | .literal i positive => if positive then x i else !x i

private def gapNodeProjection {n b : ℕ} (v : HolzerDagNode n b)
    (j : ℕ) : HolzerGapLiteral n :=
  match v with
  | .query i l r =>
      if j = l.val + 1 then
        if j = r.val + 1 then .const true else .literal i false
      else if j = r.val + 1 then .literal i true else .const false
  | .split l r => .const (decide (j = l.val + 1 ∨ j = r.val + 1))
  | .relay a => .const (decide (j = a.val + 1))
  | .accept => .const (decide (j = b + 1))
  | .reject => .const false

private def gapNodeTarget {n b : ℕ} (x : Fin n → Bool)
    (v : HolzerDagNode n b) (j : ℕ) : Prop :=
  match v with
  | .query i l r => j = (if x i then r else l).val + 1
  | .split l r => j = l.val + 1 ∨ j = r.val + 1
  | .relay a => j = a.val + 1
  | .accept => j = b + 1
  | .reject => False

private theorem gap_node_projection_eval {n b : ℕ} (x : Fin n → Bool)
    (v : HolzerDagNode n b) (j : ℕ) :
    (gapNodeProjection v j).eval x = true ↔ gapNodeTarget x v j := by
  cases v with
  | query i l r =>
      by_cases hl : j = l.val + 1 <;> by_cases hr : j = r.val + 1 <;>
        cases hx : x i <;>
        simp_all [gapNodeProjection, gapNodeTarget, HolzerGapLiteral.eval]
  | split l r => simp [gapNodeProjection, gapNodeTarget, HolzerGapLiteral.eval]
  | relay a => simp [gapNodeProjection, gapNodeTarget, HolzerGapLiteral.eval]
  | accept => simp [gapNodeProjection, gapNodeTarget, HolzerGapLiteral.eval]
  | reject => simp [gapNodeProjection, gapNodeTarget, HolzerGapLiteral.eval]

private theorem gap_node_target_iff {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (u : Fin B.size) (j : ℕ) :
    gapNodeTarget x (B.nodes u) j ↔
      (∃ v : Fin B.size, j = v.val + 1 ∧ HolzerDagStep B x u v) ∨
      (j = B.size + 1 ∧ B.nodes u = .accept) := by
  cases hu : B.nodes u with
  | query i l r =>
      simp only [gapNodeTarget, HolzerDagStep, hu]
      constructor
      · intro h
        exact Or.inl ⟨if x i then r else l, h, rfl⟩
      · rintro (⟨v,hj,hv⟩ | ⟨_,ha⟩)
        · rw [hv] at hj
          exact hj
        · cases ha
  | split l r =>
      simp only [gapNodeTarget, HolzerDagStep, hu]
      constructor
      · rintro (hl | hr)
        · exact Or.inl ⟨l,hl,Or.inl rfl⟩
        · exact Or.inl ⟨r,hr,Or.inr rfl⟩
      · rintro (⟨v,hj,hv⟩ | ⟨_,ha⟩)
        · rcases hv with rfl | rfl
          · exact Or.inl hj
          · exact Or.inr hj
        · cases ha
  | relay a =>
      simp only [gapNodeTarget, HolzerDagStep, hu]
      constructor
      · intro h
        exact Or.inl ⟨a,h,rfl⟩
      · rintro (⟨v,hj,hv⟩ | ⟨_,ha⟩)
        · rw [hv] at hj
          exact hj
        · cases ha
  | accept => simp [gapNodeTarget, HolzerDagStep, hu]
  | reject => simp [gapNodeTarget, HolzerDagStep, hu]

private def gapRow {n : ℕ} (B : HolzerDagProgram n) :
    ℕ → ℕ → HolzerGapLiteral n
  | 0, j => .const (decide (j = B.start.val + 1))
  | i + 1, j =>
      if hi : i < B.size then gapNodeProjection (B.nodes ⟨i,hi⟩) j
      else .const false

/-- Lemma 7: the row-major adjacency matrix projection, independent
of the input assignment. The zero source and the accepting sink
are distinct from all embedded DAG nodes. -/
def holzerGapProjection {n : ℕ} (B : HolzerDagProgram n)
    (p : Fin ((B.size+2)*(B.size+2))) : HolzerGapLiteral n :=
  gapRow B (p.val / (B.size+2)) (p.val % (B.size+2))

/-- Lemma 7: the binary word encoding the projected adjacency matrix. -/
def holzerGapWord {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) : List Bool :=
  List.ofFn (fun p => (holzerGapProjection B p).eval x)

/-- Lemma 7: the matrix has exactly the square of its vertex count
as input length. -/
theorem holzerGapWord_length {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) :
    (holzerGapWord B x).length = (B.size+2)*(B.size+2) :=
  List.length_ofFn

/-- Lemma 7: the three types of actual edges of the projected graph. -/
def holzerGapArc {n : ℕ} (B : HolzerDagProgram n) (x : Fin n → Bool)
    (i j : ℕ) : Prop :=
  (i = 0 ∧ j = B.start.val + 1) ∨
  (∃ u v : Fin B.size, i = u.val + 1 ∧ j = v.val + 1 ∧
    HolzerDagStep B x u v) ∨
  (∃ u : Fin B.size, i = u.val + 1 ∧ j = B.size + 1 ∧
    B.nodes u = .accept)

private theorem gap_row_eval {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (i j : ℕ) :
    (gapRow B i j).eval x = true ↔ holzerGapArc B x i j := by
  unfold holzerGapArc
  cases i with
  | zero =>
      change decide (j = B.start.val + 1) = true ↔
        (0 = 0 ∧ j = B.start.val+1) ∨
        (∃ u v : Fin B.size, 0 = u.val+1 ∧ j = v.val+1 ∧ HolzerDagStep B x u v) ∨
        (∃ u : Fin B.size, 0 = u.val+1 ∧ j = B.size+1 ∧ B.nodes u = .accept)
      rw [decide_eq_true_iff]
      constructor
      · intro h
        exact Or.inl ⟨rfl,h⟩
      · rintro (⟨_,h⟩ | ⟨u,_,hi,_,_⟩ | ⟨u,hi,_,_⟩)
        · exact h
        · omega
        · omega
  | succ i =>
      by_cases hi : i < B.size
      · simp only [gapRow, dif_pos hi, gap_node_projection_eval,
          gap_node_target_iff]
        constructor
        · rintro (⟨v,hj,hs⟩ | ⟨hj,ha⟩)
          · exact Or.inr (Or.inl ⟨⟨i,hi⟩,v,rfl,hj,hs⟩)
          · exact Or.inr (Or.inr ⟨⟨i,hi⟩,rfl,hj,ha⟩)
        · rintro (⟨hz,_⟩ | ⟨u,v,hu,hj,hs⟩ | ⟨u,hu,hj,ha⟩)
          · omega
          · have he : u = (⟨i,hi⟩ : Fin B.size) := by
              apply Fin.ext
              change u.val = i
              omega
            subst u
            exact Or.inl ⟨v,hj,hs⟩
          · have he : u = (⟨i,hi⟩ : Fin B.size) := by
              apply Fin.ext
              change u.val = i
              omega
            subst u
            exact Or.inr ⟨hj,ha⟩
      · simp only [gapRow, dif_neg hi, HolzerGapLiteral.eval]
        constructor
        · intro h
          cases h
        · rintro (⟨hz,_⟩ | ⟨u,_,hu,_,_⟩ | ⟨u,hu,_,_⟩)
          · omega
          · have hb := u.isLt
            omega
          · have hb := u.isLt
            omega

private theorem gap_step_edge {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) {u v : Fin B.size}
    (h : HolzerDagStep B x u v) : HolzerDagEdge B u v := by
  cases hn : B.nodes u with
  | query i l r =>
      simp only [HolzerDagStep, hn] at h
      simp only [HolzerDagEdge, hn]
      by_cases hx : x i = true
      · rw [if_pos hx] at h
        exact Or.inr h
      · rw [if_neg hx] at h
        exact Or.inl h
  | split l r =>
      simpa only [HolzerDagStep, HolzerDagEdge, hn] using h
  | relay a =>
      simpa only [HolzerDagStep, HolzerDagEdge, hn] using h
  | accept =>
      simp only [HolzerDagStep, hn] at h
  | reject =>
      simp only [HolzerDagStep, hn] at h

private theorem gap_arc_bounds {n : ℕ} (B : HolzerDagProgram n)
    (hB : HolzerDagOrdered B) (x : Fin n → Bool)
    {i j : ℕ} (h : holzerGapArc B x i j) : i < j ∧ j < B.size+2 := by
  rcases h with ⟨hi,hj⟩ | ⟨u,v,hi,hj,hs⟩ | ⟨u,hi,hj,_⟩
  · have hb := B.start.isLt
    omega
  · have huv : u.val < v.val := hB u v (gap_step_edge B x hs)
    have hv := v.isLt
    omega
  · have hu := u.isLt
    omega

private theorem gap_target_unique {n b : ℕ} (x : Fin n → Bool)
    (v : HolzerDagNode n b)
    (hd : match v with | .split _ _ => False | _ => True)
    {j k : ℕ} (hj : gapNodeTarget x v j) (hk : gapNodeTarget x v k) :
    j = k := by
  cases v with
  | query i l r => exact hj.trans hk.symm
  | split l r => exact hd.elim
  | relay a => exact hj.trans hk.symm
  | accept => exact hj.trans hk.symm
  | reject => exact hj.elim

private theorem gap_arc_unique {n : ℕ} (B : HolzerDagProgram n)
    (hB : HolzerDagDeterministic B) (x : Fin n → Bool)
    {i j k : ℕ} (hj : holzerGapArc B x i j) (hk : holzerGapArc B x i k) :
    j = k := by
  have ej := (gap_row_eval B x i j).mpr hj
  have ek := (gap_row_eval B x i k).mpr hk
  cases i with
  | zero =>
      change decide (j = B.start.val+1) = true at ej
      change decide (k = B.start.val+1) = true at ek
      exact (of_decide_eq_true ej).trans (of_decide_eq_true ek).symm
  | succ i =>
      by_cases hi : i < B.size
      · simp only [gapRow, dif_pos hi, gap_node_projection_eval] at ej ek
        exact gap_target_unique x (B.nodes ⟨i,hi⟩)
          (by
            have hb := hB ⟨i,hi⟩
            revert hb
            cases B.nodes ⟨i,hi⟩ <;> intro hb <;> exact hb)
          ej ek
      · simp only [gapRow, dif_neg hi, HolzerGapLiteral.eval] at ej
        cases ej

private theorem gap_matrix_index_lt (m i j : ℕ)
    (hi : i < m) (hj : j < m) : i*m+j < m*m := by
  have hm := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
  calc
    i*m+j < i*m+m := by omega
    _ = (i+1)*m := (Nat.succ_mul i m).symm
    _ ≤ m*m := hm

private theorem gap_word_get {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (i j : ℕ)
    (hi : i < B.size+2) (hj : j < B.size+2) :
    (holzerGapWord B x).getD (i*(B.size+2)+j) false =
      (gapRow B i j).eval x := by
  let m := B.size+2
  have hm : 0 < m := by dsimp [m]; omega
  have hp : i*m+j < m*m := gap_matrix_index_lt m i j hi hj
  unfold holzerGapWord
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hp]
  change (gapRow B ((i*m+j)/m) ((i*m+j)%m)).eval x = _
  have hdiv : (i*m+j)/m = i := by
    rw [Nat.add_comm (i*m) j, Nat.add_mul_div_right j i hm,
      Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i*m+j)%m = j := Nat.mul_add_mod_of_lt hj
  rw [hdiv,hmod]

/-- Lemma 7: every graph edge is exactly a source edge, an enabled
DAG transition, or an accepting-node edge into the sink. Ordering
ensures that no active matrix bit is discarded by the GAP predicate. -/
theorem holzerGap_edge_iff {n : ℕ} (B : HolzerDagProgram n)
    (hB : HolzerDagOrdered B) (x : Fin n → Bool) (i j : ℕ) :
    HolzerGapEdge (holzerGapWord B x) (B.size+2) i j ↔
      holzerGapArc B x i j := by
  constructor
  · rintro ⟨hij,hj,hbit⟩
    rw [gap_word_get B x i j (hij.trans hj) hj] at hbit
    exact (gap_row_eval B x i j).mp hbit
  · intro h
    obtain ⟨hij,hj⟩ := gap_arc_bounds B hB x h
    refine ⟨hij,hj,?_⟩
    rw [gap_word_get B x i j (hij.trans hj) hj]
    exact (gap_row_eval B x i j).mpr h

private theorem gap_lift_path {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) {u v : Fin B.size}
    (h : Relation.ReflTransGen (HolzerDagStep B x) u v) :
    Relation.ReflTransGen (holzerGapArc B x) (u.val+1) (v.val+1) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
      exact ih.tail (Or.inr (Or.inl ⟨_,_,rfl,rfl,hs⟩))

private def gapCertificate {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (j : ℕ) : Prop :=
  j = 0 ∨
    (∃ u : Fin B.size, j = u.val+1 ∧
      Relation.ReflTransGen (HolzerDagStep B x) B.start u) ∨
    (j = B.size+1 ∧ HolzerDagAccepts B x)

private theorem gap_certificate_node {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) {j : ℕ} (u : Fin B.size)
    (h : gapCertificate B x j) (he : j = u.val+1) :
    Relation.ReflTransGen (HolzerDagStep B x) B.start u := by
  rcases h with hz | ⟨v,hv,hr⟩ | ⟨hs,_⟩
  · omega
  · have huv : v = u := Fin.ext (by omega)
    rw [huv] at hr
    exact hr
  · have hu := u.isLt
    omega

private theorem gap_path_certificate {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) {j : ℕ}
    (h : Relation.ReflTransGen (holzerGapArc B x) 0 j) :
    gapCertificate B x j := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
      rcases hs with ⟨_,hj⟩ | ⟨u,v,hi,hj,ht⟩ | ⟨u,hi,hj,ha⟩
      · exact Or.inr (Or.inl ⟨B.start,hj,Relation.ReflTransGen.refl⟩)
      · exact Or.inr (Or.inl ⟨v,hj,(gap_certificate_node B x u ih hi).tail ht⟩)
      · exact Or.inr (Or.inr ⟨hj,u,gap_certificate_node B x u ih hi,ha⟩)

private theorem gap_sink_iff {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) :
    HolzerDagAccepts B x ↔
      Relation.ReflTransGen (holzerGapArc B x) 0 (B.size+1) := by
  constructor
  · rintro ⟨u,hr,ha⟩
    have hs : holzerGapArc B x 0 (B.start.val+1) := Or.inl ⟨rfl,rfl⟩
    have he : holzerGapArc B x (u.val+1) (B.size+1) :=
      Or.inr (Or.inr ⟨u,rfl,rfl,ha⟩)
    exact (Relation.ReflTransGen.head hs (gap_lift_path B x hr)).tail he
  · intro hr
    rcases gap_path_certificate B x hr with hz | ⟨u,hu,_⟩ | ⟨_,ha⟩
    · omega
    · have hb := u.isLt
      omega
    · exact ha

private theorem gap_square_injective {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a*a=b*b) : a = b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have h₁ : a*a < b*a := Nat.mul_lt_mul_of_pos_right h ha
    have h₂ : b*a ≤ b*b := Nat.mul_le_mul_left b h.le
    omega
  · have h₁ : b*b < a*b := Nat.mul_lt_mul_of_pos_right h hb
    have h₂ : a*b ≤ a*a := Nat.mul_le_mul_left a h.le
    omega

/-- Lemma 7: the projection preserves the answer, and its image
satisfies the outdegree restriction when the determinism flag is true.
The positive matrix dimension is unique, so a different dimension
cannot provide an unintended accepting GAP interpretation. -/
theorem holzerGap_projection_accepts {n : ℕ} (B : HolzerDagProgram n)
    (hB : HolzerDagOrdered B) (det : Bool)
    (hd : det = true → HolzerDagDeterministic B) (x : Fin n → Bool) :
    HolzerDagAccepts B x ↔ holzerGapWord B x ∈ HolzerGapLanguage det := by
  constructor
  · intro h
    refine ⟨B.size+2,by omega,holzerGapWord_length B x,?_,?_⟩
    · intro ht i j k hj hk
      exact gap_arc_unique B (hd ht) x
        ((holzerGap_edge_iff B hB x i j).mp hj)
        ((holzerGap_edge_iff B hB x i k).mp hk)
    · have hr := (gap_sink_iff B x).mp h
      have he : B.size+2-1 = B.size+1 := by omega
      rw [he]
      exact Relation.ReflTransGen.mono
        (fun i j hs => (holzerGap_edge_iff B hB x i j).mpr hs) hr
  · rintro ⟨m,hm,hlen,_,hr⟩
    have he : m = B.size+2 := gap_square_injective hm (by omega)
      (hlen.symm.trans (holzerGapWord_length B x))
    subst m
    have hend : B.size+2-1 = B.size+1 := by omega
    rw [hend] at hr
    apply (gap_sink_iff B x).mpr
    exact Relation.ReflTransGen.mono
      (fun i j hs => (holzerGap_edge_iff B hB x i j).mp hs) hr

/-! ### Substitution into adjacent-layer branching programs -/

private def gapSubNode {n N b : ℕ} (P : Fin N → HolzerGapLiteral n) :
    HolzerBranchNode N b → HolzerBranchNode n b
  | .query i l r =>
      match P i with
      | .const v => .relay (if v then r else l)
      | .literal j positive => if positive then .query j l r else .query j r l
  | .split l r => .split l r
  | .relay a => .relay a

private theorem gap_sub_node_step {n N b : ℕ} (P : Fin N → HolzerGapLiteral n)
    (x : Fin n → Bool) (v : HolzerBranchNode N b) (s : Fin b) :
    HolzerBranchStep x (gapSubNode P v) s ↔
      HolzerBranchStep (fun i => (P i).eval x) v s := by
  cases v with
  | query i l r =>
      cases hp : P i with
      | const c =>
          simp [gapSubNode, HolzerBranchStep, hp, HolzerGapLiteral.eval]
      | literal j positive =>
          cases positive <;> cases hx : x j <;>
            simp_all [gapSubNode, HolzerBranchStep, HolzerGapLiteral.eval]
  | split l r => rfl
  | relay a => rfl

/-- Lemma 7: replacing the input coordinates by signed literals
or constants preserves every layer and every control slot. Constants
become relays, so the construction also handles zero input variables. -/
def holzerBPProjection {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (G : HolzerLayeredProgram N) : HolzerLayeredProgram n where
  width := G.width
  depth := G.depth
  start := G.start
  final := G.final
  nodes := fun t s => gapSubNode P (G.nodes t s)

/-- Lemma 7: a deterministic layered program remains deterministic
after projection substitution. In particular no split is introduced. -/
theorem holzerBP_projection_det {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (G : HolzerLayeredProgram N) (hG : HolzerBPDeterministic G) :
    HolzerBPDeterministic (holzerBPProjection P G) := by
  intro t s
  have hn : (holzerBPProjection P G).nodes t s = gapSubNode P (G.nodes t s) := rfl
  rw [hn]
  have hb := hG t s
  generalize G.nodes t s = v at hb ⊢
  cases v with
  | query i l r =>
      cases hp : P i with
      | const c => simp [gapSubNode, hp]
      | literal j positive => cases positive <;> simp [gapSubNode, hp]
  | split l r => exact hb.elim
  | relay a => trivial

/-- Lemma 7: the reachable slots agree at every layer. -/
theorem holzerBP_projection_reach {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (G : HolzerLayeredProgram N) (x : Fin n → Bool) (t : ℕ)
    (s : Fin G.width) :
    HolzerBPReach (holzerBPProjection P G) x t s ↔
      HolzerBPReach G (fun i => (P i).eval x) t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
      change (∃ (ht : t < G.depth) (r : Fin G.width),
        HolzerBPReach (holzerBPProjection P G) x t r ∧
          HolzerBranchStep x (gapSubNode P (G.nodes ⟨t,ht⟩ r)) s) ↔
        (∃ (ht : t < G.depth) (r : Fin G.width),
          HolzerBPReach G (fun i => (P i).eval x) t r ∧
            HolzerBranchStep (fun i => (P i).eval x) (G.nodes ⟨t,ht⟩ r) s)
      constructor
      · rintro ⟨ht,r,hr,hs⟩
        exact ⟨ht,r,(ih r).mp hr,(gap_sub_node_step P x _ _).mp hs⟩
      · rintro ⟨ht,r,hr,hs⟩
        exact ⟨ht,r,(ih r).mpr hr,(gap_sub_node_step P x _ _).mpr hs⟩

/-- Lemma 7: acceptance is preserved under projection substitution. -/
theorem holzerBP_projection_accepts {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (G : HolzerLayeredProgram N) (x : Fin n → Bool) :
    HolzerBPAccepts (holzerBPProjection P G) x ↔
      HolzerBPAccepts G (fun i => (P i).eval x) := by
  change (∃ s : Fin G.width,
      HolzerBPReach (holzerBPProjection P G) x G.depth s ∧ s ∈ G.final) ↔
    (∃ s : Fin G.width,
      HolzerBPReach G (fun i => (P i).eval x) G.depth s ∧ s ∈ G.final)
  constructor
  · rintro ⟨s,hr,hs⟩
    exact ⟨s,(holzerBP_projection_reach P G x G.depth s).mp hr,hs⟩
  · rintro ⟨s,hr,hs⟩
    exact ⟨s,(holzerBP_projection_reach P G x G.depth s).mpr hr,hs⟩

private theorem gap_word_input {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) (i : Fin (holzerGapWord B x).length) :
    HolzerBPInput (holzerGapWord B x) i =
      (holzerGapProjection B (Fin.cast (holzerGapWord_length B x) i)).eval x := by
  change (List.ofFn (fun p => (holzerGapProjection B p).eval x))[i.val]'i.isLt = _
  rw [List.getElem_ofFn]
  rfl

private theorem gap_family_accepts {L : Set (List Bool)}
    (G : (n : ℕ) → HolzerLayeredProgram n)
    (hG : ∀ w, w ∈ L ↔ HolzerBPAccepts (G w.length) (HolzerBPInput w))
    (w : List Bool) (N : ℕ) (hlen : w.length = N) (x : Fin N → Bool)
    (hx : ∀ i : Fin w.length, HolzerBPInput w i = x (Fin.cast hlen i)) :
    w ∈ L ↔ HolzerBPAccepts (G N) x := by
  subst N
  have he : HolzerBPInput w = x := by
    funext i
    exact hx i
  rw [← he]
  exact hG w

theorem gap_family_projection {n : ℕ}
    (B : HolzerDagProgram n) (x : Fin n → Bool)
    (det : Bool) (G : (N : ℕ) → HolzerLayeredProgram N)
    (hG : ∀ w, w ∈ HolzerGapLanguage det ↔
      HolzerBPAccepts (G w.length) (HolzerBPInput w)) :
    holzerGapWord B x ∈ HolzerGapLanguage det ↔
      HolzerBPAccepts
        (holzerBPProjection (holzerGapProjection B) (G ((B.size+2)*(B.size+2)))) x := by
  have h := gap_family_accepts G hG (holzerGapWord B x)
    ((B.size+2)*(B.size+2)) (holzerGapWord_length B x)
    (fun p => (holzerGapProjection B p).eval x) (gap_word_input B x)
  exact h.trans (holzerBP_projection_accepts _ _ _).symm

/-! ### Polynomial depth after the matrix expansion -/

theorem gap_vertex_bound (n s C e : ℕ)
    (hs : s ≤ C*(n+2)^e) :
    s+2 ≤ (C*2^e+2)*(n+1)^e := by
  have hb : n+2 ≤ 2*(n+1) := by omega
  have hp := Nat.pow_le_pow_left hb e
  rw [mul_pow] at hp
  have hpos : 0 < (n+1)^e := Nat.pow_pos (by omega)
  have hscale : 2 ≤ 2*(n+1)^e :=
    Nat.mul_le_mul_left 2 (by omega : 1 ≤ (n+1)^e)
  calc
    s+2 ≤ C*(n+2)^e+2 := Nat.add_le_add hs le_rfl
    _ ≤ C*(2^e*(n+1)^e)+2 :=
      Nat.add_le_add (Nat.mul_le_mul_left C hp) le_rfl
    _ ≤ C*(2^e*(n+1)^e)+2*(n+1)^e := Nat.add_le_add le_rfl hscale
    _ = (C*2^e+2)*(n+1)^e := by ring

theorem gap_length_bound (n s C e : ℕ)
    (hs : s ≤ C*(n+2)^e) :
    (s+2)*(s+2)+1 ≤
      ((C*2^e+2)*(C*2^e+2)+1)*(n+1)^(e+e) := by
  let A := C*2^e+2
  have hm : s+2 ≤ A*(n+1)^e := gap_vertex_bound n s C e hs
  have hsq := Nat.mul_le_mul hm hm
  have he : (A*(n+1)^e)*(A*(n+1)^e) = (A*A)*(n+1)^(e+e) := by
    rw [pow_add]
    ring
  rw [he] at hsq
  have hpos : 0 < (n+1)^(e+e) := Nat.pow_pos (by omega)
  change (s+2)*(s+2)+1 ≤ (A*A+1)*(n+1)^(e+e)
  calc
    (s+2)*(s+2)+1 ≤ (A*A)*(n+1)^(e+e)+(n+1)^(e+e) :=
      Nat.add_le_add hsq (by omega)
    _ = (A*A+1)*(n+1)^(e+e) := by ring

theorem gap_depth_bound (n s C e D f : ℕ)
    (hs : s ≤ C*(n+2)^e) :
    D*((s+2)*(s+2)+1)^f ≤
      (D*((C*2^e+2)*(C*2^e+2)+1)^f)*(n+1)^((e+e)*f) := by
  let K := (C*2^e+2)*(C*2^e+2)+1
  have hb : (s+2)*(s+2)+1 ≤ K*(n+1)^(e+e) := gap_length_bound n s C e hs
  have hp := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hb f)
  calc
    D*((s+2)*(s+2)+1)^f ≤ D*(K*(n+1)^(e+e))^f := hp
    _ = (D*K^f)*(n+1)^((e+e)*f) := by
      rw [mul_pow, ← pow_mul (n+1) (e+e) f, ← Nat.mul_assoc]

/-- Holzer, Lemma 7 in the nonuniform branching-program formulation:
if the corresponding ordered accessibility problem has constant-width
polynomial-depth programs, all polynomial-size ordered DAG programs
of that determinism class have such programs. No uniformity or
complementation assumption is used. -/
theorem HolzerGapReductionStatement_holds : HolzerGapReductionStatement := by
  intro det hgap L hL
  obtain ⟨G,C,D,f,hC,hD,hG,hLang⟩ := hgap
  obtain ⟨B,A,e,hB,hRecognize⟩ := hL
  let K := (A*2^e+2)*(A*2^e+2)+1
  let N (n : ℕ) := ((B n).size+2)*((B n).size+2)
  let H (n : ℕ) : HolzerLayeredProgram n :=
    holzerBPProjection (holzerGapProjection (B n)) (G (N n))
  have hK : 0 < K := by dsimp [K]; omega
  have hDp : 0 < D*K^f := Nat.mul_pos hD (Nat.pow_pos hK)
  refine ⟨H,C,D*K^f,(e+e)*f,hC,hDp,?_,?_⟩
  · intro n
    have hsize := (hB n).1
    obtain ⟨hw,hd,hdet⟩ := hG (N n)
    refine ⟨hw,?_,?_⟩
    · change (G (N n)).depth ≤ (D*K^f)*(n+1)^((e+e)*f)
      exact hd.trans (gap_depth_bound n (B n).size A e D f hsize)
    · intro ht
      exact holzerBP_projection_det _ _ (hdet ht)
  · intro w
    have h := holzerGap_projection_accepts (B w.length) (hB w.length).2.1
      det (hB w.length).2.2 (HolzerBPInput w)
    have hg := gap_family_projection (B w.length) (HolzerBPInput w) det G hLang
    exact (hRecognize w).trans (h.trans hg)

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGapWord_length
#print axioms Agafonov.Holzer.holzerGap_edge_iff
#print axioms Agafonov.Holzer.holzerGap_projection_accepts
#print axioms Agafonov.Holzer.holzerBP_projection_det
#print axioms Agafonov.Holzer.holzerBP_projection_reach
#print axioms Agafonov.Holzer.holzerBP_projection_accepts
#print axioms Agafonov.Holzer.HolzerGapReductionStatement_holds
