import Agafonov.Holzer.HeadReverseHalf
import Agafonov.Holzer.UniformToNonuniform
import Agafonov.Holzer.ComplexityTheorems
import Agafonov.Holzer.UniformCorollaries

/-!
# Logarithmic space with advice and polynomial-size branching programs

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), §6, Theorem 24.
The first inclusion uses Theorems 6 and 13. Prefix advice is then
specialized without adding vertices or changing their numbering.
-/

namespace Agafonov.Holzer

/-- Holzer, Theorem 24, the inclusion of advice logspace in
polynomial-size branching programs. -/
def HolzerAdviceLogspaceToBPStatement : Prop :=
  ∀ det : Bool,
    HolzerAdvicePoly (if det then Logspace.LogspaceL else Logspace.LogspaceNL) ⊆
      HolzerPolySizeBPClass det

/-- Logarithmic space without advice embeds in polynomial-size
branching programs (Holzer, Theorems 6 and 13). -/
theorem holzerLogspace_subset_polySize (det : Bool) :
    (if det then Logspace.LogspaceL else Logspace.LogspaceNL) ⊆
      HolzerPolySizeBPClass det := by
  intro A hA
  have h : ∃ k : ℕ, 0 < k ∧ A ∈ HolzerUniformClass Bool k det false := by
    cases det with
    | false => exact holzerLogspaceToHeads_holds.2 A hA
    | true => exact holzerLogspaceToHeads_holds.1 A hA
  obtain ⟨k,hk,hM⟩ := h
  exact (HolzerTheoremThirteenStatement_holds det A).mpr
    ⟨k,hk,HolzerUniformToNonuniformStatement_holds k det false hM⟩

/-- A suffix assignment extended by a fixed binary prefix.
The length equality permits arbitrary dependent input indices
(Holzer, Theorem 24). -/
def adviceDagAssignment {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (x : Fin n → Bool) (i : Fin N) : Bool :=
  if hi : i.val < a.length then a[i.val]'hi
  else x ⟨i.val-a.length,by have hb := i.isLt; omega⟩

private def adviceDagNode {N n b : ℕ} (a : List Bool)
    (h : N = a.length+n) : HolzerDagNode N b → HolzerDagNode n b
  | .query i l r =>
      if hi : i.val < a.length then .relay (if a[i.val]'hi then r else l)
      else .query ⟨i.val-a.length,by have hb := i.isLt; omega⟩ l r
  | .split l r => .split l r
  | .relay r => .relay r
  | .accept => .accept
  | .reject => .reject

/-- Specialization fixes every prefix query to its prescribed successor
and shifts the remaining variable indices (Holzer, Theorem 24). -/
def adviceDagSpecialize {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N) :
    HolzerDagProgram n where
  size := B.size
  start := B.start
  nodes := fun u => adviceDagNode a h (B.nodes u)

/-- No vertex is added by prefix specialization
(Holzer, Theorem 24). -/
theorem adviceDagSpecialize_size {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N) :
    (adviceDagSpecialize a h B).size = B.size := rfl

/-- Every possible edge of the restricted program was already a
possible edge of the source program (Holzer, Theorem 24). -/
theorem adviceDagSpecialize_edge {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N) (u v : Fin B.size)
    (hv : HolzerDagEdge (adviceDagSpecialize a h B) u v) :
    HolzerDagEdge B u v := by
  simp only [HolzerDagEdge,adviceDagSpecialize] at hv
  unfold HolzerDagEdge
  generalize B.nodes u = z at hv ⊢
  cases z with
  | query i l r =>
      by_cases hi : i.val < a.length
      · simp only [adviceDagNode,dif_pos hi] at hv
        change v = (if a[i.val]'hi then r else l) at hv
        change v = l ∨ v = r
        split at hv
        · exact Or.inr hv
        · exact Or.inl hv
      · simp only [adviceDagNode,dif_neg hi] at hv
        exact hv
  | split l r => exact hv
  | relay r => exact hv
  | accept => exact hv
  | reject => exact hv

/-- Strict ordering of every edge is preserved, including relays
(Holzer, Theorem 24). -/
theorem adviceDagSpecialize_ordered {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N)
    (hB : HolzerDagOrdered B) :
    HolzerDagOrdered (adviceDagSpecialize a h B) := by
  intro u v hv
  exact hB u v (adviceDagSpecialize_edge a h B u v hv)

/-- Specialization introduces no split nodes
(Holzer, Theorem 24). -/
theorem adviceDagSpecialize_det {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N)
    (hB : HolzerDagDeterministic B) :
    HolzerDagDeterministic (adviceDagSpecialize a h B) := by
  intro u
  have hu := hB u
  change (match B.nodes u with | .split _ _ => False | _ => True) at hu
  dsimp only [adviceDagSpecialize]
  generalize B.nodes u = z at hu ⊢
  cases z with
  | query i l r =>
      by_cases hi : i.val < a.length
      · simp only [adviceDagNode,dif_pos hi]
      · simp only [adviceDagNode,dif_neg hi]
  | split l r => exact hu
  | relay r => trivial
  | accept => trivial
  | reject => trivial

/-- Each enabled edge on the suffix assignment is precisely the
corresponding edge on the extended assignment
(Holzer, Theorem 24). -/
theorem adviceDagSpecialize_step {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N)
    (x : Fin n → Bool) (u v : Fin B.size) :
    HolzerDagStep (adviceDagSpecialize a h B) x u v ↔
      HolzerDagStep B (adviceDagAssignment a h x) u v := by
  simp only [HolzerDagStep,adviceDagSpecialize]
  generalize B.nodes u = z
  cases z with
  | query i l r =>
      by_cases hi : i.val < a.length
      · simp only [adviceDagNode,adviceDagAssignment,dif_pos hi]
      · simp only [adviceDagNode,adviceDagAssignment,dif_neg hi]
  | split l r => rfl
  | relay r => rfl
  | accept => rfl
  | reject => rfl

/-- Reflect and lift every finite path, including the empty path,
by induction on reflexive-transitive closure
(Holzer, Theorem 24). -/
theorem adviceDagSpecialize_reach {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N)
    (x : Fin n → Bool) (u v : Fin B.size) :
    Relation.ReflTransGen (HolzerDagStep (adviceDagSpecialize a h B) x) u v ↔
      Relation.ReflTransGen (HolzerDagStep B (adviceDagAssignment a h x)) u v := by
  constructor
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
        exact ih.tail ((adviceDagSpecialize_step a h B x _ _).mp hs)
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
        exact ih.tail ((adviceDagSpecialize_step a h B x _ _).mpr hs)

private theorem adviceDagSpecialize_acceptNode {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N) (u : Fin B.size) :
    (adviceDagSpecialize a h B).nodes u = .accept ↔ B.nodes u = .accept := by
  change adviceDagNode a h (B.nodes u) = .accept ↔ B.nodes u = .accept
  generalize B.nodes u = z
  cases z with
  | query i l r =>
      by_cases hi : i.val < a.length
      · simp [adviceDagNode,hi]
      · simp [adviceDagNode,hi]
  | split l r => simp [adviceDagNode]
  | relay r => simp [adviceDagNode]
  | accept => simp [adviceDagNode]
  | reject => simp [adviceDagNode]

/-- Prefix specialization preserves acceptance on every assignment,
since both the path and the accepting vertex are preserved
(Holzer, Theorem 24). -/
theorem adviceDagSpecialize_accepts {N n : ℕ} (a : List Bool)
    (h : N = a.length+n) (B : HolzerDagProgram N) (x : Fin n → Bool) :
    HolzerDagAccepts (adviceDagSpecialize a h B) x ↔
      HolzerDagAccepts B (adviceDagAssignment a h x) := by
  constructor
  · rintro ⟨v,hv,ha⟩
    exact ⟨v,(adviceDagSpecialize_reach a h B x B.start v).mp hv,
      (adviceDagSpecialize_acceptNode a h B v).mp ha⟩
  · rintro ⟨v,hv,ha⟩
    exact ⟨v,(adviceDagSpecialize_reach a h B x B.start v).mpr hv,
      (adviceDagSpecialize_acceptNode a h B v).mpr ha⟩

/-- Extend the suffix by its actual prefix using one length-generic
cast, including the empty prefix and empty suffix cases
(Holzer, Theorem 24). -/
theorem adviceDagAssignment_append {N : ℕ} (a w : List Bool)
    (h : N = a.length+w.length) :
    adviceDagAssignment a h (HolzerBPInput w) =
      fun i => HolzerBPInput (a++w)
        (Fin.cast (h.trans (List.length_append (as := a) (bs := w)).symm) i) := by
  funext i
  have hb := i.isLt
  have hz : i.val < (a++w).length := by
    rw [List.length_append]
    omega
  by_cases hi : i.val < a.length
  · rw [adviceDagAssignment,dif_pos hi]
    change a[i.val]'hi = (a++w)[i.val]'hz
    rw [List.getElem_append hz,dif_pos hi]
  · have hj : i.val-a.length < w.length := by omega
    rw [adviceDagAssignment,dif_neg hi]
    change w[i.val-a.length]'hj = (a++w)[i.val]'hz
    rw [List.getElem_append hz,dif_neg hi]

/-- Word-level acceptance for an arbitrary source program of
the specified total length (Holzer, Theorem 24). -/
theorem adviceDagSpecialize_word {N : ℕ} (a w : List Bool)
    (h : N = a.length+w.length) (B : HolzerDagProgram N) :
    HolzerDagAccepts (adviceDagSpecialize a h B) (HolzerBPInput w) ↔
      HolzerDagAccepts B (fun i => HolzerBPInput (a++w)
        (Fin.cast (h.trans (List.length_append (as := a) (bs := w)).symm) i)) := by
  rw [adviceDagSpecialize_accepts,adviceDagAssignment_append]

private theorem adviceDag_family_transport
    (B : (n : ℕ) → HolzerDagProgram n)
    (z : List Bool) (N : ℕ) (h : N = z.length) :
    HolzerDagAccepts (B N) (fun i => HolzerBPInput z (Fin.cast h i)) ↔
      HolzerDagAccepts (B z.length) (HolzerBPInput z) := by
  subst N
  rfl

private theorem adviceDag_length_bound (a n D d : ℕ)
    (ha : a ≤ D*(n+1)^d) :
    a+n+2 ≤ (D+1)*(n+2)^(d+1) := by
  have hbase : 1 ≤ n+2 := by omega
  have hp : (n+1)^d ≤ (n+2)^(d+1) :=
    (Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) d).trans
      (Nat.pow_le_pow_right hbase (Nat.le_succ d))
  have hn : n+2 ≤ (n+2)^(d+1) := by
    calc
      n+2 = (n+2)^1 := (pow_one _).symm
      _ ≤ (n+2)^(d+1) := Nat.pow_le_pow_right hbase (by omega)
  calc
    a+n+2 = a+(n+2) := by omega
    _ ≤ D*(n+2)^(d+1)+(n+2)^(d+1) :=
      Nat.add_le_add (ha.trans (Nat.mul_le_mul_left D hp)) hn
    _ = _ := by rw [Nat.add_mul,Nat.one_mul]

/-- Substitution of a polynomially long prefix into a polynomial
size bound preserves polynomial size (Holzer, Theorem 24). -/
theorem adviceDag_size_bound (a n D d C e : ℕ)
    (ha : a ≤ D*(n+1)^d) :
    C*(a+n+2)^e ≤ (C*(D+1)^e)*(n+2)^((d+1)*e) := by
  calc
    C*(a+n+2)^e ≤ C*((D+1)*(n+2)^(d+1))^e :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (adviceDag_length_bound a n D d ha) e)
    _ = _ := by rw [mul_pow,← pow_mul (n+2) (d+1) e,← Nat.mul_assoc]

/-- A polynomial-size program family remains polynomial size after
prefix specialization, independently of any uniformity of the advice
(Holzer, Theorem 24). -/
theorem holzerPolySize_prefix_closed (det : Bool) (S : Set (List Bool))
    (hS : S ∈ HolzerPolySizeBPClass det)
    (α : ℕ → List Bool) (D d : ℕ)
    (hα : ∀ n, (α n).length ≤ D*(n+1)^d) :
    {w : List Bool | α w.length ++ w ∈ S} ∈ HolzerPolySizeBPClass det := by
  obtain ⟨B,C,e,hB,hLang⟩ := hS
  let G : (n : ℕ) → HolzerDagProgram n :=
    fun n => adviceDagSpecialize (α n) rfl (B ((α n).length+n))
  refine ⟨G,C*(D+1)^e,(d+1)*e,?_,?_⟩
  · intro n
    have hb := hB ((α n).length+n)
    change (adviceDagSpecialize (n := n) (α n) rfl (B ((α n).length+n))).size ≤
        (C*(D+1)^e)*(n+2)^((d+1)*e) ∧
      HolzerDagOrdered (adviceDagSpecialize (n := n) (α n) rfl (B ((α n).length+n))) ∧
      (det = true → HolzerDagDeterministic
        (adviceDagSpecialize (n := n) (α n) rfl (B ((α n).length+n))))
    exact ⟨hb.1.trans (adviceDag_size_bound _ n D d C e (hα n)),
      adviceDagSpecialize_ordered _ rfl _ hb.2.1,
      fun hd => adviceDagSpecialize_det _ rfl _ (hb.2.2 hd)⟩
  · intro w
    change α w.length ++ w ∈ S ↔
      HolzerDagAccepts
        (adviceDagSpecialize (α w.length) rfl (B ((α w.length).length+w.length)))
        (HolzerBPInput w)
    have he := adviceDagSpecialize_word (α w.length) w rfl
      (B ((α w.length).length+w.length))
    have ht := adviceDag_family_transport B (α w.length++w)
      ((α w.length).length+w.length) List.length_append.symm
    exact (hLang (α w.length++w)).trans (ht.symm.trans he.symm)

/-- Polynomial-size branching programs absorb polynomial prefix advice
(Holzer, Theorem 24). -/
theorem holzerAdvicePoly_polySize_subset (det : Bool) :
    HolzerAdvicePoly (HolzerPolySizeBPClass det) ⊆ HolzerPolySizeBPClass det := by
  intro A hA
  obtain ⟨S,hS,α,D,d,_hD,hα,hA⟩ := hA
  have he : A = {w : List Bool | α w.length ++ w ∈ S} := by
    ext w
    exact hA w
  rw [he]
  exact holzerPolySize_prefix_closed det S hS α D d hα

/-- Holzer, Theorem 24, logarithmic space with polynomial advice is
contained in polynomial-size branching programs for both flags. -/
theorem holzerAdviceLogspaceToBP_holds : HolzerAdviceLogspaceToBPStatement := by
  intro det
  exact (holzerAdvicePoly_mono (holzerLogspace_subset_polySize det)).trans
    (holzerAdvicePoly_polySize_subset det)

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerLogspace_subset_polySize
#print axioms Agafonov.Holzer.adviceDagSpecialize_size
#print axioms Agafonov.Holzer.adviceDagSpecialize_edge
#print axioms Agafonov.Holzer.adviceDagSpecialize_ordered
#print axioms Agafonov.Holzer.adviceDagSpecialize_det
#print axioms Agafonov.Holzer.adviceDagSpecialize_step
#print axioms Agafonov.Holzer.adviceDagSpecialize_reach
#print axioms Agafonov.Holzer.adviceDagSpecialize_accepts
#print axioms Agafonov.Holzer.adviceDagAssignment_append
#print axioms Agafonov.Holzer.adviceDagSpecialize_word
#print axioms Agafonov.Holzer.adviceDag_size_bound
#print axioms Agafonov.Holzer.holzerPolySize_prefix_closed
#print axioms Agafonov.Holzer.holzerAdvicePoly_polySize_subset
#print axioms Agafonov.Holzer.holzerAdviceLogspaceToBP_holds
