import Agafonov.Algthermo.TropicalComponentGibbs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/-!
# Reachability ranks and cyclic components
The cardinality of the reachable state set decreases strictly
when a legal run leaves its strongly connected component.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

namespace WeightedEdges

def tropicalReaches {b d : ℕ} (M : WeightedEdges b d) (p q : Fin d) : Prop :=
  ∃ (w : List (Fin b)) (z : Fin (w.length+1) → Fin d),
    M.Legal w z ∧ z 0=p ∧ z (Fin.last w.length)=q

theorem tropicalReaches_refl {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    M.tropicalReaches p p := by
  refine ⟨[],fun _ => p,?_,rfl,rfl⟩
  intro i
  exact Fin.elim0 i

theorem tropicalReaches_trans {b d : ℕ} (M : WeightedEdges b d)
    {p q r : Fin d} (hp : M.tropicalReaches p q)
    (hq : M.tropicalReaches q r) : M.tropicalReaches p r := by
  obtain ⟨u,x,hx,hx₀,hx₁⟩ := hp
  obtain ⟨v,y,hy,hy₀,hy₁⟩ := hq
  obtain ⟨z,hz,hz₀,hz₁,_⟩ := M.tropicalRun_join u v x y hx hy
    (hx₁.trans hy₀.symm)
  exact ⟨u++v,z,hz,hz₀.trans hx₀,hz₁.trans hy₁⟩

theorem tropicalReaches_edge {b d : ℕ} (M : WeightedEdges b d)
    (p q : Fin d) (a : Fin b) (h : (M.weight p a q).isSome=true) :
    M.tropicalReaches p q := by
  let z : Fin (1+1) → Fin d :=
    Fin.cons (α:=fun _ : Fin (1+1) => Fin d) p (fun _ => q)
  refine ⟨[a],z,?_,?_,?_⟩
  · intro i
    have hi : i=0 := Fin.eq_zero i
    subst i
    change (M.weight (z 0) a (z (0 : Fin 1).succ)).isSome=true
    simp only [z,Fin.cons_zero,Fin.cons_succ]
    exact h
  · exact Fin.cons_zero (α:=fun _ : Fin (1+1) => Fin d) p (fun _ => q)
  · change z (0 : Fin 1).succ=q
    exact Fin.cons_succ (α:=fun _ : Fin (1+1) => Fin d) p (fun _ => q) 0

/-- Every intermediate state is reachable from the starting state,
and the terminal state is reachable from that intermediate state. -/
theorem tropicalRun_reaches {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    ∀ (z : Fin (w.length+1) → Fin d), M.Legal w z →
      ∀ i, M.tropicalReaches (z 0) (z i) ∧
        M.tropicalReaches (z i) (z (Fin.last w.length)) := by
  induction w with
  | nil =>
      intro z _ i
      have hi : i=0 := Fin.eq_zero i
      subst i
      exact ⟨M.tropicalReaches_refl _,M.tropicalReaches_refl _⟩
  | cons a w ih =>
      intro z hz i
      let r : Fin (w.length+1) → Fin d := fun j => z j.succ
      have hr : M.Legal w r := fun j => hz j.succ
      have hhead : (M.weight (z 0) a (r 0)).isSome=true :=
        hz (0 : Fin (w.length+1))
      have he := M.tropicalReaches_edge (z 0) (r 0) a hhead
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨M.tropicalReaches_refl _,⟨a::w,z,hz,rfl,rfl⟩⟩
      · obtain ⟨h₁,h₂⟩ := ih r hr j
        exact ⟨M.tropicalReaches_trans he h₁,h₂⟩

def tropicalReachSet {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    Finset (Fin d) :=
  Finset.univ.filter (M.tropicalReaches p)

def tropicalReachRank {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) : ℕ :=
  (M.tropicalReachSet p).card

theorem tropicalReachRank_le_card {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    M.tropicalReachRank p≤d := by
  have H := Finset.card_le_card (Finset.subset_univ (M.tropicalReachSet p))
  simpa only [tropicalReachRank,Finset.card_univ,Fintype.card_fin] using H

theorem tropicalReachRank_le {b d : ℕ} (M : WeightedEdges b d)
    {p q : Fin d} (h : M.tropicalReaches p q) :
    M.tropicalReachRank q≤M.tropicalReachRank p := by
  apply Finset.card_le_card
  intro r hr
  have hqr := (Finset.mem_filter.mp hr).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,M.tropicalReaches_trans h hqr⟩

theorem tropicalReachRank_lt {b d : ℕ} (M : WeightedEdges b d)
    {p q : Fin d} (h : M.tropicalReaches p q) (hn : ¬M.tropicalReaches q p) :
    M.tropicalReachRank q<M.tropicalReachRank p := by
  apply Finset.card_lt_card
  have H : M.tropicalReachSet q⊆M.tropicalReachSet p := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M.tropicalReaches_trans h (Finset.mem_filter.mp hr).2⟩
  apply (Finset.ssubset_iff_of_subset H).mpr
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,M.tropicalReaches_refl p⟩,
    fun hp => hn (Finset.mem_filter.mp hp).2⟩

def tropicalClassStates {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    Finset (Fin d) :=
  Finset.univ.filter (fun q => M.tropicalReaches p q ∧ M.tropicalReaches q p)

theorem mem_tropicalClassStates {b d : ℕ} (M : WeightedEdges b d)
    (p q : Fin d) :
    q∈M.tropicalClassStates p ↔ M.tropicalReaches p q ∧ M.tropicalReaches q p := by
  simp [tropicalClassStates]

theorem tropicalClassStates_self {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    p∈M.tropicalClassStates p :=
  (M.mem_tropicalClassStates p p).mpr
    ⟨M.tropicalReaches_refl p,M.tropicalReaches_refl p⟩

def tropicalClassSize {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) : ℕ :=
  (M.tropicalClassStates p).card

theorem tropicalClassSize_pos {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    0<M.tropicalClassSize p :=
  Finset.card_pos.mpr ⟨p,M.tropicalClassStates_self p⟩

def tropicalClassEmbedding {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    Fin (M.tropicalClassSize p) ↪ Fin d where
  toFun i := ((M.tropicalClassStates p).equivFin.symm i).val
  inj' := fun _ _ h => (M.tropicalClassStates p).equivFin.symm.injective (Subtype.ext h)

theorem tropicalClassEmbedding_mem {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (i : Fin (M.tropicalClassSize p)) :
    M.tropicalClassEmbedding p i∈M.tropicalClassStates p :=
  ((M.tropicalClassStates p).equivFin.symm i).property

def tropicalClassAutomaton {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    WeightedEdges b (M.tropicalClassSize p) where
  weight i a j := M.weight (M.tropicalClassEmbedding p i) a (M.tropicalClassEmbedding p j)

/-- An internal run transports to the restricted automaton with
exactly the same weight and all of its state coordinates. -/
theorem tropicalClass_liftRun {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (w : List (Fin b)) (z : Fin (w.length+1) → Fin d)
    (hz : M.Legal w z) (hin : ∀ i,z i∈M.tropicalClassStates p) :
    ∃ q : Fin (w.length+1) → Fin (M.tropicalClassSize p),
      (M.tropicalClassAutomaton p).Legal w q ∧
      (∀ i,M.tropicalClassEmbedding p (q i)=z i) ∧
      (M.tropicalClassAutomaton p).tropicalRunWeight w q=M.tropicalRunWeight w z := by
  let q : Fin (w.length+1) → Fin (M.tropicalClassSize p) :=
    fun i => (M.tropicalClassStates p).equivFin ⟨z i,hin i⟩
  have he (i : Fin (w.length+1)) : M.tropicalClassEmbedding p (q i)=z i :=
    congrArg Subtype.val ((M.tropicalClassStates p).equivFin.symm_apply_apply ⟨z i,hin i⟩)
  refine ⟨q,?_,he,?_⟩
  · intro i
    change (M.weight (M.tropicalClassEmbedding p (q i.castSucc)) (w.get i)
      (M.tropicalClassEmbedding p (q i.succ))).isSome=true
    rw [he,he]
    exact hz i
  · unfold tropicalRunWeight
    apply Finset.sum_congr rfl
    intro i _
    change (M.weight (M.tropicalClassEmbedding p (q i.castSucc)) (w.get i)
      (M.tropicalClassEmbedding p (q i.succ))).getD 0=_
    rw [he,he]

theorem tropicalRun_inClass_of_endpoints {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (w : List (Fin b)) (z : Fin (w.length+1) → Fin d)
    (hz : M.Legal w z) (hstart : z 0∈M.tropicalClassStates p)
    (hend : z (Fin.last w.length)∈M.tropicalClassStates p) :
    ∀ i,z i∈M.tropicalClassStates p := by
  intro i
  obtain ⟨ha,hb⟩ := M.tropicalRun_reaches w z hz i
  exact (M.mem_tropicalClassStates p (z i)).mpr
    ⟨M.tropicalReaches_trans ((M.mem_tropicalClassStates _ _).mp hstart).1 ha,
      M.tropicalReaches_trans hb ((M.mem_tropicalClassStates _ _).mp hend).2⟩

theorem tropicalClass_connected {b d : ℕ} (M : WeightedEdges b d) (p : Fin d)
    (i j : Fin (M.tropicalClassSize p)) :
    ∃ (w : List (Fin b)) (z : Fin (w.length+1) → Fin (M.tropicalClassSize p)),
      (M.tropicalClassAutomaton p).Legal w z ∧ z 0=i ∧ z (Fin.last w.length)=j := by
  have hi := M.tropicalClassEmbedding_mem p i
  have hj := M.tropicalClassEmbedding_mem p j
  obtain ⟨w,z,hz,hz₀,hz₁⟩ := M.tropicalReaches_trans
    ((M.mem_tropicalClassStates _ _).mp hi).2
    ((M.mem_tropicalClassStates _ _).mp hj).1
  have hin := M.tropicalRun_inClass_of_endpoints p w z hz
    (by rw [hz₀]; exact hi) (by rw [hz₁]; exact hj)
  obtain ⟨q,hq,he,_⟩ := M.tropicalClass_liftRun p w z hz hin
  exact ⟨w,q,hq,(M.tropicalClassEmbedding p).injective ((he 0).trans hz₀),
    (M.tropicalClassEmbedding p).injective ((he _).trans hz₁)⟩

/-- A representative is cyclic if it has an outgoing edge whose
target can return to it. Repetitions of the same component in this
finite index set cause no problem. -/
def tropicalCyclicStates {b d : ℕ} (M : WeightedEdges b d) : Finset (Fin d) :=
  Finset.univ.filter (fun p => ∃ (a : Fin b) (q : Fin d),
    (M.weight p a q).isSome=true ∧ M.tropicalReaches q p)

theorem tropicalClass_outgoing {b d : ℕ} (M : WeightedEdges b d)
    (p : ↥M.tropicalCyclicStates) (i : Fin (M.tropicalClassSize p.val)) :
    ∃ (a : Fin b) (j : Fin (M.tropicalClassSize p.val)),
      ((M.tropicalClassAutomaton p.val).weight i a j).isSome=true := by
  obtain ⟨a,r,ha,hr⟩ := (Finset.mem_filter.mp p.property).2
  have hinr : r∈M.tropicalClassStates p.val :=
    (M.mem_tropicalClassStates _ _).mpr ⟨M.tropicalReaches_edge _ _ a ha,hr⟩
  let e := (M.tropicalClassStates p.val).equivFin
  let j := e ⟨p.val,M.tropicalClassStates_self p.val⟩
  let k := e ⟨r,hinr⟩
  have hj : M.tropicalClassEmbedding p.val j=p.val :=
    congrArg Subtype.val (e.symm_apply_apply _)
  have hk : M.tropicalClassEmbedding p.val k=r :=
    congrArg Subtype.val (e.symm_apply_apply _)
  by_cases he : i=j
  · rw [he]
    refine ⟨a,k,?_⟩
    change (M.weight (M.tropicalClassEmbedding p.val j) a
      (M.tropicalClassEmbedding p.val k)).isSome=true
    rw [hj,hk]
    exact ha
  · obtain ⟨w,z,hz,hz₀,hz₁⟩ := M.tropicalClass_connected p.val i j
    cases w with
    | nil =>
        have hij : i=j := hz₀.symm.trans hz₁
        exact (he hij).elim
    | cons c u =>
        refine ⟨c,z (0 : Fin (u.length+1)).succ,?_⟩
        rw [← hz₀]
        exact hz (0 : Fin (u.length+1))

/-- If a nonempty legal run ends at the same reachability rank
where it starts, its initial state is a cyclic representative and
the whole run lies in that component. -/
theorem tropicalRun_cyclic_of_rank_eq {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (hw : w≠[]) (z : Fin (w.length+1) → Fin d)
    (hz : M.Legal w z)
    (he : M.tropicalReachRank (z 0)=M.tropicalReachRank (z (Fin.last w.length))) :
    z 0∈M.tropicalCyclicStates ∧ ∀ i,z i∈M.tropicalClassStates (z 0) := by
  let p := z 0
  let q := z (Fin.last w.length)
  have hpq : M.tropicalReaches p q := ⟨w,z,hz,rfl,rfl⟩
  have hqp : M.tropicalReaches q p := by
    by_cases H : M.tropicalReaches q p
    · exact H
    · exact ((ne_of_lt (M.tropicalReachRank_lt hpq H)) he.symm).elim
  have hin := M.tropicalRun_inClass_of_endpoints p w z hz
    (M.tropicalClassStates_self p) ((M.mem_tropicalClassStates p q).mpr ⟨hpq,hqp⟩)
  refine ⟨?_,hin⟩
  cases w with
  | nil => exact (hw rfl).elim
  | cons a u =>
      let r := z (0 : Fin (u.length+1)).succ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        a,r,hz (0 : Fin (u.length+1)),
        ((M.mem_tropicalClassStates _ _).mp (hin _)).2⟩

end WeightedEdges
end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.WeightedEdges.tropicalReaches_refl
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalReaches_trans
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalReaches_edge
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRun_reaches
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalReachRank_le_card
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalReachRank_le
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalReachRank_lt
#print axioms Agafonov.Algthermo.WeightedEdges.mem_tropicalClassStates
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalClassStates_self
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalClassSize_pos
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalClassEmbedding_mem
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalClass_liftRun
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRun_inClass_of_endpoints
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalClass_connected
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalClass_outgoing
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRun_cyclic_of_rank_eq
