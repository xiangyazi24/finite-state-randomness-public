import Agafonov.Holzer.CollapseReplay
import Agafonov.Holzer.LemmaTwelveSource
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Constant-width programs to synchronized machines

Holzer (2002), Theorem 10 and Corollary 11, converse direction.
The active and accumulated subsets both fit in the fixed finite
control. In each layer the program visits every source slot in a
prescribed order, not just an active slot. It uses one designated
query head and keeps the other heads stationary. Existential split
edges are handled by deterministic subset accumulation.
-/

namespace Agafonov.Holzer

noncomputable section

private def collapseEmbed {b C : ℕ} (h : b ≤ C) : Fin b ↪ Fin C where
  toFun i := ⟨i.val,i.isLt.trans_le h⟩
  inj' i j he := by
    apply Fin.ext
    exact congrArg (fun x : Fin C => x.val) he

private abbrev CollapseControl (C : ℕ) :=
  Bool × (Finset (Fin C) × Finset (Fin C))

private def collapseStart (C : ℕ) : CollapseControl C :=
  (false,∅,∅)

private def collapseSuccessors {n b C : ℕ} (e : Fin b ↪ Fin C)
    (v : HolzerBranchNode n b) (a : HolzerTapeSym Bool) : Finset (Fin C) :=
  ((bpSides v a).map (fun side => e (bpTarget v side))).toFinset

private theorem collapse_successors_mem {k b C : ℕ}
    (w : List Bool) (head : Fin k) (p : BpPositions k w.length)
    (e : Fin b ↪ Fin C) (v : HolzerBranchNode w.length b) (r : Fin b) :
    e r ∈ collapseSuccessors e v (HolzerRead w (bpQueryPosition head p v head)) ↔
      HolzerBranchStep (HolzerBPInput w) v r := by
  rw [bpSides_correct w head p v r]
  unfold collapseSuccessors
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨side,hs,he⟩
    exact ⟨side,hs,e.injective he.symm⟩
  · rintro ⟨side,hs,he⟩
    exact ⟨side,hs,congrArg (fun j => e j) he.symm⟩

private def collapseAddSet {n b C : ℕ} (e : Fin b ↪ Fin C) (i : Fin b)
    (v : HolzerBranchNode n b) (a : HolzerTapeSym Bool)
    (A R : Finset (Fin C)) : Finset (Fin C) :=
  if e i ∈ A then R ∪ collapseSuccessors e v a else R

private def collapseAccumulate {n b C : ℕ} (e : Fin b ↪ Fin C) (i : Fin b)
    (v : HolzerBranchNode n b) (a : HolzerTapeSym Bool)
    (s : CollapseControl C) : CollapseControl C :=
  (s.1,s.2.1,collapseAddSet e i v a s.2.1 s.2.2)

private def collapseCollect {k n b C : ℕ} (head : Fin k) (e : Fin b ↪ Fin C)
    (i : Fin b) (v : HolzerBranchNode n b) :
    BpTable (CollapseControl C) k :=
  bpStationary (fun s obs => [collapseAccumulate e i v (obs head) s])

private theorem collapse_collect_correct {k b C : ℕ} (w : List Bool)
    (head : Fin k) (e : Fin b ↪ Fin C) (i : Fin b)
    (v : HolzerBranchNode w.length b) (s : CollapseControl C)
    (p : BpPositions k w.length) (d : BpConfiguration (CollapseControl C) k w.length) :
    BpExec w [collapseCollect head e i v] (s,p) d ↔
      d = (collapseAccumulate e i v (HolzerRead w (p head)) s,p) := by
  rw [bpExec_single,collapseCollect,bpStationary_step]
  constructor
  · rintro ⟨hs,hp⟩
    exact Prod.ext (List.mem_singleton.mp hs) hp
  · rintro rfl
    exact ⟨List.mem_singleton.mpr rfl,rfl⟩

private def collapseVisit {k n b C : ℕ} (head : Fin k) (p : BpPositions k n)
    (e : Fin b ↪ Fin C) (i : Fin b) (v : HolzerBranchNode n b) :
    List (BpTable (CollapseControl C) k) :=
  let r := bpQueryPosition head p v
  bpWalk (fun _ => some (p,r)) ++
    ([collapseCollect head e i v] ++ bpWalk (fun _ => some (r,p)))

private theorem collapse_visit_correct {k b C : ℕ} (w : List Bool)
    (head : Fin k) (p : BpPositions k w.length) (e : Fin b ↪ Fin C)
    (i : Fin b) (v : HolzerBranchNode w.length b)
    (s : CollapseControl C) (d : BpConfiguration (CollapseControl C) k w.length) :
    BpExec w (collapseVisit head p e i v) (s,p) d ↔
      d = (collapseAccumulate e i v
        (HolzerRead w (bpQueryPosition head p v head)) s,p) := by
  let r := bpQueryPosition head p v
  let u := collapseAccumulate e i v (HolzerRead w (r head)) s
  change BpExec w (bpWalk (fun _ => some (p,r)) ++
    ([collapseCollect head e i v] ++ bpWalk (fun _ => some (r,p)))) (s,p) d ↔
      d = (u,p)
  rw [bpExec_prefix_eq w _ _ (s,p) (s,r) d
    (fun z => bpWalk_some w (fun _ => some (p,r)) s p r rfl z)]
  rw [bpExec_prefix_eq w _ _ (s,r) (u,r) d
    (fun z => collapse_collect_correct w head e i v s r z)]
  exact bpWalk_some w (fun _ => some (r,p)) u r p rfl d

private theorem collapse_visit_length {k n b C : ℕ} (head : Fin k)
    (p : BpPositions k n) (e : Fin b ↪ Fin C) (i : Fin b)
    (v : HolzerBranchNode n b) :
    (collapseVisit head p e i v).length = 2*(n+1)+1 := by
  simp only [collapseVisit,List.length_append,List.length_singleton,bpWalk_length]
  omega

private theorem collapse_visit_tables {k n b C : ℕ} (head : Fin k)
    (p : BpPositions k n) (e : Fin b ↪ Fin C) (i : Fin b)
    (v : HolzerBranchNode n b) :
    ∀ δ ∈ collapseVisit head p e i v, BpFunctional δ ∧ CollapseMotion δ := by
  intro δ h
  let r := bpQueryPosition head p v
  change δ ∈ bpWalk (fun _ => some (p,r)) ++
    ([collapseCollect head e i v] ++ bpWalk (fun _ => some (r,p))) at h
  rcases List.mem_append.mp h with h | h
  · exact ⟨bpWalk_functional _ δ h,collapseWalk_motion p r δ h⟩
  · rcases List.mem_append.mp h with h | h
    · have he := List.mem_singleton.mp h
      subst δ
      refine ⟨?_,collapseStationary_motion _⟩
      apply bpStationary_functional
      intro _ _ a b ha hb
      exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
    · exact ⟨bpWalk_functional _ δ h,collapseWalk_motion r p δ h⟩

private def collapseSweep {k n b C : ℕ} (head : Fin k) (p : BpPositions k n)
    (e : Fin b ↪ Fin C) (nodes : Fin b → HolzerBranchNode n b) :
    List (Fin b) → List (BpTable (CollapseControl C) k)
  | [] => []
  | i::is => collapseVisit head p e i (nodes i) ++ collapseSweep head p e nodes is

private def collapseFold {k b C : ℕ} (w : List Bool) (head : Fin k)
    (p : BpPositions k w.length) (e : Fin b ↪ Fin C)
    (nodes : Fin b → HolzerBranchNode w.length b) (A : Finset (Fin C)) :
    List (Fin b) → Finset (Fin C) → Finset (Fin C)
  | [],R => R
  | i::is,R => collapseFold w head p e nodes A is
      (collapseAddSet e i (nodes i)
        (HolzerRead w (bpQueryPosition head p (nodes i) head)) A R)

private theorem collapse_sweep_correct {k b C : ℕ} (w : List Bool)
    (head : Fin k) (p : BpPositions k w.length) (e : Fin b ↪ Fin C)
    (nodes : Fin b → HolzerBranchNode w.length b) (is : List (Fin b))
    (bflag : Bool) (A R : Finset (Fin C))
    (d : BpConfiguration (CollapseControl C) k w.length) :
    BpExec w (collapseSweep head p e nodes is) ((bflag,A,R),p) d ↔
      d = ((bflag,A,collapseFold w head p e nodes A is R),p) := by
  induction is generalizing R with
  | nil => rfl
  | cons i is ih =>
      rw [collapseSweep,collapseFold]
      rw [bpExec_prefix_eq w _ _ _ _ d
        (fun z => collapse_visit_correct w head p e i (nodes i) (bflag,A,R) z)]
      exact ih _

private theorem collapse_fold_mem {k b C : ℕ} (w : List Bool) (head : Fin k)
    (p : BpPositions k w.length) (e : Fin b ↪ Fin C)
    (nodes : Fin b → HolzerBranchNode w.length b) (A R : Finset (Fin C))
    (is : List (Fin b)) (r : Fin b) :
    e r ∈ collapseFold w head p e nodes A is R ↔
      e r ∈ R ∨ ∃ i ∈ is, e i ∈ A ∧ HolzerBranchStep (HolzerBPInput w) (nodes i) r := by
  induction is generalizing R with
  | nil => simp [collapseFold]
  | cons i is ih =>
      rw [collapseFold,ih]
      by_cases hi : e i ∈ A
      · rw [collapseAddSet,if_pos hi,Finset.mem_union,
          collapse_successors_mem w head p e (nodes i) r]
        constructor
        · rintro ((hR | hs) | ⟨j,hj,hA,hstep⟩)
          · exact Or.inl hR
          · exact Or.inr ⟨i,List.mem_cons_self,hi,hs⟩
          · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,hA,hstep⟩
        · rintro (hR | ⟨j,hj,hA,hstep⟩)
          · exact Or.inl (Or.inl hR)
          · rcases List.mem_cons.mp hj with he | hj
            · subst j
              exact Or.inl (Or.inr hstep)
            · exact Or.inr ⟨j,hj,hA,hstep⟩
      · rw [collapseAddSet,if_neg hi]
        constructor
        · rintro (hR | ⟨j,hj,hA,hstep⟩)
          · exact Or.inl hR
          · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,hA,hstep⟩
        · rintro (hR | ⟨j,hj,hA,hstep⟩)
          · exact Or.inl hR
          · rcases List.mem_cons.mp hj with he | hj
            · subst j
              exact (hi hA).elim
            · exact Or.inr ⟨j,hj,hA,hstep⟩

private theorem collapse_sweep_length {k n b C : ℕ} (head : Fin k)
    (p : BpPositions k n) (e : Fin b ↪ Fin C)
    (nodes : Fin b → HolzerBranchNode n b) (is : List (Fin b)) :
    (collapseSweep head p e nodes is).length = is.length*(2*(n+1)+1) := by
  induction is with
  | nil => simp [collapseSweep]
  | cons i is ih =>
      rw [collapseSweep,List.length_append,collapse_visit_length,ih,List.length_cons]
      ring

private theorem collapse_sweep_tables {k n b C : ℕ} (head : Fin k)
    (p : BpPositions k n) (e : Fin b ↪ Fin C)
    (nodes : Fin b → HolzerBranchNode n b) (is : List (Fin b)) :
    ∀ δ ∈ collapseSweep head p e nodes is, BpFunctional δ ∧ CollapseMotion δ := by
  induction is with
  | nil =>
      intro δ h
      change δ ∈ ([] : List (BpTable (CollapseControl C) k)) at h
      simp at h
  | cons i is ih =>
      intro δ h
      rw [collapseSweep,List.mem_append] at h
      exact h.elim (collapse_visit_tables head p e i (nodes i) δ) (ih δ)

private def collapseSlotList (b : ℕ) : List (Fin b) := List.ofFn id

private def collapsePromote {C : ℕ} (s : CollapseControl C) : CollapseControl C :=
  (s.1,s.2.2,∅)

private def collapseLayerSweep {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) (t : Fin B.depth) :
    List (BpTable (CollapseControl C) k) :=
  collapseSweep head (bpInitialPos k n) e (B.nodes t) (collapseSlotList B.width) ++
    [bpUpdate collapsePromote]

private def collapseLayerSet {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C) (t : Fin B.depth)
    (A : Finset (Fin C)) : Finset (Fin C) :=
  collapseFold w head (bpInitialPos k w.length) e (B.nodes t) A
    (collapseSlotList B.width) ∅

private theorem collapse_layer_mem {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C) (t : Fin B.depth)
    (A : Finset (Fin C)) (r : Fin B.width) :
    e r ∈ collapseLayerSet w head B e t A ↔
      ∃ i : Fin B.width, e i ∈ A ∧ HolzerBranchStep (HolzerBPInput w) (B.nodes t i) r := by
  rw [collapseLayerSet,collapse_fold_mem]
  constructor
  · rintro (h | ⟨i,_,hi,hs⟩)
    · simp at h
    · exact ⟨i,hi,hs⟩
  · rintro ⟨i,hi,hs⟩
    exact Or.inr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi,hs⟩

private theorem collapse_layer_correct {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C) (t : Fin B.depth)
    (bflag : Bool) (A : Finset (Fin C))
    (d : BpConfiguration (CollapseControl C) k w.length) :
    BpExec w (collapseLayerSweep head B e t) ((bflag,A,∅),bpInitialPos k w.length) d ↔
      d = ((bflag,collapseLayerSet w head B e t A,∅),bpInitialPos k w.length) := by
  unfold collapseLayerSweep
  rw [bpExec_prefix_eq w _ _ _ _ d
    (fun z => collapse_sweep_correct w head (bpInitialPos k w.length) e
      (B.nodes t) (collapseSlotList B.width) bflag A ∅ z)]
  exact bpUpdate_correct w collapsePromote _ d

private theorem collapse_layer_length {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) (t : Fin B.depth) :
    (collapseLayerSweep head B e t).length = B.width*(2*(n+1)+1)+1 := by
  simp [collapseLayerSweep,collapse_sweep_length,collapseSlotList]

private theorem collapse_layer_tables {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) (t : Fin B.depth) :
    ∀ δ ∈ collapseLayerSweep head B e t, BpFunctional δ ∧ CollapseMotion δ := by
  intro δ h
  rw [collapseLayerSweep,List.mem_append] at h
  rcases h with h | h
  · exact collapse_sweep_tables head _ e _ _ δ h
  · have he := List.mem_singleton.mp h
    subst δ
    exact ⟨bpUpdate_functional _,collapseUpdate_motion _⟩

private def collapseSweeps {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) :
    ℕ → List (BpTable (CollapseControl C) k)
  | 0 => []
  | t+1 => collapseSweeps head B e t ++
      if h : t < B.depth then collapseLayerSweep head B e ⟨t,h⟩ else []

private def collapseReachSet {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C) :
    ℕ → Finset (Fin C)
  | 0 => {e B.start}
  | t+1 => if h : t < B.depth then
      collapseLayerSet w head B e ⟨t,h⟩ (collapseReachSet w head B e t)
    else ∅

private theorem collapse_reach_mem {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C)
    (t : ℕ) (ht : t ≤ B.depth) (r : Fin B.width) :
    e r ∈ collapseReachSet w head B e t ↔ HolzerBPReach B (HolzerBPInput w) t r := by
  induction t generalizing r with
  | zero =>
      change e r ∈ ({e B.start} : Finset (Fin C)) ↔ r = B.start
      rw [Finset.mem_singleton]
      exact e.injective.eq_iff
  | succ t ih =>
      have hlt : t < B.depth := ht
      rw [collapseReachSet,dif_pos hlt,collapse_layer_mem]
      constructor
      · rintro ⟨i,hi,hs⟩
        exact ⟨hlt,i,(ih (by omega) i).mp hi,hs⟩
      · rintro ⟨_,i,hi,hs⟩
        exact ⟨i,(ih (by omega) i).mpr hi,hs⟩

private theorem collapse_sweeps_correct {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C)
    (t : ℕ) (ht : t ≤ B.depth) (bflag : Bool)
    (d : BpConfiguration (CollapseControl C) k w.length) :
    BpExec w (collapseSweeps head B e t)
      ((bflag,{e B.start},∅),bpInitialPos k w.length) d ↔
      d = ((bflag,collapseReachSet w head B e t,∅),bpInitialPos k w.length) := by
  induction t generalizing d with
  | zero => rfl
  | succ t ih =>
      have hlt : t < B.depth := ht
      rw [collapseSweeps,dif_pos hlt,collapseReachSet,dif_pos hlt]
      rw [bpExec_prefix_eq w _ _ _ _ d
        (fun z => ih (by omega) z)]
      exact collapse_layer_correct w head B e ⟨t,hlt⟩ bflag
        (collapseReachSet w head B e t) d

private theorem collapse_sweeps_length {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) (t : ℕ) (ht : t ≤ B.depth) :
    (collapseSweeps head B e t).length = t*(B.width*(2*(n+1)+1)+1) := by
  induction t with
  | zero => simp [collapseSweeps]
  | succ t ih =>
      have hlt : t < B.depth := ht
      rw [collapseSweeps,dif_pos hlt,List.length_append,ih (by omega),
        collapse_layer_length]
      ring

private theorem collapse_sweeps_tables {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) (t : ℕ) (ht : t ≤ B.depth) :
    ∀ δ ∈ collapseSweeps head B e t, BpFunctional δ ∧ CollapseMotion δ := by
  induction t with
  | zero =>
      intro δ h
      change δ ∈ ([] : List (BpTable (CollapseControl C) k)) at h
      simp at h
  | succ t ih =>
      have hlt : t < B.depth := ht
      intro δ h
      rw [collapseSweeps,dif_pos hlt,List.mem_append] at h
      exact h.elim (ih (by omega) δ) (collapse_layer_tables head B e ⟨t,hlt⟩ δ)

private def collapseInit {n C : ℕ} (B : HolzerLayeredProgram n)
    (e : Fin B.width ↪ Fin C) (_s : CollapseControl C) : CollapseControl C :=
  (false,{e B.start},∅)

private def collapseFinish {n C : ℕ} (B : HolzerLayeredProgram n)
    (e : Fin B.width ↪ Fin C) (s : CollapseControl C) : CollapseControl C := by
  classical
  exact (decide (∃ r : Fin B.width, e r ∈ s.2.1 ∧ r ∈ B.final),s.2)

private def collapseCompile {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) :
    List (BpTable (CollapseControl C) k) :=
  [bpUpdate (collapseInit B e)] ++
    (collapseSweeps head B e B.depth ++ [bpUpdate (collapseFinish B e)])

private theorem collapse_compile_correct {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C)
    (d : BpConfiguration (CollapseControl C) k w.length) :
    BpExec w (collapseCompile head B e) (collapseStart C,bpInitialPos k w.length) d ↔
      d = (collapseFinish B e (false,collapseReachSet w head B e B.depth,∅),
        bpInitialPos k w.length) := by
  unfold collapseCompile
  rw [bpExec_prefix_eq w _ _ _ _ d
    (fun z => bpUpdate_correct w (collapseInit B e) _ z)]
  change BpExec w (collapseSweeps head B e B.depth ++ [bpUpdate (collapseFinish B e)])
    ((false,{e B.start},∅),bpInitialPos k w.length) d ↔ _
  rw [bpExec_prefix_eq w _ _ _ _ d
    (fun z => collapse_sweeps_correct w head B e B.depth le_rfl false z)]
  exact bpUpdate_correct w (collapseFinish B e) _ d

private theorem collapse_compile_length {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) :
    (collapseCompile head B e).length = 2+B.depth*(B.width*(2*(n+1)+1)+1) := by
  simp only [collapseCompile,List.length_append,List.length_singleton,
    collapse_sweeps_length head B e B.depth le_rfl]
  omega

private theorem collapse_compile_tables {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) :
    ∀ δ ∈ collapseCompile head B e, BpFunctional δ ∧ CollapseMotion δ := by
  intro δ h
  rw [collapseCompile,List.mem_append] at h
  rcases h with h | h
  · have he := List.mem_singleton.mp h
    subst δ
    exact ⟨bpUpdate_functional _,collapseUpdate_motion _⟩
  · rcases List.mem_append.mp h with h | h
    · exact collapse_sweeps_tables head B e B.depth le_rfl δ h
    · have he := List.mem_singleton.mp h
      subst δ
      exact ⟨bpUpdate_functional _,collapseUpdate_motion _⟩

private theorem collapse_compile_bound {k n C : ℕ} (head : Fin k)
    (B : HolzerLayeredProgram n) (e : Fin B.width ↪ Fin C) (D d : ℕ)
    (hw : B.width ≤ C) (hd : B.depth ≤ D*(n+1)^d) :
    (collapseCompile head B e).length ≤ (D*(3*C+1)+2)*(n+1)^(d+1) := by
  rw [collapse_compile_length]
  have hunit : 2*(n+1)+1 ≤ 3*(n+1) := by omega
  have hmul := Nat.mul_le_mul hw hunit
  have hfactor : B.width*(2*(n+1)+1)+1 ≤ (3*C+1)*(n+1) := by
    calc
      _ ≤ C*(3*(n+1))+1 := Nat.add_le_add hmul (Nat.le_refl 1)
      _ ≤ C*(3*(n+1))+(n+1) := by omega
      _ = _ := by ring
  have hpow : 1 ≤ (n+1)^(d+1) := pow_pos (Nat.succ_pos n) _
  have htwo := Nat.mul_le_mul_left 2 hpow
  rw [Nat.mul_one] at htwo
  calc
    _ ≤ 2+(D*(n+1)^d)*((3*C+1)*(n+1)) :=
      Nat.add_le_add (Nat.le_refl 2) (Nat.mul_le_mul hd hfactor)
    _ = 2+D*(3*C+1)*(n+1)^(d+1) := by rw [pow_succ]; ring
    _ ≤ 2*(n+1)^(d+1)+D*(3*C+1)*(n+1)^(d+1) :=
      Nat.add_le_add htwo (Nat.le_refl _)
    _ = _ := by ring

private theorem collapse_finish_accepts {k C : ℕ} (w : List Bool) (head : Fin k)
    (B : HolzerLayeredProgram w.length) (e : Fin B.width ↪ Fin C) :
    (collapseFinish B e (false,collapseReachSet w head B e B.depth,∅)).1 = true ↔
      HolzerBPAccepts B (HolzerBPInput w) := by
  classical
  change decide (∃ r : Fin B.width,
    e r ∈ collapseReachSet w head B e B.depth ∧ r ∈ B.final) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr,hf⟩
    exact ⟨r,(collapse_reach_mem w head B e B.depth le_rfl r).mp hr,hf⟩
  · rintro ⟨r,hr,hf⟩
    exact ⟨r,(collapse_reach_mem w head B e B.depth le_rfl r).mpr hr,hf⟩

/-- Corollary 11, converse direction. The machine is deterministic
even for branching programs with existential splits. It uses one
query head and stationary spare heads, so works at every positive
head count and satisfies synchronized termination. -/
theorem holzerConstantWidth_subset_nuDi (k : ℕ) (hk : 0 < k)
    (det : Bool) (mode : HolzerTrajectory) :
    HolzerConstantWidthBPClass det ⊆ HolzerNuDiClass Bool k det false mode := by
  classical
  intro L hL
  obtain ⟨B,C,D,d,_hC,_hD,hB,hLang⟩ := hL
  let head : Fin k := ⟨0,hk⟩
  let e (n : ℕ) : Fin (B n).width ↪ Fin C := collapseEmbed (hB n).1
  let P (n : ℕ) := collapseCompile head (B n) (e n)
  let F : CollapseControl C → Prop := fun s => s.1 = true
  have hp : ∃ K f : ℕ, 0 < K ∧ ∀ n, (P n).length ≤ K*(n+1)^f := by
    refine ⟨D*(3*C+1)+2,d+1,by omega,?_⟩
    intro n
    exact collapse_compile_bound head (B n) (e n) D d (hB n).1 (hB n).2.1
  have htables (n : ℕ) (δ : BpTable (CollapseControl C) k) (hδ : δ ∈ P n) :
      BpFunctional δ ∧ CollapseMotion δ :=
    collapse_compile_tables head (B n) (e n) δ hδ
  have hfull (w : List Bool) : ∃ z,
      BpExec w (P w.length) (collapseStart C,bpInitialPos k w.length) z :=
    ⟨_,(collapse_compile_correct w head (B w.length) (e w.length) _).mpr rfl⟩
  have hu := collapseReplay_synchronized P (collapseStart C) F hp
    (fun n δ hδ => (htables n δ hδ).1) (fun n δ hδ => (htables n δ hδ).2) hfull
  have hdi : HolzerNonuniformDI mode (bpMachine P (collapseStart C) F hp) := by
    cases mode with
    | definedTime => exact hu.1.1
    | full => exact HolzerU_implies_F hu.1
    | synchronized => exact hu
  refine ⟨inferInstance,inferInstance,hk,Fintype.card (CollapseControl C),
    bpMachine P (collapseStart C) F hp,?_,?_,hdi,?_⟩
  · intro _
    exact bpMachine_det P (collapseStart C) F hp
      (fun n δ hδ => (htables n δ hδ).1)
  · intro h
    cases h
  · apply Set.ext
    intro w
    change HolzerNonuniformAccepts (bpMachine P (collapseStart C) F hp) w ↔ w ∈ L
    rw [bpMachine_accepts]
    apply Iff.trans _ (hLang w).symm
    constructor
    · rintro ⟨z,hz,hf⟩
      have he := (collapse_compile_correct w head (B w.length) (e w.length) z).mp hz
      subst z
      exact (collapse_finish_accepts w head (B w.length) (e w.length)).mp hf
    · intro h
      exact ⟨_,(collapse_compile_correct w head (B w.length) (e w.length) _).mpr rfl,
        (collapse_finish_accepts w head (B w.length) (e w.length)).mpr h⟩

/-- Theorem 10: all positive-head nonuniform Di classes are equal,
by the two inclusions through the constant-width class. -/
theorem HolzerTheoremTenStatement_holds : HolzerTheoremTenStatement := by
  intro k hk det mode
  apply Set.Subset.antisymm
  · exact (holzerNuDi_subset_constantWidth k det mode).trans
      (holzerConstantWidth_subset_nuDi 1 (by omega) det mode)
  · exact (holzerNuDi_subset_constantWidth 1 det mode).trans
      (holzerConstantWidth_subset_nuDi k hk det mode)

/-- Corollary 11: the constant-width class is exactly each positive
head class, hence also their existential union. -/
theorem HolzerCorollaryElevenStatement_holds : HolzerCorollaryElevenStatement := by
  intro det mode L
  have h (k : ℕ) (hk : 0 < k) :
      L ∈ HolzerNuDiClass Bool k det false mode ↔ L ∈ HolzerConstantWidthBPClass det :=
    ⟨fun hL => holzerNuDi_subset_constantWidth k det mode hL,
      fun hL => holzerConstantWidth_subset_nuDi k hk det mode hL⟩
  refine ⟨?_,h⟩
  constructor
  · rintro ⟨k,hk,hL⟩
    exact (h k hk).mp hL
  · intro hL
    exact ⟨1,by omega,(h 1 (by omega)).mpr hL⟩

end

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerConstantWidth_subset_nuDi
#print axioms Agafonov.Holzer.HolzerTheoremTenStatement_holds
#print axioms Agafonov.Holzer.HolzerCorollaryElevenStatement_holds
