module
public import Agafonov.Closing.Holzer3.DistanceFrontier
public import Agafonov.Holzer.ComplexityTheorems
@[expose] public section

/-!
# Time-frontier and leveled shortest-distance width

Holzer (2002), section 2, Lemma 12 and Corollary 11. A leveled DAG
has just one path length from the source to any reachable node.
More generally, requiring bounded cardinality of each exact-length
frontier suffices for both branching-program comparison results.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

/-- A graph has a unique length for paths from its source to each
reachable vertex. In particular, any leveled graph in the sense of
Holzer's Section 2 satisfies this condition. -/
def SourceLeveled {n : ℕ} (B : HolzerDagProgram n) : Prop :=
  ∀ t r v, holzerDagReachAt B t v → holzerDagReachAt B r v → t = r

/-- Reachability in exactly a specified number of edges from an arbitrary vertex. -/
def dagReachFromAt {n : ℕ} (B : HolzerDagProgram n) (u : Fin B.size) :
    ℕ → Fin B.size → Prop
  | 0, v => v = u
  | t+1, v => ∃ w, dagReachFromAt B u t w ∧ HolzerDagEdge B w v

/-- Holzer's leveled condition: all directed paths connecting the same
two vertices have the same length. -/
def PathLeveled {n : ℕ} (B : HolzerDagProgram n) : Prop :=
  ∀ u v t r, dagReachFromAt B u t v → dagReachFromAt B u r v → t = r

/-- Exact-length reachability from the distinguished source is the original DAG reachability predicate. -/
theorem reachFrom_start {n : ℕ} (B : HolzerDagProgram n) (t : ℕ) (v : Fin B.size) :
    dagReachFromAt B B.start t v ↔ holzerDagReachAt B t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    constructor
    · rintro ⟨u,hu,he⟩
      exact ⟨u,(ih u).mp hu,he⟩
    · rintro ⟨u,hu,he⟩
      exact ⟨u,(ih u).mpr hu,he⟩

/-- Holzer’s all-endpoint leveling condition implies unique path lengths from the source. -/
theorem sourceLeveled_of_pathLeveled {n : ℕ} (B : HolzerDagProgram n)
    (h : PathLeveled B) : SourceLeveled B := by
  intro t r v ht hr
  exact h B.start v t r ((reachFrom_start B t v).mpr ht) ((reachFrom_start B r v).mpr hr)

/-- Polynomial-depth DAG programs with a bound on the cardinality
of every exact-length graph reachability frontier. -/
def PathFrontierClass (k : ℕ) (det : Bool) : HolzerBinaryClass :=
  {L | ∃ (B : (n : ℕ) → HolzerDagProgram n) (C D e : ℕ),
    0 < C ∧ 0 < D ∧
    (∀ n, HolzerDagOrdered (B n) ∧
      (det = true → HolzerDagDeterministic (B n)) ∧
      (∀ t, (pathFrontier (B n) t).card ≤ C * (n+2)^k) ∧
      (∀ t v, holzerDagReachAt (B n) t v → t ≤ D * (n+1)^e)) ∧
    ∀ w, w ∈ L ↔ HolzerDagAccepts (B w.length) (HolzerBPInput w)}

/-- The shortest-distance class restricted to leveled graphs. -/
def LeveledWidthClass (k : ℕ) (det : Bool) : HolzerBinaryClass :=
  {L | ∃ (B : (n : ℕ) → HolzerDagProgram n) (C D e : ℕ),
    0 < C ∧ 0 < D ∧
    (∀ n, HolzerDagOrdered (B n) ∧ PathLeveled (B n) ∧
      (det = true → HolzerDagDeterministic (B n)) ∧
      (∀ t, (holzerDagLevel (B n) t).ncard ≤ C * (n+2)^k) ∧
      (∀ t v, holzerDagReachAt (B n) t v → t ≤ D * (n+1)^e)) ∧
    ∀ w, w ∈ L ↔ HolzerDagAccepts (B w.length) (HolzerBPInput w)}

/-- For source-leveled graphs the shortest distance and the
unique path length agree. -/
theorem frontier_eq_level {n : ℕ} (B : HolzerDagProgram n)
    (hl : SourceLeveled B) (t : ℕ) :
    (↑(pathFrontier B t) : Set (Fin B.size)) = holzerDagLevel B t := by
  ext v
  change (v ∈ pathFrontier B t) ↔
    (holzerDagReachAt B t v ∧ ∀ j < t, ¬ holzerDagReachAt B j v)
  rw [mem_pathFrontier]
  constructor
  · intro h
    exact ⟨h, fun j hj he => (Nat.ne_of_lt hj) (hl j t v he h)⟩
  · exact And.left

/-- A shortest-distance bound on source-leveled graphs is also an
exact-length frontier width bound. -/
theorem leveledWidth_subset_frontier (k : ℕ) (det : Bool) :
    LeveledWidthClass k det ⊆ PathFrontierClass k det := by
  rintro L ⟨B,C,D,e,hC,hD,hB,hL⟩
  refine ⟨B,C,D,e,hC,hD,?_,hL⟩
  intro n
  obtain ⟨ho,hl,hdet,hw,hd⟩ := hB n
  refine ⟨ho,hdet,fun t => ?_,hd⟩
  rw [← Set.ncard_coe_finset, frontier_eq_level _ (sourceLeveled_of_pathLeveled _ hl)]
  exact hw t

/-- Positive width exponents are unchanged by frontier simulation. -/
theorem frontier_subset_bp {k : ℕ} (hk : 0 < k) (det : Bool) :
    PathFrontierClass k det ⊆ HolzerBPClass k det := by
  rintro L ⟨B,C,D,e,hC,hD,hB,hL⟩
  let P (n : ℕ) := frontierLayered (B n) (C*(n+2)^k) (D*(n+1)^e) (hB n).2.2.1
  refine ⟨hk,P,C+2,D+1,e,by omega,by omega,?_,?_⟩
  · intro n
    obtain ⟨_,hdet,hw,hd⟩ := hB n
    refine ⟨?_,?_,fun h => frontierLayered_det _ _ _ _ (hdet h)⟩
    · change C*(n+2)^k+2 ≤ (C+2)*(n+2)^k
      have hone : 1 ≤ (n+2)^k := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul]
      have := Nat.mul_le_mul_left 2 hone
      omega
    · change D*(n+1)^e+1 ≤ (D+1)*(n+1)^e
      have hone : 1 ≤ (n+1)^e := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · intro w
    exact (hL w).trans (frontierLayered_accepts _ _ _ _ (hB w.length).2.2.2 _).symm

/-- Constant exact-length frontier width also suffices for constant
adjacent-layer width. -/
theorem frontier_subset_constant (det : Bool) :
    PathFrontierClass 0 det ⊆ HolzerConstantWidthBPClass det := by
  rintro L ⟨B,C,D,e,hC,hD,hB,hL⟩
  let P (n : ℕ) := frontierLayered (B n) (C*(n+2)^0) (D*(n+1)^e) (hB n).2.2.1
  refine ⟨P,C+2,D+1,e,by omega,by omega,?_,?_⟩
  · intro n
    obtain ⟨_,hdet,hw,hd⟩ := hB n
    refine ⟨?_,?_,fun h => frontierLayered_det _ _ _ _ (hdet h)⟩
    · change C*(n+2)^0+2 ≤ C+2
      simp
    · change D*(n+1)^e+1 ≤ (D+1)*(n+1)^e
      have hone : 1 ≤ (n+1)^e := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · intro w
    exact (hL w).trans (frontierLayered_accepts _ _ _ _ (hB w.length).2.2.2 _).symm

/-- The vertex of the flattened layered program for slot `s` of layer `t`. -/
def layerIndex {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    Fin ((B.depth+1)*B.width) := by
  refine ⟨t*B.width+s.val,?_⟩
  calc
    t*B.width+s.val < t*B.width+B.width := Nat.add_lt_add_left s.isLt _
    _ = (t+1)*B.width := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (B.depth+1)*B.width := Nat.mul_le_mul_right B.width (Nat.succ_le_succ ht)

/-- The slot of a vertex of the flattened layered program within its layer. -/
def layerSlot {n : ℕ} (B : HolzerLayeredProgram n)
    (v : Fin ((B.depth+1)*B.width)) : Fin B.width :=
  ⟨v.val % B.width, Nat.mod_lt _ (Nat.zero_lt_of_lt B.start.isLt)⟩

/-- A branching-program node with its successor slots relabelled by `enc`. -/
def layerNode {n b c : ℕ} (enc : Fin b → Fin c) :
    HolzerBranchNode n b → HolzerDagNode n c
  | .query i l r => .query i (enc l) (enc r)
  | .split l r => .split (enc l) (enc r)
  | .relay a => .relay (enc a)

private theorem layerIndex_div {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    (layerIndex B t ht s).val / B.width = t := by
  change (t*B.width+s.val)/B.width = t
  have hp : 0 < B.width := Nat.zero_lt_of_lt B.start.isLt
  rw [Nat.add_comm (t*B.width) s.val, Nat.add_mul_div_right s.val t hp,
    Nat.div_eq_of_lt s.isLt, Nat.zero_add]

private theorem layered_edge_rank {n : ℕ} (B : HolzerLayeredProgram n)
    (u v : Fin (holzerLayeredDag B).size)
    (he : HolzerDagEdge (holzerLayeredDag B) u v) :
    v.val/B.width = u.val/B.width+1 := by
  let t := u.val/B.width
  have hu : (holzerLayeredDag B).nodes u =
      if h : t < B.depth then
        layerNode (layerIndex B (t+1) (Nat.succ_le_of_lt h))
          (B.nodes ⟨t,h⟩ (layerSlot B u))
      else if layerSlot B u ∈ B.final then .accept else .reject := rfl
  unfold HolzerDagEdge at he
  rw [hu] at he
  by_cases ht : t < B.depth
  · rw [dite_eq_left ht] at he
    generalize B.nodes ⟨t,ht⟩ (layerSlot B u) = nd at he
    have htar : ∃ s : Fin B.width, v = layerIndex B (t+1) (Nat.succ_le_of_lt ht) s := by
      cases nd with
      | query i l r | split l r =>
        change v = _ ∨ v = _ at he
        rcases he with h | h
        · exact ⟨l,h⟩
        · exact ⟨r,h⟩
      | relay a => exact ⟨a,he⟩
    obtain ⟨s,hs⟩ := htar
    rw [hs,layerIndex_div]
  · rw [dite_eq_right ht] at he
    by_cases hf : layerSlot B u ∈ B.final
    · rw [ite_eq_left hf] at he
      exact he.elim
    · rw [ite_eq_right hf] at he
      exact he.elim

private theorem layered_reach_rank {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (v : Fin (holzerLayeredDag B).size)
    (h : holzerDagReachAt (holzerLayeredDag B) t v) :
    v.val/B.width = t := by
  induction t generalizing v with
  | zero =>
    change v = (holzerLayeredDag B).start at h
    rw [h]
    exact layerIndex_div B 0 (Nat.zero_le _) B.start
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := h
    rw [layered_edge_rank B u v he,ih u hu]

private theorem layered_source_leveled {n : ℕ} (B : HolzerLayeredProgram n) :
    SourceLeveled (holzerLayeredDag B) := by
  intro t r v ht hr
  exact (layered_reach_rank B t v ht).symm.trans (layered_reach_rank B r v hr)

private theorem layered_path_rank {n : ℕ} (B : HolzerLayeredProgram n)
    (u : Fin (holzerLayeredDag B).size) (t : ℕ) (v : Fin (holzerLayeredDag B).size)
    (h : dagReachFromAt (holzerLayeredDag B) u t v) :
    v.val / B.width = u.val / B.width + t := by
  induction t generalizing v with
  | zero =>
    change v = u at h
    subst v
    exact (Nat.add_zero _).symm
  | succ t ih =>
    obtain ⟨w,hw,he⟩ := h
    rw [layered_edge_rank B w v he, ih w hw]
    omega

private theorem layered_path_leveled {n : ℕ} (B : HolzerLayeredProgram n) :
    PathLeveled (holzerLayeredDag B) := by
  intro u v t r ht hr
  have h := (layered_path_rank B u t v ht).symm.trans (layered_path_rank B u r v hr)
  omega

private theorem layered_frontier_width {n : ℕ} (B : HolzerLayeredProgram n) (t : ℕ) :
    (pathFrontier (holzerLayeredDag B) t).card ≤ B.width := by
  classical
  let f (v : pathFrontier (holzerLayeredDag B) t) : Fin B.width := layerSlot B v.val
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Fin.ext
    have hu := layered_reach_rank B t u.val ((mem_pathFrontier _ _ _).mp u.property)
    have hv := layered_reach_rank B t v.val ((mem_pathFrontier _ _ _).mp v.property)
    have hm := congrArg Fin.val h
    change u.val.val % B.width = v.val.val % B.width at hm
    calc
      u.val.val = (u.val.val/B.width)*B.width+u.val.val%B.width :=
        (Nat.div_add_mod' u.val.val B.width).symm
      _ = (v.val.val/B.width)*B.width+v.val.val%B.width := by rw [hu,hv,hm]
      _ = v.val.val := Nat.div_add_mod' v.val.val B.width
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem layered_depth {n : ℕ} (B : HolzerLayeredProgram n)
    (t : ℕ) (v : Fin (holzerLayeredDag B).size)
    (h : holzerDagReachAt (holzerLayeredDag B) t v) : t ≤ B.depth := by
  have hv : v.val < (B.depth+1)*B.width := v.isLt
  have hlt := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt B.start.isLt)).mpr hv
  rw [layered_reach_rank B t v h] at hlt
  omega

private theorem layered_level_width {n : ℕ} (B : HolzerLayeredProgram n) (t : ℕ) :
    (holzerDagLevel (holzerLayeredDag B) t).ncard ≤ B.width := by
  rw [← frontier_eq_level _ (layered_source_leveled B), Set.ncard_coe_finset]
  exact layered_frontier_width B t

/-- The usual layer-major DAG encoding preserves the width exponent
and obeys the unique source-path-length condition. -/
theorem bp_subset_leveledWidth (k : ℕ) (det : Bool) :
    HolzerBPClass k det ⊆ LeveledWidthClass k det := by
  rintro L ⟨_,B,C,D,e,hC,hD,hB,hL⟩
  refine ⟨fun n => holzerLayeredDag (B n),C,D,e,hC,hD,?_,?_⟩
  · intro n
    obtain ⟨hw,hd,hdet⟩ := hB n
    exact ⟨holzerLayeredDag_ordered _,layered_path_leveled _,
      fun h => holzerLayeredDag_deterministic _ (hdet h),
      fun t => (layered_level_width _ t).trans hw,
      fun t v h => (layered_depth _ t v h).trans hd⟩
  · intro w
    exact (hL w).trans (holzerLayeredDag_accepts _ _).symm

/-- The constant-width layered encoding is also source-leveled. -/
theorem constant_subset_leveledWidth (det : Bool) :
    HolzerConstantWidthBPClass det ⊆ LeveledWidthClass 0 det := by
  rintro L ⟨B,C,D,e,hC,hD,hB,hL⟩
  refine ⟨fun n => holzerLayeredDag (B n),C,D,e,hC,hD,?_,?_⟩
  · intro n
    obtain ⟨hw,hd,hdet⟩ := hB n
    exact ⟨holzerLayeredDag_ordered _,layered_path_leveled _,
      fun h => holzerLayeredDag_deterministic _ (hdet h),
      fun t => (layered_level_width _ t).trans (by simpa using hw),
      fun t v h => (layered_depth _ t v h).trans hd⟩
  · intro w
    exact (hL w).trans (holzerLayeredDag_accepts _ _).symm

/-- Holzer's Lemma 12 holds with exact-length graph frontiers
as the width measure, whether or not the graph is leveled. -/
theorem frontier_lemmaTwelve {k : ℕ} (hk : 0 < k) (det : Bool) :
    HolzerNuClass Bool k det false = PathFrontierClass k det := by
  rw [HolzerLemmaTwelveStatement_holds k hk det]
  exact Set.Subset.antisymm
    ((bp_subset_leveledWidth k det).trans (leveledWidth_subset_frontier k det))
    (frontier_subset_bp hk det)

/-- Holzer's Lemma 12 holds for shortest-distance widths on leveled graphs. -/
theorem leveled_lemmaTwelve {k : ℕ} (hk : 0 < k) (det : Bool) :
    HolzerNuClass Bool k det false = LeveledWidthClass k det := by
  rw [HolzerLemmaTwelveStatement_holds k hk det]
  exact Set.Subset.antisymm (bp_subset_leveledWidth k det)
    ((leveledWidth_subset_frontier k det).trans (frontier_subset_bp hk det))

/-- The constant-frontier comparison of Corollary 11. -/
theorem frontier_corollaryEleven (det : Bool) (L : Set (List Bool)) :
    (∃ k, 0 < k ∧ L ∈ HolzerNuDiClass Bool k det false .definedTime) ↔
    L ∈ PathFrontierClass 0 det := by
  have he : HolzerConstantWidthBPClass det = PathFrontierClass 0 det :=
    Set.Subset.antisymm
      ((constant_subset_leveledWidth det).trans (leveledWidth_subset_frontier 0 det))
      (frontier_subset_constant det)
  rw [← he, HolzerBarringtonStatement_holds det]
  exact ⟨fun ⟨k,hk,hL⟩ => (HolzerTheoremFiveTwoStatement_holds k hk det .definedTime) ▸ hL,
    fun hL => ⟨1,Nat.one_pos,
      (HolzerTheoremFiveTwoStatement_holds 1 Nat.one_pos det .definedTime).symm ▸ hL⟩⟩

/-- Corollary 11 for shortest-distance width on leveled graphs. -/
theorem leveled_corollaryEleven (det : Bool) (L : Set (List Bool)) :
    (∃ k, 0 < k ∧ L ∈ HolzerNuDiClass Bool k det false .definedTime) ↔
    L ∈ LeveledWidthClass 0 det := by
  have he : HolzerConstantWidthBPClass det = LeveledWidthClass 0 det :=
    Set.Subset.antisymm (constant_subset_leveledWidth det)
      ((leveledWidth_subset_frontier 0 det).trans (frontier_subset_constant det))
  rw [← he, HolzerBarringtonStatement_holds det]
  exact ⟨fun ⟨k,hk,hL⟩ => (HolzerTheoremFiveTwoStatement_holds k hk det .definedTime) ▸ hL,
    fun hL => ⟨1,Nat.one_pos,
      (HolzerTheoremFiveTwoStatement_holds 1 Nat.one_pos det .definedTime).symm ▸ hL⟩⟩

/-- Forgetting the leveling requirement gives the unrestricted
shortest-distance DAG class. -/
theorem leveledWidth_subset_dagWidth (k : ℕ) (det : Bool) :
    LeveledWidthClass k det ⊆ HolzerDagWidthClass k det := by
  rintro L ⟨B,C,D,e,hC,hD,hB,hL⟩
  refine ⟨B,C,D,e,hC,hD,?_,hL⟩
  intro n
  obtain ⟨ho,_,hdet,hw,hd⟩ := hB n
  exact ⟨ho,hdet,hw,hd⟩

/-- The automaton-to-program half of the unrestricted shortest-distance
Lemma 12 holds, with the original width exponent. -/
theorem dagWidth_lemmaTwelve_forward {k : ℕ} (hk : 0 < k) (det : Bool) :
    HolzerNuClass Bool k det false ⊆ HolzerDagWidthClass k det := by
  rw [leveled_lemmaTwelve hk det]
  exact leveledWidth_subset_dagWidth k det

/-- The automaton-to-program half of the unrestricted shortest-distance
Corollary 11 holds without a complexity-class collapse assumption. -/
theorem dagWidth_corollaryEleven_forward (det : Bool) (L : Set (List Bool))
    (h : ∃ k, 0 < k ∧ L ∈ HolzerNuDiClass Bool k det false .definedTime) :
    L ∈ HolzerDagWidthClass 0 det :=
  leveledWidth_subset_dagWidth 0 det ((leveled_corollaryEleven det L).mp h)


end Agafonov.Closing.Holzer3
