module
public import Agafonov.Holzer.DagDistanceWidth
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
@[expose] public section

/-!
# Shortest-distance levels and polynomial-size programs

Holzer (2002), Lemma 12 and Corollary 11. A shortest-distance
width bound counts every graph-reachable node once. Pruning the
other nodes gives a size bound without changing the language.
-/

namespace Agafonov.Closing.Holzer

open Agafonov.Holzer

noncomputable section

private def reachableNodes {n : ℕ} (B : HolzerDagProgram n) : Finset (Fin B.size) := by
  classical
  exact Finset.univ.filter (fun v => ∃ t, holzerDagReachAt B t v)

private theorem mem_reachable {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    v ∈ reachableNodes B ↔ ∃ t, holzerDagReachAt B t v := by
  classical
  simp [reachableNodes]

private theorem start_mem {n : ℕ} (B : HolzerDagProgram n) :
    B.start ∈ reachableNodes B :=
  (mem_reachable B _).mpr ⟨0, rfl⟩

private theorem successor_mem {n : ℕ} (B : HolzerDagProgram n) {u v : Fin B.size}
    (hu : u ∈ reachableNodes B) (he : HolzerDagEdge B u v) : v ∈ reachableNodes B := by
  obtain ⟨t, ht⟩ := (mem_reachable B u).mp hu
  exact (mem_reachable B v).mpr ⟨t + 1, u, ht, he⟩

private def reachableOrder {n : ℕ} (B : HolzerDagProgram n) :
    Fin (reachableNodes B).card ≃o reachableNodes B :=
  (reachableNodes B).orderIsoOfFin rfl

private def originalNode {n : ℕ} (B : HolzerDagProgram n)
    (v : Fin (reachableNodes B).card) : Fin B.size :=
  (reachableOrder B v).val

private def reachableIndex {n : ℕ} (B : HolzerDagProgram n)
    (v : Fin B.size) : Fin (reachableNodes B).card := by
  classical
  exact if h : v ∈ reachableNodes B then (reachableOrder B).symm ⟨v, h⟩
    else (reachableOrder B).symm ⟨B.start, start_mem B⟩

private theorem originalIndex {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size)
    (hv : v ∈ reachableNodes B) : originalNode B (reachableIndex B v) = v := by
  classical
  simp [reachableIndex, hv, originalNode]

private theorem indexOriginal {n : ℕ} (B : HolzerDagProgram n)
    (v : Fin (reachableNodes B).card) : reachableIndex B (originalNode B v) = v := by
  classical
  have h : originalNode B v ∈ reachableNodes B := (reachableOrder B v).property
  unfold reachableIndex
  rw [dite_eq_left h]
  have he : (⟨originalNode B v, h⟩ : reachableNodes B) = reachableOrder B v :=
    Subtype.ext rfl
  rw [he, OrderIso.symm_apply_apply]

private theorem eq_index {n : ℕ} (B : HolzerDagProgram n)
    (u : Fin (reachableNodes B).card) (v : Fin B.size) (hv : v ∈ reachableNodes B) :
    u = reachableIndex B v ↔ originalNode B u = v := by
  constructor
  · intro h
    rw [h, originalIndex B v hv]
  · intro h
    rw [← h, indexOriginal]

private def renumber {n b c : ℕ} (f : Fin b → Fin c) :
    HolzerDagNode n b → HolzerDagNode n c
  | .query i l r => .query i (f l) (f r)
  | .split l r => .split (f l) (f r)
  | .relay v => .relay (f v)
  | .accept => .accept
  | .reject => .reject

private def reachableProgram {n : ℕ} (B : HolzerDagProgram n) : HolzerDagProgram n :=
  ⟨(reachableNodes B).card, reachableIndex B B.start,
    fun u => renumber (reachableIndex B) (B.nodes (originalNode B u))⟩

private theorem reachable_edges {n : ℕ} (B : HolzerDagProgram n)
    (u v : Fin (reachableNodes B).card) :
    HolzerDagEdge (reachableProgram B) u v ↔ HolzerDagEdge B (originalNode B u) (originalNode B v) := by
  have hm (z : Fin B.size) (h : HolzerDagEdge B (originalNode B u) z) :
      z ∈ reachableNodes B := successor_mem B (reachableOrder B u).property h
  unfold HolzerDagEdge at hm ⊢
  have hn : (reachableProgram B).nodes u =
      renumber (reachableIndex B) (B.nodes (originalNode B u)) := rfl
  rw [hn]
  generalize B.nodes (originalNode B u) = node at hm ⊢
  cases node with
  | query i l r | split l r =>
    exact or_congr (eq_index B v l (hm l (Or.inl rfl))) (eq_index B v r (hm r (Or.inr rfl)))
  | relay a => exact eq_index B v a (hm a rfl)
  | accept | reject => rfl

private theorem reachable_steps {n : ℕ} (B : HolzerDagProgram n) (x : Fin n → Bool)
    (u v : Fin (reachableNodes B).card) :
    HolzerDagStep (reachableProgram B) x u v ↔
      HolzerDagStep B x (originalNode B u) (originalNode B v) := by
  have hm (z : Fin B.size) (h : HolzerDagEdge B (originalNode B u) z) :
      z ∈ reachableNodes B := successor_mem B (reachableOrder B u).property h
  unfold HolzerDagEdge at hm
  unfold HolzerDagStep
  have hn : (reachableProgram B).nodes u =
      renumber (reachableIndex B) (B.nodes (originalNode B u)) := rfl
  rw [hn]
  generalize B.nodes (originalNode B u) = node at hm ⊢
  cases node with
  | query i l r =>
    cases hx : x i
    · simp only [renumber, hx, Bool.false_eq_true, ite_false]
      exact eq_index B v l (hm l (Or.inl rfl))
    · simp only [renumber, hx, ite_true]
      exact eq_index B v r (hm r (Or.inr rfl))
  | split l r =>
    exact or_congr (eq_index B v l (hm l (Or.inl rfl))) (eq_index B v r (hm r (Or.inr rfl)))
  | relay a => exact eq_index B v a (hm a rfl)
  | accept | reject => rfl

private theorem original_step_edge {n : ℕ} (B : HolzerDagProgram n) (x : Fin n → Bool)
    {u v : Fin B.size} (h : HolzerDagStep B x u v) : HolzerDagEdge B u v := by
  unfold HolzerDagStep at h
  unfold HolzerDagEdge
  generalize B.nodes u = node at h ⊢
  cases node with
  | query i l r =>
    cases hx : x i
    · exact Or.inl (by simpa [hx] using h)
    · exact Or.inr (by simpa [hx] using h)
  | split | relay | accept | reject => exact h

private theorem reachable_ordered {n : ℕ} (B : HolzerDagProgram n)
    (h : HolzerDagOrdered B) : HolzerDagOrdered (reachableProgram B) := by
  intro u v he
  exact (reachableOrder B).lt_iff_lt.mp (h _ _ ((reachable_edges B u v).mp he))

private theorem reachable_det {n : ℕ} (B : HolzerDagProgram n)
    (h : HolzerDagDeterministic B) : HolzerDagDeterministic (reachableProgram B) := by
  intro u
  have hode := h (originalNode B u)
  have hn : (reachableProgram B).nodes u =
      renumber (reachableIndex B) (B.nodes (originalNode B u)) := rfl
  rw [hn]
  generalize B.nodes (originalNode B u) = node at hode ⊢
  cases node <;> exact hode

private theorem reachable_terminal {n : ℕ} (B : HolzerDagProgram n)
    (v : Fin (reachableNodes B).card) :
    (reachableProgram B).nodes v = .accept ↔ B.nodes (originalNode B v) = .accept := by
  change renumber (reachableIndex B) (B.nodes (originalNode B v)) = .accept ↔ _
  cases B.nodes (originalNode B v) <;> simp [renumber]

private theorem reachable_accepts {n : ℕ} (B : HolzerDagProgram n) (x : Fin n → Bool) :
    HolzerDagAccepts (reachableProgram B) x ↔ HolzerDagAccepts B x := by
  constructor
  · rintro ⟨v, hv, ht⟩
    refine ⟨originalNode B v, ?_, (reachable_terminal B v).mp ht⟩
    have hh : Relation.ReflTransGen (HolzerDagStep B x)
        (originalNode B (reachableProgram B).start) (originalNode B v) :=
      hv.lift (originalNode B) (fun u v h => (reachable_steps B x u v).mp h)
    change Relation.ReflTransGen (HolzerDagStep B x)
      (originalNode B (reachableIndex B B.start)) (originalNode B v) at hh
    rwa [originalIndex B B.start (start_mem B)] at hh
  · rintro ⟨v, hv, ht⟩
    have walk {u : Fin B.size} (hu : Relation.ReflTransGen (HolzerDagStep B x) B.start u) :
        u ∈ reachableNodes B ∧
          Relation.ReflTransGen (HolzerDagStep (reachableProgram B) x)
            (reachableProgram B).start (reachableIndex B u) := by
      induction hu with
      | refl => exact ⟨start_mem B, .refl⟩
      | @tail a b _ hstep ih =>
        have hb := successor_mem B ih.1 (original_step_edge B x hstep)
        refine ⟨hb, ih.2.tail ((reachable_steps B x _ _).mpr ?_)⟩
        rwa [originalIndex B a ih.1, originalIndex B b hb]
    obtain ⟨hm, hr⟩ := walk hv
    refine ⟨reachableIndex B v, hr, (reachable_terminal B _).mpr ?_⟩
    rwa [originalIndex B v hm]

private theorem reachable_card {n : ℕ} (B : HolzerDagProgram n) (w d : ℕ)
    (hwidth : ∀ t, (holzerDagLevel B t).ncard ≤ w)
    (hdepth : ∀ t v, holzerDagReachAt B t v → t ≤ d) :
    (reachableNodes B).card ≤ (d + 1) * w := by
  classical
  let layer (t : ℕ) : Finset (Fin B.size) := Finset.univ.filter (fun v => v ∈ holzerDagLevel B t)
  have hsub : reachableNodes B ⊆ (Finset.range (d + 1)).biUnion layer := by
    intro v hv
    have he := (mem_reachable B v).mp hv
    have ht := Nat.find_spec he
    refine Finset.mem_biUnion.mpr ⟨Nat.find he, Finset.mem_range.mpr (by
      have := hdepth _ _ ht
      omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, fun j hj => Nat.find_min he hj⟩
  have hcard (t : ℕ) : (layer t).card = (holzerDagLevel B t).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [layer]
  calc
    _ ≤ ((Finset.range (d + 1)).biUnion layer).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.range (d + 1), (layer t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.range (d + 1), w :=
      Finset.sum_le_sum (fun t _ => (hcard t).le.trans (hwidth t))
    _ = _ := by simp

/-- In the shortest-distance interpretation of Holzer's width
definition, all polynomial width bounds give polynomial-size DAG
programs after restricting to graph-reachable vertices. -/
theorem dagWidth_subset_polySize (k : ℕ) (det : Bool) :
    HolzerDagWidthClass k det ⊆ HolzerPolySizeBPClass det := by
  rintro L ⟨B, C, D, e, _, _, hb, hL⟩
  refine ⟨fun n => reachableProgram (B n), (D + 1) * C, e + k, ?_, ?_⟩
  · intro n
    obtain ⟨ho, hd, hw, ht⟩ := hb n
    refine ⟨?_, reachable_ordered _ ho, fun h => reachable_det _ (hd h)⟩
    have hpow : (n + 1)^e ≤ (n + 2)^e := Nat.pow_le_pow_left (by omega) _
    have hpos : 1 ≤ (n + 2)^e := Nat.pow_pos (by omega)
    calc
      _ ≤ (D * (n + 1)^e + 1) * (C * (n + 2)^k) := reachable_card _ _ _ hw ht
      _ ≤ ((D + 1) * (n + 2)^e) * (C * (n + 2)^k) := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left D hpow) hpos
      _ = _ := by rw [pow_add]; ac_rfl
  · intro w
    exact (hL w).trans (reachable_accepts _ _).symm

/-- The shortest-distance class in Holzer, Lemma 12, is already
the polynomial-size class at every width exponent. -/
theorem dagWidth_eq_polySize (k : ℕ) (det : Bool) :
    HolzerDagWidthClass k det = HolzerPolySizeBPClass det :=
  Set.Subset.antisymm (dagWidth_subset_polySize k det) (holzerPolySize_subset_dagWidth k det)

/-- The literal shortest-distance Lemma 12 is equivalent to a
collapse of all positive fixed-head nonuniform classes to their
union, separately for each determinism flag. -/
theorem dagWidthLemmaTwelve_iff_collapse :
    HolzerDagWidthLemmaTwelveStatement ↔
      ∀ k det, 0 < k → HolzerNuClass Bool k det false = HolzerPolySizeBPClass det := by
  simp only [HolzerDagWidthLemmaTwelveStatement, dagWidth_eq_polySize]

/-- The literal shortest-distance Corollary 11 is equivalent to
both nonuniform NC¹ versus polynomial-size class equalities. -/
theorem dagWidthCorollaryEleven_iff_collapse :
    HolzerDagWidthCorollaryElevenStatement ↔
      ∀ det, HolzerNCOneClass = HolzerPolySizeBPClass det := by
  refine ⟨fun h det => holzerDagWidthCorollaryEleven_implies_collapse h det, ?_⟩
  intro h det L
  rw [dagWidth_eq_polySize, ← h det]
  exact ⟨fun ⟨k, hk, hL⟩ => (HolzerTheoremFiveTwoStatement_holds k hk det .definedTime) ▸ hL,
    fun hL => ⟨1, Nat.one_pos, (HolzerTheoremFiveTwoStatement_holds 1 Nat.one_pos det .definedTime).symm ▸ hL⟩⟩


end

end Agafonov.Closing.Holzer
