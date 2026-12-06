module
public import Agafonov.Algthermo.Energy.CommonMarker
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.OrderOfElement
@[expose] public section

/-!
# Boolean rectangles and return permutations

The structure theorem in §4 of *Partition functions of finite-state energies
and loss of normality* identifies the column clusters with the nonempty
marker rows. Words ending in the marker permute these clusters.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped Classical
noncomputable section

private abbrev BooleanRelation (α : Type*) := α → α → Prop

private def booleanComp {α : Type*} (r s : BooleanRelation α) : BooleanRelation α :=
  fun i j => ∃ k, r i k ∧ s k j

local infixl:70 " ⋄ " => booleanComp

private theorem booleanComp_assoc {α : Type*} (r s t : BooleanRelation α) :
    (r ⋄ s) ⋄ t = r ⋄ (s ⋄ t) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨k, ⟨l, hil, hlk⟩, hkj⟩
    exact ⟨l, hil, k, hlk, hkj⟩
  · rintro ⟨l, hil, k, hlk, hkj⟩
    exact ⟨k, ⟨l, hil, hlk⟩, hkj⟩

private abbrev BooleanCorner {α : Type*} (e : BooleanRelation α) :=
  {r : BooleanRelation α // e ⋄ r = r ∧ r ⋄ e = r}

private instance {α : Type*} (e : BooleanRelation α) [h : Fact (e ⋄ e = e)] :
    Monoid (BooleanCorner e) where
  one := ⟨e, h.out, h.out⟩
  mul r s := ⟨r.val ⋄ s.val, by rw [← booleanComp_assoc, r.property.1],
    by rw [booleanComp_assoc, s.property.2]⟩
  mul_assoc r s t := Subtype.ext (booleanComp_assoc r.val s.val t.val)
  one_mul r := Subtype.ext r.property.1
  mul_one r := Subtype.ext r.property.2

private def booleanSandwich {α : Type*} {e : BooleanRelation α}
    (he : e ⋄ e = e) (r : BooleanRelation α) : BooleanCorner e :=
  ⟨e ⋄ r ⋄ e,
    by rw [← booleanComp_assoc e (e ⋄ r) e, ← booleanComp_assoc e e r, he],
    by rw [booleanComp_assoc (e ⋄ r) e e, he]⟩

private theorem finiteMul_eq_one_swap {S : Type*} [Monoid S] [Finite S]
    {a b : S} (h : a * b = 1) : b * a = 1 := by
  have hinj : Function.Injective (fun x : S => x * a) := by
    intro x y hxy
    have he : (x * a) * b = (y * a) * b := congrArg (fun z => z * b) hxy
    simpa only [mul_assoc, h, mul_one] using he
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hinj 1
  change t * a = 1 at ht
  have htb : t = b := by
    calc
      t = t * (a * b) := by rw [h, mul_one]
      _ = b := by rw [← mul_assoc, ht, one_mul]
  exact htb ▸ ht

private theorem corner_exists_inverse {α : Type*} [Finite α] {e : BooleanRelation α}
    [h : Fact (e ⋄ e = e)] (g : BooleanCorner e) (a b : BooleanRelation α)
    (hfactor : e = a ⋄ g.val ⋄ b) :
    ∃ k : BooleanCorner e, g * k = 1 ∧ k * g = 1 := by
  let A := booleanSandwich h.out a
  let B := booleanSandwich h.out b
  have hab : A * g * B = 1 := by
    apply Subtype.ext
    change (e ⋄ a ⋄ e) ⋄ g.val ⋄ (e ⋄ b ⋄ e) = e
    calc
      _ = (e ⋄ a ⋄ g.val) ⋄ (e ⋄ b ⋄ e) := by
        rw [booleanComp_assoc (e ⋄ a) e g.val, g.property.1]
      _ = ((e ⋄ a ⋄ g.val) ⋄ e) ⋄ b ⋄ e := by simp only [booleanComp_assoc]
      _ = (e ⋄ a ⋄ g.val) ⋄ b ⋄ e := by
        rw [booleanComp_assoc (e ⋄ a) g.val e, g.property.2]
      _ = e ⋄ (a ⋄ g.val ⋄ b) ⋄ e := by simp only [booleanComp_assoc]
      _ = e := by rw [← hfactor, h.out, h.out]
  have ha : A * (g * B) = 1 := by rw [← mul_assoc, hab]
  have hga : g * (B * A) = 1 := by
    rw [← mul_assoc]
    exact finiteMul_eq_one_swap ha
  exact ⟨B * A, hga, finiteMul_eq_one_swap hga⟩

private theorem corner_power_identity {α : Type*} [Finite α] {e : BooleanRelation α}
    [Fact (e ⋄ e = e)] (g k : BooleanCorner e)
    (hgk : g * k = 1) (hkg : k * g = 1) :
    ∃ n : ℕ, 0 < n ∧ g ^ n = 1 := by
  let u : (BooleanCorner e)ˣ := ⟨g, k, hgk, hkg⟩
  let : Finite (BooleanCorner e)ˣ := Finite.of_injective _ Units.val_injective
  exact ⟨orderOf u, orderOf_pos u, congrArg Units.val (pow_orderOf_eq_one u)⟩

private theorem corner_edges_at_loop {α : Type*} [Finite α] {e : BooleanRelation α}
    [Fact (e ⋄ e = e)] (g k : BooleanCorner e)
    (hgk : g * k = 1) (hkg : k * g = 1)
    {x y : α} (he : e x x) (hg : g.val x x) :
    (g.val y x → e y x) ∧ (g.val x y → e x y) := by
  have hloop (n : ℕ) : (g ^ n).val x x := by
    induction n with
    | zero => rw [pow_zero]; exact he
    | succ n ih =>
      rw [pow_succ]
      exact ⟨x, ih, hg⟩
  obtain ⟨n, hn, hpow⟩ := corner_power_identity g k hgk hkg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  constructor
  · intro hy
    have h : (g ^ (m + 1)).val y x := by
      rw [pow_succ']
      exact ⟨x, hy, hloop m⟩
    rw [hpow] at h
    exact h
  · intro hy
    have h : (g ^ (m + 1)).val x y := by
      rw [pow_succ]
      exact ⟨x, hloop m, hy⟩
    rw [hpow] at h
    exact h

private theorem supports_start_mem {b d : ℕ} {M : WeightedEdges b d}
    {J : Finset (Fin d)} {w : List (Fin b)} {i j : Fin d}
    (h : M.supports J w i j) : i ∈ J := by
  obtain ⟨q, _, hstay, hi, _⟩ := h
  exact hi ▸ hstay 0

private theorem supports_end_mem {b d : ℕ} {M : WeightedEdges b d}
    {J : Finset (Fin d)} {w : List (Fin b)} {i j : Fin d}
    (h : M.supports J w i j) : j ∈ J := by
  obtain ⟨q, _, hstay, _, hj⟩ := h
  exact hj ▸ hstay _

private theorem supports_empty_iff {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (i j : Fin d) :
    M.supports J [] i j ↔ i ∈ J ∧ i = j := by
  constructor
  · intro h
    refine ⟨supports_start_mem h, ?_⟩
    obtain ⟨_, _, _, hi, hj⟩ := h
    exact hi.symm.trans hj
  · rintro ⟨hi, rfl⟩
    exact ⟨fun _ => i, fun t => Fin.elim0 t, fun _ => hi, rfl, rfl⟩

private theorem legal_run_reaches {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length + 1) → Fin d) (hq : M.Legal w q)
    (t : Fin (w.length + 1)) :
    (∃ u, M.supports Finset.univ u (q 0) (q t)) ∧
      (∃ u, M.supports Finset.univ u (q t) (q (Fin.last w.length))) := by
  induction w with
  | nil =>
    have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
    subst t
    exact ⟨⟨[], (supports_empty_iff M _ _ _).2 ⟨Finset.mem_univ _, rfl⟩⟩,
      ⟨[], (supports_empty_iff M _ _ _).2 ⟨Finset.mem_univ _, rfl⟩⟩⟩
  | cons a w ih =>
    let tail : Fin (w.length + 1) → Fin d := fun i => q i.succ
    have htail : M.Legal w tail := fun i => hq i.succ
    let head : Fin 2 → Fin d :=
      Fin.cons (α := fun _ : Fin 2 => Fin d) (q 0) (fun _ => tail 0)
    have hh : M.supports Finset.univ [a] (q 0) (tail 0) := by
      refine ⟨head, ?_, fun _ => Finset.mem_univ _, ?_, ?_⟩
      · intro i
        have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst i
        change (M.weight (head 0) a (head (0 : Fin 1).succ)).isSome = true
        simp only [head, Fin.cons_zero, Fin.cons_succ]
        exact hq (0 : Fin ((a :: w).length))
      · exact Fin.cons_zero (α := fun _ : Fin 2 => Fin d) _ _
      · change head (0 : Fin 1).succ = tail 0
        exact Fin.cons_succ (α := fun _ : Fin 2 => Fin d) _ _ _
    refine Fin.cases ?_ (fun s => ?_) t
    · obtain ⟨_, u, hu⟩ := ih tail htail 0
      exact ⟨⟨[], (supports_empty_iff M _ _ _).2 ⟨Finset.mem_univ _, rfl⟩⟩,
        ⟨[a] ++ u, (supports_append_iff M _ _ _ _ _).2 ⟨tail 0, hh, hu⟩⟩⟩
    · obtain ⟨⟨u, hu⟩, hright⟩ := ih tail htail s
      exact ⟨⟨[a] ++ u, (supports_append_iff M _ _ _ _ _).2 ⟨tail 0, hh, hu⟩⟩, hright⟩

/-- The SCC condition supplies internal connectivity. -/
theorem completeComponent_supports_between {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} (hJ : M.CompleteComponent J) {i j : Fin d}
    (hi : i ∈ J) (hj : j ∈ J) :
    ∃ w, M.supports J w i j := by
  classical
  obtain ⟨⟨s, hs⟩, _⟩ := hJ
  have hsi : ∃ u, M.supports Finset.univ u s i :=
    (Finset.mem_filter.mp (hs ▸ hi)).2.1
  have hjs : ∃ u, M.supports Finset.univ u j s :=
    (Finset.mem_filter.mp (hs ▸ hj)).2.2
  obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hs ▸ hi)).2.2
  obtain ⟨r, hr⟩ := (Finset.mem_filter.mp (hs ▸ hj)).2.1
  obtain ⟨q, hq, _, hqi, hqj⟩ :=
    (supports_append_iff M _ p r i j).2 ⟨s, hp, hr⟩
  refine ⟨p ++ r, q, hq, ?_, hqi, hqj⟩
  intro t
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := legal_run_reaches M (p ++ r) q hq t
  obtain ⟨a, ha⟩ := hsi
  obtain ⟨c, hc⟩ := hjs
  rw [hs]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨a ++ u, (supports_append_iff M _ a u s _).2 ⟨i, ha, hqi ▸ hu⟩⟩,
    ⟨w ++ c, (supports_append_iff M _ w c _ s).2 ⟨j, hqj ▸ hw, hc⟩⟩⟩

section Marker

variable {b d : ℕ} (M : WeightedEdges b d) {J : Finset (Fin d)} {v : List (Fin b)}

private theorem word_booleanComp (J : Finset (Fin d)) (u w : List (Fin b)) :
    M.supports J u ⋄ M.supports J w = M.supports J (u ++ w) :=
  funext fun i => funext fun j => propext (supports_append_iff M J u w i j).symm

private theorem marker_boolean_idem (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    M.supports J v ⋄ M.supports J v = M.supports J v :=
  (word_booleanComp M J v v).trans (hv.2 J hJ).1.symm

private theorem marker_sandwich_inverse (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (u : List (Fin b)) :
    ∃ k : BooleanRelation (Fin d),
      M.supports J v ⋄ k = k ∧ k ⋄ M.supports J v = k ∧
      M.supports J (v ++ u ++ v) ⋄ k = M.supports J v ∧
      k ⋄ M.supports J (v ++ u ++ v) = M.supports J v := by
  let : Fact (M.supports J v ⋄ M.supports J v = M.supports J v) :=
    ⟨marker_boolean_idem M hJ hv⟩
  let g := booleanSandwich (marker_boolean_idem M hJ hv) (M.supports J u)
  have hg : g.val = M.supports J (v ++ u ++ v) := by
    change M.supports J v ⋄ M.supports J u ⋄ M.supports J v = _
    rw [word_booleanComp, word_booleanComp]
  have hne : v ++ u ++ v ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_nil] at hl
    exact hv.1 (List.length_eq_zero_iff.mp (by omega))
  obtain ⟨a, c, hac⟩ := (hv.2 J hJ).2 (v ++ u ++ v) hne
  have hfactor : M.supports J v = M.supports J a ⋄ g.val ⋄ M.supports J c := by
    rw [hg, word_booleanComp, word_booleanComp]
    exact hac
  obtain ⟨k, hgk, hkg⟩ := corner_exists_inverse g _ _ hfactor
  have h₁ : g.val ⋄ k.val = M.supports J v := congrArg Subtype.val hgk
  have h₂ : k.val ⋄ g.val = M.supports J v := congrArg Subtype.val hkg
  exact ⟨k.val, k.property.1, k.property.2, hg ▸ h₁, hg ▸ h₂⟩

private theorem marker_sandwich_edges_at_loop (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (u : List (Fin b)) {x y : Fin d} (he : M.supports J v x x)
    (hg : M.supports J (v ++ u ++ v) x x) :
    (M.supports J (v ++ u ++ v) y x → M.supports J v y x) ∧
      (M.supports J (v ++ u ++ v) x y → M.supports J v x y) := by
  let : Fact (M.supports J v ⋄ M.supports J v = M.supports J v) :=
    ⟨marker_boolean_idem M hJ hv⟩
  let g := booleanSandwich (marker_boolean_idem M hJ hv) (M.supports J u)
  have hval : g.val = M.supports J (v ++ u ++ v) := by
    change M.supports J v ⋄ M.supports J u ⋄ M.supports J v = _
    rw [word_booleanComp, word_booleanComp]
  obtain ⟨k, hke, hek, hk₁, hk₂⟩ := marker_sandwich_inverse M hJ hv u
  let z : BooleanCorner (M.supports J v) := ⟨k, hke, hek⟩
  have hz₁ : g * z = 1 := by
    apply Subtype.ext
    change g.val ⋄ k = M.supports J v
    exact hval.symm ▸ hk₁
  have hz₂ : z * g = 1 := by
    apply Subtype.ext
    change k ⋄ g.val = M.supports J v
    exact hval.symm ▸ hk₂
  exact hval ▸ corner_edges_at_loop g z hz₁ hz₂ he (hval.symm ▸ hg)

private theorem marker_trans (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {i j k : Fin d} (hij : M.supports J v i j) (hjk : M.supports J v j k) :
    M.supports J v i k := by
  rw [(hv.2 J hJ).1, supports_append_iff]
  exact ⟨j, hij, hjk⟩

private theorem marker_sandwich_intro {u : List (Fin b)} {i j k l : Fin d}
    (hij : M.supports J v i j) (hjk : M.supports J u j k)
    (hkl : M.supports J v k l) :
    M.supports J (v ++ u ++ v) i l :=
  (supports_append_iff M J _ _ _ _).2
    ⟨k, (supports_append_iff M J _ _ _ _).2 ⟨j, hij, hjk⟩, hkl⟩

private def markerRow (J : Finset (Fin d)) (v : List (Fin b)) (i : Fin d) :
    Finset (Fin d) := J.filter (M.supports J v i)

private theorem mem_markerRow {i j : Fin d} :
    j ∈ markerRow M J v i ↔ M.supports J v i j := by
  unfold markerRow
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨supports_end_mem h, h⟩⟩

/-- Every marker edge factors through a state with a marker loop. -/
theorem marker_supports_factor_loop (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {i j : Fin d} (hij : M.supports J v i j) :
    ∃ a, M.supports J v i a ∧ M.supports J v a a ∧ M.supports J v a j := by
  classical
  let A := J.filter fun a => M.supports J v i a ∧ M.supports J v a j
  have hA : A.Nonempty := by
    obtain ⟨a, hia, haj⟩ :=
      (supports_append_iff M J v v i j).1 ((hv.2 J hJ).1 ▸ hij)
    exact ⟨a, Finset.mem_filter.mpr ⟨supports_start_mem haj, hia, haj⟩⟩
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image A (fun k => (markerRow M J v k).card) hA
  obtain ⟨_, hia, haj⟩ := Finset.mem_filter.mp ha
  obtain ⟨c, hic, hca⟩ :=
    (supports_append_iff M J v v i a).1 ((hv.2 J hJ).1 ▸ hia)
  have hc : c ∈ A :=
    Finset.mem_filter.mpr ⟨supports_start_mem hca, hic, marker_trans M hJ hv hca haj⟩
  have hsub : markerRow M J v a ⊆ markerRow M J v c := by
    intro k hk
    exact (mem_markerRow M).2 (marker_trans M hJ hv hca ((mem_markerRow M).1 hk))
  have heq : markerRow M J v a = markerRow M J v c :=
    Finset.eq_of_subset_of_card_le hsub (hamax c hc)
  exact ⟨a, hia, (mem_markerRow M).1 (heq.symm ▸ (mem_markerRow M).2 hca), haj⟩

private theorem marker_loops_symmetric (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {a c : Fin d} (haa : M.supports J v a a) (hcc : M.supports J v c c)
    (hac : M.supports J v a c) : M.supports J v c a := by
  obtain ⟨u, hu⟩ := completeComponent_supports_between M hJ
    (supports_start_mem hcc) (supports_start_mem haa)
  exact (marker_sandwich_edges_at_loop M hJ hv u haa (marker_sandwich_intro M hac hu haa)).1
    (marker_sandwich_intro M hcc hu haa)

private theorem marker_loop_rows_equal (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {a c : Fin d} (hac : M.supports J v a c) (hca : M.supports J v c a) :
    markerRow M J v a = markerRow M J v c := by
  apply Finset.Subset.antisymm
  · intro j hj
    exact (mem_markerRow M).2 (marker_trans M hJ hv hca ((mem_markerRow M).1 hj))
  · intro j hj
    exact (mem_markerRow M).2 (marker_trans M hJ hv hac ((mem_markerRow M).1 hj))

private theorem marker_loop_rows_of_common_pred (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {i a c : Fin d} (haa : M.supports J v a a) (hcc : M.supports J v c c)
    (hia : M.supports J v i a) (hic : M.supports J v i c) :
    markerRow M J v a = markerRow M J v c := by
  obtain ⟨u, hu⟩ := completeComponent_supports_between M hJ
    (supports_start_mem haa) (supports_start_mem hia)
  have hac := (marker_sandwich_edges_at_loop M hJ hv u haa (marker_sandwich_intro M haa hu hia)).2
    (marker_sandwich_intro M haa hu hic)
  exact marker_loop_rows_equal M hJ hv hac (marker_loops_symmetric M hJ hv haa hcc hac)

private theorem marker_loop_rows_of_common_succ (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {a c j : Fin d} (haa : M.supports J v a a) (hcc : M.supports J v c c)
    (haj : M.supports J v a j) (hcj : M.supports J v c j) :
    markerRow M J v a = markerRow M J v c := by
  obtain ⟨u, hu⟩ := completeComponent_supports_between M hJ
    (supports_end_mem haj) (supports_start_mem haa)
  have hca := (marker_sandwich_edges_at_loop M hJ hv u haa (marker_sandwich_intro M haj hu haa)).1
    (marker_sandwich_intro M hcj hu haa)
  exact marker_loop_rows_equal M hJ hv (marker_loops_symmetric M hJ hv hcc haa hca) hca

private theorem markerRow_eq_of_loop (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {i a : Fin d} (hia : M.supports J v i a) (haa : M.supports J v a a) :
    markerRow M J v i = markerRow M J v a := by
  apply Finset.Subset.antisymm
  · intro j hj
    obtain ⟨c, hic, hcc, hcj⟩ := marker_supports_factor_loop M hJ hv ((mem_markerRow M).1 hj)
    rw [marker_loop_rows_of_common_pred M hJ hv haa hcc hia hic]
    exact (mem_markerRow M).2 hcj
  · intro j hj
    exact (mem_markerRow M).2 (marker_trans M hJ hv hia ((mem_markerRow M).1 hj))

private theorem mem_columnClusters_iff {C : Finset (Fin d)} :
    C ∈ M.columnClusters J v ↔ C.Nonempty ∧ ∃ i ∈ J, markerRow M J v i = C := by
  simp only [WeightedEdges.columnClusters, Finset.mem_erase, Finset.mem_image,
    Finset.nonempty_iff_ne_empty, markerRow]

private theorem loop_row_mem_columnClusters {a : Fin d} (ha : M.supports J v a a) :
    markerRow M J v a ∈ M.columnClusters J v :=
  (mem_columnClusters_iff M).2 ⟨⟨a, (mem_markerRow M).2 ha⟩, a, supports_start_mem ha, rfl⟩

/-- Every column cluster is nonempty. -/
theorem columnCluster_nonempty {C : Finset (Fin d)} (hC : C ∈ M.columnClusters J v) :
    C.Nonempty := ((mem_columnClusters_iff M).1 hC).1

/-- Completeness supplies a nonempty row even when some marker rows vanish. -/
theorem columnClusters_nonempty (hJ : M.CompleteComponent J) :
    (M.columnClusters J v).Nonempty := by
  obtain ⟨i, j, hij⟩ := hJ.2 v
  exact ⟨markerRow M J v i, (mem_columnClusters_iff M).2
    ⟨⟨j, (mem_markerRow M).2 hij⟩, i, supports_start_mem hij, rfl⟩⟩

/-- Each nonempty row is the row of a state with a marker loop. -/
theorem columnCluster_exists_loop (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {C : Finset (Fin d)} (hC : C ∈ M.columnClusters J v) :
    ∃ a, M.supports J v a a ∧ ∀ j, j ∈ C ↔ M.supports J v a j := by
  obtain ⟨⟨j, hj⟩, i, _, rfl⟩ := (mem_columnClusters_iff M).1 hC
  obtain ⟨a, hia, haa, _⟩ := marker_supports_factor_loop M hJ hv ((mem_markerRow M).1 hj)
  exact ⟨a, haa, fun _ => by rw [markerRow_eq_of_loop M hJ hv hia haa]; exact mem_markerRow M⟩

/-- Distinct column clusters are disjoint. -/
theorem columnClusters_pairwise_disjoint (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {C D : Finset (Fin d)} (hC : C ∈ M.columnClusters J v)
    (hD : D ∈ M.columnClusters J v) (hne : C ≠ D) : Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro j hjC hjD
  obtain ⟨a, haa, ha⟩ := columnCluster_exists_loop M hJ hv hC
  obtain ⟨c, hcc, hc⟩ := columnCluster_exists_loop M hJ hv hD
  have heq := marker_loop_rows_of_common_succ M hJ hv haa hcc ((ha j).1 hjC) ((hc j).1 hjD)
  apply hne
  ext k
  rw [ha, hc, ← mem_markerRow M (i := a), ← mem_markerRow M (i := c), heq]

/-- A marker row meeting a column cluster equals that cluster. -/
theorem marker_row_iff_mem_of_meets (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    {C : Finset (Fin d)} (hC : C ∈ M.columnClusters J v) {i j : Fin d}
    (hj : j ∈ C) (hij : M.supports J v i j) :
    ∀ k, M.supports J v i k ↔ k ∈ C := by
  have hR : markerRow M J v i ∈ M.columnClusters J v :=
    (mem_columnClusters_iff M).2 ⟨⟨j, (mem_markerRow M).2 hij⟩, i, supports_start_mem hij, rfl⟩
  have heq : markerRow M J v i = C := by
    by_contra hne
    exact Finset.disjoint_left.mp (columnClusters_pairwise_disjoint M hJ hv hR hC hne)
      ((mem_markerRow M).2 hij) hj
  intro k
  rw [← heq]
  exact (mem_markerRow M).symm


/-- The marker support is the union of the rectangles obtained by taking each
column cluster and the rows that meet it. -/
theorem marker_supports_iff_exists_cluster (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (i j : Fin d) :
    M.supports J v i j ↔
      ∃ C ∈ M.columnClusters J v, (∃ k ∈ C, M.supports J v i k) ∧ j ∈ C := by
  constructor
  · intro hij
    let C := markerRow M J v i
    have hj : j ∈ C := (mem_markerRow M).2 hij
    have hC : C ∈ M.columnClusters J v :=
      (mem_columnClusters_iff M).2 ⟨⟨j, hj⟩, i, supports_start_mem hij, rfl⟩
    exact ⟨C, hC, ⟨j, hj, hij⟩, hj⟩
  · rintro ⟨C, hC, ⟨k, hk, hik⟩, hj⟩
    exact (marker_row_iff_mem_of_meets M hJ hv hC hk hik j).2 hj

end Marker

private theorem equiv_of_inverse_boolean {α : Type*} (r s : BooleanRelation α)
    (hrs : r ⋄ s = fun i j => i = j) (hsr : s ⋄ r = fun i j => i = j) :
    ∃ σ : Equiv.Perm α, ∀ i j, r i j ↔ σ i = j := by
  have hex (i : α) : ∃ j, r i j := by
    have h : (r ⋄ s) i i := by rw [hrs]
    obtain ⟨j, hij, _⟩ := h
    exact ⟨j, hij⟩
  have hreverse {i j : α} (hij : r i j) : s j i := by
    have h : (s ⋄ r) j j := by rw [hsr]
    obtain ⟨k, hjk, _⟩ := h
    have hik : (r ⋄ s) i k := ⟨j, hij, hjk⟩
    rw [hrs] at hik
    exact hik.symm ▸ hjk
  have hfun {i j k : α} (hij : r i j) (hik : r i k) : j = k := by
    have hjk : (s ⋄ r) j k := ⟨i, hreverse hij, hik⟩
    rwa [hsr] at hjk
  let f (i : α) := (hex i).choose
  have hf (i : α) : r i (f i) := (hex i).choose_spec
  have hinj : Function.Injective f := by
    intro i k h
    have hik : (r ⋄ s) i k := ⟨f i, hf i, h.symm ▸ hreverse (hf k)⟩
    rwa [hrs] at hik
  have hsurj : Function.Surjective f := by
    intro j
    have h : (s ⋄ r) j j := by rw [hsr]
    obtain ⟨i, _, hij⟩ := h
    exact ⟨i, hfun (hf i) hij⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i j =>
    ⟨hfun (hf i), fun h => h ▸ hf i⟩⟩

section Return

variable {b d : ℕ} (M : WeightedEdges b d) {J : Finset (Fin d)} {v : List (Fin b)}

/-- The reachable endpoints from a cluster are exactly its image cluster. -/
def IsReturnPermutation (J : Finset (Fin d)) (v w : List (Fin b))
    (σ : Equiv.Perm ↥(M.columnClusters J v)) : Prop :=
  ∀ C j, (∃ i ∈ C.val, M.supports J w i j) ↔ j ∈ (σ C).val

/-- Every word with the marker as suffix acts by a permutation of the column clusters. -/
theorem exists_returnPermutation (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (u : List (Fin b)) :
    ∃ σ : Equiv.Perm ↥(M.columnClusters J v), IsReturnPermutation M J v (u ++ v) σ := by
  classical
  let X := ↥(M.columnClusters J v)
  let e := M.supports J v
  let g := M.supports J (v ++ u ++ v)
  let a (C : X) := (columnCluster_exists_loop M hJ hv C.property).choose
  have ha (C : X) : e (a C) (a C) :=
    (columnCluster_exists_loop M hJ hv C.property).choose_spec.1
  have haRow (C : X) (j : Fin d) : j ∈ C.val ↔ e (a C) j :=
    (columnCluster_exists_loop M hJ hv C.property).choose_spec.2 j
  let lift (r : BooleanRelation (Fin d)) : BooleanRelation X := fun C D => r (a C) (a D)
  have hlift_id : lift e = fun C D => C = D := by
    funext C D
    apply propext
    constructor
    · intro h
      by_contra hne
      have hne' : C.val ≠ D.val := fun hval => hne (Subtype.ext hval)
      have hd := columnClusters_pairwise_disjoint M hJ hv C.property D.property hne'
      exact Finset.disjoint_left.mp hd ((haRow C (a D)).2 h) ((haRow D (a D)).2 (ha D))
    · rintro rfl
      exact ha C
  have hrow (r : BooleanRelation (Fin d)) (hr : r ⋄ e = r) (C : X) (j : Fin d) :
      r (a C) j ↔ ∃ D : X, lift r C D ∧ j ∈ D.val := by
    constructor
    · intro h
      have hsplit : (r ⋄ e) (a C) j := hr.symm ▸ h
      obtain ⟨i, hi, hij⟩ := hsplit
      obtain ⟨c, hic, hcc, hcj⟩ := marker_supports_factor_loop M hJ hv hij
      let D : X := ⟨markerRow M J v c, loop_row_mem_columnClusters M hcc⟩
      have haD : e c (a D) := (mem_markerRow M).1 ((haRow D (a D)).2 (ha D))
      have hiD : e i (a D) := marker_trans M hJ hv hic haD
      exact ⟨D, hr ▸ (show (r ⋄ e) (a C) (a D) from ⟨i, hi, hiD⟩),
        (mem_markerRow M).2 hcj⟩
    · rintro ⟨D, hCD, hj⟩
      exact hr ▸ (show (r ⋄ e) (a C) j from ⟨a D, hCD, (haRow D j).1 hj⟩)
  have hlift_comp (r s : BooleanRelation (Fin d)) (hr : r ⋄ e = r) (hs : e ⋄ s = s) :
      lift (r ⋄ s) = lift r ⋄ lift s := by
    funext C D
    apply propext
    constructor
    · rintro ⟨j, hcj, hjd⟩
      obtain ⟨E, hCE, hjE⟩ := (hrow r hr C j).1 hcj
      exact ⟨E, hCE, hs ▸ (show (e ⋄ s) (a E) (a D) from
        ⟨j, (haRow E j).1 hjE, hjd⟩)⟩
    · rintro ⟨E, hCE, hED⟩
      exact ⟨a E, hCE, hED⟩
  have hg : g = e ⋄ M.supports J (u ++ v) := by
    change M.supports J (v ++ u ++ v) = M.supports J v ⋄ M.supports J (u ++ v)
    rw [word_booleanComp, List.append_assoc]
  have hge : g ⋄ e = g := by
    change M.supports J (v ++ u ++ v) ⋄ M.supports J v = M.supports J (v ++ u ++ v)
    rw [← word_booleanComp M J (v ++ u) v, booleanComp_assoc, marker_boolean_idem M hJ hv]
  have heg : e ⋄ g = g := by
    rw [hg, ← booleanComp_assoc, marker_boolean_idem M hJ hv]
  obtain ⟨k, hek, hke, hgk, hkg⟩ := marker_sandwich_inverse M hJ hv u
  obtain ⟨σ, hσ⟩ := equiv_of_inverse_boolean (lift g) (lift k)
    (by rw [← hlift_comp g k hge hek, hgk, hlift_id])
    (by rw [← hlift_comp k g hke heg, hkg, hlift_id])
  refine ⟨σ, fun C j => ?_⟩
  have hequiv : (∃ i ∈ C.val, M.supports J (u ++ v) i j) ↔ g (a C) j := by
    rw [hg]
    change (∃ i ∈ C.val, M.supports J (u ++ v) i j) ↔
      ∃ i, e (a C) i ∧ M.supports J (u ++ v) i j
    simp only [haRow]
  rw [hequiv, hrow g hge]
  constructor
  · rintro ⟨D, hCD, hj⟩
    exact ((hσ C D).1 hCD).symm ▸ hj
  · intro hj
    exact ⟨σ C, (hσ C (σ C)).2 rfl, hj⟩

/-- Cluster actions compose in reading order. -/
theorem returnPermutation_append {u w : List (Fin b)}
    {σ τ : Equiv.Perm ↥(M.columnClusters J v)}
    (hσ : IsReturnPermutation M J v u σ) (hτ : IsReturnPermutation M J v w τ) :
    IsReturnPermutation M J v (u ++ w) (σ.trans τ) := by
  intro C j
  constructor
  · rintro ⟨i, hi, hij⟩
    obtain ⟨k, hik, hkj⟩ := (supports_append_iff M J u w i j).1 hij
    exact (hτ (σ C) j).1 ⟨k, (hσ C k).1 ⟨i, hi, hik⟩, hkj⟩
  · intro hj
    obtain ⟨k, hk, hkj⟩ := (hτ (σ C) j).2 hj
    obtain ⟨i, hi, hik⟩ := (hσ C k).2 hk
    exact ⟨i, hi, (supports_append_iff M J u w i j).2 ⟨k, hik, hkj⟩⟩

/-- A word has at most one cluster action. -/
theorem returnPermutation_unique {w : List (Fin b)}
    {σ τ : Equiv.Perm ↥(M.columnClusters J v)}
    (hσ : IsReturnPermutation M J v w σ) (hτ : IsReturnPermutation M J v w τ) :
    σ = τ := by
  apply Equiv.ext
  intro C
  apply Subtype.ext
  apply Finset.ext
  intro j
  rw [← hσ C j, hτ C j]

/-- The marker acts as the identity on its clusters. -/
theorem returnPermutation_marker (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    IsReturnPermutation M J v v (Equiv.refl _) := by
  intro C j
  obtain ⟨a, haa, ha⟩ := columnCluster_exists_loop M hJ hv C.property
  constructor
  · rintro ⟨i, hi, hij⟩
    exact (ha j).2 (marker_trans M hJ hv ((ha i).1 hi) hij)
  · intro hj
    exact ⟨a, (ha a).2 haa, (ha j).1 hj⟩

/-- The empty word acts as the identity on the column clusters. -/
theorem returnPermutation_nil : IsReturnPermutation M J v [] (Equiv.refl _) := by
  intro C j
  constructor
  · rintro ⟨i, hi, hij⟩
    exact ((supports_empty_iff M J i j).1 hij).2 ▸ hi
  · intro hj
    obtain ⟨_, i, _, hi⟩ := (mem_columnClusters_iff M).1 C.property
    have hj' : j ∈ markerRow M J v i := hi.symm ▸ hj
    exact ⟨j, hj, (supports_empty_iff M J j j).2
      ⟨supports_end_mem ((mem_markerRow M).1 hj'), rfl⟩⟩

end Return

end
end Agafonov.Algthermo.Energy
