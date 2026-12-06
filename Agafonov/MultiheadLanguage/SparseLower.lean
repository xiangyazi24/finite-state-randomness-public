-- Agafonov/MultiheadLanguage/SparseLower.lean
module
public import Agafonov.MultiheadLanguage.SparseFamily
public import Agafonov.MultiheadLanguage.Splice
public import Agafonov.MultiheadLanguage.PatternBound
public import Agafonov.YaoRivest.NestedPairs
public import Agafonov.YaoRivest.PatternCounting
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
@[expose] public section

/-!
# Lower bounds from nested sparse intervals

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, J. Comput. System Sci. 114 (2020), proof of
Theorem 9. A monotone boundary layout bounds the length and number
of accepting-run patterns. The nested-pair capacity lemma supplies
an interval pair missed by every configuration in one common pattern;
the local replay theorem then splices two accepting runs.
-/

namespace Agafonov.MultiheadLanguage

open Agafonov.YaoRivest

private abbrev SparsePayload (r d : ℕ) := Fin r → Fin d → Bool

/-- Count the four tagged endpoints of every variable interval.
Tags retain multiplicity when adjacent intervals share an endpoint. -/
private def sparseEndpointCount {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d p : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r)).filter (fun i => F.xl d i ≤ p)).card +
  ((Finset.univ : Finset (Fin r)).filter (fun i => F.xr d i ≤ p)).card +
  ((Finset.univ : Finset (Fin r)).filter (fun i => F.yl d i ≤ p)).card +
  ((Finset.univ : Finset (Fin r)).filter (fun i => F.yr d i ≤ p)).card

/-- The layout number is the number of passed endpoints, normalized
to make the initial cell have type zero. -/
private def sparseLayout {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d p : ℕ) : ℕ :=
  sparseEndpointCount F d p - sparseEndpointCount F d 0

private theorem sparseEndpointCount_mono {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d p q : ℕ) (hpq : p ≤ q) :
    sparseEndpointCount F d p ≤ sparseEndpointCount F d q := by
  have hxl :
      (Finset.univ.filter (fun i : Fin r => F.xl d i ≤ p)) ⊆
        (Finset.univ.filter (fun i : Fin r => F.xl d i ≤ q)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hpq
  have hxr :
      (Finset.univ.filter (fun i : Fin r => F.xr d i ≤ p)) ⊆
        (Finset.univ.filter (fun i : Fin r => F.xr d i ≤ q)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hpq
  have hyl :
      (Finset.univ.filter (fun i : Fin r => F.yl d i ≤ p)) ⊆
        (Finset.univ.filter (fun i : Fin r => F.yl d i ≤ q)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hpq
  have hyr :
      (Finset.univ.filter (fun i : Fin r => F.yr d i ≤ p)) ⊆
        (Finset.univ.filter (fun i : Fin r => F.yr d i ≤ q)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hpq
  unfold sparseEndpointCount
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Finset.card_le_card hxl)
    (Finset.card_le_card hxr)) (Finset.card_le_card hyl)) (Finset.card_le_card hyr)

private theorem sparseLayout_mono {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) : Monotone (sparseLayout F d) := by
  intro p q hpq
  unfold sparseLayout
  exact Nat.sub_le_sub_right (sparseEndpointCount_mono F d p q hpq) _

private theorem sparseLayout_zero {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) : sparseLayout F d 0 = 0 := by
  simp [sparseLayout]

private theorem sparseEndpointCount_le {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d p : ℕ) :
    sparseEndpointCount F d p ≤ 4 * r := by
  have hxl :
      (Finset.univ.filter (fun i : Fin r => F.xl d i ≤ p)).card ≤ r := by
    calc
      _ ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := by simp
  have hxr :
      (Finset.univ.filter (fun i : Fin r => F.xr d i ≤ p)).card ≤ r := by
    calc
      _ ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := by simp
  have hyl :
      (Finset.univ.filter (fun i : Fin r => F.yl d i ≤ p)).card ≤ r := by
    calc
      _ ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := by simp
  have hyr :
      (Finset.univ.filter (fun i : Fin r => F.yr d i ≤ p)).card ≤ r := by
    calc
      _ ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := by simp
  unfold sparseEndpointCount
  omega

private theorem sparseLayout_bound {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d p : ℕ) :
    sparseLayout F d p < 4 * r + 1 := by
  unfold sparseLayout
  have h := sparseEndpointCount_le F d p
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) h)

/-- Every X interval lies to the left of every Y interval. -/
private theorem sparse_x_before_y {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) : F.xr d i ≤ F.yl d j := by
  by_cases hij : i < j
  · have h1 := F.x_order d hd i j hij
    have h2 := F.xy_order d hd i j hij
    have h3 := F.x_nonempty d hd j
    omega
  · by_cases hji : j < i
    · have h1 := F.x_le_y d hd i
      have h2 := F.y_order d hd j i hji
      have h3 := F.y_nonempty d hd i
      omega
    · have he : i = j := by omega
      subst j
      exact F.x_le_y d hd i

private theorem sparse_xl_pred {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (hlo : F.xl d i ≤ p) (hhi : p < F.xr d i) :
    (F.xl d j ≤ p) ↔ j ≤ i := by
  constructor
  · intro hj
    by_contra hji
    have hij : i < j := by omega
    have h := F.x_order d hd i j hij
    omega
  · intro hji
    by_cases hlt : j < i
    · have h := F.x_order d hd j i hlt
      have hn := F.x_nonempty d hd j
      omega
    · have he : j = i := by omega
      subst j
      exact hlo

private theorem sparse_xr_pred {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (hlo : F.xl d i ≤ p) (hhi : p < F.xr d i) :
    (F.xr d j ≤ p) ↔ j < i := by
  constructor
  · intro hj
    by_contra hji
    by_cases he : j = i
    · subst j
      omega
    · have hij : i < j := by omega
      have h := F.x_order d hd i j hij
      have hn := F.x_nonempty d hd j
      omega
  · intro hji
    have h := F.x_order d hd j i hji
    omega

private theorem sparse_yl_not_le {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (_hlo : F.xl d i ≤ p) (hhi : p < F.xr d i) :
    ¬ F.yl d j ≤ p := by
  have h := sparse_x_before_y F d hd i j
  omega

private theorem sparse_yr_not_le {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (_hlo : F.xl d i ≤ p) (hhi : p < F.xr d i) :
    ¬ F.yr d j ≤ p := by
  have h := sparse_x_before_y F d hd i j
  have hn := F.y_nonempty d hd j
  omega

private theorem sparse_xl_le_y_pred {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (hlo : F.yl d i ≤ p) :
    F.xl d j ≤ p := by
  have h := sparse_x_before_y F d hd j i
  have hn := F.x_nonempty d hd j
  omega

private theorem sparse_xr_le_y_pred {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (hlo : F.yl d i ≤ p) :
    F.xr d j ≤ p := by
  exact (sparse_x_before_y F d hd j i).trans hlo

private theorem sparse_yl_pred {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (hlo : F.yl d i ≤ p) (hhi : p < F.yr d i) :
    (F.yl d j ≤ p) ↔ i ≤ j := by
  constructor
  · intro hj
    by_contra hji
    have hlt : j < i := by omega
    have h := F.y_order d hd j i hlt
    omega
  · intro hij
    by_cases hlt : i < j
    · have h := F.y_order d hd i j hlt
      have hn := F.y_nonempty d hd j
      omega
    · have he : i = j := by omega
      subst j
      exact hlo

private theorem sparse_yr_pred {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i j : Fin r) (p : ℕ) (hlo : F.yl d i ≤ p) (hhi : p < F.yr d i) :
    (F.yr d j ≤ p) ↔ i < j := by
  constructor
  · intro hj
    by_contra hji
    by_cases he : j = i
    · subst j
      omega
    · have hlt : j < i := by omega
      have h := F.y_order d hd j i hlt
      have hn := F.y_nonempty d hd j
      omega
  · intro hij
    exact (F.y_order d hd i j hij).trans hlo

/-- The endpoint count is constant on each variable interval. Its value
is the number of tagged endpoints at or to the left of that interval. -/
private theorem sparseEndpointCount_x {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i : Fin r) (p : ℕ) (hlo : F.xl d i ≤ p) (hhi : p < F.xr d i) :
    sparseEndpointCount F d p = 2 * i.val + 1 := by
  have hxl : (Finset.univ.filter (fun j : Fin r => F.xl d j ≤ p)) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact sparse_xl_pred F d hd i j p hlo hhi
  have hxr : (Finset.univ.filter (fun j : Fin r => F.xr d j ≤ p)) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact sparse_xr_pred F d hd i j p hlo hhi
  have hyl : (Finset.univ.filter (fun j : Fin r => F.yl d j ≤ p)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact sparse_yl_not_le F d hd i j p hlo hhi
  have hyr : (Finset.univ.filter (fun j : Fin r => F.yr d j ≤ p)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact sparse_yr_not_le F d hd i j p hlo hhi
  simp [sparseEndpointCount, hxl, hxr, hyl, hyr]
  omega

/-- The corresponding count on a Y interval includes all X endpoints
and the endpoints of precisely the Y intervals to its left. -/
private theorem sparseEndpointCount_y {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i : Fin r) (p : ℕ) (hlo : F.yl d i ≤ p) (hhi : p < F.yr d i) :
    sparseEndpointCount F d p = 4 * r - 2 * i.val - 1 := by
  have hxl : (Finset.univ.filter (fun j : Fin r => F.xl d j ≤ p)) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => sparse_xl_le_y_pred F d hd i j p hlo⟩
  have hxr : (Finset.univ.filter (fun j : Fin r => F.xr d j ≤ p)) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => sparse_xr_le_y_pred F d hd i j p hlo⟩
  have hyl : (Finset.univ.filter (fun j : Fin r => F.yl d j ≤ p)) = Finset.Ici i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    exact sparse_yl_pred F d hd i j p hlo hhi
  have hyr : (Finset.univ.filter (fun j : Fin r => F.yr d j ≤ p)) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    exact sparse_yr_pred F d hd i j p hlo hhi
  simp [sparseEndpointCount, hxl, hxr, hyl, hyr]
  omega

/-- Coarsen region types to the symmetric indices used by the nested-pair
count. Gaps may share a coarsened type; this only makes the missed-pair
condition stronger. -/
private def sparsePairCode {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d t : ℕ) : ℕ :=
  (t + sparseEndpointCount F d 0) / 2

private theorem sparsePairCode_mono {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) : Monotone (sparsePairCode F d) := by
  intro a b hab
  unfold sparsePairCode
  exact Nat.div_le_div_right (Nat.add_le_add_right hab _)

private theorem sparsePairCode_x {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i : Fin r) (p : ℕ) (hlo : F.xl d i ≤ p) (hhi : p < F.xr d i) :
    sparsePairCode F d (sparseLayout F d p) = i.val := by
  unfold sparsePairCode sparseLayout
  rw [Nat.sub_add_cancel (sparseEndpointCount_mono F d 0 p (Nat.zero_le p))]
  rw [sparseEndpointCount_x F d hd i p hlo hhi]
  omega

private theorem sparsePairCode_y {α : Type} {r : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (i : Fin r) (p : ℕ) (hlo : F.yl d i ≤ p) (hhi : p < F.yr d i) :
    sparsePairCode F d (sparseLayout F d p) = 2 * r - 1 - i.val := by
  unfold sparsePairCode sparseLayout
  rw [Nat.sub_add_cancel (sparseEndpointCount_mono F d 0 p (Nat.zero_le p))]
  rw [sparseEndpointCount_y F d hd i p hlo hhi]
  omega

/-- A pattern misses an interval pair when no configuration has heads
in both corresponding coarsened endpoint types. -/
private def SparseMisses {α : Type} {r h q : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (ty : ℕ → ℕ)
    (l : List (Config h q)) (a : Fin r) : Prop :=
  ∀ c ∈ l, ¬ ∃ s t : Fin h, s ≠ t ∧
    sparsePairCode F d (ty (c.pos s)) = a.val ∧
    sparsePairCode F d (ty (c.pos t)) = 2 * r - 1 - a.val

/-- Apply the triangular head-pair bound to the coarsened types of a
pattern. The coarsening maps the X_i and Y_i regions to i and 2r-1-i. -/
private theorem sparse_pattern_miss {α : Type} {r h q : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ)
    (A : Machine α h q) (w : List α) (ρ : List (Config h q))
    (hρ : IsRun true A w ρ) (hbad : h.choose 2 < r) :
    ∃ a : Fin r, SparseMisses F d (sparseLayout F d) (pattern (sparseLayout F d) ρ) a := by
  let ps := pattern (sparseLayout F d) ρ
  let t : Fin ps.length → Fin h → ℕ :=
    fun j i => sparsePairCode F d (sparseLayout F d ((ps[j.val]'j.isLt).pos i))
  have hmono : ∀ j j' : Fin ps.length, j ≤ j' → ∀ i : Fin h, t j i ≤ t j' i := by
    intro j j' hj i
    dsimp [t]
    apply sparsePairCode_mono
    exact pattern_typeVec_mono true A w (sparseLayout F d)
      (sparseLayout_mono F d) ρ hρ j.val j'.val
      (Fin.le_iff_val_le_val.mp hj) j'.isLt i
  obtain ⟨a, ha, hunc⟩ := exists_uncovered h r t hmono hbad
  refine ⟨⟨a, ha⟩, ?_⟩
  intro c hc hcov
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨s, u, hsu, hs, hu⟩ := hcov
  have hs' : t ⟨j, hj⟩ s = a := by
    simpa [t] using hs
  have hu' : t ⟨j, hj⟩ u = 2 * r - 1 - a := by
    simpa [t] using hu
  exact hunc ⟨⟨j, hj⟩, s, u, hsu, hs', hu'⟩

/-- A finite accepting computation together with its initial and final
configurations. -/
private structure SparseRun {α : Type} {h q : ℕ}
    (A : Machine α h q) (w : List α) where
  trace : List (Config h q)
  terminal : Config h q
  first : trace.head? = some (initial A)
  last : trace.getLast? = some terminal
  valid : IsRun true A w trace
  accepting : A.halt terminal.state = some true

private theorem sparse_run_exists {α : Type} {r h q : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (A : Machine α h q) (hA : language true A = L)
    (f : SparsePayload r d) :
    Nonempty (SparseRun A (F.word d f f)) := by
  have hmem : F.word d f f ∈ language true A := by
    rw [hA]
    exact F.yes_mem d hd f
  obtain ⟨ρ, c, h0, he, hr, ha⟩ :=
    (accepts_iff_exists_run true A (F.word d f f)).mp hmem
  exact ⟨⟨ρ, c, h0, he, hr, ha⟩⟩

/-- Every configuration on a run is within the input and its endmarker. -/
private theorem sparse_run_bound {α : Type} {h q : ℕ}
    (A : Machine α h q) (w : List α) (ρ : List (Config h q))
    (h0 : ρ.head? = some (initial A)) (hr : IsRun true A w ρ) :
    ∀ c ∈ ρ, ∀ i, c.pos i ≤ w.length := by
  intro c hc i
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  cases j with
  | zero =>
      have hh : ρ[0]? = some (initial A) :=
        List.head?_eq_getElem?.symm.trans h0
      have hi : ρ[0] = initial A :=
        Option.some.inj ((getElem?_pos ρ 0 hj).symm.trans hh)
      rw [hi]
      exact Nat.zero_le _
  | succ j =>
      obtain ⟨_, _, _, _, _, hb⟩ := hr j hj
      exact hb i

/-- The layout has fewer than 4r+1 types, so its pattern has at most
1+4rh configurations. -/
private theorem sparse_pattern_length {α : Type} {r h q : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ)
    (A : Machine α h q) (w : List α) (ρ : List (Config h q))
    (h0 : ρ.head? = some (initial A)) (hr : IsRun true A w ρ) :
    (pattern (sparseLayout F d) ρ).length ≤ 1 + h * (4 * r) := by
  have hbound : ∀ c ∈ ρ, ∀ i, sparseLayout F d (c.pos i) < 4 * r + 1 := by
    intro c hc i
    exact sparseLayout_bound F d (c.pos i)
  have hp := pattern_length_le true A w (sparseLayout F d)
    (sparseLayout_mono F d) (4 * r + 1) (sparseLayout_zero F d) ρ hr h0 hbound
  have hH : 4 * r + 1 - 1 = 4 * r := by omega
  rw [hH] at hp
  exact hp

private abbrev SparseCode (h q N : ℕ) :=
  Fin (q + 1) × (Fin h → Fin (N + 1))

private def sparseEncode {h q : ℕ} (N : ℕ) (c : Config h q) :
    SparseCode h q N :=
  (⟨c.state.val, Nat.lt_succ_of_lt c.state.isLt⟩,
    fun i => ⟨min (c.pos i) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

private def sparseDecode {α : Type} {h q : ℕ}
    (A : Machine α h q) (N : ℕ) (c : SparseCode h q N) : Config h q :=
  ⟨if hstate : c.1.val < q then ⟨c.1.val, hstate⟩ else A.start,
    fun i => (c.2 i).val⟩

private theorem sparse_decode_encode {α : Type} {h q : ℕ}
    (A : Machine α h q) (N : ℕ) (c : Config h q)
    (hc : ∀ i, c.pos i ≤ N) :
    sparseDecode A N (sparseEncode N c) = c := by
  cases c with
  | mk state pos =>
      unfold sparseDecode sparseEncode
      rw [Config.mk.injEq]
      refine ⟨?_, ?_⟩
      · simp [state.isLt]
      · funext i
        simp [Nat.min_eq_left (hc i)]

private theorem sparse_decode_list {α : Type} {h q : ℕ}
    (A : Machine α h q) (N : ℕ) (l : List (Config h q))
    (hb : ∀ c ∈ l, ∀ i, c.pos i ≤ N) :
    (l.map (sparseEncode N)).map (sparseDecode A N) = l := by
  rw [List.map_map]
  calc
    _ = l.map id :=
      List.map_congr_left (fun c hc => sparse_decode_encode A N c (hb c hc))
    _ = l := by simp

private theorem sparse_code_list_inj {α : Type} {h q : ℕ}
    (A : Machine α h q) (N : ℕ) (l l' : List (Config h q))
    (hl : ∀ c ∈ l, ∀ i, c.pos i ≤ N)
    (hl' : ∀ c ∈ l', ∀ i, c.pos i ≤ N)
    (he : l.map (sparseEncode N) = l'.map (sparseEncode N)) : l = l' :=
  (sparse_decode_list A N l hl).symm.trans
    ((congrArg (List.map (sparseDecode A N)) he).trans
      (sparse_decode_list A N l' hl'))

private theorem sparseCode_card (h q N : ℕ) :
    Fintype.card (SparseCode h q N) = (q + 1) * (N + 1) ^ h := by
  change Fintype.card (Fin (q + 1) × (Fin h → Fin (N + 1))) = _
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_fin]

private theorem sparseCode_card_two {α : Type} {h q N : ℕ}
    (A : Machine α h q) : 2 ≤ Fintype.card (SparseCode h q N) := by
  rw [sparseCode_card]
  have hq0 : 0 < q :=
    lt_of_le_of_lt (Nat.zero_le A.start.val) A.start.isLt
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt hq0
  have hq : 2 ≤ q + 1 := Nat.succ_le_succ hq1
  have hp : 1 ≤ (N + 1) ^ h := by
    have hp' : 0 < (N + 1) ^ h := by positivity
    omega
  calc
    2 ≤ q + 1 := hq
    _ = (q + 1) * 1 := by omega
    _ ≤ (q + 1) * (N + 1) ^ h := Nat.mul_le_mul_left _ hp

/-- Extend a missed-index choice from realized patterns to every
element of the finite pattern type. -/
private theorem sparse_miss_choice {α : Type} {r h q : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (ty : ℕ → ℕ) (hr : 0 < r)
    {P : Type} (pat : SparsePayload r d → P)
    (raw : SparsePayload r d → List (Config h q))
    (hinj : ∀ f g, pat f = pat g → raw f = raw g)
    (hmiss : ∀ f, ∃ a : Fin r, SparseMisses F d ty (raw f) a) :
    ∃ miss : P → Fin r, ∀ f, SparseMisses F d ty (raw f) (miss (pat f)) := by
  classical
  have hex (p : P) : ∃ a : Fin r, ∀ f, pat f = p →
      SparseMisses F d ty (raw f) a := by
    by_cases hp : ∃ f, pat f = p
    · obtain ⟨f, hf⟩ := hp
      obtain ⟨a, ha⟩ := hmiss f
      refine ⟨a, fun g hg => ?_⟩
      rw [hinj g f (hg.trans hf.symm)]
      exact ha
    · exact ⟨⟨0, by omega⟩, fun f hf => (hp ⟨f, hf⟩).elim⟩
  exact ⟨fun p => Classical.choose (hex p),
    fun f => Classical.choose_spec (hex (pat f)) f rfl⟩

/-- On a tape with one mismatched pair, a pattern that misses that
pair has a source word agreeing on all cells of each configuration's
head types. -/
private theorem sparse_mixed_agreement {α : Type} {r h q : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (f g : SparsePayload r d) (a : Fin r)
    (hrest : ∀ j, j ≠ a → f j = g j) (c : Config h q)
    (hmiss : ¬ ∃ s t : Fin h, s ≠ t ∧
      sparsePairCode F d (sparseLayout F d (c.pos s)) = a.val ∧
      sparsePairCode F d (sparseLayout F d (c.pos t)) = 2 * r - 1 - a.val) :
    (∀ p, (∃ j, sparseLayout F d p = sparseLayout F d (c.pos j)) →
      (F.word d f g)[p]? = (F.word d f f)[p]?) ∨
    (∀ p, (∃ j, sparseLayout F d p = sparseLayout F d (c.pos j)) →
      (F.word d f g)[p]? = (F.word d g g)[p]?) := by
  by_cases hleft : ∃ j, sparsePairCode F d (sparseLayout F d (c.pos j)) = a.val
  · have hright : ¬ ∃ j, sparsePairCode F d (sparseLayout F d (c.pos j)) = 2 * r - 1 - a.val := by
      rintro ⟨t, ht⟩
      obtain ⟨s, hs⟩ := hleft
      have hne : s ≠ t := by
        intro he
        subst t
        have hv : a.val = 2 * r - 1 - a.val := hs.symm.trans ht
        omega
      exact hmiss ⟨s, t, hne, hs, ht⟩
    left
    intro p hp
    by_cases hx : ∃ j, F.xl d j ≤ p ∧ p < F.xr d j
    · obtain ⟨j, hlo, hhi⟩ := hx
      exact F.x_local d hd f g f f j p hlo hhi rfl
    · by_cases hy : ∃ j, F.yl d j ≤ p ∧ p < F.yr d j
      · obtain ⟨j, hlo, hhi⟩ := hy
        by_cases hja : j = a
        · subst j
          obtain ⟨k, hk⟩ := hp
          have hcode : sparsePairCode F d (sparseLayout F d (c.pos k)) = 2 * r - 1 - a.val := by
            calc
              _ = sparsePairCode F d (sparseLayout F d p) :=
                congrArg (sparsePairCode F d) hk.symm
              _ = _ := sparsePairCode_y F d hd a p hlo hhi
          exact (hright ⟨k, hcode⟩).elim
        · exact F.y_local d hd f g f f j p hlo hhi (hrest j hja).symm
      · exact F.outside_agree d hd f g f f p (by
          intro j
          constructor
          · intro h
            exact hx ⟨j, h.1, h.2⟩
          · intro h
            exact hy ⟨j, h.1, h.2⟩)
  · right
    intro p hp
    by_cases hx : ∃ j, F.xl d j ≤ p ∧ p < F.xr d j
    · obtain ⟨j, hlo, hhi⟩ := hx
      by_cases hja : j = a
      · subst j
        obtain ⟨k, hk⟩ := hp
        have hcode : sparsePairCode F d (sparseLayout F d (c.pos k)) = a.val := by
          calc
            _ = sparsePairCode F d (sparseLayout F d p) :=
              congrArg (sparsePairCode F d) hk.symm
            _ = _ := sparsePairCode_x F d hd a p hlo hhi
        exact (hleft ⟨k, hcode⟩).elim
      · exact F.x_local d hd f g g g j p hlo hhi (hrest j hja)
    · by_cases hy : ∃ j, F.yl d j ≤ p ∧ p < F.yr d j
      · obtain ⟨j, hlo, hhi⟩ := hy
        exact F.y_local d hd f g g g j p hlo hhi rfl
      · exact F.outside_agree d hd f g g g p (by
          intro j
          constructor
          · intro h
            exact hx ⟨j, h.1, h.2⟩
          · intro h
            exact hy ⟨j, h.1, h.2⟩)

/-- The mixed word is accepted by splicing the two accepting runs, which
contradicts the promised exclusion of a one-pair hybrid. -/
private theorem sparse_splice_false {α : Type} {r h q : ℕ} {L : Set (List α)}
    (F : SparseFamily α r L) (d : ℕ) (hd : SparseAdmissible F.grain d)
    (A : Machine α h q) (hA : language true A = L)
    (f g : SparsePayload r d) (a : Fin r)
    (hne : f a ≠ g a) (hrest : ∀ j, j ≠ a → f j = g j)
    (r1 : SparseRun A (F.word d f f)) (r2 : SparseRun A (F.word d g g))
    (hpat : pattern (sparseLayout F d) r1.trace =
      pattern (sparseLayout F d) r2.trace)
    (hmiss : SparseMisses F d (sparseLayout F d)
      (pattern (sparseLayout F d) r1.trace) a) : False := by
  let w1 := F.word d f f
  let w2 := F.word d g g
  let w3 := F.word d f g
  have hl1 : w1.length = w3.length := by
    change (F.word d f f).length = (F.word d f g).length
    rw [F.length_eq d hd f f, F.length_eq d hd f g]
  have hl2 : w2.length = w3.length := by
    change (F.word d g g).length = (F.word d f g).length
    rw [F.length_eq d hd g g, F.length_eq d hd f g]
  have hsplit : ∀ c ∈ pattern (sparseLayout F d) r1.trace,
      (∀ p, (∃ i, sparseLayout F d p =
        sparseLayout F d (c.pos i)) → w3[p]? = w1[p]?) ∨
      (∀ p, (∃ i, sparseLayout F d p =
        sparseLayout F d (c.pos i)) → w3[p]? = w2[p]?) := by
    intro c hc
    exact sparse_mixed_agreement F d hd f g a hrest c (hmiss c hc)
  have hacc : Accepts true A w3 :=
    splice_accepts true A (sparseLayout F d) w1 w2 w3 hl1 hl2
      r1.trace r2.trace r1.terminal r2.terminal
      r1.first r1.last r1.valid r1.accepting
      r2.first r2.last r2.valid r2.accepting hpat hsplit
  have hmem : w3 ∈ language true A := hacc
  rw [hA] at hmem
  exact (F.hybrid_not_mem d hd f g a hrest hne hmem).elim

/-- Interval splicing: no h-head nondeterministic machine with sensing recognizes a language
that has a sparse family with more than C(h, 2) nested pairs. -/
theorem sparse_lower_bound : sparseLowerBoundStatement := by
  intro α r L F h _hh hhr
  classical
  rintro ⟨q, A, hA⟩
  let T := 1 + h * (4 * r)
  obtain ⟨n, hncut⟩ :=
    exists_cutoff (q + 1) h (F.slope * F.grain) T
  let d := F.grain * (n + 1)
  let N := F.slope * d
  have hd : SparseAdmissible F.grain d := by
    refine ⟨Nat.mul_pos F.grain_pos (Nat.succ_pos n), ?_⟩
    exact ⟨n + 1, rfl⟩
  have hT : 1 ≤ T := by
    dsimp [T]
    omega
  have hprod : F.slope * (F.grain * (n + 1)) =
      (F.slope * F.grain) * (n + 1) := (Nat.mul_assoc _ _ _).symm
  have hfactor : F.slope * F.grain ≤ 2 * (F.slope * F.grain) := by
    simpa using Nat.mul_le_mul_right (F.slope * F.grain)
      (show 1 ≤ 2 by omega)
  have hN : N + 1 ≤ 2 * (F.slope * F.grain) * (n + 1) + 1 := by
    dsimp [N, d]
    rw [hprod]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (n + 1) hfactor) 1
  have hcode : Fintype.card (SparseCode h q N) ≤
      (q + 1) * (2 * (F.slope * F.grain) * (n + 1) + 1) ^ h := by
    rw [sparseCode_card]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN h)
  have hcodepow : Fintype.card (SparseCode h q N) ^ T ≤
      ((q + 1) * (2 * (F.slope * F.grain) * (n + 1) + 1) ^ h) ^ T :=
    Nat.pow_le_pow_left hcode T
  have hnd : n ≤ d := by
    dsimp [d]
    have hg : 1 ≤ F.grain := Nat.succ_le_of_lt F.grain_pos
    have hm := Nat.mul_le_mul_right (n + 1) hg
    omega
  have hpow : 2 ^ n ≤ 2 ^ d :=
    Nat.pow_le_pow_of_le (by decide : 1 < 2) hnd
  let startCode : SparseCode h q N := sparseEncode N (initial A)
  let S : Set (List (SparseCode h q N)) :=
    {l | l.length ≤ T ∧ l.head? = some startCode}
  have hC : 2 ≤ Fintype.card (SparseCode h q N) := sparseCode_card_two A
  obtain ⟨hfinite, hcard⟩ := card_patterns_lt startCode hC T hT
  let : Fintype S := hfinite.fintype
  have hcount : Fintype.card S < Fintype.card (Fin d → Bool) := by
    calc
      Fintype.card S = Nat.card S := (Nat.card_eq_fintype_card).symm
      _ = S.ncard := Nat.card_coe_set_eq S
      _ < Fintype.card (SparseCode h q N) ^ T := hcard
      _ ≤ ((q + 1) * (2 * (F.slope * F.grain) * (n + 1) + 1) ^ h) ^ T :=
        hcodepow
      _ < 2 ^ n := hncut
      _ ≤ 2 ^ d := hpow
      _ = Fintype.card (Fin d → Bool) := by
        rw [Fintype.card_pi_const, Fintype.card_bool]
  let run : ∀ f : SparsePayload r d, SparseRun A (F.word d f f) :=
    fun f => Classical.choice (sparse_run_exists F d hd A hA f)
  let raw : SparsePayload r d → List (Config h q) :=
    fun f => pattern (sparseLayout F d) (run f).trace
  have hrawLen (f : SparsePayload r d) : (raw f).length ≤ T := by
    exact sparse_pattern_length F d A (F.word d f f)
      (run f).trace (run f).first (run f).valid
  have hrawHead (f : SparsePayload r d) :
      (raw f).head? = some (initial A) := by
    change (pattern (sparseLayout F d) (run f).trace).head? = _
    rw [pattern_head]
    exact (run f).first
  have hrawBound (f : SparsePayload r d) :
      ∀ c ∈ raw f, ∀ i, c.pos i ≤ N := by
    intro c hc i
    have hm : c ∈ (run f).trace :=
      (pattern_sublist (sparseLayout F d) (run f).trace).subset hc
    have hp := sparse_run_bound A (F.word d f f) (run f).trace
      (run f).first (run f).valid c hm i
    have hlen := F.length_eq d hd f f
    rw [hlen] at hp
    have hlin := F.len_le d hd
    change c.pos i ≤ F.slope * d
    exact hp.trans hlin
  let pat : SparsePayload r d → S := fun f =>
    ⟨(raw f).map (sparseEncode N), by
      change ((raw f).map (sparseEncode N)).length ≤ T ∧
        ((raw f).map (sparseEncode N)).head? = some startCode
      constructor
      · rw [List.length_map]
        exact hrawLen f
      · rw [List.head?_map, hrawHead f]
        rfl⟩
  have hrawEq (f g : SparsePayload r d) (he : pat f = pat g) :
      raw f = raw g := by
    apply sparse_code_list_inj A N (raw f) (raw g)
      (hrawBound f) (hrawBound g)
    exact congrArg Subtype.val he
  have hrawMiss (f : SparsePayload r d) :
      ∃ a : Fin r, SparseMisses F d (sparseLayout F d) (raw f) a :=
    sparse_pattern_miss F d A (F.word d f f) (run f).trace
      (run f).valid hhr
  obtain ⟨miss, hmiss⟩ := sparse_miss_choice F d
    (sparseLayout F d) (by omega) pat raw hrawEq hrawMiss
  obtain ⟨f, g, hsame, hne, hrest⟩ :=
    exists_same_pattern_differ_at_miss r pat miss hcount
  let a := miss (pat f)
  have hpat : raw f = raw g := hrawEq f g hsame
  have hunc : SparseMisses F d (sparseLayout F d) (raw f) a := hmiss f
  exact sparse_splice_false F d hd A hA f g a hne hrest
    (run f) (run g) hpat hunc

end Agafonov.MultiheadLanguage
