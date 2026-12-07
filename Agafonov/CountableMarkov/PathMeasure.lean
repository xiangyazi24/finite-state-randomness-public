module
public import Agafonov.CountableMarkov.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.MeasurableSpace.PreorderRestrict
public import Mathlib.Probability.ProductMeasure
@[expose] public section

/-!
# The canonical Markov chain on a countable state space

For a countable state space `I`, an initial law `ν` and a transition matrix `P`, we build the
path measure `pathMeasure ν P` on `ℕ → I` and show that the coordinate process is
`Markov(ν, P)` (Norris, Theorem 1.1.1). Conversely, the law of every `Markov(ν, P)` chain is
`pathMeasure ν P`, so statements about path functionals transfer between chains.

The construction uses a random-mapping representation: on the seed space
`I × (ℕ × I → I)` carrying `ν ⊗ ⨂_{(n, i)} P i`, the initial state is the first coordinate and
the state at time `n + 1` is the coordinate `(n, X_n)` of the second factor.

* `pathMeasure ν P`: the law of the chain, a probability measure on `ℕ → I`.
* `isMarkovChain_pathMeasure`: the coordinate process is `Markov(ν, P)` under it.
* `IsMarkovChain.map_eq_map`, `IsMarkovChain.map_eq_pathMeasure`: uniqueness of the law.
* `IsMarkovChain.measure_preimage_eq`, `IsMarkovChain.ae_iff`: transfer between chains.
-/

namespace Agafonov.Markov

open MeasureTheory Finset
open scoped ENNReal

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]

namespace PathMeasure

/-- The seed space: an initial state and, for every time `n` and state `i`, a next state. -/
abbrev Seed (I : Type*) := I × (ℕ × I → I)

/-- The law of the seed: `ν` times the independent product of the rows `P i`. -/
noncomputable def seedMeasure (ν : PMF I) (P : TransMatrix I) : Measure (Seed I) :=
  ν.toMeasure.prod (Measure.infinitePi fun p : ℕ × I => (P p.2).toMeasure)

instance (ν : PMF I) (P : TransMatrix I) : IsProbabilityMeasure (seedMeasure ν P) := by
  unfold seedMeasure; infer_instance

/-- The chain driven by a seed: `X_0 = ω.1`, `X_{n+1} = ω.2 (n, X_n)`. -/
def walk (ω : Seed I) : ℕ → I
  | 0 => ω.1
  | n + 1 => ω.2 (n, walk ω n)

theorem measurable_walk (n : ℕ) : Measurable fun ω : Seed I => walk ω n := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h : Measurable fun q : Seed I × I => q.1.2 (n, q.2) :=
      measurable_from_prod_countable_left fun i =>
        (measurable_pi_apply (n, i)).comp measurable_snd
    exact h.comp (measurable_id.prodMk ih)

theorem measurable_walk_path : Measurable fun (ω : Seed I) n => walk ω n :=
  Measurable.of_eval measurable_walk

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem walk_cylinder_iff (n : ℕ) (x : Fin (n + 1) → I) (ω : Seed I) :
    (∀ k : Fin (n + 1), walk ω k = x k) ↔
      ω.1 = x 0 ∧ ∀ k : Fin n, ω.2 (k, x k.castSucc) = x k.succ := by
  constructor
  · intro h
    refine ⟨by simpa [walk] using h 0, fun k => ?_⟩
    have h1 := h k.succ
    have h2 := h k.castSucc
    rw [Fin.val_castSucc] at h2
    rw [Fin.val_succ] at h1
    simp only [walk] at h1
    rwa [h2] at h1
  · rintro ⟨h0, h⟩ k
    induction k using Fin.induction with
    | zero => simpa [walk] using h0
    | succ k ih =>
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ]
      simp only [walk]
      rw [ih]
      exact h k

open Classical in
/-- The seed event of a finite path, as a measurable box. -/
noncomputable def box (n : ℕ) (x : Fin (n + 1) → I) : Set (Seed I) :=
  {x 0} ×ˢ Set.pi (↑(univ.image fun k : Fin n => ((k : ℕ), x k.castSucc)))
    (fun p => {y | ∀ k : Fin n, (k : ℕ) = p.1 → y = x k.succ})

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem walk_cylinder_eq_box (n : ℕ) (x : Fin (n + 1) → I) :
    {ω : Seed I | ∀ k : Fin (n + 1), walk ω k = x k} = box n x := by
  ext ω
  rw [Set.mem_ofPred_eq, walk_cylinder_iff, box, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_pi]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p hp k hk
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hp
    obtain ⟨j, rfl⟩ := hp
    have : k = j := Fin.ext hk
    subst this
    exact h k
  · intro h k
    exact h _ (by simp only [coe_image, coe_univ, Set.image_univ]; exact ⟨k, rfl⟩) k rfl

theorem seedMeasure_box (ν : PMF I) (P : TransMatrix I) (n : ℕ) (x : Fin (n + 1) → I) :
    seedMeasure ν P (box n x) = ν (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ) := by
  classical
  rw [seedMeasure, box, Measure.prod_prod, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), Measure.infinitePi_pi _
    (fun _ _ => (Set.to_countable _).measurableSet)]
  congr 1
  rw [prod_image (by
    intro a _ b _ h
    exact Fin.ext (congrArg Prod.fst h))]
  refine prod_congr rfl fun k _ => ?_
  have : {y | ∀ j : Fin n, (j : ℕ) = ((k : ℕ), x k.castSucc).1 → y = x j.succ} = {x k.succ} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; exact h k rfl
    · intro h j hj
      rw [Fin.ext hj, h]
  rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end PathMeasure

open PathMeasure

/-- The law on `ℕ → I` of the Markov chain with initial law `ν` and transition matrix `P`. -/
noncomputable def pathMeasure (ν : PMF I) (P : TransMatrix I) : Measure (ℕ → I) :=
  (seedMeasure ν P).map fun ω n => walk ω n

instance (ν : PMF I) (P : TransMatrix I) : IsProbabilityMeasure (pathMeasure ν P) :=
  by unfold pathMeasure; infer_instance

omit [Countable I] in
theorem measurableSet_pathCylinder (n : ℕ) (x : Fin (n + 1) → I) :
    MeasurableSet {ω : ℕ → I | ∀ k : Fin (n + 1), ω k = x k} := by
  have : {ω : ℕ → I | ∀ k : Fin (n + 1), ω k = x k} =
      ⋂ k : Fin (n + 1), (fun ω : ℕ → I => ω k) ⁻¹' {x k} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun k => measurable_pi_apply _ (measurableSet_singleton _)

/-- The coordinate process is `Markov(ν, P)` under `pathMeasure ν P`. -/
theorem isMarkovChain_pathMeasure (ν : PMF I) (P : TransMatrix I) :
    IsMarkovChain (pathMeasure ν P) (fun n ω => ω n) ν P where
  measurable n := measurable_pi_apply n
  cylinder n x := by
    rw [pathMeasure, Measure.map_apply measurable_walk_path (measurableSet_pathCylinder n x)]
    exact (congrArg _ (walk_cylinder_eq_box n x)).trans (seedMeasure_box ν P n x)

section Uniqueness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → I} {ν : PMF I}
  {P : TransMatrix I}

/-- A Markov chain lives on a probability space. -/
theorem IsMarkovChain.isProbabilityMeasure (h : IsMarkovChain μ X ν P) :
    IsProbabilityMeasure μ := by
  constructor
  have hU : (Set.univ : Set Ω) = ⋃ i, X 0 ⁻¹' {i} := by ext; simp
  have hi : ∀ i, μ (X 0 ⁻¹' {i}) = ν i := by
    intro i
    have e : X 0 ⁻¹' {i} = {ω | ∀ k : Fin (0 + 1), X k ω = (fun _ => i) k} := by
      ext ω; simp
    rw [e, h.cylinder]
    simp
  rw [hU, measure_iUnion (fun i j hij => Disjoint.preimage _ (Set.disjoint_singleton.2 hij))
    (fun i => h.measurable 0 (measurableSet_singleton i))]
  simp only [hi]
  exact ν.tsum_coe

omit [MeasurableSingletonClass I] [Countable I] in
theorem IsMarkovChain.measurable_path (h : IsMarkovChain μ X ν P) :
    Measurable fun ω n => X n ω :=
  Measurable.of_eval h.measurable

/-- Two finite measures on `ℕ → I` with the same finite-dimensional laws are equal. -/
theorem ext_of_map_frestrictLe {μ₁ μ₂ : Measure (ℕ → I)} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂]
    (h : ∀ n, μ₁.map (Preorder.frestrictLe n) = μ₂.map (Preorder.frestrictLe n)) :
    μ₁ = μ₂ := by
  have h₂ : IsProjectiveLimit μ₂ (fun J : Finset ℕ => μ₂.map J.restrict) := fun _ => rfl
  have h₁ : IsProjectiveLimit μ₁ (fun J : Finset ℕ => μ₂.map J.restrict) := by
    intro J
    have hJ : J ⊆ Iic (J.sup id) := J.subset_Iic_sup_id
    let r : (ℕ → I) → (Iic (J.sup id) → I) := Preorder.frestrictLe (J.sup id)
    let r₂ : (Iic (J.sup id) → I) → (J → I) :=
      Finset.restrict₂ (π := fun _ : ℕ => I) hJ
    have hr : Measurable r := Preorder.measurable_frestrictLe _
    have hr₂ : Measurable r₂ := by fun_prop
    calc μ₁.map J.restrict
        = (μ₁.map r).map r₂ := by rw [Measure.map_map hr₂ hr]; rfl
      _ = (μ₂.map r).map r₂ := by rw [h]
      _ = μ₂.map J.restrict := by rw [Measure.map_map hr₂ hr]; rfl
  exact h₁.unique h₂

omit [Countable I] in
/-- The finite-dimensional laws of a `Markov(ν, P)` chain. -/
theorem IsMarkovChain.map_frestrictLe_singleton (h : IsMarkovChain μ X ν P) (n : ℕ)
    (y : Iic n → I) :
    (μ.map fun ω k => X k ω).map (Preorder.frestrictLe n) {y} =
      ν (y ⟨0, by simp⟩) * ∏ k : Fin n,
        P (y ⟨k, by simp⟩) (y ⟨k + 1, by simp⟩) := by
  rw [Measure.map_map (by fun_prop) h.measurable_path,
    Measure.map_apply ((Preorder.measurable_frestrictLe n).comp h.measurable_path)
      (measurableSet_singleton _)]
  have e : (Preorder.frestrictLe n ∘ fun ω k => X k ω) ⁻¹' {y} =
      {ω | ∀ k : Fin (n + 1), X k ω = y ⟨k, by simp; omega⟩} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω k
      exact congrFun hω ⟨k, _⟩
    · intro hω
      funext i
      have hi : (i : ℕ) < n + 1 := by have := Finset.mem_Iic.1 i.2; omega
      exact hω ⟨i, hi⟩
  rw [e, h.cylinder]
  rfl

/-- Any two `Markov(ν, P)` chains have the same law on path space. -/
theorem IsMarkovChain.map_eq_map {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {X' : ℕ → Ω' → I} (h : IsMarkovChain μ X ν P) (h' : IsMarkovChain μ' X' ν P) :
    μ.map (fun ω n => X n ω) = μ'.map (fun ω n => X' n ω) := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  refine ext_of_map_frestrictLe fun n => Measure.ext_of_singleton fun y => ?_
  rw [h.map_frestrictLe_singleton, h'.map_frestrictLe_singleton]

/-- The law of any `Markov(ν, P)` chain is `pathMeasure ν P`. -/
theorem IsMarkovChain.map_eq_pathMeasure (h : IsMarkovChain μ X ν P) :
    μ.map (fun ω n => X n ω) = pathMeasure ν P := by
  have := h.map_eq_map (isMarkovChain_pathMeasure ν P)
  have e : (fun (ω : ℕ → I) n => ω n) = id := rfl
  rwa [e, Measure.map_id] at this

/-- Path events have the same probability under every `Markov(ν, P)` chain. -/
theorem IsMarkovChain.measure_preimage_eq (h : IsMarkovChain μ X ν P) {S : Set (ℕ → I)}
    (hS : MeasurableSet S) :
    μ ((fun ω n => X n ω) ⁻¹' S) = pathMeasure ν P S := by
  rw [← h.map_eq_pathMeasure, Measure.map_apply h.measurable_path hS]

/-- A measurable path property holds a.e. along a `Markov(ν, P)` chain iff it holds
`pathMeasure ν P`-a.e. -/
theorem IsMarkovChain.ae_iff (h : IsMarkovChain μ X ν P) {p : (ℕ → I) → Prop}
    (hp : MeasurableSet {ω | p ω}) :
    (∀ᵐ ω ∂μ, p (fun n => X n ω)) ↔ ∀ᵐ ω ∂pathMeasure ν P, p ω := by
  rw [← h.map_eq_pathMeasure, ae_map_iff h.measurable_path.aemeasurable hp]

/-- A measurable path property holding a.e. along one `Markov(ν, P)` chain holds a.e. along
any other. -/
theorem IsMarkovChain.ae_transfer {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {X' : ℕ → Ω' → I} (h : IsMarkovChain μ X ν P) (h' : IsMarkovChain μ' X' ν P)
    {p : (ℕ → I) → Prop} (hp : MeasurableSet {ω | p ω})
    (hae : ∀ᵐ ω ∂μ, p (fun n => X n ω)) : ∀ᵐ ω ∂μ', p (fun n => X' n ω) :=
  (h'.ae_iff hp).2 ((h.ae_iff hp).1 hae)

end Uniqueness

end Agafonov.Markov
