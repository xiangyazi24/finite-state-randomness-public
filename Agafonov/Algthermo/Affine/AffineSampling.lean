module
public import Agafonov.Kamae1973.SquareTimeInterpolation
public import Agafonov.Kamae1973.SquareTimeStrongLaw
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
@[expose] public section

/-!
# Strong law for finite coordinate statistics

For the independent sampling in the affine entropy and rank arguments,
two centered statistics on disjoint coordinate sets have zero covariance.
A uniform bound on the number of intersecting supports yields the linear
second-moment estimate of Kamae (1973), Section 1, pp. 123–124.
-/

namespace Agafonov.Algthermo.Affine

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-- Real functions on disjoint finite coordinate sets of a product of
independent labels are independent. -/
private theorem indepFun_of_disjoint_supports {b : ℕ}
    (ν : ℕ → Measure (Fin b)) [∀ i, IsProbabilityMeasure (ν i)]
    {s t : Finset ℕ} (hd : Disjoint s t)
    {f : (s → Fin b) → ℝ} {g : (t → Fin b) → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω : ℕ → Fin b => f (fun k : s => ω k))
      (fun ω : ℕ → Fin b => g (fun k : t => ω k)) (Measure.infinitePi ν) := by
  classical
  have hi : iIndepFun (fun k : ℕ => fun ω : ℕ → Fin b => ω k)
      (Measure.infinitePi ν) := by
    simpa using
      (iIndepFun_infinitePi (P := ν) (X := fun _ : ℕ => fun a : Fin b => a)
        (fun _ => measurable_id))
  exact (hi.indepFun_finset s t hd (fun k => measurable_pi_apply k)).comp hf hg

/-- A sequence of measurable, mean-zero statistics bounded by one has a linear
second-moment bound when mixed moments vanish off a neighborhood of bounded size. -/
private theorem bounded_sum_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : ℕ → Ω → ℝ) (hu : ∀ i, Measurable (u i)) (hbound : ∀ i ω, |u i ω| ≤ 1)
    (S : ℕ → Finset ℕ) (K : ℕ)
    (hoverlap : ∀ i N, ((Finset.range N).filter
      (fun j => ¬ Disjoint (S i) (S j))).card ≤ K)
    (hzero : ∀ i j, Disjoint (S i) (S j) → (∫ ω, u i ω * u j ω ∂μ) = 0)
    (N : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range N, u i ω) ^ 2) μ ∧
      (∫ ω, (∑ i ∈ Finset.range N, u i ω) ^ 2 ∂μ) ≤ (K : ℝ) * (N : ℝ) := by
  classical
  have hprod (i j : ℕ) (ω : Ω) : |u i ω * u j ω| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using
      (mul_le_mul (hbound i ω) (hbound j ω) (abs_nonneg _) zero_le_one)
  have hint (i j : ℕ) : Integrable (fun ω => u i ω * u j ω) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((hu i).mul (hu j)).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hprod i j ω
  have hrow (i : ℕ) :
      (∑ j ∈ Finset.range N, ∫ ω, u i ω * u j ω ∂μ) ≤ (K : ℝ) := by
    let T := (Finset.range N).filter (fun j => ¬ Disjoint (S i) (S j))
    have heq : (∑ j ∈ T, ∫ ω, u i ω * u j ω ∂μ) =
        ∑ j ∈ Finset.range N, ∫ ω, u i ω * u j ω ∂μ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hjT
      exact hzero i j (Classical.byContradiction fun hd =>
        hjT (Finset.mem_filter.mpr ⟨hj, hd⟩))
    rw [← heq]
    calc
      (∑ j ∈ T, ∫ ω, u i ω * u j ω ∂μ) ≤ ∑ _j ∈ T, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        calc
          (∫ ω, u i ω * u j ω ∂μ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
            integral_mono (hint i j) (integrable_const 1)
              (fun ω => (le_abs_self _).trans (hprod i j ω))
          _ = 1 := by simp
      _ = (T.card : ℝ) := by simp
      _ ≤ (K : ℝ) := Nat.cast_le.mpr (hoverlap i N)
  have hexpand : (fun ω => (∑ i ∈ Finset.range N, u i ω) ^ 2) =
      fun ω => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, u i ω * u j ω := by
    funext ω
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hrowInt (i : ℕ) :
      Integrable (fun ω => ∑ j ∈ Finset.range N, u i ω * u j ω) μ :=
    integrable_finsetSum (Finset.range N) (fun j _ => hint i j)
  rw [hexpand]
  refine ⟨integrable_finsetSum (Finset.range N) (fun i _ => hrowInt i), ?_⟩
  calc
    (∫ ω, (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, u i ω * u j ω) ∂μ) =
        ∑ i ∈ Finset.range N, ∫ ω, (∑ j ∈ Finset.range N, u i ω * u j ω) ∂μ :=
      integral_finsetSum (Finset.range N) (fun i _ => hrowInt i)
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∫ ω, u i ω * u j ω ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum (Finset.range N) (fun j _ => hint i j)
    _ ≤ ∑ _i ∈ Finset.range N, (K : ℝ) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = (K : ℝ) * (N : ℝ) := by simp [mul_comm]

/-- For independent finite labels with arbitrary coordinate laws, bounded
cylinder statistics with uniformly bounded support overlap have almost-sure
Cesàro convergence after centering by their respective expectations. -/
theorem ae_centered_cylinder_average_tendsto {b : ℕ}
    (ν : ℕ → Measure (Fin b)) [∀ i, IsProbabilityMeasure (ν i)]
    (S : ℕ → Finset ℕ) (g : (i : ℕ) → (S i → Fin b) → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    (K : ℕ) (hoverlap : ∀ i N, ((Finset.range N).filter
      (fun j => ¬ Disjoint (S i) (S j))).card ≤ K) :
    ∀ᵐ ω ∂(Measure.infinitePi ν),
      Tendsto (fun N : ℕ =>
        (∑ i ∈ Finset.range N,
          (g i (fun k : S i => ω k) -
            ∫ x, g i (fun k : S i => x k) ∂(Measure.infinitePi ν))) / (N : ℝ))
        atTop (𝓝 0) := by
  classical
  let μ := Measure.infinitePi ν
  let f (i : ℕ) (ω : ℕ → Fin b) := g i (fun k : S i => ω k)
  let u (i : ℕ) (ω : ℕ → Fin b) := f i ω - ∫ x, f i x ∂μ
  have hf (i : ℕ) : Measurable (f i) :=
    (measurable_of_finite (g i)).comp (measurable_pi_iff.mpr fun k =>
      measurable_pi_apply (k : ℕ))
  have hfInt (i : ℕ) : Integrable (f i) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hf i).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      have h := hg i (fun k => ω k)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
  have hmeanNonneg (i : ℕ) : 0 ≤ ∫ ω, f i ω ∂μ :=
    integral_nonneg (fun ω => (hg i (fun k => ω k)).1)
  have hmeanLe (i : ℕ) : (∫ ω, f i ω ∂μ) ≤ 1 := by
    calc
      (∫ ω, f i ω ∂μ) ≤ ∫ _ : ℕ → Fin b, (1 : ℝ) ∂μ :=
        integral_mono (hfInt i) (integrable_const 1)
          (fun ω => (hg i (fun k => ω k)).2)
      _ = 1 := by simp [μ]
  have hu (i : ℕ) : Measurable (u i) := (hf i).sub measurable_const
  have hbound (i : ℕ) (ω : ℕ → Fin b) : |u i ω| ≤ 1 := by
    have h := hg i (fun k => ω k)
    apply abs_le.mpr
    exact ⟨by simpa only [zero_sub] using sub_le_sub h.1 (hmeanLe i),
      by simpa only [sub_zero] using sub_le_sub h.2 (hmeanNonneg i)⟩
  have hmeanZero (i : ℕ) : (∫ ω, u i ω ∂μ) = 0 := by
    unfold u
    rw [integral_sub (hfInt i) (integrable_const _)]
    simp [μ]
  have hzero (i j : ℕ) (hd : Disjoint (S i) (S j)) :
      (∫ ω, u i ω * u j ω ∂μ) = 0 := by
    have hind : IndepFun (u i) (u j) μ :=
      indepFun_of_disjoint_supports ν hd
        ((measurable_of_finite (g i)).sub measurable_const)
        ((measurable_of_finite (g j)).sub measurable_const)
    rw [hind.integral_fun_mul_eq_mul_integral
      (hu i).aestronglyMeasurable (hu j).aestronglyMeasurable, hmeanZero i, zero_mul]
  have hm := bounded_sum_secondMoment μ u hu hbound S K hoverlap hzero
  have hsq := Kamae1973.ae_tendsto_div_sq_of_secondMoment_le μ
    (fun N ω => ∑ i ∈ Finset.range N, u i ω)
    (fun N => (hm N).1) (K : ℝ) (fun N => (hm N).2)
  exact hsq.mono fun ω hω =>
    Kamae1973.tendsto_avg_of_tendsto_avg_sq (fun i => hbound i ω) hω

/-- For a finite family of query roles, a uniform bound on the size of each
role's fibers gives a uniform overlap bound for the resulting supports. -/
private theorem card_query_support_overlap_le {I : Type*} [Fintype I]
    (q : I → ℕ → ℕ) (C : ℕ)
    (hC : ∀ a N u, ((Finset.range N).filter (fun j => q a j = u)).card ≤ C)
    (i N : ℕ) :
    ((Finset.range N).filter (fun j => ¬ Disjoint
      (Finset.univ.image (fun a => q a i)) (Finset.univ.image (fun a => q a j)))).card ≤
      Fintype.card (I × I) * C := by
  classical
  let T (p : I × I) := (Finset.range N).filter (fun j => q p.2 j = q p.1 i)
  have hsub : (Finset.range N).filter (fun j => ¬ Disjoint
      (Finset.univ.image (fun a => q a i)) (Finset.univ.image (fun a => q a j))) ⊆
      Finset.univ.biUnion T := by
    intro j hj
    obtain ⟨hjN, hj⟩ := Finset.mem_filter.mp hj
    obtain ⟨u, hui, huj⟩ := Finset.not_disjoint_iff.mp hj
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hui
    obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp huj
    exact Finset.mem_biUnion.mpr ⟨(a, a'), Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hjN, ha'.trans ha.symm⟩⟩
  exact (Finset.card_le_card hsub).trans (by
    simpa only [Finset.card_univ] using
      (Finset.card_biUnion_le_card_mul (Finset.univ : Finset (I × I)) T C
        (fun p _ => hC p.2 N (q p.1 i))))

/-- Bounded statistics of a finite list of queries obey the strong law when
each query role has bounded fibers. Roles may query the same label. -/
theorem ae_centered_query_average_tendsto {b : ℕ} {I : Type*} [Fintype I]
    (ν : ℕ → Measure (Fin b)) [∀ i, IsProbabilityMeasure (ν i)]
    (q : I → ℕ → ℕ)
    (hfiber : ∀ a, ∃ C : ℕ,
      ∀ N u, ((Finset.range N).filter (fun j => q a j = u)).card ≤ C)
    (F : ℕ → (I → Fin b) → ℝ) (hF : ∀ i x, F i x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(Measure.infinitePi ν),
      Tendsto (fun N : ℕ =>
        (∑ i ∈ Finset.range N,
          (F i (fun a => ω (q a i)) -
            ∫ x, F i (fun a => x (q a i)) ∂(Measure.infinitePi ν))) / (N : ℝ))
        atTop (𝓝 0) := by
  classical
  choose C hC using hfiber
  let M := ∑ a : I, C a
  have hM (a : I) (N u : ℕ) :
      ((Finset.range N).filter (fun j => q a j = u)).card ≤ M :=
    (hC a N u).trans (Finset.single_le_sum (fun i _ => Nat.zero_le (C i)) (Finset.mem_univ a))
  let S (i : ℕ) := Finset.univ.image (fun a => q a i)
  let g (i : ℕ) (x : S i → Fin b) :=
    F i (fun a => x ⟨q a i, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  exact ae_centered_cylinder_average_tendsto ν S g (fun i x => hF i _)
    (Fintype.card (I × I) * M) (card_query_support_overlap_le q M hM)

end Agafonov.Algthermo.Affine
