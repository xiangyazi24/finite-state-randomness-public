import Agafonov.MatrixNormality.UniformWordConcentration
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

open scoped BigOperators

namespace Agafonov

/-- A row with nonnegative entries, as in the non-betting cone of
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
def NonnegRow {m : ℕ} (v : Fin m → ℝ) : Prop := ∀ i, 0 ≤ v i

/-- The total capital in a row, using its finite coordinate sum.
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
def RowMass {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i, v i

/-- Superfair letter matrices: the average mass after one letter is
at most the initial mass. Bienvenu–Cifuentes–Gimbert, Definition 6. -/
def SuperfairRows {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ v : Fin m → ℝ, NonnegRow v →
    ∑ a : Fin q, RowMass (Matrix.vecMul v (M a)) ≤ (q : ℝ) * RowMass v

/-- Fair letter matrices: the average mass after one letter equals the
initial mass, for every nonnegative row. Bienvenu–Cifuentes–Gimbert,
Definition 6. -/
def FairRows {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ v : Fin m → ℝ, NonnegRow v →
    ∑ a : Fin q, RowMass (Matrix.vecMul v (M a)) = (q : ℝ) * RowMass v

/-- A fair family is superfair. Bienvenu–Cifuentes–Gimbert, Definition 6. -/
theorem FairRows.superfairRows {q m : ℕ}
    {M : Fin q → Matrix (Fin m) (Fin m) ℝ} (h : FairRows M) :
    SuperfairRows M :=
  fun v hv => le_of_eq (h v hv)

/-- The matrix of a finite word, multiplied in increasing position order.
The empty word has identity matrix. Bienvenu–Cifuentes–Gimbert,
Definition 31. -/
def wordMatrix {q m : ℕ} (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    {N : ℕ} (z : Fin N → Fin q) : Matrix (Fin m) (Fin m) ℝ :=
  (List.ofFn fun i => M (z i)).prod

/-- The non-betting cone: nonnegative rows whose mass is preserved
by every finite-word matrix. Bienvenu–Cifuentes–Gimbert, Definition 31. -/
def StableRow {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) : Prop :=
  NonnegRow s ∧ ∀ (N : ℕ) (z : Fin N → Fin q),
    RowMass (Matrix.vecMul s (wordMatrix M z)) = RowMass s

/-- Live capital is the initial row mass minus the supremum of the
masses of stable subvectors. It is total even for signed input rows.
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
noncomputable def rowLive {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) : ℝ :=
  RowMass v - sSup (RowMass '' {s | StableRow M s ∧ ∀ i, s i ≤ v i})

private theorem rowMass_add {m : ℕ} (s t : Fin m → ℝ) :
    RowMass (s + t) = RowMass s + RowMass t := by
  simp only [RowMass, Pi.add_apply, Finset.sum_add_distrib]

private theorem rowMass_smul {m : ℕ} (c : ℝ) (s : Fin m → ℝ) :
    RowMass (c • s) = c * RowMass s := by
  simp only [RowMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem rowMass_pointwise_add {m : ℕ} (s t : Fin m → ℝ) :
    RowMass (fun i => s i + t i) = RowMass s + RowMass t := by
  simp only [RowMass, Finset.sum_add_distrib]

private theorem rowMass_pointwise_mul {m : ℕ} (c : ℝ) (s : Fin m → ℝ) :
    RowMass (fun i => c * s i) = c * RowMass s := by
  simp only [RowMass, Finset.mul_sum]

private theorem rowMass_pointwise_sub {m : ℕ} (s t : Fin m → ℝ) :
    RowMass (fun i => s i - t i) = RowMass s - RowMass t := by
  simp only [RowMass, Finset.sum_sub_distrib]

/-- The zero row is non-betting. Bienvenu–Cifuentes–Gimbert,
Definition 31. -/
theorem stableRow_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    StableRow M (0 : Fin m → ℝ) := by
  refine ⟨fun _ => le_rfl, ?_⟩
  intro N z
  simp [RowMass]

/-- Addition preserves the non-betting cone.
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
theorem stableRow_add {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s t : Fin m → ℝ) (hs : StableRow M s) (ht : StableRow M t) :
    StableRow M (s + t) := by
  refine ⟨fun i => add_nonneg (hs.1 i) (ht.1 i), ?_⟩
  intro N z
  calc
    RowMass (Matrix.vecMul (s + t) (wordMatrix M z)) =
        RowMass (Matrix.vecMul s (wordMatrix M z) +
          Matrix.vecMul t (wordMatrix M z)) :=
      congrArg RowMass (Matrix.add_vecMul (wordMatrix M z) s t)
    _ = RowMass (Matrix.vecMul s (wordMatrix M z)) +
        RowMass (Matrix.vecMul t (wordMatrix M z)) :=
      rowMass_add _ _
    _ = RowMass s + RowMass t := by
      rw [hs.2 N z, ht.2 N z]
    _ = RowMass (s + t) := (rowMass_add s t).symm

/-- Nonnegative scalar multiplication preserves the non-betting cone.
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
theorem stableRow_smul {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (hc : 0 ≤ c) (s : Fin m → ℝ) (hs : StableRow M s) :
    StableRow M (c • s) := by
  refine ⟨?_, ?_⟩
  · intro i
    change 0 ≤ c * s i
    exact mul_nonneg hc (hs.1 i)
  · intro N z
    calc
      RowMass (Matrix.vecMul (c • s) (wordMatrix M z)) =
          RowMass (c • Matrix.vecMul s (wordMatrix M z)) :=
        congrArg RowMass (Matrix.smul_vecMul c s (wordMatrix M z))
      _ = c * RowMass (Matrix.vecMul s (wordMatrix M z)) :=
        rowMass_smul c _
      _ = c * RowMass s := by rw [hs.2 N z]
      _ = RowMass (c • s) := (rowMass_smul c s).symm

private theorem continuous_rowMass {m : ℕ} :
    Continuous (fun s : Fin m → ℝ => RowMass s) := by
  change Continuous (fun s : Fin m → ℝ => ∑ i : Fin m, s i)
  exact continuous_finsetSum Finset.univ
    (fun i _ => continuous_apply i)

private theorem continuous_rowMass_vecMul {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun s : Fin m → ℝ => RowMass (Matrix.vecMul s W)) := by
  change Continuous
    (fun s : Fin m → ℝ =>
      ∑ j : Fin m, ∑ i : Fin m, s i * W i j)
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).mul continuous_const

private theorem isClosed_nonnegRow {m : ℕ} :
    IsClosed {s : Fin m → ℝ | NonnegRow s} := by
  simp only [NonnegRow, Set.setOf_forall]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_apply i)

private theorem isClosed_stableRow {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    IsClosed {s : Fin m → ℝ | StableRow M s} := by
  have hmass :
      IsClosed {s : Fin m → ℝ |
        ∀ (N : ℕ) (z : Fin N → Fin q),
          RowMass (Matrix.vecMul s (wordMatrix M z)) = RowMass s} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun N =>
      isClosed_iInter fun z =>
        isClosed_eq (continuous_rowMass_vecMul (wordMatrix M z))
          continuous_rowMass
  change IsClosed
    ({s : Fin m → ℝ | NonnegRow s} ∩
      {s : Fin m → ℝ |
        ∀ (N : ℕ) (z : Fin N → Fin q),
          RowMass (Matrix.vecMul s (wordMatrix M z)) = RowMass s})
  exact isClosed_nonnegRow.inter hmass

private theorem isClosed_stableFeasible {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    IsClosed {s : Fin m → ℝ | StableRow M s ∧ ∀ i, s i ≤ v i} := by
  have hbound :
      IsClosed {s : Fin m → ℝ | ∀ i, s i ≤ v i} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_apply i) continuous_const
  change IsClosed
    ({s : Fin m → ℝ | StableRow M s} ∩
      {s : Fin m → ℝ | ∀ i, s i ≤ v i})
  exact (isClosed_stableRow M).inter hbound

/-- A nonnegative row has a stable coordinatewise subvector attaining
the largest possible stable mass. The witness need not be unique.
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
theorem stableMax_exists {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    ∃ s : Fin m → ℝ, StableRow M s ∧ (∀ i, s i ≤ v i) ∧
      ∀ t : Fin m → ℝ, StableRow M t →
        (∀ i, t i ≤ v i) → RowMass t ≤ RowMass s := by
  let K : Set (Fin m → ℝ) :=
    {s | StableRow M s ∧ ∀ i, s i ≤ v i}
  have hclosed : IsClosed K := isClosed_stableFeasible M v
  have hbox : IsCompact (Set.Icc (0 : Fin m → ℝ) v) :=
    isCompact_Icc
  have hsubset : K ⊆ Set.Icc (0 : Fin m → ℝ) v := by
    intro s hs
    refine ⟨?_, ?_⟩
    · exact Pi.le_def.mpr (hs.1.1)
    · exact Pi.le_def.mpr hs.2
  have hcompact : IsCompact K :=
    hbox.of_isClosed_subset hclosed hsubset
  have hnonempty : K.Nonempty := by
    refine ⟨0, ?_⟩
    exact ⟨stableRow_zero M, hv⟩
  obtain ⟨s, hs, hmax⟩ :=
    hcompact.exists_isMaxOn hnonempty continuous_rowMass.continuousOn
  exact ⟨s, hs.1, hs.2,
    fun t ht htv => hmax ⟨ht, htv⟩⟩

/-- Choose an arbitrary mass-maximizing stable subvector.
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
noncomputable def maxStableSubvector {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) : Fin m → ℝ :=
  (stableMax_exists M v hv).choose

private theorem maxStableSubvector_spec {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    StableRow M (maxStableSubvector M v hv) ∧
      (∀ i, maxStableSubvector M v hv i ≤ v i) ∧
      (∀ t : Fin m → ℝ, StableRow M t →
        (∀ i, t i ≤ v i) →
          RowMass t ≤ RowMass (maxStableSubvector M v hv)) :=
  (stableMax_exists M v hv).choose_spec

private theorem rowLive_eq_mass_sub_max {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v = RowMass v - RowMass (maxStableSubvector M v hv) := by
  let s : Fin m → ℝ := maxStableSubvector M v hv
  have hs := maxStableSubvector_spec M v hv
  have hgreatest :
      IsGreatest
        (RowMass '' {t : Fin m → ℝ |
          StableRow M t ∧ ∀ i, t i ≤ v i})
        (RowMass s) := by
    constructor
    · exact ⟨s, ⟨hs.1, hs.2.1⟩, rfl⟩
    · rintro x ⟨t, ht, rfl⟩
      exact hs.2.2 t ht.1 ht.2
  unfold rowLive
  rw [hgreatest.csSup_eq]

/-- Live capital is exactly the mass of the residual after removing
a maximal stable subvector. Bienvenu–Cifuentes–Gimbert, Definition 31. -/
theorem rowLive_eq_residualMass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v =
      RowMass (fun i => v i - maxStableSubvector M v hv i) := by
  calc
    rowLive M v =
        RowMass v - RowMass (maxStableSubvector M v hv) :=
      rowLive_eq_mass_sub_max M v hv
    _ = RowMass (fun i => v i - maxStableSubvector M v hv i) :=
      (rowMass_pointwise_sub v (maxStableSubvector M v hv)).symm

/-- Live capital is nonnegative on the nonnegative cone.
Bienvenu–Cifuentes–Gimbert, Proposition 32(a). -/
theorem rowLive_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    0 ≤ rowLive M v := by
  rw [rowLive_eq_residualMass M v hv]
  change 0 ≤ ∑ i : Fin m, (v i - maxStableSubvector M v hv i)
  exact Finset.sum_nonneg
    (fun i _ => sub_nonneg.mpr
      ((maxStableSubvector_spec M v hv).2.1 i))

/-- A nonnegative row has zero live capital exactly when it belongs
to the non-betting cone. Bienvenu–Cifuentes–Gimbert, Definition 31. -/
theorem rowLive_eq_zero_iff {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v = 0 ↔ StableRow M v := by
  have hs := maxStableSubvector_spec M v hv
  constructor
  · intro hzero
    have hmass :
        RowMass (fun i => v i - maxStableSubvector M v hv i) = 0 := by
      rw [rowLive_eq_residualMass M v hv] at hzero
      exact hzero
    have hsum :
        (∑ i : Fin m, (v i - maxStableSubvector M v hv i)) = 0 := by
      exact hmass
    have hcoord : ∀ i, v i - maxStableSubvector M v hv i = 0 := by
      have hh :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
            sub_nonneg.mpr (hs.2.1 i))).mp hsum
      exact fun i => hh i (Finset.mem_univ i)
    have heq : maxStableSubvector M v hv = v := by
      funext i
      exact (sub_eq_zero.mp (hcoord i)).symm
    rw [← heq]
    exact hs.1
  · intro hvStable
    have hle : RowMass (maxStableSubvector M v hv) ≤ RowMass v := by
      exact Finset.sum_le_sum (fun i _ => hs.2.1 i)
    have hge : RowMass v ≤ RowMass (maxStableSubvector M v hv) :=
      hs.2.2 v hvStable (fun i => le_rfl)
    have hm : RowMass v = RowMass (maxStableSubvector M v hv) :=
      le_antisymm hge hle
    rw [rowLive_eq_mass_sub_max M v hv, hm, sub_self]

/-- Live capital is positively homogeneous.
Bienvenu–Cifuentes–Gimbert, Proposition 32(b). -/
theorem rowLive_homogeneous {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (c : ℝ) (hc : 0 ≤ c) :
    rowLive M (fun i => c * v i) = c * rowLive M v := by
  rcases eq_or_lt_of_le hc with hzero | hcpos
  · subst c
    have hz : rowLive M (fun _ : Fin m => (0 : ℝ)) = 0 :=
      (rowLive_eq_zero_iff M _ (fun _ => le_rfl)).mpr (stableRow_zero M)
    simpa only [zero_mul] using hz
  · have hcv : NonnegRow (fun i => c * v i) :=
      fun i => mul_nonneg hc (hv i)
    let s : Fin m → ℝ := maxStableSubvector M v hv
    let t : Fin m → ℝ :=
      maxStableSubvector M (fun i => c * v i) hcv
    have hs := maxStableSubvector_spec M v hv
    have ht := maxStableSubvector_spec M (fun i => c * v i) hcv
    have hscaled : ∀ i, (c • s) i ≤ c * v i := by
      intro i
      change c * s i ≤ c * v i
      exact mul_le_mul_of_nonneg_left (hs.2.1 i) hc
    have hforward : c * RowMass s ≤ RowMass t := by
      have h := ht.2.2 (c • s)
        (stableRow_smul M c hc s hs.1) hscaled
      simpa only [rowMass_smul] using h
    have hback : ∀ i, ((c⁻¹ : ℝ) • t) i ≤ v i := by
      intro i
      have hh : c⁻¹ * t i ≤ c⁻¹ * (c * v i) :=
        mul_le_mul_of_nonneg_left (ht.2.1 i)
          (inv_nonneg.mpr hc)
      have hcancel : c⁻¹ * (c * v i) = v i := by
        rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
      simpa only [Pi.smul_apply, smul_eq_mul, hcancel] using hh
    have hbackMass : c⁻¹ * RowMass t ≤ RowMass s := by
      have h := hs.2.2 ((c⁻¹ : ℝ) • t)
        (stableRow_smul M c⁻¹ (inv_nonneg.mpr hc) t ht.1) hback
      simpa only [rowMass_smul] using h
    have hreverse : RowMass t ≤ c * RowMass s := by
      have h := mul_le_mul_of_nonneg_left hbackMass hc
      have hcancel : c * (c⁻¹ * RowMass t) = RowMass t := by
        rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
      rw [hcancel] at h
      exact h
    have hmass : RowMass t = c * RowMass s :=
      le_antisymm hreverse hforward
    calc
      rowLive M (fun i => c * v i) =
          RowMass (fun i => c * v i) - RowMass t :=
        rowLive_eq_mass_sub_max M _ hcv
      _ = c * RowMass v - c * RowMass s := by
        rw [rowMass_pointwise_mul c v, hmass]
      _ = c * rowLive M v := by
        rw [rowLive_eq_mass_sub_max M v hv]
        ring

/-- Live capital is subadditive on nonnegative rows.
Bienvenu–Cifuentes–Gimbert, Proposition 32(c). -/
theorem rowLive_subadditive {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m → ℝ) (hu : NonnegRow u) (hv : NonnegRow v) :
    rowLive M (fun i => u i + v i) ≤ rowLive M u + rowLive M v := by
  let w : Fin m → ℝ := fun i => u i + v i
  have hw : NonnegRow w := fun i => add_nonneg (hu i) (hv i)
  let su : Fin m → ℝ := maxStableSubvector M u hu
  let sv : Fin m → ℝ := maxStableSubvector M v hv
  let sw : Fin m → ℝ := maxStableSubvector M w hw
  have hsu := maxStableSubvector_spec M u hu
  have hsv := maxStableSubvector_spec M v hv
  have hsw := maxStableSubvector_spec M w hw
  have hstable : StableRow M (su + sv) :=
    stableRow_add M su sv hsu.1 hsv.1
  have hle : ∀ i, (su + sv) i ≤ w i := by
    intro i
    change su i + sv i ≤ u i + v i
    exact add_le_add (hsu.2.1 i) (hsv.2.1 i)
  have hmax : RowMass su + RowMass sv ≤ RowMass sw := by
    have h := hsw.2.2 (su + sv) hstable hle
    rw [rowMass_add] at h
    exact h
  change rowLive M w ≤ rowLive M u + rowLive M v
  rw [rowLive_eq_mass_sub_max M w hw,
    rowLive_eq_mass_sub_max M u hu,
    rowLive_eq_mass_sub_max M v hv]
  have hmass : RowMass w = RowMass u + RowMass v :=
    rowMass_pointwise_add u v
  rw [hmass]
  linarith

end Agafonov

#print axioms Agafonov.stableRow_zero
#print axioms Agafonov.stableRow_add
#print axioms Agafonov.stableRow_smul
#print axioms Agafonov.stableMax_exists
#print axioms Agafonov.rowLive_eq_residualMass
#print axioms Agafonov.rowLive_nonneg
#print axioms Agafonov.rowLive_eq_zero_iff
#print axioms Agafonov.rowLive_homogeneous
#print axioms Agafonov.rowLive_subadditive
