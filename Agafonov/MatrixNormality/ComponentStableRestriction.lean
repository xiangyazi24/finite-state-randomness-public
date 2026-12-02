import Agafonov.MatrixNormality.CoordinateReachability
import Agafonov.MatrixNormality.StronglyConnectedCapital
import Agafonov.MatrixNormality.WordProbBasics
import Agafonov.MatrixNormality.StableCapitalGeometry
import Agafonov.MatrixNormality.StableCapitalGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable cones of coordinate restrictions

Bienvenu–Cifuentes–Gimbert (2026), Claim 10: the stable-cone part of the
induction over a source class C and its complement D. Stable rows of the
restricted families extend by zero to stable rows of the whole family (for C
only without leakage), so live capital of the whole family is bounded by the
restricted live capitals; this is an inequality, the additive identity fails.
When C leaks into D, some row of the restriction to C is strictly deficient,
its stable cone is zero and its live capital equals its mass; Proposition 33
on C then gives a mass decay rate.
-/

namespace Agafonov

open scoped BigOperators

/-- Uniform all-row contraction of live capital along a finite word.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10. -/
def ComponentGoodLive {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (β : ℝ) (z : Fin N → Fin q) : Prop :=
  ∀ v : Fin m → ℝ, NonnegRow v →
    rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
      Real.exp (-β * (N : ℝ)) * rowLive M v

/-- Uniform mass contraction of every nonnegative row.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, leaking source case. -/
def ComponentGoodMass {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (β : ℝ) (z : Fin N → Fin q) : Prop :=
  ∀ v : Fin m → ℝ, NonnegRow v →
    RowMass (Matrix.vecMul v (wordMatrix M z)) ≤
      Real.exp (-β * (N : ℝ)) * RowMass v

/-- A fixed positive exponential rate for live capital, uniformly
over nonnegative initial rows and with probability tending to one.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10. -/
def ComponentHasLiveRate {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧
    ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        1 - η ≤ wordProb N (fun z => ComponentGoodLive M β z)

/-- A fixed exponential norm rate, needed when a source SCC leaks
and its only stable row is zero.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, equation (11) repaired. -/
def ComponentHasMassRate {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧
    ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        1 - η ≤ wordProb N (fun z => ComponentGoodMass M β z)

/-- The maximal stable subvector gives a concrete formula for
live mass, without using its private specification. -/
private theorem component_live_mass_sub_max {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v =
      RowMass v - RowMass (maxStableSubvector M v hv) := by
  calc
    rowLive M v =
        RowMass (fun i => v i - maxStableSubvector M v hv i) :=
      rowLive_eq_residualMass M v hv
    _ = RowMass v - RowMass (maxStableSubvector M v hv) := by
      simp only [RowMass, Finset.sum_sub_distrib]

/-- A stable row below v bounds how much of v can be live. -/
private theorem component_live_le_of_stable {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (hsv : ∀ i, s i ≤ v i) :
    rowLive M v ≤ RowMass v - RowMass s := by
  have hmax : RowMass s ≤ RowMass (maxStableSubvector M v hv) :=
    ((stableMax_exists M v hv).choose_spec).2.2 s hs hsv
  rw [component_live_mass_sub_max M v hv]
  linarith

/-- The mass of a pointwise sum is the sum of its masses. -/
private theorem component_mass_add {m : ℕ}
    (u v : Fin m → ℝ) :
    RowMass (u + v) = RowMass u + RowMass v := by
  change (∑ i : Fin m, (u i + v i)) =
    (∑ i : Fin m, u i) + (∑ i : Fin m, v i)
  exact Finset.sum_add_distrib

/-- Restricting a zero-extended row to its original coordinates
recovers it exactly, using the canonical enumeration. -/
private theorem component_restrict_extend_self {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    coordRestrictRow S (coordExtendRow S u) = u := by
  funext i
  change coordExtendRow S u (coordIndex S i) = u i
  have hi : coordIndex S i ∈ S := (S.orderIsoOfFin rfl i).2
  simp only [coordExtendRow, dif_pos hi]
  change u ((S.orderIsoOfFin rfl).symm ((S.orderIsoOfFin rfl) i)) = u i
  rw [OrderIso.symm_apply_apply]

/-- The zero extension has no coordinates in the complementary set. -/
private theorem component_restrict_extend_complement {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    coordRestrictRow (coordComplement S) (coordExtendRow S u) = 0 := by
  funext i
  change coordExtendRow S u (coordIndex (coordComplement S) i) = 0
  have hi : coordIndex (coordComplement S) i ∉ S :=
    (Finset.mem_sdiff.mp
      ((coordComplement S).orderIsoOfFin rfl i).2).2
  simp only [coordExtendRow, dif_neg hi]

/-- A row zero-extended from D has no C coordinates. -/
private theorem component_restrict_source_extend_complement {m : ℕ}
    (C : Finset (Fin m))
    (u : Fin (coordComplement C).card → ℝ) :
    coordRestrictRow C (coordExtendRow (coordComplement C) u) = 0 := by
  funext i
  change coordExtendRow (coordComplement C) u (coordIndex C i) = 0
  have hi : coordIndex C i ∉ coordComplement C := by
    have hiC : coordIndex C i ∈ C := (C.orderIsoOfFin rfl i).2
    simp [coordComplement, hiC]
  simp only [coordExtendRow, dif_neg hi]

/-- Extending a row by zero preserves its total mass. -/
private theorem component_extend_mass {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    RowMass (coordExtendRow S u) = RowMass u := by
  calc
    RowMass (coordExtendRow S u) =
      RowMass (coordRestrictRow S (coordExtendRow S u)) +
        RowMass (coordRestrictRow (coordComplement S)
          (coordExtendRow S u)) :=
      coordRowMass_split S (coordExtendRow S u)
    _ = RowMass u := by
      rw [component_restrict_extend_self S u,
        component_restrict_extend_complement S u]
      simp [RowMass]

/-- Zero extension is coordinatewise monotone. -/
private theorem component_extend_mono {m : ℕ}
    (S : Finset (Fin m)) (u v : Fin S.card → ℝ)
    (huv : ∀ i, u i ≤ v i) :
    ∀ i, coordExtendRow S u i ≤ coordExtendRow S v i := by
  intro i
  by_cases hi : i ∈ S
  · simp only [coordExtendRow, dif_pos hi]
    exact huv _
  · simp only [coordExtendRow, dif_neg hi]
    exact le_rfl

/-- Live mass never exceeds total mass on a nonnegative row.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 32(a). -/
theorem coordRowLive_le_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v ≤ RowMass v := by
  have hz : ∀ i, (0 : Fin m → ℝ) i ≤ v i := hv
  have hbound :=
    component_live_le_of_stable M v hv 0 (stableRow_zero M) hz
  have hzero : RowMass (0 : Fin m → ℝ) = 0 := by
    simp [RowMass]
  rw [hzero, sub_zero] at hbound
  exact hbound

/-- A stable subvector of the forward-closed complement extends to
a stable row of the original matrix family. No mass can flow
from D back into the source component C.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, triangular case. -/
theorem coordStable_extend_complement {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (s : Fin (coordComplement C).card → ℝ)
    (hs : StableRow
      (coordRestrictFamily M (coordComplement C)) s) :
    StableRow M (coordExtendRow (coordComplement C) s) := by
  let D := coordComplement C
  let A := coordRestrictFamily M D
  have hnonneg : NonnegRow (coordExtendRow D s) :=
    coordExtendRow_nonneg D s hs.1
  refine ⟨hnonneg, ?_⟩
  intro N z
  have hCzero :
      coordRestrictRow C (coordExtendRow D s) = 0 :=
    component_restrict_source_extend_complement C s
  have hDself :
      coordRestrictRow D (coordExtendRow D s) = s :=
    component_restrict_extend_self D s
  have hact :=
    coordSource_word_row_action M hM C hC
      (coordExtendRow D s) z
  have hzC :
      coordRestrictRow C
        (Matrix.vecMul (coordExtendRow D s) (wordMatrix M z)) = 0 := by
    rw [hact.1, hCzero]
    simp
  have hzD :
      coordRestrictRow D
        (Matrix.vecMul (coordExtendRow D s) (wordMatrix M z)) =
          Matrix.vecMul s (wordMatrix A z) := by
    change coordRestrictRow (coordComplement C)
        (Matrix.vecMul (coordExtendRow D s) (wordMatrix M z)) =
      Matrix.vecMul s
        (wordMatrix (coordRestrictFamily M (coordComplement C)) z)
    rw [hact.2, hCzero, hDself]
    simp
  calc
    RowMass (Matrix.vecMul (coordExtendRow D s) (wordMatrix M z)) =
        RowMass (coordRestrictRow C
            (Matrix.vecMul (coordExtendRow D s) (wordMatrix M z))) +
          RowMass (coordRestrictRow D
            (Matrix.vecMul (coordExtendRow D s) (wordMatrix M z))) :=
      coordRowMass_split C _
    _ = RowMass (Matrix.vecMul s (wordMatrix A z)) := by
      rw [hzC, hzD]
      simp only [RowMass, Pi.zero_apply, Finset.sum_const_zero, zero_add]
      rfl
    _ = RowMass s := hs.2 N z
    _ = RowMass (coordExtendRow D s) :=
      (component_extend_mass D s).symm

/-- Without C-to-D leakage, a stable source row also remains stable
when extended by zero to the whole coordinate space.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, block-diagonal case. -/
theorem coordStable_extend_source_nonleak {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hnoleak : ¬ coordLeaks M C)
    (s : Fin C.card → ℝ)
    (hs : StableRow (coordRestrictFamily M C) s) :
    StableRow M (coordExtendRow C s) := by
  let D := coordComplement C
  let A := coordRestrictFamily M C
  have hnonneg : NonnegRow (coordExtendRow C s) :=
    coordExtendRow_nonneg C s hs.1
  refine ⟨hnonneg, ?_⟩
  intro N z
  have hCself :
      coordRestrictRow C (coordExtendRow C s) = s :=
    component_restrict_extend_self C s
  have hDzero :
      coordRestrictRow D (coordExtendRow C s) = 0 :=
    component_restrict_extend_complement C s
  have htrans : coordTransferWord M C z = 0 :=
    coordNonLeak_word_transfer_zero M hM C hnoleak z
  have hact :=
    coordSource_word_row_action M hM C hC
      (coordExtendRow C s) z
  have hzC :
      coordRestrictRow C
        (Matrix.vecMul (coordExtendRow C s) (wordMatrix M z)) =
          Matrix.vecMul s (wordMatrix A z) := by
    rw [hact.1, hCself]
  have hzD :
      coordRestrictRow D
        (Matrix.vecMul (coordExtendRow C s) (wordMatrix M z)) = 0 := by
    change coordRestrictRow (coordComplement C)
        (Matrix.vecMul (coordExtendRow C s) (wordMatrix M z)) = 0
    rw [hact.2, hCself, hDzero, htrans]
    simp
  calc
    RowMass (Matrix.vecMul (coordExtendRow C s) (wordMatrix M z)) =
        RowMass (coordRestrictRow C
            (Matrix.vecMul (coordExtendRow C s) (wordMatrix M z))) +
          RowMass (coordRestrictRow D
            (Matrix.vecMul (coordExtendRow C s) (wordMatrix M z))) :=
      coordRowMass_split C _
    _ = RowMass (Matrix.vecMul s (wordMatrix A z)) := by
      rw [hzC, hzD]
      simp [RowMass]
    _ = RowMass s := hs.2 N z
    _ = RowMass (coordExtendRow C s) :=
      (component_extend_mass C s).symm

/-- A D-stable subvector can be embedded globally, giving one
direction of the comparison between full and restricted live mass.
No equality of Live across components is assumed.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, triangular case. -/
theorem coordLive_complement_le {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (v : Fin (coordComplement C).card → ℝ)
    (hv : NonnegRow v) :
    rowLive M (coordExtendRow (coordComplement C) v) ≤
      rowLive (coordRestrictFamily M (coordComplement C)) v := by
  let D := coordComplement C
  let A := coordRestrictFamily M D
  let s : Fin D.card → ℝ := maxStableSubvector A v hv
  have hs := (stableMax_exists A v hv).choose_spec
  have hG : StableRow M (coordExtendRow D s) :=
    coordStable_extend_complement M hM C hC s hs.1
  have hGle :
      ∀ i, coordExtendRow D s i ≤ coordExtendRow D v i :=
    component_extend_mono D s v hs.2.1
  have hGV : NonnegRow (coordExtendRow D v) :=
    coordExtendRow_nonneg D v hv
  have hbound :=
    component_live_le_of_stable M
      (coordExtendRow D v) hGV (coordExtendRow D s) hG hGle
  calc
    rowLive M (coordExtendRow D v) ≤
        RowMass (coordExtendRow D v) -
          RowMass (coordExtendRow D s) := hbound
    _ = RowMass v - RowMass s := by
      rw [component_extend_mass D v, component_extend_mass D s]
    _ = rowLive A v := (component_live_mass_sub_max A v hv).symm

/-- In a block-diagonal family, the global Live of a nonnegative
row is bounded above by the sum of its restricted Live masses.
The reverse inequality and additive equality can fail.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, nonleaking case. -/
theorem coordLive_blockDiagonal_le {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hnoleak : ¬ coordLeaks M C)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v ≤
      rowLive (coordRestrictFamily M C)
        (coordRestrictRow C v) +
      rowLive (coordRestrictFamily M (coordComplement C))
        (coordRestrictRow (coordComplement C) v) := by
  let D := coordComplement C
  let A := coordRestrictFamily M C
  let B := coordRestrictFamily M D
  let vC := coordRestrictRow C v
  let vD := coordRestrictRow D v
  have hvC : NonnegRow vC := coordRestrictRow_nonneg C v hv
  have hvD : NonnegRow vD := coordRestrictRow_nonneg D v hv
  let sC : Fin C.card → ℝ := maxStableSubvector A vC hvC
  let sD : Fin D.card → ℝ := maxStableSubvector B vD hvD
  have hsC := (stableMax_exists A vC hvC).choose_spec
  have hsD := (stableMax_exists B vD hvD).choose_spec
  have hSC :
      StableRow M (coordExtendRow C sC) :=
    coordStable_extend_source_nonleak M hM C hC hnoleak sC hsC.1
  have hSD :
      StableRow M (coordExtendRow D sD) :=
    coordStable_extend_complement M hM C hC sD hsD.1
  let s : Fin m → ℝ := coordExtendRow C sC + coordExtendRow D sD
  have hs : StableRow M s := stableRow_add M _ _ hSC hSD
  have hle : ∀ i, s i ≤ v i := by
    intro i
    have hleft :=
      component_extend_mono C sC vC hsC.2.1 i
    have hright :=
      component_extend_mono D sD vD hsD.2.1 i
    have hvsplit := congrFun (coordRow_split C v) i
    change coordExtendRow C sC i + coordExtendRow D sD i ≤ v i
    rw [hvsplit]
    change coordExtendRow C sC i + coordExtendRow D sD i ≤
      coordExtendRow C vC i + coordExtendRow D vD i
    exact add_le_add hleft hright
  have hmass :
      RowMass s = RowMass sC + RowMass sD := by
    change RowMass (coordExtendRow C sC + coordExtendRow D sD) =
      RowMass sC + RowMass sD
    rw [component_mass_add, component_extend_mass C sC,
      component_extend_mass D sD]
  have hbound : rowLive M v ≤ RowMass v - RowMass s :=
    component_live_le_of_stable M v hv s hs hle
  calc
    rowLive M v ≤ RowMass v - RowMass s := hbound
    _ = (RowMass vC - RowMass sC) +
        (RowMass vD - RowMass sD) := by
      rw [coordRowMass_split C v, hmass]
      ring
    _ = rowLive A vC + rowLive B vD := by
      rw [component_live_mass_sub_max A vC hvC,
        component_live_mass_sub_max B vD hvD]

/-- Superfairness bounds the sum of the outgoing masses of any
single coordinate, across the entire alphabet. -/
private theorem component_superfair_basis_row {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hsf : SuperfairRows M)
    (i : Fin m) :
    (∑ a : Fin q, ∑ j : Fin m, M a i j) ≤ (q : ℝ) := by
  classical
  let e : Fin m → ℝ := fun j => if j = i then 1 else 0
  have he : NonnegRow e := by
    intro j
    dsimp [e]
    split_ifs <;> norm_num
  have heMass : RowMass e = 1 := by
    simp [RowMass, e]
  have heProd (a : Fin q) :
      RowMass (Matrix.vecMul e (M a)) =
        ∑ j : Fin m, M a i j := by
    change (∑ j : Fin m, ∑ t : Fin m, e t * M a t j) =
      ∑ j : Fin m, M a i j
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∑ t : Fin m, e t * M a t j) =
          ∑ t : Fin m, if t = i then M a t j else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = i <;> simp [e, ht]
      _ = M a i j := by simp
  have h := hsf e he
  simp_rw [heProd] at h
  rw [heMass, mul_one] at h
  exact h

/-- Positive leakage from a source block creates one strictly
subfair coordinate in the restricted family.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, leaking source. -/
theorem coordLeak_deficient_row {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (C : Finset (Fin m))
    (hleak : coordLeaks M C) :
    ∃ i : Fin C.card,
      (∑ a : Fin q, ∑ j : Fin C.card,
        coordRestrictFamily M C a i j) < (q : ℝ) := by
  classical
  obtain ⟨a, i, j, hi, hj, hpositive⟩ := hleak
  let D := coordComplement C
  have hjD : j ∈ D := by
    simp [D, coordComplement, hj]
  let ir : Fin C.card := (C.orderIsoOfFin rfl).symm ⟨i, hi⟩
  let jr : Fin D.card := (D.orderIsoOfFin rfl).symm ⟨j, hjD⟩
  have hiEq : coordIndex C ir = i := by
    change ((C.orderIsoOfFin rfl)
      ((C.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i
    rw [OrderIso.apply_symm_apply]
  have hjEq : coordIndex D jr = j := by
    change ((D.orderIsoOfFin rfl)
      ((D.orderIsoOfFin rfl).symm ⟨j, hjD⟩)).1 = j
    rw [OrderIso.apply_symm_apply]
  have hDterm :
      0 < ∑ t : Fin D.card, M a i (coordIndex D t) := by
    have hpos : 0 < M a i (coordIndex D jr) := by
      rw [hjEq]
      exact hpositive
    have hle : M a i (coordIndex D jr) ≤
        ∑ t : Fin D.card, M a i (coordIndex D t) :=
      Finset.single_le_sum
        (fun t _ => hM a i (coordIndex D t))
        (Finset.mem_univ jr)
    exact lt_of_lt_of_le hpos hle
  have hDsum :
      0 < ∑ b : Fin q, ∑ t : Fin D.card,
        M b i (coordIndex D t) := by
    have hle : (∑ t : Fin D.card, M a i (coordIndex D t)) ≤
        ∑ b : Fin q, ∑ t : Fin D.card,
          M b i (coordIndex D t) :=
      Finset.single_le_sum
        (fun b _ => Finset.sum_nonneg
          (fun t _ => hM b i (coordIndex D t)))
        (Finset.mem_univ a)
    exact lt_of_lt_of_le hDterm hle
  have hsplit (b : Fin q) :
      (∑ j : Fin m, M b i j) =
        (∑ j : Fin C.card, M b i (coordIndex C j)) +
          (∑ j : Fin D.card, M b i (coordIndex D j)) := by
    have h := coordRowMass_split C (fun j => M b i j)
    change (∑ j : Fin m, M b i j) =
      (∑ j : Fin C.card, M b i (coordIndex C j)) +
        (∑ j : Fin D.card, M b i (coordIndex D j)) at h
    exact h
  have htotal :
      (∑ b : Fin q, ∑ j : Fin C.card, M b i (coordIndex C j)) +
        (∑ b : Fin q, ∑ j : Fin D.card, M b i (coordIndex D j)) ≤
        (q : ℝ) := by
    calc
      _ = ∑ b : Fin q, ∑ j : Fin m, M b i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl
          (fun b _ => (hsplit b).symm)
      _ ≤ (q : ℝ) := component_superfair_basis_row M hsf i
  refine ⟨ir, ?_⟩
  change (∑ b : Fin q, ∑ j : Fin C.card,
      M b (coordIndex C ir) (coordIndex C j)) < (q : ℝ)
  rw [hiEq]
  linarith

/-- Expand the mass of a row after one letter by its source
coordinates; this is finite linearity, not a probabilistic lemma. -/
private theorem component_mass_letter_expand {q m : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (a : Fin q) :
    RowMass (Matrix.vecMul v (A a)) =
      ∑ i : Fin m, v i * (∑ j : Fin m, A a i j) := by
  change (∑ j : Fin m, ∑ i : Fin m, v i * A a i j) =
    ∑ i : Fin m, v i * (∑ j : Fin m, A a i j)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- Regroup expected row mass by its original coordinate. -/
private theorem component_mass_all_letters {q m : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    (∑ a : Fin q, RowMass (Matrix.vecMul v (A a))) =
      ∑ i : Fin m, v i *
        (∑ a : Fin q, ∑ j : Fin m, A a i j) := by
  simp_rw [component_mass_letter_expand A v]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- A positive coordinate in a strictly deficient row makes
the expected mass after one letter strictly smaller. -/
private theorem component_strict_deficit {q m : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hsf : SuperfairRows A)
    (i : Fin m)
    (hdef : (∑ a : Fin q, ∑ j : Fin m, A a i j) < (q : ℝ))
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (hvi : 0 < v i) :
    (∑ a : Fin q, RowMass (Matrix.vecMul v (A a))) <
      (q : ℝ) * RowMass v := by
  have hbound :
      (∑ j : Fin m, v j *
        (∑ a : Fin q, ∑ k : Fin m, A a j k)) <
      (∑ j : Fin m, v j * (q : ℝ)) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left
        (component_superfair_basis_row A hsf j) (hv j)
    · exact ⟨i, Finset.mem_univ i,
        mul_lt_mul_of_pos_left hdef hvi⟩
  calc
    (∑ a : Fin q, RowMass (Matrix.vecMul v (A a))) =
        ∑ j : Fin m, v j *
          (∑ a : Fin q, ∑ k : Fin m, A a j k) :=
      component_mass_all_letters A v
    _ < ∑ j : Fin m, v j * (q : ℝ) := hbound
    _ = (∑ j : Fin m, v j) * (q : ℝ) := by
      rw [Finset.sum_mul]
    _ = (q : ℝ) * RowMass v := by
      rw [RowMass]
      ring

/-- The stable-row condition is available for any list word,
using the compiled List-to-Fin word-matrix bridge. -/
private theorem component_stable_list_mass {q m : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : StableRow A s)
    (w : List (Fin q)) :
    RowMass (Matrix.vecMul s (wordMatrixList A w)) = RowMass s := by
  rw [← coordWordMatrix_of_list A w]
  exact hs.2 w.length w.get

/-- Reading one more letter after a stable prefix preserves
the prefix capital, including a prefix whose mass is zero. -/
private theorem component_stable_list_letter_mass {q m : ℕ}
    (A : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : StableRow A s)
    (w : List (Fin q)) (a : Fin q) :
    RowMass
      (Matrix.vecMul (Matrix.vecMul s (wordMatrixList A w)) (A a)) =
        RowMass (Matrix.vecMul s (wordMatrixList A w)) := by
  have hwa := component_stable_list_mass A s hs (w ++ [a])
  have hw := component_stable_list_mass A s hs w
  have hprod :
      wordMatrixList A (w ++ [a]) =
        wordMatrixList A w * A a := by
    simp [wordMatrixList, List.map_append, List.prod_append]
  rw [hprod, ← Matrix.vecMul_vecMul] at hwa
  exact hwa.trans hw.symm

/-- A leaking, strongly connected source component has no nonzero
stable nonnegative row. The proof uses strict row deficiency and
positive-word reachability, not the Case 1/Case 0 classification.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, source decay. -/
theorem coordLeak_restricted_stable_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hleak : coordLeaks M C) :
    ∀ s : Fin C.card → ℝ,
      StableRow (coordRestrictFamily M C) s → s = 0 := by
  let A := coordRestrictFamily M C
  have hAn : ∀ a i j, 0 ≤ A a i j :=
    coordRestrictFamily_nonneg M hM C
  have hAsf : SuperfairRows A :=
    coordRestrictFamily_superfair M hM hsf C
  obtain ⟨i, hdef⟩ := coordLeak_deficient_row M hM hsf C hleak
  have hstar : StarCondition A :=
    coordSource_restricted_star M hM C hC
  intro s hs
  by_contra hne
  have hspos : ∃ j : Fin C.card, 0 < s j := by
    by_contra h
    have hnonpos : ∀ j, s j ≤ 0 := by
      intro j
      apply le_of_not_gt
      intro hp
      exact h ⟨j, hp⟩
    have hz : s = 0 := by
      funext j
      exact le_antisymm (hnonpos j) (hs.1 j)
    exact hne hz
  obtain ⟨j, hj⟩ := hspos
  obtain ⟨w, hw⟩ := hstar j i
  let W := wordMatrixList A w
  let u : Fin C.card → ℝ := Matrix.vecMul s W
  have hW : ∀ j k, 0 ≤ W j k := by
    have hf := wordMatrix_nonneg A hAn w.get
    simpa only [coordWordMatrix_of_list] using hf
  have hu : NonnegRow u := by
    intro k
    change 0 ≤ ∑ j : Fin C.card, s j * W j k
    exact Finset.sum_nonneg
      (fun j _ => mul_nonneg (hs.1 j) (hW j k))
  have hui : 0 < u i := by
    have hterm : 0 < s j * W j i := mul_pos hj hw
    have hle : s j * W j i ≤
        ∑ t : Fin C.card, s t * W t i :=
      Finset.single_le_sum
        (fun t _ => mul_nonneg (hs.1 t) (hW t i))
        (Finset.mem_univ j)
    change 0 < ∑ t : Fin C.card, s t * W t i
    exact lt_of_lt_of_le hterm hle
  have hstrict :
      (∑ a : Fin q, RowMass (Matrix.vecMul u (A a))) <
        (q : ℝ) * RowMass u :=
    component_strict_deficit A hAsf i hdef u hu hui
  have hequal :
      (∑ a : Fin q, RowMass (Matrix.vecMul u (A a))) =
        (q : ℝ) * RowMass u := by
    have hletter (a : Fin q) :
        RowMass (Matrix.vecMul u (A a)) = RowMass u :=
      component_stable_list_letter_mass A s hs w a
    simp_rw [hletter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  linarith

/-- With a zero stable cone, all nonnegative restricted capital
is live. This includes a source whose restricted family is null.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, leaking source. -/
theorem coordLeak_restricted_live_eq_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hleak : coordLeaks M C)
    (v : Fin C.card → ℝ) (hv : NonnegRow v) :
    rowLive (coordRestrictFamily M C) v = RowMass v := by
  let A := coordRestrictFamily M C
  have hzero : maxStableSubvector A v hv = 0 :=
    coordLeak_restricted_stable_zero M hM hsf C hC hleak
      (maxStableSubvector A v hv)
      ((stableMax_exists A v hv).choose_spec).1
  calc
    rowLive A v =
        RowMass v - RowMass (maxStableSubvector A v hv) :=
      component_live_mass_sub_max A v hv
    _ = RowMass v := by
      rw [hzero]
      simp [RowMass]

/-- The compiled strongly connected theorem provides a fixed
positive live-contraction rate whenever the star condition holds.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 33. -/
theorem coordStar_hasLiveRate {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (hstar : StarCondition M) :
    ComponentHasLiveRate M := by
  exact stronglyConnected_liveContraction hq M hM hsf hstar

/-- A leaking source has a uniform exponential bound in *initial
mass*, not a scale-free bound. It follows from strongly connected
Live contraction because the restricted stable cone is zero.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, equation (11). -/
theorem coordLeak_source_hasMassRate {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hleak : coordLeaks M C) :
    ComponentHasMassRate (coordRestrictFamily M C) := by
  let A := coordRestrictFamily M C
  have hAn : ∀ a i j, 0 ≤ A a i j :=
    coordRestrictFamily_nonneg M hM C
  have hAsf : SuperfairRows A :=
    coordRestrictFamily_superfair M hM hsf C
  have hAstar : StarCondition A :=
    coordSource_restricted_star M hM C hC
  obtain ⟨β, hβ, hprob⟩ :=
    coordStar_hasLiveRate hq A hAn hAsf hAstar
  refine ⟨β, hβ, ?_⟩
  intro η hη
  obtain ⟨N₀, hN⟩ := hprob η hη
  refine ⟨N₀, ?_⟩
  intro N hN₀
  apply (hN N hN₀).trans
  apply wordProb_mono hq
  intro z hz
  change ∀ v : Fin C.card → ℝ, NonnegRow v →
    RowMass (Matrix.vecMul v (wordMatrix A z)) ≤
      Real.exp (-β * (N : ℝ)) * RowMass v
  intro v hv
  have hW : ∀ i j, 0 ≤ wordMatrix A z i j :=
    wordMatrix_nonneg A hAn z
  have hvW : NonnegRow (Matrix.vecMul v (wordMatrix A z)) := by
    intro j
    change 0 ≤ ∑ i : Fin C.card, v i * wordMatrix A z i j
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hv i) (hW i j))
  have hIn :=
    coordLeak_restricted_live_eq_mass M hM hsf C hC hleak v hv
  have hOut :=
    coordLeak_restricted_live_eq_mass M hM hsf C hC hleak
      (Matrix.vecMul v (wordMatrix A z)) hvW
  calc
    RowMass (Matrix.vecMul v (wordMatrix A z)) =
        rowLive A (Matrix.vecMul v (wordMatrix A z)) := hOut.symm
    _ ≤ Real.exp (-β * (N : ℝ)) * rowLive A v := hz v hv
    _ = Real.exp (-β * (N : ℝ)) * RowMass v := by
      rw [hIn]

end Agafonov

#print axioms Agafonov.coordRowLive_le_mass
#print axioms Agafonov.coordStable_extend_complement
#print axioms Agafonov.coordStable_extend_source_nonleak
#print axioms Agafonov.coordLive_complement_le
#print axioms Agafonov.coordLive_blockDiagonal_le
#print axioms Agafonov.coordLeak_deficient_row
#print axioms Agafonov.coordLeak_restricted_stable_zero
#print axioms Agafonov.coordLeak_restricted_live_eq_mass
#print axioms Agafonov.coordStar_hasLiveRate
#print axioms Agafonov.coordLeak_source_hasMassRate
