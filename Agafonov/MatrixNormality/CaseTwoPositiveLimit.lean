import Agafonov.MatrixNormality.CaseTwoLiveDecay
import Agafonov.MatrixNormality.NormalMatrixConvergence
import Agafonov.MatrixNormality.SupportAutomaton
import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.Normality
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Positive limiting mass in the zero-risk case

This file proves the positive-limit conclusion of Proposition 30 in
Bienvenu–Cifuentes–Gimbert, *Characterizing normality via automata and
random matrix products*, Case 2. The exponential convergence theorem gives
a nonnegative limit. The missing positivity step is supplied by finding
a positive-mass stable subrow below a finite prefix of every non-extinct
trajectory.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

private theorem caseTwo_vecMul_nonneg {m : ℕ}
    (u : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (hu : NonnegRow u) (hW : ∀ i j, 0 ≤ W i j) :
    NonnegRow (Matrix.vecMul u W) := by
  intro j
  change 0 ≤ ∑ i : Fin m, u i * W i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu i) (hW i j))

private theorem caseTwo_basis_row_vecMul {m : ℕ}
    (i : Fin m) (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.vecMul (Pi.single i (1 : ℝ)) W = W i := by
  classical
  funext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private theorem caseTwo_basis_row_nonneg {m : ℕ} (i : Fin m) :
    NonnegRow (Pi.single i (1 : ℝ)) := by
  intro j
  by_cases h : i = j
  · subst h
    simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h']

private theorem caseTwo_rowSupport_empty_eq_zero {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u)
    (h : rowSupport u = ∅) :
    u = 0 := by
  classical
  funext i
  have hnot : ¬ 0 < u i := by
    intro hi
    have hmem : i ∈ rowSupport u := by
      simp [rowSupport, hi]
    simp [h] at hmem
  exact le_antisymm (le_of_not_gt hnot) (hu i)

private theorem caseTwo_basis_trajectory_zero_persist {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (X : ℕ → Fin q) (i : Fin m)
    {n₀ n : ℕ} (hn : n₀ ≤ n)
    (hz : Matrix.vecMul (Pi.single i (1 : ℝ))
      (wordMatrixList M (prefixList X n₀)) = 0) :
    Matrix.vecMul (Pi.single i (1 : ℝ))
      (wordMatrixList M (prefixList X n)) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add, wordMatrixList_append,
    ← Matrix.vecMul_vecMul, hz]
  simp

/-- If a nonnegative row never becomes extinct, one of its initially
positive coordinate rows survives every finite prefix. This is the
finite-coordinate reduction used in Proposition 30, Case 2. -/
theorem caseTwo_surviving_basis_trajectory {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (X : ℕ → Fin q)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (hnotEventuallyZero :
      ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Matrix.vecMul v (wordMatrixList M (prefixList X n)) =
          (0 : Fin m → ℝ)) :
    ∃ i : Fin m, 0 < v i ∧
      ∀ n : ℕ,
        Matrix.vecMul (Pi.single i (1 : ℝ))
          (wordMatrixList M (prefixList X n)) ≠ 0 := by
  classical
  by_contra hExists
  have hzeroEach (i : Fin m) (hi : 0 < v i) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Matrix.vecMul (Pi.single i (1 : ℝ))
          (wordMatrixList M (prefixList X n)) = 0 := by
    by_cases hz : ∃ n : ℕ,
        Matrix.vecMul (Pi.single i (1 : ℝ))
          (wordMatrixList M (prefixList X n)) = 0
    · obtain ⟨n₀, hn₀⟩ := hz
      exact ⟨n₀, fun n hn =>
        caseTwo_basis_trajectory_zero_persist M X i hn hn₀⟩
    · have hsurv : ∀ n : ℕ,
          Matrix.vecMul (Pi.single i (1 : ℝ))
            (wordMatrixList M (prefixList X n)) ≠ 0 := by
        intro n hn
        exact hz ⟨n, hn⟩
      exact (hExists ⟨i, hi, hsurv⟩).elim
  let cutoff : Fin m → ℕ := fun i =>
    if hi : 0 < v i then Classical.choose (hzeroEach i hi) else 0
  have hcutoff (i : Fin m) (hi : 0 < v i) (n : ℕ)
      (hn : cutoff i ≤ n) :
      Matrix.vecMul (Pi.single i (1 : ℝ))
        (wordMatrixList M (prefixList X n)) = 0 := by
    have h := Classical.choose_spec (hzeroEach i hi)
    exact h n (by simpa [cutoff, hi] using hn)
  let N : ℕ := ∑ i : Fin m, cutoff i
  have hNi (i : Fin m) : cutoff i ≤ N := by
    dsimp [N]
    exact Finset.single_le_sum
      (fun j _ => Nat.zero_le (cutoff j)) (Finset.mem_univ i)
  have hzeroAll (n : ℕ) (hn : N ≤ n) :
      Matrix.vecMul v (wordMatrixList M (prefixList X n)) = 0 := by
    funext j
    change
      (∑ k : Fin m, v k * wordMatrixList M (prefixList X n) k j) = 0
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hkpos : 0 < v k
    · have hzeroBasis := hcutoff k hkpos n (le_trans (hNi k) hn)
      have hrowEq :=
        caseTwo_basis_row_vecMul k (wordMatrixList M (prefixList X n))
      rw [hrowEq] at hzeroBasis
      have hcoord := congrFun hzeroBasis j
      simp [hcoord]
    · have hvzero : v k = 0 :=
        le_antisymm (le_of_not_gt hkpos) (hv k)
      simp [hvzero]
  exact hnotEventuallyZero ⟨N, hzeroAll⟩

/-- A surviving basis trajectory meets a common synchronizing word
at a nonempty closed support state. The occurrence is supplied by
normality, and the support identity is the support-automaton lemma
used in Proposition 30, Case 2. -/
theorem caseTwo_synchronizer_occurrence {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (X : ℕ → Fin q) (hX : IsNormal X)
    (i : Fin m)
    (hsurv : ∀ n : ℕ,
      Matrix.vecMul (Pi.single i (1 : ℝ))
        (wordMatrixList M (prefixList X n)) ≠ 0) :
    ∃ t : ℕ, ∃ E : Finset (Fin m),
      (supportSelector M).Reaches {i} E ∧
      (supportSelector M).ClosedState E ∧
      E ≠ ∅ ∧
      HasPosSupport E
        (Matrix.vecMul (Pi.single i (1 : ℝ))
          (wordMatrixList M (prefixList X t))) := by
  classical
  obtain ⟨u, hu⟩ := (supportSelector M).exists_closed_word_of_finite
  obtain ⟨k, hk⟩ := hX.block_occurs u
  let t : ℕ := k + u.length
  let r : Fin m → ℝ :=
    Matrix.vecMul (Pi.single i (1 : ℝ))
      (wordMatrixList M (prefixList X t))
  let E : Finset (Fin m) := rowSupport r
  have hprefix : prefixList X t = prefixList X k ++ u := by
    dsimp [t]
    rw [prefix_add, hk]
  have hsplit :
      (supportSelector M).run {i} (prefixList X t) =
        (supportSelector M).run
          ((supportSelector M).run {i} (prefixList X k)) u := by
    rw [hprefix, Selector.run_append]
  have hrun : (supportSelector M).run {i} (prefixList X t) = E := by
    have h := supportSelector_run_rowSupport M hM
      (Pi.single i (1 : ℝ)) (caseTwo_basis_row_nonneg i)
      (prefixList X t)
    have hsupp : rowSupport (Pi.single i (1 : ℝ)) = {i} := by
      classical
      ext j
      by_cases hji : j = i
      · subst hji
        simp [rowSupport]
      · simp [rowSupport, hji]
    rw [hsupp] at h
    simpa [E, r] using h
  have hclosed : (supportSelector M).ClosedState E := by
    rw [← hrun, hsplit]
    exact hu _
  have hWnonneg :
      ∀ a b, 0 ≤ wordMatrixList M (prefixList X t) a b :=
    wordMatrixList_nonneg M hM (prefixList X t)
  have hrnonneg : NonnegRow r := by
    exact caseTwo_vecMul_nonneg
      (Pi.single i (1 : ℝ)) (wordMatrixList M (prefixList X t))
      (caseTwo_basis_row_nonneg i) hWnonneg
  have hrSupport : HasPosSupport E r := by
    constructor
    · intro j hj
      have hmem : j ∈ rowSupport r := by simpa [E] using hj
      exact (Finset.mem_filter.mp hmem).2
    · intro j hj
      have hnot : j ∉ rowSupport r := by simpa [E] using hj
      have hnotpos : ¬ 0 < r j := by
        intro hpos
        apply hnot
        simp [rowSupport, hpos]
      exact le_antisymm (le_of_not_gt hnotpos) (hrnonneg j)
  have hne : E ≠ ∅ := by
    intro hE
    have hz : r = 0 :=
      caseTwo_rowSupport_empty_eq_zero r hrnonneg (by simpa [E] using hE)
    exact hsurv t hz
  exact ⟨t, E, ⟨prefixList X t, hrun⟩, hclosed, hne, hrSupport⟩

/-- In a closed support state, a path to F can be reversed:
every state reachable from a closed state can return to it.
This is the ClosedState property used in Proposition 30, Case 2. -/
theorem caseTwo_reverse_support_path {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    {E F : Finset (Fin m)}
    (hclosed : (supportSelector M).ClosedState E)
    (hEF : (supportSelector M).Reaches E F) :
    (supportSelector M).Reaches F E :=
  hclosed F hEF

/-- Transport the normalized Case-2 reference row along a support
path. Its support becomes the endpoint support, while the zero-risk
immortal-cone theorem preserves stability and unit mass. This is
the reference-row step in Proposition 30, Case 2. -/
theorem caseTwo_transport_stable_reference_row {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F E : Finset (Fin m))
    (x : Fin m → ℝ)
    (hxSupport : HasPosSupport F x)
    (hxUnit : RowMass x = 1)
    (hRisk : ∀ z : List (Fin q),
      0 < RowMass (Matrix.vecMul x (wordMatrixList M z)) →
        wordRisk M
          ((RowMass (Matrix.vecMul x (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul x (wordMatrixList M z)) = 0)
    (p : List (Fin q))
    (hp : (supportSelector M).run F p = E) :
    HasPosSupport E (Matrix.vecMul x (wordMatrixList M p)) ∧
      StableRow M (Matrix.vecMul x (wordMatrixList M p)) ∧
      RowMass (Matrix.vecMul x (wordMatrixList M p)) = 1 := by
  classical
  obtain ⟨_, hmass, hdesc⟩ :=
    caseTwo_riskZero_immortal hq M hM hsf F x hxSupport hxUnit hRisk
  have hxRowSupport : rowSupport x = F := by
    ext i
    simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpos
      by_contra hnot
      exact (ne_of_gt hpos) (hxSupport.2 i hnot)
    · exact hxSupport.1 i
  have hxNonneg : NonnegRow x := by
    intro i
    by_cases hi : i ∈ F
    · exact (hxSupport.1 i hi).le
    · simp [hxSupport.2 i hi]
  let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M p)
  have hrunSupport : (supportSelector M).run F p = rowSupport y := by
    rw [← hxRowSupport]
    simpa [y] using
      supportSelector_run_rowSupport M hM x hxNonneg p
  have hrowSupport : rowSupport y = E := hrunSupport.symm.trans hp
  have hyStable : StableRow M y := by
    simpa [y] using (hdesc p).1
  have hyUnit : RowMass y = 1 := by
    simpa [y] using hmass p
  have hySupport : HasPosSupport E y := by
    constructor
    · intro i hi
      have hmem : i ∈ rowSupport y := by rw [hrowSupport]; exact hi
      exact (Finset.mem_filter.mp hmem).2
    · intro i hi
      have hnot : i ∉ rowSupport y := by rw [hrowSupport]; exact hi
      have hnotpos : ¬ 0 < y i := by
        intro hpos
        apply hnot
        simp [rowSupport, hpos]
      exact le_antisymm (le_of_not_gt hnotpos) (hyStable.1 i)
  exact ⟨hySupport, hyStable, hyUnit⟩

/-- On a common finite nonempty support, a positive scalar multiple
of one positive row lies below another. The scalar is the minimum
of the finitely many coordinate ratios, as used in Proposition 30. -/
theorem caseTwo_positive_scaling_below_basis_trajectory {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (r y : Fin m → ℝ)
    (hr : HasPosSupport E r) (hy : HasPosSupport E y) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : Fin m, c * y j ≤ r j := by
  classical
  let ratio : Fin m → ℝ := fun j => r j / y j
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image E ratio hE
  refine ⟨ratio i, div_pos (hr.1 i hi) (hy.1 i hi), ?_⟩
  intro j
  by_cases hj : j ∈ E
  · exact (le_div_iff₀ (hy.1 j hj)).mp (hmin j hj)
  · simp [ratio, hr.2 j hj, hy.2 j hj]

private theorem caseTwo_basis_subrow_le {m : ℕ}
    (i : Fin m) (v : Fin m → ℝ) (hv : NonnegRow v)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    ∀ j : Fin m,
      v i * (Matrix.vecMul (Pi.single i (1 : ℝ)) W) j ≤
        Matrix.vecMul v W j := by
  intro j
  rw [caseTwo_basis_row_vecMul]
  change v i * W i j ≤ ∑ k : Fin m, v k * W k j
  exact Finset.single_le_sum
    (fun k _ => mul_nonneg (hv k) (hW k j))
    (Finset.mem_univ i)

/-- A surviving trajectory contains a positive-mass stable subrow
at a finite prefix. The support return property and the Case-2
immortal reference row supply the common support; a finite minimum
of coordinate ratios supplies the positive scaling. This is the
missing subrow assertion in Proposition 30, Case 2. -/
theorem caseTwo_stable_subrow_of_nonextinct
    {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ →
      (supportSelector M).Reaches E F)
    (x : Fin m → ℝ)
    (hxSupport : HasPosSupport F x)
    (hxUnit : RowMass x = 1)
    (hRisk : ∀ z : List (Fin q),
      0 < RowMass (Matrix.vecMul x (wordMatrixList M z)) →
        wordRisk M
          ((RowMass (Matrix.vecMul x (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul x (wordMatrixList M z)) = 0)
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (hnotEventuallyZero :
      ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Matrix.vecMul v (wordMatrixList M (prefixList X n)) =
          (0 : Fin m → ℝ)) :
    ∃ t : ℕ, ∃ s : Fin m → ℝ,
      StableRow M s ∧
      0 < RowMass s ∧
      ∀ j : Fin m, s j ≤
        Matrix.vecMul v (wordMatrixList M (prefixList X t)) j := by
  obtain ⟨i, hvi, hsurv⟩ :=
    caseTwo_surviving_basis_trajectory M X v hv hnotEventuallyZero
  obtain ⟨t, E, hreach, hclosed, hEne, hrSupport⟩ :=
    caseTwo_synchronizer_occurrence M hM X hX i hsurv
  have hEF := hreturn i E hreach hclosed hEne
  have hFE := caseTwo_reverse_support_path M hclosed hEF
  obtain ⟨p, hp⟩ := hFE
  let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M p)
  have htransport :=
    caseTwo_transport_stable_reference_row hq M hM hsf F E x
      hxSupport hxUnit hRisk p hp
  have hySupport : HasPosSupport E y := by
    simpa [y] using htransport.1
  have hyStable : StableRow M y := by
    simpa [y] using htransport.2.1
  have hyUnit : RowMass y = 1 := by
    simpa [y] using htransport.2.2
  let W : Matrix (Fin m) (Fin m) ℝ :=
    wordMatrixList M (prefixList X t)
  let r : Fin m → ℝ := Matrix.vecMul (Pi.single i (1 : ℝ)) W
  have hrSupport' : HasPosSupport E r := by
    simpa [r, W] using hrSupport
  obtain ⟨c, hcpos, hcdom⟩ :=
    caseTwo_positive_scaling_below_basis_trajectory E
      (Finset.nonempty_iff_ne_empty.mpr hEne) r y hrSupport' hySupport
  have hWnonneg : ∀ i j, 0 ≤ W i j := by
    exact wordMatrixList_nonneg M hM (prefixList X t)
  have hbaseDom : ∀ j : Fin m,
      v i * r j ≤ Matrix.vecMul v W j := by
    simpa [r, W] using caseTwo_basis_subrow_le i v hv W hWnonneg
  let s : Fin m → ℝ := (v i * c) • y
  have hsStable : StableRow M s :=
    stableRow_smul M (v i * c) (mul_nonneg hvi.le hcpos.le) y hyStable
  have hmassS : RowMass s = v i * c := by
    calc
      RowMass s = (v i * c) * RowMass y := by
        simp only [s, RowMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = v i * c := by rw [hyUnit]; ring
  have hsMass : 0 < RowMass s := by
    rw [hmassS]
    exact mul_pos hvi hcpos
  have hsDom : ∀ j : Fin m, s j ≤
      Matrix.vecMul v (wordMatrixList M (prefixList X t)) j := by
    intro j
    change (v i * c) * y j ≤ Matrix.vecMul v W j
    calc
      (v i * c) * y j = v i * (c * y j) := by ring
      _ ≤ v i * r j := mul_le_mul_of_nonneg_left (hcdom j) hvi.le
      _ ≤ Matrix.vecMul v W j := hbaseDom j
  exact ⟨t, s, hsStable, hsMass, hsDom⟩

private theorem caseTwo_stable_subrow_lower_bound {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (X : ℕ → Fin q)
    (v : Fin m → ℝ)
    (t : ℕ) (s : Fin m → ℝ)
    (hs : StableRow M s)
    (hdom : ∀ j : Fin m,
      s j ≤ Matrix.vecMul v (wordMatrixList M (prefixList X t)) j) :
    ∀ n : ℕ, t ≤ n →
      RowMass s ≤
        RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  let W : Matrix (Fin m) (Fin m) ℝ :=
    wordMatrixList M (prefixList (fun j => X (t + j)) d)
  have hWnonneg : ∀ i j, 0 ≤ W i j := by
    exact wordMatrixList_nonneg M hM
      (prefixList (fun j => X (t + j)) d)
  have hdomTail (j : Fin m) :
      Matrix.vecMul s W j ≤
        Matrix.vecMul
          (Matrix.vecMul v (wordMatrixList M (prefixList X t))) W j := by
    change
      (∑ i : Fin m, s i * W i j) ≤
        ∑ i : Fin m,
          (Matrix.vecMul v (wordMatrixList M (prefixList X t))) i * W i j
    exact Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_right (hdom i) (hWnonneg i j))
  have hmassTail :
      RowMass (Matrix.vecMul s W) ≤
        RowMass
          (Matrix.vecMul
            (Matrix.vecMul v (wordMatrixList M (prefixList X t))) W) := by
    change
      (∑ j : Fin m, Matrix.vecMul s W j) ≤
        ∑ j : Fin m,
          Matrix.vecMul
            (Matrix.vecMul v (wordMatrixList M (prefixList X t))) W j
    exact Finset.sum_le_sum (fun j _ => hdomTail j)
  have hstableTail : RowMass (Matrix.vecMul s W) = RowMass s := by
    have h := hs.2 d (fun j : Fin d => X (t + j))
    simpa [W, prefixList, wordMatrix_eq_wordMatrixList] using h
  have hmat :
      wordMatrixList M (prefixList X (t + d)) =
        wordMatrixList M (prefixList X t) * W := by
    change
      wordMatrixList M (prefixList X (t + d)) =
        wordMatrixList M (prefixList X t) *
          wordMatrixList M (prefixList (fun j => X (t + j)) d)
    rw [prefix_add, wordMatrixList_append]
  have hprod :
      Matrix.vecMul v (wordMatrixList M (prefixList X (t + d))) =
        Matrix.vecMul
          (Matrix.vecMul v (wordMatrixList M (prefixList X t))) W := by
    rw [hmat, ← Matrix.vecMul_vecMul]
  calc
    RowMass s = RowMass (Matrix.vecMul s W) := hstableTail.symm
    _ ≤ RowMass
        (Matrix.vecMul
          (Matrix.vecMul v (wordMatrixList M (prefixList X t))) W) :=
      hmassTail
    _ = RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X (t + d)))) := by
      rw [← hprod]

/-- The Case-2 trajectory has a strictly positive limiting mass.
Theorem 7 gives exponential convergence to a nonnegative limit;
the stable subrow from Proposition 30 supplies a uniform positive
lower bound after its finite prefix, forcing that limit to be positive. -/
theorem caseTwo_positive_limit_of_nonextinct
    {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ →
      (supportSelector M).Reaches E F)
    (x : Fin m → ℝ)
    (hxSupport : HasPosSupport F x)
    (hxUnit : RowMass x = 1)
    (hRisk : ∀ z : List (Fin q),
      0 < RowMass (Matrix.vecMul x (wordMatrixList M z)) →
        wordRisk M
          ((RowMass (Matrix.vecMul x (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul x (wordMatrixList M z)) = 0)
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (hnotEventuallyZero :
      ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Matrix.vecMul v (wordMatrixList M (prefixList X n)) =
          (0 : Fin m → ℝ)) :
    ∃ ℓ C β : ℝ,
      0 < ℓ ∧ 0 ≤ C ∧ 0 < β ∧
      Tendsto
        (fun n : ℕ =>
          RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))))
        atTop (𝓝 ℓ) ∧
      ∀ n : ℕ,
        |RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) - ℓ| ≤
          C * Real.exp (-β * (n : ℝ)) := by
  obtain ⟨t, s, hsStable, hsMass, hsDom⟩ :=
    caseTwo_stable_subrow_of_nonextinct hq M hM hsf F hreturn x
      hxSupport hxUnit hRisk X hX v hv hnotEventuallyZero
  obtain ⟨β, hβ, hconvergence⟩ :=
    normalMatrix_mass_exponential_convergence hq M hM hsf
  obtain ⟨ℓ, C, _, hC, hT, herr⟩ := hconvergence X hX v hv
  have htail :=
    caseTwo_stable_subrow_lower_bound M hM X v t s hsStable hsDom
  have heventually : ∀ᶠ n : ℕ in atTop,
      RowMass s ≤
        RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) :=
    Filter.eventually_atTop.2 ⟨t, htail⟩
  have hlimitLower : RowMass s ≤ ℓ := ge_of_tendsto hT heventually
  exact ⟨ℓ, C, β, lt_of_lt_of_le hsMass hlimitLower, hC, hβ, hT, herr⟩

end Agafonov

#print axioms Agafonov.caseTwo_surviving_basis_trajectory
#print axioms Agafonov.caseTwo_synchronizer_occurrence
#print axioms Agafonov.caseTwo_reverse_support_path
#print axioms Agafonov.caseTwo_transport_stable_reference_row
#print axioms Agafonov.caseTwo_positive_scaling_below_basis_trajectory
#print axioms Agafonov.caseTwo_stable_subrow_of_nonextinct
#print axioms Agafonov.caseTwo_positive_limit_of_nonextinct
