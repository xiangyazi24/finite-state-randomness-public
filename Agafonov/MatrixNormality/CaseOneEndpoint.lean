import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.StableCapitalGeometry
import Agafonov.MatrixNormality.UniformWordConcentration
import Agafonov.NivenEquivalence
import Agafonov.MatrixNormality.StableCapitalGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Case One: deterministic endpoint
Bienvenu–Cifuentes–Gimbert, Proposition 29 and Claim 4.
The unrestricted basis-event statement in the task is false when
the alphabet and the row dimension are both zero and the word length
is positive. Its valid positive-alphabet repair is proved below.
-/
namespace Agafonov
open Filter Topology
open scoped BigOperators Classical
private theorem caseOne_matrix_mass {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    (∑ j : Fin m, Matrix.vecMul v W j) =
      ∑ i : Fin m, v i * ∑ j : Fin m, W i j := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
private theorem caseOne_basis_controls_row {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (h : ∀ i : Fin m, (∑ j : Fin m, W i j) ≤ c)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ j : Fin m, Matrix.vecMul v W j) ≤ c * ∑ i : Fin m, v i := by
  rw [caseOne_matrix_mass]
  calc
    (∑ i : Fin m, v i * ∑ j : Fin m, W i j) ≤
        ∑ i : Fin m, v i * c := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (h i) (hv i)
    _ = c * ∑ i : Fin m, v i := by
      rw [← Finset.sum_mul]
      ring
/-- Claim 4 with the necessary positive-alphabet hypothesis.
No sign assumption on matrix entries or the threshold is needed
for the basis-to-row linearity argument. -/
theorem caseOne_all_rows_of_basis_pos {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (_hM : ∀ a i j, 0 ≤ M a i j)
    (N : ℕ) (c p : ℝ) (_hc : 0 ≤ c)
    (h : ∀ i : Fin m,
      1 - p ≤ wordProb N
        (fun w : Fin N → Fin q => ∑ j, wordMatrix M w i j ≤ c)) :
    1 - (m : ℝ) * p ≤ wordProb N (fun w : Fin N → Fin q =>
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
        ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤ c * ∑ i, v i) := by
  classical
  let U : Finset (Fin N → Fin q) := Finset.univ
  let P : Fin m → (Fin N → Fin q) → Prop :=
    fun i w => (∑ j : Fin m, wordMatrix M w i j) ≤ c
  let G : Finset (Fin N → Fin q) := U.filter (fun w => ∀ i, P i w)
  let D : Finset (Fin N → Fin q) := U.filter (fun w => ¬ ∀ i, P i w)
  let Bad : Fin m → Finset (Fin N → Fin q) :=
    fun i => U.filter (fun w => ¬ P i w)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) ^ N := pow_pos hqR _
  have hcardU : U.card = q ^ N := by simp [U]
  have hsplit (i : Fin m) :
      (U.filter (P i)).card + (Bad i).card = q ^ N := by
    simpa only [Bad, hcardU] using
      (Finset.card_filter_add_card_filter_not (s := U) (P i))
  have hbad (i : Fin m) :
      ((Bad i).card : ℝ) ≤ p * (q : ℝ) ^ N := by
    have hi : 1 - p ≤
        (((U.filter (P i)).card : ℝ) / (q : ℝ) ^ N) := by
      simpa only [wordProb, U, P] using h i
    have hbound :
        (1 - p) * (q : ℝ) ^ N ≤ ((U.filter (P i)).card : ℝ) :=
      (le_div_iff₀ hden).mp hi
    have hcast :
        ((U.filter (P i)).card : ℝ) + ((Bad i).card : ℝ) =
          (q : ℝ) ^ N := by
      exact_mod_cast hsplit i
    nlinarith
  have hcover :
      D ⊆ Finset.univ.biUnion (fun i : Fin m => Bad i) := by
    intro w hw
    have hnot : ¬ ∀ i : Fin m, P i w :=
      (Finset.mem_filter.mp hw).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1, hi⟩⟩
  have hD :
      (D.card : ℝ) ≤ (m : ℝ) * p * (q : ℝ) ^ N := by
    have hNat : D.card ≤ ∑ i : Fin m, (Bad i).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hReal : (D.card : ℝ) ≤ ∑ i : Fin m, ((Bad i).card : ℝ) := by
      exact_mod_cast hNat
    calc
      (D.card : ℝ) ≤ ∑ i : Fin m, ((Bad i).card : ℝ) := hReal
      _ ≤ ∑ _i : Fin m, (p * (q : ℝ) ^ N) :=
        Finset.sum_le_sum (fun i _ => hbad i)
      _ = (m : ℝ) * p * (q : ℝ) ^ N := by
        simp [nsmul_eq_mul]
        ring
  have hcount : G.card + D.card = q ^ N := by
    simpa only [G, D, hcardU] using
      (Finset.card_filter_add_card_filter_not (s := U) (fun w => ∀ i, P i w))
  have hG :
      (1 - (m : ℝ) * p) * (q : ℝ) ^ N ≤ (G.card : ℝ) := by
    have hcast : (G.card : ℝ) + (D.card : ℝ) = (q : ℝ) ^ N := by
      exact_mod_cast hcount
    nlinarith [hD]
  have hsubset :
      G ⊆ U.filter (fun w =>
        ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
          (∑ j, Matrix.vecMul v (wordMatrix M w) j) ≤
            c * ∑ i, v i) := by
    intro w hw
    have hb := (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    exact ⟨(Finset.mem_filter.mp hw).1,
      fun v hv => caseOne_basis_controls_row (wordMatrix M w)
        c (fun i => hb i) v hv⟩
  have hsubsetCard :
      (G.card : ℝ) ≤
        ((U.filter (fun w =>
          ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
            (∑ j, Matrix.vecMul v (wordMatrix M w) j) ≤
              c * ∑ i, v i)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  change (1 - (m : ℝ) * p) ≤
    ((U.filter (fun w =>
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
        ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤ c * ∑ i, v i)).card : ℝ) /
        (q : ℝ) ^ N
  exact (le_div_iff₀ hden).mpr (hG.trans hsubsetCard)
/-- Claim 4 with the positive-alphabet hypothesis, in the named
basis-to-all-rows interface. Bienvenu–Cifuentes–Gimbert, Claim 4. -/
theorem caseOne_all_rows_of_basis {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (N : ℕ) (c p : ℝ) (hc : 0 ≤ c)
    (h : ∀ i : Fin m,
      1 - p ≤ wordProb N
        (fun w : Fin N → Fin q => ∑ j, wordMatrix M w i j ≤ c)) :
    1 - (m : ℝ) * p ≤ wordProb N (fun w : Fin N → Fin q =>
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
        ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤ c * ∑ i, v i) :=
  caseOne_all_rows_of_basis_pos hq M hM N c p hc h


/-- Every matrix product of a nonnegative letter family has nonnegative entries. -/
private theorem caseOne_list_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (w : List (Fin q)) (i j : Fin m) :
    0 ≤ wordMatrixList M w i j := by
  have hw := wordMatrix_nonneg M hM w.get i j
  rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at hw
  exact hw
/-- Nonnegative rows stay nonnegative under a nonnegative matrix. -/
private theorem caseOne_vecMul_nonneg {m : ℕ}
    (v : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hv : ∀ i, 0 ≤ v i) (hW : ∀ i j, 0 ≤ W i j) :
    ∀ j, 0 ≤ Matrix.vecMul v W j := by
  intro j
  change 0 ≤ ∑ i : Fin m, v i * W i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (hW i j))
/-- A nonnegative row has zero total mass precisely when it is zero. -/
private theorem caseOne_mass_zero_iff {m : ℕ}
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i : Fin m, v i) = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hi (i : Fin m) : v i = 0 :=
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈
        (Finset.univ : Finset (Fin m))) => hv i)).mp h) i
        (Finset.mem_univ i)
    funext i
    exact hi i
  · rintro rfl
    simp
/-- The per-letter superfair inequality bounds each individual letter. -/
private theorem caseOne_letter_growth {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j : Fin m, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j : Fin m, v j)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (a : Fin q) :
    (∑ j : Fin m, Matrix.vecMul v (M a) j) ≤
      (q : ℝ) * ∑ j : Fin m, v j := by
  have hnonneg (b : Fin q) :
      0 ≤ ∑ j : Fin m, Matrix.vecMul v (M b) j := by
    exact Finset.sum_nonneg
      (fun j _ => caseOne_vecMul_nonneg v (M b) hv (hM b) j)
  exact
    (Finset.single_le_sum
      (fun b _ => hnonneg b)
      (Finset.mem_univ a)).trans (hsf v hv)
/-- A word of length L enlarges nonnegative row mass by at most q^L. -/
private theorem caseOne_word_growth {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j : Fin m, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j : Fin m, v j) :
    ∀ w : List (Fin q), ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      (∑ j : Fin m, Matrix.vecMul v (wordMatrixList M w) j) ≤
        (q : ℝ) ^ w.length * ∑ j : Fin m, v j := by
  intro w
  induction w with
  | nil =>
      intro v _hv
      simp [wordMatrixList]
  | cons a w ih =>
      intro v hv
      have hnext : ∀ i, 0 ≤ Matrix.vecMul v (M a) i :=
        caseOne_vecMul_nonneg v (M a) hv (hM a)
      have hstep := caseOne_letter_growth M hM hsf v hv a
      have hpower : 0 ≤ (q : ℝ) ^ w.length := by positivity
      calc
        (∑ j : Fin m,
            Matrix.vecMul v (wordMatrixList M (a :: w)) j) =
            ∑ j : Fin m,
              Matrix.vecMul (Matrix.vecMul v (M a))
                (wordMatrixList M w) j := by
          simp only [wordMatrixList, List.map_cons, List.prod_cons,
            Matrix.vecMul_vecMul]
        _ ≤ (q : ℝ) ^ w.length *
              ∑ j : Fin m, Matrix.vecMul v (M a) j :=
          ih _ hnext
        _ ≤ (q : ℝ) ^ w.length *
              ((q : ℝ) * ∑ j : Fin m, v j) :=
          mul_le_mul_of_nonneg_left hstep hpower
        _ = (q : ℝ) ^ (a :: w).length *
              ∑ j : Fin m, v j := by
          simp only [List.length_cons, pow_succ]
          ring
/-- Taking an additional finite prefix composes the corresponding actions. -/
private theorem caseOne_prefix_action {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (n k : ℕ) :
    Matrix.vecMul v (wordMatrixList M (prefixList X (n + k))) =
      Matrix.vecMul
        (Matrix.vecMul v (wordMatrixList M (prefixList X n)))
        (wordMatrixList M (prefixList (fun j => X (n + j)) k)) := by
  rw [prefix_add, wordMatrixList_append, Matrix.vecMul_vecMul]
/-- A zero row product never revives on subsequent letters. -/
private theorem caseOne_zero_absorbs {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (X : ℕ → Fin q) (v : Fin m → ℝ)
    (n k : ℕ)
    (hzero : Matrix.vecMul v
      (wordMatrixList M (prefixList X n)) = 0) :
    Matrix.vecMul v
      (wordMatrixList M (prefixList X (n + k))) = 0 := by
  rw [caseOne_prefix_action, hzero, Matrix.zero_vecMul]
/-- Every prefix of a nonnegative initial row remains nonnegative. -/
private theorem caseOne_prefix_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (X : ℕ → Fin q) (v : Fin m → ℝ)
    (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    ∀ j, 0 ≤ Matrix.vecMul v
      (wordMatrixList M (prefixList X n)) j :=
  caseOne_vecMul_nonneg v (wordMatrixList M (prefixList X n))
    hv (caseOne_list_nonneg M hM (prefixList X n))
/-- Every normal stream yields either permanent extinction, or a strictly
positive mass at every prefix. Exponential decay is proved separately. -/
private theorem caseOne_extinction_or_positive {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (X : ℕ → Fin q) (v : Fin m → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    (∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Matrix.vecMul v (wordMatrixList M (prefixList X n)) = 0) ∨
      (∀ n, 0 < ∑ j : Fin m,
        Matrix.vecMul v (wordMatrixList M (prefixList X n)) j) := by
  classical
  by_cases hzero : ∃ n,
      Matrix.vecMul v (wordMatrixList M (prefixList X n)) = 0
  · left
    obtain ⟨n, hn⟩ := hzero
    refine ⟨n, ?_⟩
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact caseOne_zero_absorbs M X v n d hn
  · right
    intro n
    have hnonneg := caseOne_prefix_nonneg M hM X v hv n
    have hne :
        Matrix.vecMul v (wordMatrixList M (prefixList X n)) ≠ 0 :=
      fun hn => hzero ⟨n, hn⟩
    have hmass :
        (∑ j : Fin m,
          Matrix.vecMul v (wordMatrixList M (prefixList X n)) j) ≠ 0 := by
      intro hz
      exact hne ((caseOne_mass_zero_iff _ hnonneg).mp hz)
    exact lt_of_le_of_ne
      (Finset.sum_nonneg (fun j _ => hnonneg j)) hmass.symm
/-- The normal aligned-block law for a two-valued observable.
The limit is the uniform word probability of the first value,
not a probability on independent sampled blocks. -/
private theorem caseOne_aligned_binary_average {q N : ℕ}
    (hq : 0 < q) (hN : 0 < N)
    (X : ℕ → Fin q) (hX : IsNormal X)
    (P : List (Fin q) → Prop) (A B : ℝ) :
    Tendsto
      (fun K : ℕ =>
        (∑ k ∈ Finset.range K,
          if P (prefixList (fun j => X (k * N + j)) N)
          then A else B) / (K : ℝ))
      atTop
      (𝓝 (A * wordProb N (fun w : Fin N → Fin q => P (List.ofFn w)) +
        B * (1 - wordProb N (fun w : Fin N → Fin q => P (List.ofFn w))))) := by
  classical
  let Q : (Fin N → Fin q) → Prop := fun w => P (List.ofFn w)
  let U : Finset (Fin N → Fin q) := Finset.univ
  let D : ℝ := (q : ℝ) ^ N
  have hD : 0 < D := by
    dsimp [D]
    exact pow_pos (by exact_mod_cast hq) _
  have hDne : D ≠ 0 := hD.ne'
  have hcard : (U.card : ℝ) = D := by
    simp [U, D]
  have hgoodbad :
      ((U.filter Q).card : ℝ) +
        ((U.filter (fun w => ¬ Q w)).card : ℝ) = D := by
    have h := Finset.card_filter_add_card_filter_not (s := U) Q
    have hc := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_add] at hc
    exact hc.trans hcard
  have hsum :
      (∑ w ∈ U, if Q w then A else B) =
        ((U.filter Q).card : ℝ) * A +
          ((U.filter (fun w => ¬ Q w)).card : ℝ) * B := by
    calc
      (∑ w ∈ U, if Q w then A else B) =
          (∑ w ∈ U.filter Q, if Q w then A else B) +
            ∑ w ∈ U.filter (fun w => ¬ Q w),
              if Q w then A else B :=
        (Finset.sum_filter_add_sum_filter_not U Q _).symm
      _ = (∑ _w ∈ U.filter Q, A) +
            ∑ _w ∈ U.filter (fun w => ¬ Q w), B := by
        congr 1
        · apply Finset.sum_congr rfl
          intro w hw
          exact if_pos (Finset.mem_filter.mp hw).2
        · apply Finset.sum_congr rfl
          intro w hw
          exact if_neg (Finset.mem_filter.mp hw).2
      _ = ((U.filter Q).card : ℝ) * A +
            ((U.filter (fun w => ¬ Q w)).card : ℝ) * B := by
        simp [nsmul_eq_mul]
  have hprob :
      wordProb N Q = ((U.filter Q).card : ℝ) / D := by
    rfl
  have hexpect :
      (∑ w : Fin N → Fin q,
        (LetterDistribution.uniform q hq).wordMass (List.ofFn w) *
          (if P (List.ofFn w) then A else B)) =
        A * wordProb N Q + B * (1 - wordProb N Q) := by
    simp only [LetterDistribution.uniform_wordMass, List.length_ofFn]
    change (∑ w ∈ U,
      D⁻¹ * (if Q w then A else B)) = _
    rw [← Finset.mul_sum, hsum, hprob]
    have hbad :
        ((U.filter (fun w => ¬ Q w)).card : ℝ) =
          D - ((U.filter Q).card : ℝ) := by linarith [hgoodbad]
    rw [hbad]
    field_simp [hDne]
  have hnormal :
      IsWeightedBlockingNormal (LetterDistribution.uniform q hq) X :=
    ((isWeightedNormal_uniform_iff hq X).mpr hX).isWeightedBlockingNormal
  have hf := hnormal.windowAverage_tendsto N hN
    (fun w => if P w then A else B)
  rw [hexpect] at hf
  change Tendsto (fun K : ℕ =>
    (∑ k ∈ Finset.range K,
      if P (prefixList (fun j => X (k * N + j)) N)
      then A else B) / (K : ℝ)) atTop _
  simpa only [Q] using hf
/-- A fixed word of length N has the matrix product of its N letter
matrices, and its mass grows by at most q^N. -/
private theorem caseOne_fixed_block_growth {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j : Fin m, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j : Fin m, v j)
    (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i)
    (w : Fin N → Fin q) :
    (∑ j : Fin m, Matrix.vecMul u
      (wordMatrixList M (List.ofFn w)) j) ≤
      (q : ℝ)^N * ∑ j : Fin m, u j := by
  simpa only [List.length_ofFn] using
    caseOne_word_growth M hM hsf (List.ofFn w) u hu
/-- The prefix ending at the next aligned block is obtained by
acting on the preceding prefix with that entire block. -/
private theorem caseOne_aligned_action {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (K : ℕ) :
    Matrix.vecMul v
      (wordMatrixList M (prefixList X ((K + 1) * N))) =
      Matrix.vecMul
        (Matrix.vecMul v (wordMatrixList M (prefixList X (K * N))))
        (wordMatrixList M
          (prefixList (fun j => X (K * N + j)) N)) := by
  have hlen : (K + 1) * N = K * N + N := Nat.succ_mul K N
  rw [hlen]
  exact caseOne_prefix_action M X v (K * N) N
/-- Replacing the worst-case q^N multiplier by the exponential
of N log q requires only q>0. -/
private theorem caseOne_power_exp {q N : ℕ}
    (hq : 0 < q) :
    (q : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.exp_nat_mul, Real.exp_log hqR]
/-- For every aligned block, use either the universal contraction
factor or the general superfair growth factor. The result holds for
all prefix lengths that are multiples of the block length. -/
private theorem caseOne_aligned_product {q m N : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j : Fin m, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j : Fin m, v j)
    (X : ℕ → Fin q)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i)
    (P : List (Fin q) → Prop) (A : ℝ)
    (hP : ∀ w : Fin N → Fin q, P (List.ofFn w) →
      ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
        (∑ j : Fin m, Matrix.vecMul u
          (wordMatrixList M (List.ofFn w)) j) ≤
          Real.exp A * ∑ j : Fin m, u j) :
    ∀ K : ℕ,
      (∑ j : Fin m, Matrix.vecMul v
        (wordMatrixList M (prefixList X (K * N))) j) ≤
      (∑ j : Fin m, v j) *
        Real.exp (∑ k ∈ Finset.range K,
          if P (prefixList (fun j => X (k * N + j)) N)
          then A else (N : ℝ) * Real.log q) := by
  classical
  intro K
  induction K with
  | zero =>
      simp [wordMatrixList, prefix_zero]
  | succ K ih =>
      let u : Fin m → ℝ :=
        Matrix.vecMul v (wordMatrixList M (prefixList X (K * N)))
      let w : Fin N → Fin q := fun i => X (K * N + i.val)
      have hwu : prefixList (fun j => X (K * N + j)) N =
          List.ofFn w := rfl
      have hu : ∀ i, 0 ≤ u i :=
        caseOne_prefix_nonneg M hM X v hv (K * N)
      have hstep :
          (∑ j : Fin m, Matrix.vecMul u
            (wordMatrixList M (List.ofFn w)) j) ≤
          Real.exp
            (if P (List.ofFn w) then A
            else (N : ℝ) * Real.log q) *
            ∑ j : Fin m, u j := by
        by_cases hgood : P (List.ofFn w)
        · simpa only [if_pos hgood] using hP w hgood u hu
        · have hg := caseOne_fixed_block_growth M hM hsf u hu w
          rw [caseOne_power_exp hq] at hg
          simpa only [if_neg hgood] using hg
      have haction :=
        caseOne_aligned_action (N := N) M X v K
      have hsum :
          (∑ k ∈ Finset.range (K + 1),
            if P (prefixList (fun j => X (k * N + j)) N)
            then A else (N : ℝ) * Real.log q) =
          (∑ k ∈ Finset.range K,
            if P (prefixList (fun j => X (k * N + j)) N)
            then A else (N : ℝ) * Real.log q) +
          (if P (List.ofFn w) then A
           else (N : ℝ) * Real.log q) := by
        rw [Finset.sum_range_succ, hwu]
      calc
        (∑ j : Fin m, Matrix.vecMul v
          (wordMatrixList M (prefixList X ((K + 1) * N))) j) =
            (∑ j : Fin m, Matrix.vecMul u
              (wordMatrixList M (List.ofFn w)) j) := by
          rw [haction, hwu]
        _ ≤ Real.exp
            (if P (List.ofFn w) then A
             else (N : ℝ) * Real.log q) *
            ∑ j : Fin m, u j := hstep
        _ ≤ Real.exp
            (if P (List.ofFn w) then A
             else (N : ℝ) * Real.log q) *
            ((∑ j : Fin m, v j) *
              Real.exp (∑ k ∈ Finset.range K,
                if P (prefixList (fun j => X (k * N + j)) N)
                then A else (N : ℝ) * Real.log q)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        _ = (∑ j : Fin m, v j) *
            Real.exp (∑ k ∈ Finset.range (K + 1),
              if P (prefixList (fun j => X (k * N + j)) N)
              then A else (N : ℝ) * Real.log q) := by
          rw [hsum, Real.exp_add]
          ring
/-- Choosing one small error parameter makes the expected logarithmic
block factor strictly more negative than -3αN/8. -/
private theorem caseOne_expected_drift {q N : ℕ}
    (hq : 0 < q) (hN : 0 < N)
    (α : ℝ) (hα : 0 < α) (g : ℝ)
    (hg : 1 - α / (32 * (α + Real.log q + 1)) ≤ g) :
    (-(α / 2) * (N : ℝ)) * g +
        ((N : ℝ) * Real.log q) * (1 - g) <
      -(3 * α / 8) * (N : ℝ) := by
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  let d : ℝ := α + Real.log q + 1
  let t : ℝ := α / 2 + Real.log q
  let η : ℝ := α / (32 * d)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htd : t ≤ d := by dsimp [t, d]; linarith
  have hηt : η * t ≤ α / 32 := by
    have hratio : t / d ≤ 1 := (div_le_one hd).mpr htd
    calc
      η * t = (α / 32) * (t / d) := by
        dsimp [η]
        field_simp [ne_of_gt hd]
      _ ≤ (α / 32) * 1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = α / 32 := by ring
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hηg : 1 - g ≤ η := by
    dsimp [η, d]
    linarith [hg]
  have hweight : 0 ≤ (N : ℝ) * t :=
    mul_nonneg hNreal.le ht
  have hbound :
      (N : ℝ) * t * (1 - g) ≤
        (N : ℝ) * (α / 32) := by
    calc
      (N : ℝ) * t * (1 - g) ≤ (N : ℝ) * t * η :=
        mul_le_mul_of_nonneg_left hηg hweight
      _ = (N : ℝ) * (η * t) := by ring
      _ ≤ (N : ℝ) * (α / 32) :=
        mul_le_mul_of_nonneg_left hηt hNreal.le
  have hrewrite :
      (-(α / 2) * (N : ℝ)) * g +
        ((N : ℝ) * Real.log q) * (1 - g) =
      -(α / 2) * (N : ℝ) + (N : ℝ) * t * (1 - g) := by
    dsimp [t]
    ring
  rw [hrewrite]
  nlinarith [mul_pos hα hNreal]
/-- A good-word probability close to one, together with normal blocking,
forces exponential decay of capital at sufficiently late aligned endpoints. -/
private theorem caseOne_aligned_eventual_decay {q m N : ℕ}
    (hq : 0 < q) (hN : 0 < N)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j : Fin m, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j : Fin m, v j)
    (α : ℝ) (hα : 0 < α)
    (P : List (Fin q) → Prop)
    (hP : ∀ w : Fin N → Fin q, P (List.ofFn w) →
      ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
        (∑ j : Fin m, Matrix.vecMul u
          (wordMatrixList M (List.ofFn w)) j) ≤
          Real.exp (-(α / 2) * (N : ℝ)) * ∑ j : Fin m, u j)
    (hprob : 1 - α / (32 * (α + Real.log q + 1)) ≤
      wordProb N (fun w : Fin N → Fin q => P (List.ofFn w)))
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      (∑ j : Fin m, Matrix.vecMul v
        (wordMatrixList M (prefixList X (K * N))) j) ≤
        (∑ j : Fin m, v j) *
          Real.exp (-(3 * α / 8) * ((K * N : ℕ) : ℝ)) := by
  let A : ℝ := -(α / 2) * (N : ℝ)
  let B : ℝ := (N : ℝ) * Real.log q
  let g : ℝ := wordProb N (fun w : Fin N → Fin q => P (List.ofFn w))
  let E : ℝ := A * g + B * (1 - g)
  let S : ℝ := -(3 * α / 8) * (N : ℝ)
  have hE : E < S :=
    caseOne_expected_drift hq hN α hα g hprob
  have hfreq :
      Tendsto
        (fun K : ℕ =>
          (∑ k ∈ Finset.range K,
            if P (prefixList (fun j => X (k * N + j)) N)
            then A else B) / (K : ℝ))
        atTop (𝓝 E) := by
    exact caseOne_aligned_binary_average hq hN X hX P A B
  have hevent :
      ∀ᶠ K : ℕ in atTop,
        (∑ k ∈ Finset.range K,
          if P (prefixList (fun j => X (k * N + j)) N)
          then A else B) / (K : ℝ) < S :=
    hfreq.eventually (eventually_lt_nhds hE)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨K₁ + 1, ?_⟩
  intro K hK
  have hKpos : 0 < K := lt_of_lt_of_le (Nat.zero_lt_succ K₁) hK
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have havg : (∑ k ∈ Finset.range K,
        if P (prefixList (fun j => X (k * N + j)) N)
        then A else B) / (K : ℝ) < S :=
    hK₁ K (Nat.le_trans (Nat.le_succ K₁) hK)
  have hsum :
      (∑ k ∈ Finset.range K,
        if P (prefixList (fun j => X (k * N + j)) N)
        then A else B) ≤ S * (K : ℝ) :=
    (div_le_iff₀ hKR).mp (le_of_lt havg)
  have hm : 0 ≤ ∑ j : Fin m, v j :=
    Finset.sum_nonneg (fun i _ => hv i)
  have hprod :=
    caseOne_aligned_product hq M hM hsf X v hv P A
      (by intro w hw u hu; exact hP w hw u hu) K
  calc
    (∑ j : Fin m, Matrix.vecMul v
      (wordMatrixList M (prefixList X (K * N))) j) ≤
        (∑ j : Fin m, v j) *
          Real.exp (∑ k ∈ Finset.range K,
            if P (prefixList (fun j => X (k * N + j)) N)
            then A else B) := hprod
    _ ≤ (∑ j : Fin m, v j) * Real.exp (S * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_monotone hsum) hm
    _ = (∑ j : Fin m, v j) *
          Real.exp (-(3 * α / 8) * ((K * N : ℕ) : ℝ)) := by
      congr 1
      dsimp [S]
      rw [Nat.cast_mul]
      ring
/-- A sufficiently late aligned exponential estimate extends to every
prefix. The multiplicative constant absorbs the finitely many earlier
positions and the incomplete terminal block. -/
private theorem caseOne_all_prefix_decay {q m N : ℕ}
    (hq : 0 < q) (hN : 0 < N)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j : Fin m, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j : Fin m, v j)
    (α : ℝ) (hα : 0 < α)
    (X : ℕ → Fin q)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i)
    (K₀ : ℕ)
    (hAligned : ∀ K : ℕ, K₀ ≤ K →
      (∑ j : Fin m, Matrix.vecMul v
        (wordMatrixList M (prefixList X (K * N))) j) ≤
        (∑ j : Fin m, v j) *
          Real.exp (-(3 * α / 8) * ((K * N : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑ j : Fin m, Matrix.vecMul v
        (wordMatrixList M (prefixList X n)) j) ≤
        C * Real.exp (-(α / 4) * (n : ℝ)) := by
  let mass : ℕ → ℝ := fun n =>
    ∑ j : Fin m, Matrix.vecMul v
      (wordMatrixList M (prefixList X n)) j
  let initial : ℝ := ∑ j : Fin m, v j
  let β : ℝ := α / 4
  let n₀ : ℕ := K₀ * N
  let C₀ : ℝ := ((q : ℝ) ^ N * initial) *
    Real.exp (β * (N : ℝ))
  let C : ℝ := 1 + C₀ +
    ∑ i ∈ Finset.range n₀, mass i * Real.exp (β * (i : ℝ))
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqnonneg : (0 : ℝ) ≤ q := le_trans (by positivity) hqone
  have hmass (n : ℕ) : 0 ≤ mass n := by
    dsimp [mass]
    exact Finset.sum_nonneg
      (fun j _ => caseOne_prefix_nonneg M hM X v hv n j)
  have hinit : 0 ≤ initial := by
    dsimp [initial]
    exact Finset.sum_nonneg (fun j _ => hv j)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact mul_nonneg
      (mul_nonneg (pow_nonneg hqnonneg _) hinit)
      (Real.exp_nonneg _)
  have hfinite : 0 ≤
      ∑ i ∈ Finset.range n₀, mass i * Real.exp (β * (i : ℝ)) :=
    Finset.sum_nonneg
      (fun i _ => mul_nonneg (hmass i) (Real.exp_nonneg _))
  have hCpos : 0 < C := by dsimp [C]; linarith
  have hC₀le : C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hCpos, ?_⟩
  intro n
  by_cases hn : n₀ ≤ n
  · let K : ℕ := n / N
    let r : ℕ := n % N
    have hdecomp : n = K * N + r := by
      dsimp [K, r]
      calc
        n = n % N + N * (n / N) := (Nat.mod_add_div n N).symm
        _ = (n / N) * N + n % N := by ac_rfl
    have hK : K₀ ≤ K := by
      change K₀ ≤ n / N
      exact (Nat.le_div_iff_mul_le hN).mpr hn
    have hr : r < N := Nat.mod_lt n hN
    have hmassK : 0 ≤ mass (K * N) := hmass _
    have hstep :
        mass n ≤ (q : ℝ) ^ r * mass (K * N) := by
      dsimp [mass]
      rw [hdecomp, caseOne_prefix_action M X v (K * N) r]
      have hu :=
        caseOne_prefix_nonneg M hM X v hv (K * N)
      simpa only [prefix_length] using
        caseOne_word_growth M hM hsf
          (prefixList (fun j => X (K * N + j)) r)
          (Matrix.vecMul v (wordMatrixList M (prefixList X (K * N)))) hu
    have hpow : (q : ℝ) ^ r ≤ (q : ℝ) ^ N :=
      pow_le_pow_right₀ hqone hr.le
    have hAlignedK :
        mass (K * N) ≤ initial *
          Real.exp (-(3 * α / 8) * ((K * N : ℕ) : ℝ)) :=
      hAligned K hK
    have hbound :
        mass n ≤ ((q : ℝ) ^ N * initial) *
          Real.exp (-(3 * α / 8) * ((K * N : ℕ) : ℝ)) := by
      calc
        mass n ≤ (q : ℝ) ^ r * mass (K * N) := hstep
        _ ≤ (q : ℝ) ^ N * mass (K * N) :=
          mul_le_mul_of_nonneg_right hpow hmassK
        _ ≤ (q : ℝ) ^ N *
            (initial * Real.exp
              (-(3 * α / 8) * ((K * N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hAlignedK (pow_nonneg hqnonneg _)
        _ = ((q : ℝ) ^ N * initial) *
            Real.exp (-(3 * α / 8) * ((K * N : ℕ) : ℝ)) := by ring
    have hKreal : (0 : ℝ) ≤ ((K * N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrreal : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr.le
    have hnr : (n : ℝ) = ((K * N : ℕ) : ℝ) + (r : ℝ) := by
      exact_mod_cast hdecomp
    have hExp :
        -(3 * α / 8) * ((K * N : ℕ) : ℝ) ≤
          β * (N : ℝ) - β * (n : ℝ) := by
      have hleft : -(α / 8) * ((K * N : ℕ) : ℝ) ≤ 0 := by
        have hproduct := mul_nonneg hα.le hKreal
        nlinarith
      have hright : 0 ≤ (α / 4) * ((N : ℝ) - (r : ℝ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hrreal)
      dsimp [β]
      rw [hnr]
      nlinarith [hleft, hright]
    calc
      mass n ≤ ((q : ℝ) ^ N * initial) *
          Real.exp (-(3 * α / 8) * ((K * N : ℕ) : ℝ)) := hbound
      _ ≤ ((q : ℝ) ^ N * initial) *
          Real.exp (β * (N : ℝ) - β * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_monotone hExp)
          (mul_nonneg (pow_nonneg hqnonneg _) hinit)
      _ = C₀ * Real.exp (-(β * (n : ℝ))) := by
        dsimp [C₀]
        rw [sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ C * Real.exp (-(α / 4) * (n : ℝ)) := by
        have heq : -(β * (n : ℝ)) = -(α / 4) * (n : ℝ) := by
          dsimp [β]
          ring
        rw [← heq]
        exact mul_le_mul_of_nonneg_right hC₀le (Real.exp_nonneg _)
  · have hlt : n < n₀ := Nat.lt_of_not_ge hn
    have hsingle :
        mass n * Real.exp (β * (n : ℝ)) ≤
          ∑ i ∈ Finset.range n₀,
            mass i * Real.exp (β * (i : ℝ)) := by
      have hnonneg (i : ℕ) (_hi : i ∈ Finset.range n₀) :
          0 ≤ mass i * Real.exp (β * (i : ℝ)) :=
        mul_nonneg (hmass i) (Real.exp_nonneg _)
      exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr hlt)
    have hbound : mass n * Real.exp (β * (n : ℝ)) ≤ C := by
      dsimp [C]
      linarith [hC₀]
    rw [neg_mul]
    change mass n ≤ C * Real.exp (-(β * (n : ℝ)))
    calc
      mass n = (mass n * Real.exp (β * (n : ℝ))) *
          Real.exp (-(β * (n : ℝ))) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (-(β * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
/-- Proposition 29, deterministic part: a sufficiently probable universal
contraction event at some length for every error tolerance forces
exponential decay along each fixed normal stream, unless capital
vanishes permanently. -/
theorem caseOne_normal_decay {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsuperfair : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j, v j)
    (α : ℝ) (hα : 0 < α)
    (hgood : ∀ η : ℝ, 0 < η → ∃ N : ℕ, 0 < N ∧
      1 - η ≤ wordProb N (fun w : Fin N → Fin q =>
        ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
          ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤
            Real.exp (-(α / 2) * (N : ℝ)) * ∑ i, v i))
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Matrix.vecMul v (wordMatrixList M (prefixList X n)) = 0) ∨
      ((∀ n, 0 < ∑ j,
        Matrix.vecMul v (wordMatrixList M (prefixList X n)) j) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ n,
          ∑ j, Matrix.vecMul v
            (wordMatrixList M (prefixList X n)) j ≤
              C * Real.exp (-(α / 4) * (n : ℝ))) := by
  classical
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  let η : ℝ := α / (32 * (α + Real.log q + 1))
  have hden : 0 < 32 * (α + Real.log q + 1) := by positivity
  have hη : 0 < η := div_pos hα hden
  obtain ⟨N, hN, hprob⟩ := hgood η hη
  let P : List (Fin q) → Prop :=
    fun w => ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
      (∑ j : Fin m, Matrix.vecMul u (wordMatrixList M w) j) ≤
        Real.exp (-(α / 2) * (N : ℝ)) * ∑ i : Fin m, u i
  have hequiv (w : Fin N → Fin q) :
      (∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
        (∑ j : Fin m, Matrix.vecMul u (wordMatrix M w) j) ≤
          Real.exp (-(α / 2) * (N : ℝ)) *
            ∑ i : Fin m, u i) ↔ P (List.ofFn w) := by
    simp only [P, wordMatrix_eq_wordMatrixList]
  have hprob' :
      1 - α / (32 * (α + Real.log q + 1)) ≤
        wordProb N (fun w : Fin N → Fin q => P (List.ofFn w)) := by
    have heq :
        (fun w : Fin N → Fin q =>
          ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
            (∑ j : Fin m, Matrix.vecMul u (wordMatrix M w) j) ≤
              Real.exp (-(α / 2) * (N : ℝ)) *
                ∑ i : Fin m, u i) =
        (fun w : Fin N → Fin q => P (List.ofFn w)) := by
      funext w
      exact propext (hequiv w)
    change 1 - α / (32 * (α + Real.log q + 1)) ≤
      wordProb N (fun w : Fin N → Fin q =>
        ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
          (∑ j, Matrix.vecMul u (wordMatrix M w) j) ≤
            Real.exp (-(α / 2) * (N : ℝ)) * ∑ i, u i) at hprob
    rw [heq] at hprob
    exact hprob
  have hP :
      ∀ w : Fin N → Fin q, P (List.ofFn w) →
        ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
          (∑ j : Fin m, Matrix.vecMul u
            (wordMatrixList M (List.ofFn w)) j) ≤
            Real.exp (-(α / 2) * (N : ℝ)) *
              ∑ j : Fin m, u j := by
    intro w hw u hu
    exact hw u hu
  obtain ⟨K₀, hAligned⟩ :=
    caseOne_aligned_eventual_decay hq hN
      M hM hsuperfair α hα P hP hprob' X hX v hv
  obtain ⟨C, hCpos, hC⟩ :=
    caseOne_all_prefix_decay hq hN
      M hM hsuperfair α hα X v hv K₀ hAligned
  rcases caseOne_extinction_or_positive M hM X v hv with
    hzero | hpositive
  · exact Or.inl hzero
  · exact Or.inr ⟨hpositive, C, hCpos, hC⟩
/-- The fixed surviving row of Case 1 cannot take the extinction
alternative, and hence has the same exponential decay rate
along every normal stream. -/
theorem caseOne_survivor_decay {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsuperfair : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j, v j)
    (α : ℝ) (hα : 0 < α)
    (hgood : ∀ η : ℝ, 0 < η → ∃ N : ℕ, 0 < N ∧
      1 - η ≤ wordProb N (fun w : Fin N → Fin q =>
        ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
          ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤
            Real.exp (-(α / 2) * (N : ℝ)) * ∑ i, v i))
    (vF : Fin m → ℝ) (hvF : ∀ i, 0 ≤ vF i)
    (hsurv : ∀ w : List (Fin q), 0 < ∑ j,
      Matrix.vecMul vF (wordMatrixList M w) j)
    (X : ℕ → Fin q) (hX : IsNormal X) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      ∑ j, Matrix.vecMul vF (wordMatrixList M (prefixList X n)) j ≤
        C * Real.exp (-(α / 4) * (n : ℝ)) := by
  rcases caseOne_normal_decay hq M hM hsuperfair
      α hα hgood X hX vF hvF with
    ⟨n₀, hzero⟩ | ⟨_hpositive, hdecay⟩
  · have hpos := hsurv (prefixList X n₀)
    rw [hzero n₀ (le_refl n₀)] at hpos
    simp at hpos
  · exact hdecay
end Agafonov
#print axioms Agafonov.caseOne_all_rows_of_basis_pos
#print axioms Agafonov.caseOne_all_rows_of_basis

#print axioms Agafonov.caseOne_normal_decay
#print axioms Agafonov.caseOne_survivor_decay
