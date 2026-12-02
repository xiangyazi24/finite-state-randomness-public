import Agafonov.MatrixNormality.ProjectiveMixing
import Agafonov.MatrixNormality.HilbertProjectiveMetric
import Agafonov.MatrixNormality.CaseTwoPackedWindows
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pathwise pseudo-mixing window contractions

Bienvenu–Cifuentes–Gimbert, Proposition 26 and Proposition 30,
Case 2 (26:21--26:41). The comparison evolves both input rows
under the same matrix words. Disjoint completed pseudo-mixing
windows contribute separate factors of a single strict
contraction coefficient; intervening letters are nonexpansive.
Extinct rows and the empty pseudo-mixer are treated separately.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators Classical

/-- A nonnegative family has nonnegative list-word products.
Bienvenu–Cifuentes–Gimbert, Proposition 26. -/
private theorem window_wordMatrix_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (w : List (Fin q)) :
    ∀ i j, 0 ≤ wordMatrixList M w i j := by
  intro i j
  have hw := wordMatrix_nonneg M hM w.get i j
  rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at hw
  exact hw

/-- Matrix multiplication respects concatenation of list words. -/
private theorem window_wordMatrix_append {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w t : List (Fin q)) :
    wordMatrixList M (w ++ t) =
      wordMatrixList M w * wordMatrixList M t := by
  simp only [wordMatrixList, List.map_append, List.prod_append]

/-- Positivity on the exact support identifies the positive-coordinate
finset of a row. -/
private theorem window_rowSupport_eq {m : ℕ}
    (E : Finset (Fin m)) (u : Fin m → ℝ)
    (hu : HasPosSupport E u) :
    rowSupport u = E := by
  classical
  ext j
  simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    by_contra hn
    rw [hu.2 j hn] at hj
    exact (lt_irrefl (0 : ℝ)) hj
  · intro hj
    exact hu.1 j hj

/-- A matrix applied to nonnegative inputs yields nonnegative outputs. -/
private theorem window_vecMul_nonneg {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∀ j, 0 ≤ Matrix.vecMul u W j := by
  intro j
  change 0 ≤ ∑ i : Fin m, u i * W i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu i) (hW i j))

/-- A nonnegative row whose positive-coordinate finset is E
is strictly positive precisely at E. -/
private theorem window_hasPosSupport_of_rowSupport {m : ℕ}
    (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i)
    (E : Finset (Fin m)) (hE : rowSupport u = E) :
    HasPosSupport E u := by
  classical
  have hmem (i : Fin m) : (0 < u i) ↔ i ∈ E := by
    have hi : i ∈ rowSupport u ↔ i ∈ E := by rw [hE]
    simpa only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      using hi
  refine ⟨?_, ?_⟩
  · intro i hi
    exact (hmem i).2 hi
  · intro i hi
    have hnot : ¬ 0 < u i := fun hp => hi ((hmem i).1 hp)
    exact le_antisymm (le_of_not_gt hnot) (hu i)

/-- The support automaton transports the exact positive support
of a row through a list word, including the zero-output case.
Bienvenu–Cifuentes–Gimbert, Lemma 12 and Section 3.3. -/
private theorem window_word_hasPosSupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E F : Finset (Fin m)) (w : List (Fin q))
    (hrun : (supportSelector M).run E w = F)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    HasPosSupport F (Matrix.vecMul u (wordMatrixList M w)) := by
  have huNonneg : ∀ i, 0 ≤ u i := by
    intro i
    by_cases hi : i ∈ E
    · exact (hu.1 i hi).le
    · rw [hu.2 i hi]
  have hW : ∀ i j, 0 ≤ wordMatrixList M w i j :=
    window_wordMatrix_nonneg M hM w
  have houtputNonneg :
      ∀ i, 0 ≤ Matrix.vecMul u (wordMatrixList M w) i :=
    window_vecMul_nonneg (wordMatrixList M w) hW u huNonneg
  have houtputSupport :
      rowSupport (Matrix.vecMul u (wordMatrixList M w)) = F := by
    calc
      rowSupport (Matrix.vecMul u (wordMatrixList M w)) =
          (supportSelector M).run (rowSupport u) w :=
        (supportSelector_run_rowSupport M hM u huNonneg w).symm
      _ = (supportSelector M).run E w := by
        rw [window_rowSupport_eq E u hu]
      _ = F := hrun
  exact window_hasPosSupport_of_rowSupport
    _ houtputNonneg F houtputSupport

/-- A list word with a nonempty surviving output support cannot
increase Hilbert distance. Both rows are evolved under the same
word. Bienvenu–Cifuentes–Gimbert, Lemma 12. -/
theorem window_word_nonexpansive {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E F : Finset (Fin m)) (hE : E.Nonempty)
    (hF : F.Nonempty) (w : List (Fin q))
    (hrun : (supportSelector M).run E w = F)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v) :
    HilbertDist F
      (Matrix.vecMul u (wordMatrixList M w))
      (Matrix.vecMul v (wordMatrixList M w)) ≤
        HilbertDist E u v := by
  have hW := window_wordMatrix_nonneg M hM w
  have huW := window_word_hasPosSupport M hM E F w hrun u hu
  have hvW := window_word_hasPosSupport M hM E F w hrun v hv
  exact hilbert_vecMul_nonexpansive
    (wordMatrixList M w) hW E hE F hF u v hu hv huW hvW

/-- The repaired Proposition 26: the strict contraction acts on
both the observed row and the reference row. The common coefficient
depends only on the matrix family, support and pseudo-mixing word.
The word product preserves that support for both rows.
Bienvenu–Cifuentes–Gimbert, Proposition 26. -/
theorem window_pseudoMixes_contraction {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : ListPseudoMixes M F w) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u v : Fin m → ℝ,
        HasPosSupport F u → HasPosSupport F v →
        HasPosSupport F (Matrix.vecMul u (wordMatrixList M w)) ∧
        HasPosSupport F (Matrix.vecMul v (wordMatrixList M w)) ∧
        HilbertDist F
          (Matrix.vecMul u (wordMatrixList M w))
          (Matrix.vecMul v (wordMatrixList M w)) ≤
            τ * HilbertDist F u v := by
  have hW := window_wordMatrix_nonneg M hM w
  have hPseudo : PseudoMixes (wordMatrixList M w) F := by
    have hTuple : WordPseudoMixes M F w.get :=
      (wordPseudoMixes_iff_list M hM F w.get).2
        (by simpa only [List.ofFn_get] using hw)
    change PseudoMixes (wordMatrix M w.get) F at hTuple
    rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at hTuple
    exact hTuple
  obtain ⟨τ, hτpos, hτlt, hcontract⟩ :=
    pseudoMixes_contraction (wordMatrixList M w) hW F hF hPseudo
  refine ⟨τ, hτpos, hτlt, ?_⟩
  intro u v hu hv
  exact ⟨pseudoMixes_vecMul_support (wordMatrixList M w)
           hW F hPseudo u hu,
         pseudoMixes_vecMul_support (wordMatrixList M w)
           hW F hPseudo v hv,
         hcontract u v hu hv⟩

/-- The finite word product applied to one initial row at a
prefix length. Bienvenu–Cifuentes–Gimbert, Proposition 30. -/
noncomputable def windowContractionRow {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin q) (u : Fin m → ℝ) (n : ℕ) :
    Fin m → ℝ :=
  Matrix.vecMul u (wordMatrixList M (prefixList x n))

/-- The support automaton state after a finite prefix.
Bienvenu–Cifuentes–Gimbert, Proposition 30. -/
noncomputable def windowContractionSupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (x : ℕ → Fin q) (n : ℕ) :
    Finset (Fin m) :=
  (supportSelector M).run E (prefixList x n)

/-- An additional word acts on the row obtained at an earlier
prefix. -/
private theorem window_prefix_action {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin q) (u : Fin m → ℝ)
    (n k : ℕ) :
    windowContractionRow M x u (n + k) =
      Matrix.vecMul (windowContractionRow M x u n)
        (wordMatrixList M (prefixList (fun j => x (n + j)) k)) := by
  unfold windowContractionRow
  rw [prefix_add, window_wordMatrix_append, Matrix.vecMul_vecMul]

/-- A sequence of nonnegative distances that never increases
and contracts by τ at disjoint length-L windows contracts
by τ to the power of the number of selected windows.
This is the deterministic counting step of
Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2. -/
private theorem window_packed_power_bound
    (L : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (H : ℕ → ℝ)
    (hmono : ∀ a b : ℕ, a ≤ b → H b ≤ H a) :
    ∀ S : Finset ℕ,
      (∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b) →
      (∀ t ∈ S, H (t + L) ≤ τ * H t) →
      ∀ N : ℕ, (∀ t ∈ S, t + L ≤ N) →
        H N ≤ τ ^ S.card * H 0 := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
      intro hsep hcontract N hfit
      by_cases hEmpty : S = ∅
      · subst S
        simpa using hmono 0 N (Nat.zero_le N)
      · have hNonempty : S.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hEmpty
        let t : ℕ := S.max' hNonempty
        have ht : t ∈ S := Finset.max'_mem S hNonempty
        have hsub : S.erase t ⊂ S := Finset.erase_ssubset ht
        have hsepTail :
            ∀ a ∈ S.erase t, ∀ b ∈ S.erase t,
              a < b → a + L ≤ b := by
          intro a ha b hb hab
          exact hsep a (Finset.mem_of_mem_erase ha)
            b (Finset.mem_of_mem_erase hb) hab
        have hcontractTail :
            ∀ a ∈ S.erase t, H (a + L) ≤ τ * H a := by
          intro a ha
          exact hcontract a (Finset.mem_of_mem_erase ha)
        have hfitTail : ∀ a ∈ S.erase t, a + L ≤ t := by
          intro a ha
          have haS : a ∈ S := Finset.mem_of_mem_erase ha
          have haLe : a ≤ t := Finset.le_max' S a haS
          have haNe : a ≠ t := Finset.ne_of_mem_erase ha
          have haLt : a < t := by omega
          exact hsep a haS t ht haLt
        have htail :
            H t ≤ τ ^ (S.erase t).card * H 0 :=
          ih (S.erase t) hsub hsepTail hcontractTail t hfitTail
        have hcard : S.card = (S.erase t).card + 1 :=
          (Finset.card_erase_add_one ht).symm
        calc
          H N ≤ H (t + L) := hmono (t + L) N (hfit t ht)
          _ ≤ τ * H t := hcontract t ht
          _ ≤ τ * (τ ^ (S.erase t).card * H 0) :=
            mul_le_mul_of_nonneg_left htail hτ
          _ = τ ^ S.card * H 0 := by
            rw [hcard, pow_succ]
            ring

/-- For a surviving trajectory, any pairwise disjoint completed
pseudo-mixing windows whose initial support is F contributes a
separate factor τ. All intervening prefixes are nonexpansive,
and the reference is evolved under the same entire input word.
This is the deterministic pathwise estimate used in
Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, Claim 5. -/
theorem window_packed_pathwise {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (_hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (x : ℕ → Fin q)
    (hSurvive : ∀ n : ℕ, (windowContractionSupport M E x n).Nonempty)
    (F : Finset (Fin m))
    (w : List (Fin q))
    (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hcontract : ∀ u v : Fin m → ℝ,
      HasPosSupport F u → HasPosSupport F v →
      HasPosSupport F (Matrix.vecMul u (wordMatrixList M w)) ∧
      HasPosSupport F (Matrix.vecMul v (wordMatrixList M w)) ∧
      HilbertDist F
        (Matrix.vecMul u (wordMatrixList M w))
        (Matrix.vecMul v (wordMatrixList M w)) ≤
          τ * HilbertDist F u v)
    (N : ℕ) (S : Finset ℕ)
    (hstarts : ∀ t ∈ S,
      windowContractionSupport M E x t = F ∧
        ∀ j : Fin w.length, x (t + j.val) = w.get j)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + w.length ≤ b)
    (hfit : ∀ t ∈ S, t + w.length ≤ N) :
    HilbertDist (windowContractionSupport M E x N)
        (windowContractionRow M x u N)
        (windowContractionRow M x v N) ≤
          τ ^ S.card * HilbertDist E u v := by
  classical
  let U : ℕ → Fin m → ℝ := windowContractionRow M x u
  let V : ℕ → Fin m → ℝ := windowContractionRow M x v
  let T : ℕ → Finset (Fin m) := windowContractionSupport M E x
  let H : ℕ → ℝ := fun n => HilbertDist (T n) (U n) (V n)
  have huPos (n : ℕ) : HasPosSupport (T n) (U n) := by
    change HasPosSupport
      ((supportSelector M).run E (prefixList x n))
      (Matrix.vecMul u (wordMatrixList M (prefixList x n)))
    exact window_word_hasPosSupport M hM E
      ((supportSelector M).run E (prefixList x n))
      (prefixList x n) rfl u hu
  have hvPos (n : ℕ) : HasPosSupport (T n) (V n) := by
    change HasPosSupport
      ((supportSelector M).run E (prefixList x n))
      (Matrix.vecMul v (wordMatrixList M (prefixList x n)))
    exact window_word_hasPosSupport M hM E
      ((supportSelector M).run E (prefixList x n))
      (prefixList x n) rfl v hv
  have hstep (n : ℕ) : H (n + 1) ≤ H n := by
    let a : List (Fin q) :=
      prefixList (fun j => x (n + j)) 1
    have hrun : (supportSelector M).run (T n) a = T (n + 1) := by
      change
        (supportSelector M).run
          ((supportSelector M).run E (prefixList x n))
          (prefixList (fun j => x (n + j)) 1) =
        (supportSelector M).run E (prefixList x (n + 1))
      rw [prefix_add x n 1, Selector.run_append]
    have hUaction :
        U (n + 1) = Matrix.vecMul (U n) (wordMatrixList M a) :=
      window_prefix_action M x u n 1
    have hVaction :
        V (n + 1) = Matrix.vecMul (V n) (wordMatrixList M a) :=
      window_prefix_action M x v n 1
    have hnonexp :=
      window_word_nonexpansive M hM
        (T n) (T (n + 1)) (hSurvive n) (hSurvive (n + 1))
        a hrun (U n) (V n) (huPos n) (hvPos n)
    change
      HilbertDist (T (n + 1)) (U (n + 1)) (V (n + 1)) ≤
        HilbertDist (T n) (U n) (V n)
    rw [hUaction, hVaction]
    exact hnonexp
  have hmono (a b : ℕ) (hab : a ≤ b) : H b ≤ H a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact (hstep n).trans ih
  have hwindow :
      ∀ t ∈ S, H (t + w.length) ≤ τ * H t := by
    intro t ht
    obtain ⟨htF, htword⟩ := hstarts t ht
    let tail : List (Fin q) :=
      prefixList (fun j => x (t + j)) w.length
    have htail : tail = w := by
      have hfn :
          (fun j : Fin w.length => x (t + j.val)) = w.get := by
        funext j
        exact htword j
      change
        List.ofFn (fun j : Fin w.length => x (t + j.val)) = w
      rw [hfn, List.ofFn_get]
    have hUaction :
        U (t + w.length) =
          Matrix.vecMul (U t) (wordMatrixList M w) := by
      have ha := window_prefix_action M x u t w.length
      change U (t + w.length) =
        Matrix.vecMul (U t) (wordMatrixList M tail) at ha
      rwa [htail] at ha
    have hVaction :
        V (t + w.length) =
          Matrix.vecMul (V t) (wordMatrixList M w) := by
      have ha := window_prefix_action M x v t w.length
      change V (t + w.length) =
        Matrix.vecMul (V t) (wordMatrixList M tail) at ha
      rwa [htail] at ha
    have huF : HasPosSupport F (U t) := by
      rw [← htF]
      exact huPos t
    have hvF : HasPosSupport F (V t) := by
      rw [← htF]
      exact hvPos t
    obtain ⟨huNew, _hvNew, hcontractNow⟩ :=
      hcontract (U t) (V t) huF hvF
    have huEnd : HasPosSupport F (U (t + w.length)) := by
      rw [hUaction]
      exact huNew
    have htarget : T (t + w.length) = F := by
      exact (window_rowSupport_eq (T (t + w.length))
        (U (t + w.length)) (huPos (t + w.length))).symm.trans
          (window_rowSupport_eq F (U (t + w.length)) huEnd)
    change
      HilbertDist (T (t + w.length))
          (U (t + w.length)) (V (t + w.length)) ≤
        τ * HilbertDist (T t) (U t) (V t)
    rw [htarget]
    dsimp only [T]
    rw [htF, hUaction, hVaction]
    exact hcontractNow
  have hzero : H 0 = HilbertDist E u v := by
    simp [H, T, U, V, windowContractionRow,
      windowContractionSupport, prefix_zero, wordMatrixList]
  have hbound :=
    window_packed_power_bound w.length τ hτ0 H hmono
      S hsep hwindow N hfit
  change H N ≤ τ ^ S.card * HilbertDist E u v
  simpa only [hzero] using hbound

/-- On singleton support, two strictly positive rows lie on the
same projective ray, hence their Hilbert distance is zero. -/
private theorem window_singleton_distance_zero {m : ℕ}
    (i : Fin m) (u v : Fin m → ℝ)
    (hu : HasPosSupport ({i} : Finset (Fin m)) u)
    (hv : HasPosSupport ({i} : Finset (Fin m)) v) :
    HilbertDist ({i} : Finset (Fin m)) u v = 0 := by
  classical
  let c : ℝ := u i / v i
  have hc : 0 < c :=
    div_pos (hu.1 i (by simp)) (hv.1 i (by simp))
  have hvec : u = fun j => c * v j := by
    funext j
    by_cases hj : j = i
    · subst j
      have hvi : v i ≠ 0 := (hv.1 i (by simp)).ne'
      change u i = (u i / v i) * v i
      field_simp [hvi]
    · have hnot : j ∉ ({i} : Finset (Fin m)) := by
        simpa using hj
      simp [hu.2 j hnot, hv.2 j hnot]
  calc
    HilbertDist ({i} : Finset (Fin m)) u v =
        HilbertDist ({i} : Finset (Fin m)) (fun j => c * v j) v := by
      rw [hvec]
    _ = HilbertDist ({i} : Finset (Fin m)) v v := by
      have hs := hilbert_scale ({i} : Finset (Fin m))
        v v hv hv c 1 hc one_pos
      simpa only [one_mul] using hs
    _ = 0 := hilbert_self _ v hv

/-- The empty pseudo-mixer on a nonempty support forces the
support to be a singleton. Immediately upon first reaching that
support, every pair of surviving normalized rows has zero
Hilbert distance. Bienvenu–Cifuentes–Gimbert, Proposition 30,
Case 2, empty-word branch. -/
theorem window_emptyPseudoMixer_distance_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (hw : ListPseudoMixes M F [])
    (u v : Fin m → ℝ)
    (hu : HasPosSupport F u) (hv : HasPosSupport F v) :
    HilbertDist F u v = 0 := by
  obtain ⟨i, hi⟩ :=
    caseTwo_emptyPseudoMixer_singleton M F hF hw
  rw [hi] at hu hv ⊢
  exact window_singleton_distance_zero i u v hu hv

/-- An extinct row remains zero after every further word; no
normalized direction or Hilbert distance is formed on this branch.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2. -/
theorem window_extinct_absorbs {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (a b : List (Fin q))
    (hzero : Matrix.vecMul u (wordMatrixList M a) = 0) :
    Matrix.vecMul u (wordMatrixList M (a ++ b)) = 0 := by
  rw [window_wordMatrix_append, ← Matrix.vecMul_vecMul, hzero,
    Matrix.zero_vecMul]

end Agafonov

#print axioms Agafonov.window_word_nonexpansive
#print axioms Agafonov.window_pseudoMixes_contraction
#print axioms Agafonov.window_packed_pathwise
#print axioms Agafonov.window_emptyPseudoMixer_distance_zero
#print axioms Agafonov.window_extinct_absorbs
