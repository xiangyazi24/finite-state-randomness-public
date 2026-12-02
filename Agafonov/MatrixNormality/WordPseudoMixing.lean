import Agafonov.MatrixNormality.ProjectiveMixing
import Agafonov.MatrixNormality.StableCapitalGrowth
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Pseudo-mixing words of a matrix family

Bienvenu, Cifuentes and Gimbert define the support action of a word and
pseudo-mixing words for a finite family of nonnegative matrices (arXiv
2604.12457, Section 3.3). The compiled projective contraction is stated for a
single matrix (`PseudoMixes`); this module transports it to words through
`wordMatrix`: the product of a concatenation, the support action and its
composition law, the row-support identity, the characterization of
pseudo-mixing by support actions, and stability of pseudo-mixing under
repetition of the word.
-/

namespace Agafonov

/-- A finite word pseudo-mixes a support when its product matrix
pseudo-mixes that support. Bienvenu–Cifuentes–Gimbert, §3.3. -/
def WordPseudoMixes {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (w : Fin N → Fin q) : Prop :=
  PseudoMixes (wordMatrix M w) E

/-- The coordinates reachable by a positive matrix entry from a support.
Bienvenu–Cifuentes–Gimbert, support action, §3.3. -/
noncomputable def supportStep {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (w : Fin N → Fin q) : Finset (Fin m) :=
  Finset.univ.filter (fun j => ∃ i ∈ E, 0 < wordMatrix M w i j)

private theorem supportStep_mem {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (w : Fin N → Fin q) (j : Fin m) :
    j ∈ supportStep M E w ↔
      ∃ i ∈ E, 0 < wordMatrix M w i j := by
  classical
  simp [supportStep]

private theorem supportStep_singleton_mem {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (w : Fin N → Fin q) (j : Fin m) :
    j ∈ supportStep M {i} w ↔ 0 < wordMatrix M w i j := by
  classical
  simp [supportStep]

private theorem supportStep_empty {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : Fin N → Fin q) :
    supportStep M ∅ w = ∅ := by
  classical
  ext j
  simp [supportStep]

/-- Concatenation of finite words corresponds to matrix
multiplication in reading order. -/
theorem wordMatrix_append {q m N K : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : Fin N → Fin q) (w' : Fin K → Fin q) :
    wordMatrix M (Fin.append w w') =
      wordMatrix M w * wordMatrix M w' := by
  unfold wordMatrix
  rw [List.ofFn_comp' (Fin.append w w') M,
      List.ofFn_fin_append, List.map_append, List.prod_append,
      ← List.ofFn_comp' w M, ← List.ofFn_comp' w' M]

private theorem matrixProduct_pos {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (i j : Fin m) :
    0 < (A * B) i j ↔ ∃ k, 0 < A i k ∧ 0 < B k j := by
  change 0 < Matrix.vecMul (A i) B j ↔
    ∃ k, 0 < A i k ∧ 0 < B k j
  exact row_support_vecMul B (A i) hB (hA i) j

/-- The support action of a concatenation is the composition of
the two support actions. Bienvenu–Cifuentes–Gimbert, §3.3. -/
theorem supportStep_append {q m N K : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m))
    (w : Fin N → Fin q) (w' : Fin K → Fin q) :
    supportStep M E (Fin.append w w') =
      supportStep M (supportStep M E w) w' := by
  classical
  ext j
  simp only [supportStep_mem, wordMatrix_append]
  constructor
  · rintro ⟨i, hi, hij⟩
    obtain ⟨k, hik, hkj⟩ :=
      (matrixProduct_pos (wordMatrix M w) (wordMatrix M w')
        (wordMatrix_nonneg M hM w) (wordMatrix_nonneg M hM w') i j).mp hij
    exact ⟨k, ⟨i, hi, hik⟩, hkj⟩
  · rintro ⟨k, ⟨i, hi, hik⟩, hkj⟩
    exact ⟨i, hi,
      (matrixProduct_pos (wordMatrix M w) (wordMatrix M w')
        (wordMatrix_nonneg M hM w) (wordMatrix_nonneg M hM w') i j).mpr
        ⟨k, hik, hkj⟩⟩

/-- Acting by a word on the positive support of a nonnegative row
returns exactly the positive support of the resulting row.
Bienvenu–Cifuentes–Gimbert, Lemma 12 and §3.3. -/
theorem supportStep_vecMul {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i)
    (w : Fin N → Fin q) :
    supportStep M (Finset.univ.filter (fun i => 0 < u i)) w =
      Finset.univ.filter
        (fun j => 0 < Matrix.vecMul u (wordMatrix M w) j) := by
  classical
  ext j
  rw [supportStep_mem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact
    (row_support_vecMul (wordMatrix M w) u
      (wordMatrix_nonneg M hM w) hu j).symm

/-- A word pseudo-mixes a support precisely if the whole support
is invariant and each of its singleton rows either reaches the
whole support or dies. Bienvenu–Cifuentes–Gimbert, §3.3. -/
theorem wordPseudoMixes_iff {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (w : Fin N → Fin q) :
    WordPseudoMixes M E w ↔
      supportStep M E w = E ∧
        ∀ i ∈ E, supportStep M {i} w = E ∨ supportStep M {i} w = ∅ := by
  constructor
  · intro hw
    change PseudoMixes (wordMatrix M w) E at hw
    refine ⟨?_, ?_⟩
    · apply Finset.ext
      intro j
      exact (supportStep_mem M E w j).trans (hw.1 j)
    · intro i hi
      rcases hw.2 i hi with hrow | hzero
      · left
        apply Finset.ext
        intro j
        exact (supportStep_singleton_mem M i w j).trans (hrow j)
      · right
        apply Finset.ext
        intro j
        simp [supportStep_singleton_mem, hzero j]
  · rintro ⟨hfix, hrow⟩
    change PseudoMixes (wordMatrix M w) E
    refine ⟨?_, ?_⟩
    · intro j
      simpa only [hfix] using (supportStep_mem M E w j).symm
    · intro i hi
      rcases hrow i hi with hfull | hdead
      · left
        intro j
        simpa only [hfull] using
          (supportStep_singleton_mem M i w j).symm
      · right
        intro j
        have hnot : ¬ 0 < wordMatrix M w i j := by
          intro hp
          have hj : j ∈ supportStep M {i} w :=
            (supportStep_singleton_mem M i w j).mpr hp
          have hempty : j ∈ (∅ : Finset (Fin m)) := by
            simpa only [hdead] using hj
          simp at hempty
        exact le_antisymm (le_of_not_gt hnot)
          (wordMatrix_nonneg M hM w i j)

/-- The k-fold repetition of a word, with the word-length index
tracking every repeated block. -/
def wordRepeat {q N : ℕ} (w : Fin N → Fin q) :
    (k : ℕ) → Fin (N * k) → Fin q
  | 0 => Fin.elim0
  | k + 1 => Fin.append (wordRepeat w k) w

/-- The matrix of a repeated word is the corresponding matrix power. -/
theorem wordMatrix_repeat {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : Fin N → Fin q) (k : ℕ) :
    wordMatrix M (wordRepeat w k) = wordMatrix M w ^ k := by
  induction k with
  | zero =>
      simp [wordMatrix]
  | succ k ih =>
      change wordMatrix M (Fin.append (wordRepeat w k) w) =
        wordMatrix M w ^ (k + 1)
      rw [pow_succ, wordMatrix_append, ih]

private theorem wordPseudoMixes_append {q m N K : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m))
    (w : Fin N → Fin q) (w' : Fin K → Fin q)
    (hw : WordPseudoMixes M E w)
    (hw' : WordPseudoMixes M E w') :
    WordPseudoMixes M E (Fin.append w w') := by
  obtain ⟨hfix, hrows⟩ := (wordPseudoMixes_iff M hM E w).mp hw
  obtain ⟨hfix', _hrows'⟩ := (wordPseudoMixes_iff M hM E w').mp hw'
  apply (wordPseudoMixes_iff M hM E (Fin.append w w')).mpr
  constructor
  · rw [supportStep_append M hM E w w', hfix, hfix']
  · intro i hi
    rcases hrows i hi with hfull | hdead
    · left
      rw [supportStep_append M hM {i} w w', hfull, hfix']
    · right
      rw [supportStep_append M hM {i} w w', hdead,
        supportStep_empty M w']

/-- A positive repetition of a pseudo-mixing word is again
pseudo-mixing, including the empty-support case.
Bienvenu–Cifuentes–Gimbert, §3.3. -/
theorem wordPseudoMixes_repeat {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (w : Fin N → Fin q)
    (hw : WordPseudoMixes M E w) (k : ℕ) (hk : 1 ≤ k) :
    WordPseudoMixes M E (wordRepeat w k) := by
  have hpos :
      ∀ t : ℕ, WordPseudoMixes M E (wordRepeat w (t + 1)) := by
    intro t
    induction t with
    | zero =>
        change WordPseudoMixes M E (wordRepeat w 1)
        simpa only [WordPseudoMixes, wordMatrix_repeat, pow_one] using hw
    | succ t ih =>
        change WordPseudoMixes M E
          (Fin.append (wordRepeat w (t + 1)) w)
        exact wordPseudoMixes_append M hM E
          (wordRepeat w (t + 1)) w ih hw
  cases k with
  | zero =>
      omega
  | succ t =>
      exact hpos t

end Agafonov

#print axioms Agafonov.wordMatrix_append
#print axioms Agafonov.supportStep_append
#print axioms Agafonov.supportStep_vecMul
#print axioms Agafonov.wordPseudoMixes_iff
#print axioms Agafonov.wordMatrix_repeat
#print axioms Agafonov.wordPseudoMixes_repeat
