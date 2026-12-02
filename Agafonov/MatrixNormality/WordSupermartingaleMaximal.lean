import Agafonov.MatrixNormality.CaseTwoClaimFiveProbability

/-!
# All-horizons maximal inequality for word supermartingales

Bienvenu, Cifuentes and Gimbert (arXiv 2604.12457v1), Theorem 14,
p. 13: for a nonnegative supermartingale `D` on words over a `q`-letter
alphabet and `C > 0`, the uniform Bernoulli probability that `D` ever
reaches `C` along an infinite sequence is at most `min 1 (D [] / C)`.
The printed bound `1 / C` needs the initial capital and the cap at one
(erratum E-T14-CAP in `docs/bcg2026/ERRATA.md`).

The finite-horizon form is `wordSupermartingale_maximal`. Here the
hitting event is written as the increasing union of its finite-horizon
truncations, each of which is a prefix event whose measure is its
finite-word probability (`caseTwo_uniformPrefix_measure`); continuity of
the measure from below gives the all-horizons bound.
-/

namespace Agafonov

open MeasureTheory Filter Topology

/-- The event that the capital reaches the threshold `C` by time `n`. -/
def wordSupermartingaleHitEvent {q : ℕ}
    (D : List (Fin q) → ℝ) (C : ℝ) (n : ℕ) :
    Set (ℕ → Fin q) :=
  {x | ∃ k : ℕ, k ≤ n ∧ C ≤ D (prefixList x k)}

/-- Finite-horizon hitting events increase with the horizon. -/
theorem wordSupermartingaleHitEvent_mono {q : ℕ}
    (D : List (Fin q) → ℝ) (C : ℝ) :
    Monotone (wordSupermartingaleHitEvent D C) := by
  intro n m hnm x hx
  obtain ⟨k, hk, hC⟩ := hx
  exact ⟨k, le_trans hk hnm, hC⟩

/-- The all-times hitting event is the union of the finite-horizon
events. -/
theorem wordSupermartingaleHitEvent_iUnion {q : ℕ}
    (D : List (Fin q) → ℝ) (C : ℝ) :
    {x : ℕ → Fin q | ∃ k : ℕ, C ≤ D (prefixList x k)} =
      ⋃ n : ℕ, wordSupermartingaleHitEvent D C n := by
  ext x
  constructor
  · rintro ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, k, le_rfl, hk⟩
  · intro hx
    obtain ⟨n, k, _, hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨k, hk⟩

/-- For `k ≤ n`, the length-`k` prefix of the first `n` letters of a
sequence is its length-`k` prefix. -/
theorem wordPrefix_restrict_eq_prefixList {q : ℕ} (x : ℕ → Fin q)
    {k n : ℕ} (hk : k ≤ n) :
    wordPrefix (fun i : Fin n => x i) k = prefixList x k := by
  apply List.ext_getElem
  · simp [wordPrefix, prefixList, hk]
  · intro i _ _
    simp [wordPrefix, prefixList]

/-- The finite-horizon hitting event is the prefix event of its
finite-word predicate. -/
theorem wordSupermartingaleHitEvent_eq_prefixEvent {q : ℕ}
    (D : List (Fin q) → ℝ) (C : ℝ) (n : ℕ) :
    wordSupermartingaleHitEvent D C n =
      {x : ℕ → Fin q |
        (fun w : Fin n → Fin q => ∃ k ≤ n, C ≤ D (wordPrefix w k))
          (fun i : Fin n => x i)} := by
  ext x
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, by rwa [wordPrefix_restrict_eq_prefixList x hk]⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, by rwa [wordPrefix_restrict_eq_prefixList x hk] at h⟩

/-- Theorem 14 of Bienvenu–Cifuentes–Gimbert (2026), all horizons,
in the corrected form of erratum E-T14-CAP: under the uniform
Bernoulli measure, a nonnegative word supermartingale ever reaches
`C > 0` with probability at most `min 1 (D [] / C)`. -/
theorem wordSupermartingale_maximal_allHorizons {q : ℕ} (hq : 0 < q)
    (D : List (Fin q) → ℝ) (hD : IsWordSupermartingale D)
    (hnn : ∀ w, 0 ≤ D w) (C : ℝ) (hC : 0 < C) :
    (LetterDistribution.uniform q hq).bernoulli
        {x : ℕ → Fin q | ∃ k : ℕ, C ≤ D (prefixList x k)} ≤
      ENNReal.ofReal (min 1 (D [] / C)) := by
  rw [wordSupermartingaleHitEvent_iUnion]
  have ht := tendsto_measure_iUnion_atTop
    (μ := (LetterDistribution.uniform q hq).bernoulli)
    (wordSupermartingaleHitEvent_mono D C)
  refine le_of_tendsto' ht (fun n => ?_)
  rw [Function.comp_apply, wordSupermartingaleHitEvent_eq_prefixEvent,
    caseTwo_uniformPrefix_measure hq n
      (fun w : Fin n → Fin q => ∃ k ≤ n, C ≤ D (wordPrefix w k))]
  exact ENNReal.ofReal_le_ofReal
    (wordSupermartingale_maximal hq D hD hnn C hC n)

#print axioms Agafonov.wordPrefix_restrict_eq_prefixList
#print axioms Agafonov.wordSupermartingaleHitEvent_eq_prefixEvent
#print axioms Agafonov.wordSupermartingale_maximal_allHorizons

end Agafonov
