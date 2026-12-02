import Agafonov.MultiheadHierarchyCommon
import Agafonov.MultiheadHierarchyEnumeration
import Agafonov.MultiheadEventualAvoidance
import Agafonov.MultiheadHierarchySummable

/-!
# Almost-sure hierarchy streams from summable bad-prefix families

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
arXiv:2509.22912v2, Theorem 5.1, items 4.2a, 4.3, and 5.4.

A bad family assigns a summable set of forbidden Boolean prefixes to
each finite rational multi-head gambler code. The good-prefix recurrence
bounds the capital of the coded gambler on every sufficiently late
nonforbidden prefix. Countable eventual avoidance selects one Boolean
source stream that works for every code. The recurrence then transfers
to every finite-state gambler and gives the lower bound one for both
multi-head dimensions of the resulting hierarchy stream.
-/

namespace Agafonov

/-- A summable family of forbidden prefixes and its capital recurrence
for one validated rational gambler code.

The recurrence is required only after `start`, and only when the
length-`n+1` prefix is not forbidden. Its capital is the explicit
initial-capital-one finite capital of the code gambler, evaluated on
the corresponding prefix of the chosen stream (Theorems 5.1 and 6.1). -/
structure StreamBadFamily {h : ℕ} (c : Code (h - 1))
    (stream : (ℕ → Bool) → ℕ → Fin 2) where
  gamma : ℚ
  gamma_nonneg : 0 ≤ gamma
  gamma_lt : gamma < 1
  start : ℕ
  Bad : (n : ℕ) → Finset (Fin (n + 1) → Bool)
  summable : Summable
    (fun n => MultiheadEventualAvoidance.fraction (n + 1) (Bad n))
  good_rec : ∀ (R : ℕ → Bool) n, start ≤ n →
    MultiheadEventualAvoidance.pfx R (n + 1) ∉ Bad n →
    let Y := stream R
    let D := fun N => c.G.finiteCapital 1 (prefixList Y N)
    D (n + 1) ≤ D (blockStart gamma n) *
      (2 : ℝ) ^ ((c.eta : ℝ) *
        ((n : ℝ) - (⌊(gamma : ℝ) * (n : ℝ)⌋₊ : ℝ)))

/-- A forbidden-prefix family for the full hierarchy stream (Theorem 5.1). -/
abbrev BadFamily {h : ℕ} (c : Code (h - 1)) :=
  StreamBadFamily c (hierarchyStream h)

/-- One Boolean source eventually avoids the forbidden prefixes of
every rational gambler code.

The family is fixed before the source is selected. Countable
eventual avoidance is applied to the enumeration, and surjectivity
of the enumeration transfers the conclusion to every code. -/
theorem one_source {h : ℕ}
    {stream : Code (h - 1) → (ℕ → Bool) → ℕ → Fin 2}
    (Fams : (c : Code (h - 1)) → StreamBadFamily c (stream c)) :
    ∃ R : ℕ → Bool, ∀ c : Code (h - 1), ∃ n₀ : ℕ,
      ∀ n, n₀ ≤ n →
        MultiheadEventualAvoidance.pfx R (n + 1) ∉ (Fams c).Bad n := by
  let N : ℕ → ℕ → ℕ := fun _ n => n + 1
  let Bad : (i n : ℕ) → Finset (Fin (N i n) → Bool) :=
    fun i n => (Fams (enumerate (h - 1) i)).Bad n
  have hsum : ∀ i, Summable (fun n =>
      MultiheadEventualAvoidance.fraction (N i n) (Bad i n)) := by
    intro i
    exact (Fams (enumerate (h - 1) i)).summable
  obtain ⟨R, havoid⟩ :=
    MultiheadEventualAvoidance.avoidEventually N Bad hsum
  refine ⟨R, ?_⟩
  intro c
  obtain ⟨i, rfl⟩ := enumerate_surjective (h - 1) c
  obtain ⟨n₀, hn₀⟩ := havoid i
  refine ⟨n₀, ?_⟩
  intro n hn
  have hword := hn₀ n hn
  exact hword

/-- Eventual avoidance of the coded bad prefixes yields the capital recurrence
for the underlying gambler (Theorems 5.1 and 6.1). -/
theorem StreamBadFamily.capitalRec {h t q : ℕ}
    {stream : (ℕ → Bool) → ℕ → Fin 2}
    (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) (h - 1)) (eta : ℚ) (heta : 0 < eta)
    (B : StreamBadFamily (fromG G eta heta : Code (h - 1)) stream)
    (R : ℕ → Bool) (avoidStart : ℕ)
    (havoid : ∀ n, avoidStart ≤ n →
      MultiheadEventualAvoidance.pfx R (n + 1) ∉ B.Bad n) :
    ∃ (gamma : ℝ) (n₀ : ℕ), 0 ≤ gamma ∧ gamma < 1 ∧
      CapitalRec gamma (eta : ℝ) n₀
        (fun N => G.finiteCapital 1 (prefixList (stream R) N)) := by
  refine ⟨(B.gamma : ℝ), max B.start avoidStart, ?_, ?_, ?_⟩
  · exact_mod_cast B.gamma_nonneg
  · exact_mod_cast B.gamma_lt
  · intro n hn
    have hstart : B.start ≤ n := (le_max_left B.start avoidStart).trans hn
    have hgood := havoid n ((le_max_right B.start avoidStart).trans hn)
    have hcoded := B.good_rec R n hstart hgood
    change (fromG G eta heta).G.finiteCapital 1 (prefixList (stream R) (n + 1)) ≤
      (fromG G eta heta).G.finiteCapital 1 (prefixList (stream R) (blockStart B.gamma n)) *
        (2 : ℝ) ^ ((eta : ℝ) * ((n : ℝ) - (⌊(B.gamma : ℝ) * (n : ℝ)⌋₊ : ℝ)))
      at hcoded
    simp only [fromG_finiteCapital] at hcoded
    exact hcoded

/-- A summable bad family for every rational code yields one hierarchy
stream whose success parameters, Hausdorff dimension, and strong
dimension all have lower bound one.

The family itself is a hypothesis; this theorem performs the
countable avoidance and the capital-recurrence transfer. -/
theorem exists_hierarchyStream_lower_of_badFamily
    (h : ℕ) (hh : 1 ≤ h)
    (fam : ∀ c : Code (h - 1), BadFamily c) :
    ∃ R : ℕ → Bool,
      Multihead.successParameters h
        ({hierarchyStream h R} : Set (ℕ → Fin 2)) ⊆ Set.Ici 1 ∧
      1 ≤ Multihead.dimH h
        ({hierarchyStream h R} : Set (ℕ → Fin 2)) ∧
      1 ≤ Multihead.DimH h
        ({hierarchyStream h R} : Set (ℕ → Fin 2)) := by
  obtain ⟨R, havoid⟩ := one_source fam
  let Y : ℕ → Fin 2 := hierarchyStream h R
  have hrecurrences :
      ∀ (t q : ℕ)
        (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) (h - 1))
        (eta : ℚ), 0 < eta →
          ∃ (gamma : ℝ) (n₀ : ℕ),
            0 ≤ gamma ∧ gamma < 1 ∧
              CapitalRec gamma (eta : ℝ) n₀
                (fun N => G.finiteCapital 1 (prefixList Y N)) := by
    intro t q G eta heta
    let c : Code (h - 1) := fromG G eta heta
    obtain ⟨avoidStart, havoidB⟩ := havoid c
    exact (fam c).capitalRec G eta heta R avoidStart havoidB
  exact ⟨R, lower_dimensions_of_recurrences h hh Y hrecurrences⟩

#print axioms Agafonov.one_source
#print axioms Agafonov.StreamBadFamily.capitalRec
#print axioms Agafonov.exists_hierarchyStream_lower_of_badFamily
