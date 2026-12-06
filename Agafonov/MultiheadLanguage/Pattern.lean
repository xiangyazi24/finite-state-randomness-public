module
public import Agafonov.MultiheadLanguage.Model
@[expose] public section

/-!
# Runs and patterns of one-way multi-head automata

Definitions for the lower bound of Yao and Rivest, *k+1 heads are better than k*,
J. ACM 25 (1978), Theorem 1 (Section 2, the definition of patterns).

A *run* on a word is a finite list of configurations in which consecutive entries are related by
`Step`. A *layout* is a function `ty : ℕ → ℕ` assigning to every cell its interval number (the
*type* of a position). The *type vector* of a configuration lists the types of its heads. The
*pattern* of a run keeps its first configuration and, afterwards, exactly those configurations
whose type vector differs from the type vector of the last configuration kept. The pattern is a
list of configuration values; no time stamps are recorded (audit item E12 of the paper phase).
-/

namespace Agafonov.MultiheadLanguage

variable {α : Type} {k q : ℕ}

/-- A finite computation of `A` on `w`: consecutive configurations are related by `Step`. -/
def IsRun (sense : Bool) (A : Machine α k q) (w : List α) (ρ : List (Config k q)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < ρ.length), Step sense A w ρ[i] ρ[i + 1]

/-- The type vector of a configuration for the layout `ty`. -/
def typeVec (ty : ℕ → ℕ) (c : Config k q) : Fin k → ℕ :=
  fun i => ty (c.pos i)

/-- The configurations of the tail kept after the configuration `c`: those whose type vector
differs from the type vector of the last kept configuration. -/
def patternAux (ty : ℕ → ℕ) : Config k q → List (Config k q) → List (Config k q)
  | _, [] => []
  | c, d :: l =>
    if typeVec ty d = typeVec ty c then patternAux ty c l else d :: patternAux ty d l

/-- The pattern of a run for the layout `ty`. -/
def pattern (ty : ℕ → ℕ) : List (Config k q) → List (Config k q)
  | [] => []
  | c :: l => c :: patternAux ty c l

end Agafonov.MultiheadLanguage
