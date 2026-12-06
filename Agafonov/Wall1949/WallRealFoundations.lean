module
public import Agafonov.UniformFrequency
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Data.Set.Countable
@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-! D. D. Wall, *Normal Numbers* (thesis, 1949), Introduction and Part One (line numbers refer
to the transcription in `sources/wall1949/body`): real fractional parts, one-based uniform
distribution of `f(1), f(2), ...`, base-`r` digits and cylinders, and Wall's six classes of
normal numbers. Digit positions are zero-based. -/

/-- Count Wall's observations f(1), ..., f(N) with fractional part ≤ t.
Wall (1949), Introduction, lines 22–24. -/
noncomputable def wallCDFCount (f : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℕ := by
  classical
  exact ((Finset.range N).filter
    (fun j => Int.fract (f (j + 1)) ≤ t)).card

/-- Count observations in a half-open interval [u,v).
This auxiliary convention avoids double-counting radix boundaries.
Wall (1949), Part One, lines 7–9. -/
noncomputable def wallIntervalCount
    (f : ℕ → ℝ) (N : ℕ) (u v : ℝ) : ℕ := by
  classical
  exact ((Finset.range N).filter
    (fun j =>
      u ≤ Int.fract (f (j + 1)) ∧
      Int.fract (f (j + 1)) < v)).card

/-- Exact point-mass count; used to formulate the boundary-null lemma.
Wall (1949), Part One, lines 7–9. -/
noncomputable def wallPointCount
    (f : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℕ := by
  classical
  exact ((Finset.range N).filter
    (fun j => Int.fract (f (j + 1)) = t)).card

/-- Wall's distribution-function definition of uniform distribution
modulo one, with inputs f(1),...,f(N) and closed left CDF.
Wall (1949), Introduction, lines 22–24. -/
def WallUD (f : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    Tendsto (fun N : ℕ => (wallCDFCount f N t : ℝ) / (N : ℝ))
      atTop (𝓝 t)

/-- Half-open interval formulation of uniform distribution. Its equivalence with `WallUD` is a
separate bridge theorem; it is not built into `WallUD`. Wall (1949), Part One, lines 7–9. -/
def WallIntervalUD (f : ℕ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    Tendsto (fun N : ℕ =>
      (wallIntervalCount f N u v : ℝ) / (N : ℝ))
      atTop (𝓝 (v - u))

/-- Digit at zero-based place n following the radix point.
The Nat floor modulo r chooses the canonical expansion ending in
zeros at radix rationals. Wall (1949), Introduction, lines 3–5. -/
noncomputable def wallDigit
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (n : ℕ) : Fin r :=
  ⟨Nat.floor ((r : ℝ) ^ (n + 1) * Int.fract x) % r,
    Nat.mod_lt _ (by omega)⟩

/-- Natural-number value of an oldest-to-newest radix-r word.
Wall (1949), Part One, lines 3–9. -/
def wallWordIndex (r k : ℕ) (w : Fin k → Fin r) : ℕ :=
  ∑ i : Fin k, (w i).val * r ^ (k - (i.val + 1))

/-- Membership in the exact half-open k-digit cylinder.
Wall (1949), Part One, lines 7–9. -/
def WallCylinder (r k : ℕ) (w : Fin k → Fin r)
    (y : ℝ) : Prop :=
  (wallWordIndex r k w : ℝ) / (r : ℝ) ^ k ≤ Int.fract y ∧
    Int.fract y <
      ((wallWordIndex r k w : ℝ) + 1) / (r : ℝ) ^ k

/-- Class I (simple normality): every one-letter digit frequency is
1/r; the digit stream is zero-based.
Wall (1949), Introduction, lines 26–28. -/
def WallClassI (r : ℕ) (hr : 2 ≤ r) (x : ℝ) : Prop :=
  ∀ d : Fin r,
    Tendsto
      (fun N : ℕ =>
        (Agafonov.blockCount (wallDigit r hr x) [d] N : ℝ) / (N : ℝ))
      atTop (𝓝 ((r : ℝ)⁻¹))

/-- Class II: the orbit x*r^j is UD for positive integer j.
Wall (1949), Introduction, lines 30–32. -/
def WallClassII (r : ℕ) (_hr : 2 ≤ r) (x : ℝ) : Prop :=
  WallUD (fun j : ℕ => x * (r : ℝ) ^ j)

/-- Class III (Borel's normality): UD along every positive integer
power step. Wall (1949), Introduction, lines 34–36. -/
def WallClassIII (r : ℕ) (_hr : 2 ≤ r) (x : ℝ) : Prop :=
  ∀ a : ℕ, 0 < a →
    WallUD (fun j : ℕ => x * (r : ℝ) ^ (a * j))

/-- Class IV (absolute normality): UD in every integer radix ≥ 2.
Wall (1949), Introduction, lines 38–42. -/
def WallClassIV (x : ℝ) : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    WallUD (fun j : ℕ => x * (r : ℝ) ^ j)

/-- The fixed countable family of real bases for Wall's Class V.
The additional requirement of all integer bases is explicitly imposed
in Wall (1949), Introduction, lines 44–46. -/
structure WallRealBaseFamily where
  carrier : Set ℝ
  countable : carrier.Countable
  gt_one : ∀ ρ : ℝ, ρ ∈ carrier → 1 < ρ
  contains_integer_bases : ∀ r : ℕ, 2 ≤ r → (r : ℝ) ∈ carrier

/-- Class V relative to an admissible countable family of real bases.
The transcription's Latin a in f_n(x)=a*ε_n^x is read as the fixed
real coefficient x (Greek alpha); scan comparison remains outstanding.
Wall (1949), Introduction, lines 44–46. -/
def WallClassV (R : WallRealBaseFamily) (x : ℝ) : Prop :=
  ∀ ρ : ℝ, ρ ∈ R.carrier →
    WallUD (fun j : ℕ => x * ρ ^ j)

/-- Class VI, supplied for completeness of the six-class hierarchy:
UD for every real base greater than one.
Wall (1949), Introduction, lines 48–50. -/
def WallClassVI (x : ℝ) : Prop :=
  ∀ ρ : ℝ, 1 < ρ →
    WallUD (fun j : ℕ => x * ρ ^ j)

end Agafonov.Wall1949
