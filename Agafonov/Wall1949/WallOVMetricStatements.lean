module
public import Agafonov.Wall1949.WallOVProduct
public import Agafonov.Wall1949.WallOVSignedBounds
public import Agafonov.Wall1949.WallRealFoundations
@[expose] public section

/-!
# The three almost-everywhere properties of the base beta

For the Riesz-product counterexample to integer translation in Wall's
Class V (Wall 1949, Part Two), one base beta in (10, 11) is chosen once so
that three metric properties hold simultaneously. This file only states them;
each is proved almost everywhere on (10, 11) in its own module.

* the powers beta^n are uniformly distributed modulo one;
* relative separation: for every integer h at least two, the distance from
  -h to every signed expansion with digits in {-1, 0, 1}, whatever its top
  exponent, is bounded below by a positive constant depending on beta and h;
* integer-difference separation: for every integer base b at least two and
  every h at least one, for large n and all 1 <= m < n, every finite signed
  polynomial in beta with exponents at least one stays farther than
  B^(1/4) from -B, where B = h (b^n - b^m).
-/

namespace Agafonov.Wall1949

open MeasureTheory

/-- Relative separation of the base from the integers h >= 2. -/
def RelativeSeparation (β : ℝ) : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∃ δ : ℝ, 0 < δ ∧
    ∀ (s : ℤ) (σ : ℕ → ℤ), IsSigned σ →
      δ ≤ |(h : ℝ) + signedValue β s σ|

/-- Separation of finite signed polynomials in beta from integer-base
differences. -/
def IntegerDifferenceSeparation (β : ℝ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ h : ℕ, 1 ≤ h → ∃ n0 : ℕ,
    ∀ n m : ℕ, n0 ≤ n → 1 ≤ m → m < n →
      ∀ (σ : ℕ → ℤ) (L : ℕ), IsSigned σ →
        ((h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m)) ^ (1 / 4 : ℝ) <
          |(h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m) +
            ∑ j ∈ Finset.range L, (σ j : ℝ) * β ^ (j + 1)|

/-- The powers of beta are uniformly distributed modulo one for almost
every beta in (10, 11). -/
def MetricBasePowers : Prop :=
  ∀ᵐ β ∂(volume.restrict G), WallUD (fun n : ℕ => β ^ n)

/-- Relative separation holds for almost every beta in (10, 11). -/
def MetricRelativeSeparation : Prop :=
  ∀ᵐ β ∂(volume.restrict G), RelativeSeparation β

/-- Integer-difference separation holds for almost every beta in
(10, 11). -/
def MetricIntegerSeparation : Prop :=
  ∀ᵐ β ∂(volume.restrict G), IntegerDifferenceSeparation β

end Agafonov.Wall1949
