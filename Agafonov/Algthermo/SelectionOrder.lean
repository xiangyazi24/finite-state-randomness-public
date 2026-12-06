module
public import Agafonov.Algthermo.AffineSelection
@[expose] public section

/-!
# Selection between affine orders

Finite-order Kamae–Weiss theory distinguishes the number of distinct slopes
from the number of cells tested. The null-kernel characterization also includes
the infinite order and imposes no independence between different sampling times.
-/

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

/-- An absent order bound permits every finite family. -/
def AtOrder {b : ℕ} : Option ℕ → (ℕ → Fin b) → Prop
  | none => JointAll
  | some h => JointNormal h

/-- Preservation on every finite source alphabet of size at least two. -/
def PreservesOrder (e : ℕ → ℕ) (src dst : Option ℕ) : Prop :=
  ∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, AtOrder src x → AtOrder dst (x ∘ e)

/-- Bounded scalar kernel whose affine product averages vanish on all admissible tests. -/
def NullKernel (h : Option ℕ) (v : ℕ → ℝ) : Prop :=
  (∃ C : ℝ, ∀ t, |v t| ≤ C) ∧ ∀ r, 0 < r → ∀ f : Fin r → AffineForm,
    Function.Injective f → (∀ j ∈ h, (Finset.univ.image (fun i => (f i).slope)).card ≤ j) →
    Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, ∏ i, v ((f i).cell t)) / N) atTop (𝓝 0)

/-- A kernel correlates with a bounded finite mask window. -/
def BiasedKernel (e : ℕ → ℕ) (h : Option ℕ) : Prop :=
  ∃ v : ℕ → ℝ, NullKernel h v ∧ ∃ D : ℕ, 0 < D ∧ ∃ G : (Fin D → Bool) → ℝ,
    0 < limsup (fun N : ℕ => |(∑ t ∈ Finset.range N,
      v t * G (fun i => Kamae1973.rangeIndicator e (t+i))) / N|) atTop

/-- The external null-kernel characterization of ordinary normal output. -/
def NullKernelSelectionStatement : Prop :=
  ∀ e, StrictMono e → Kamae1973.HasLinearGrowth e → ∀ h, (∀ j ∈ h, 0 < j) →
    (PreservesOrder e h (some 1) ↔ ¬ BiasedKernel e h)

/-- The finite and infinite orders genuinely have different preserving masks. -/
def OrderSeparationStatement : Prop :=
  (∃ e, StrictMono e ∧ Kamae1973.HasLinearGrowth e ∧ Kamae1973.ConditionFour e ∧
    ¬ ComparableRanks e) ∧
  (∃ e, StrictMono e ∧ Kamae1973.HasLinearGrowth e ∧ PreservesOrder e none none ∧
    ∀ h, 0 < h → ¬ PreservesOrder e (some h) (some 1))

/-- An infinite-order input needs only an order-two output test to force full preservation. -/
def InfiniteOrderSqueezeStatement : Prop :=
  ∀ e, StrictMono e → Kamae1973.HasLinearGrowth e → ∀ h, 2 ≤ h →
    (PreservesOrder e none (some h) ↔ PreservesOrder e none none)

/-- Finite mixed orders in the established range under positive natural density. -/
def MixedSelectionStatement : Prop :=
  ∀ e, StrictMono e → (∃ δ : ℝ, 0 < δ ∧ Tendsto (frequency (fun n => n ∈ Set.range e))
    atTop (𝓝 δ)) → ∀ h j : ℕ, 3 ≤ h → h ≤ j → j ≤ 2*h-2 →
    (PreservesOrder e (some j) (some h) ↔ Kamae1973.ConditionFour e ∧ ComparableRanks e)

/-- Extract exactly one point per adjacent pair using positive-index multiplicative signs. -/
def pairEnumerator (f : ℕ → Fin 2) (n : ℕ) : ℕ := 2*n + (f n).val

/-- The convention encodes the sign +1 by bit zero. -/
def MultiplicativeSelectionStatement : Prop :=
  ∀ f : ℕ → Fin 2, IsNormal f →
    (∀ m n : ℕ, 0 < m → 0 < n → f (m*n) = f m + f n) →
    PreservesOrder (pairEnumerator f) none none ∧
    ∀ h b : ℕ, 0 < h → 2 ≤ b → ∃ x : ℕ → Fin b,
      JointNormal h x ∧ ¬ IsNormal (x ∘ pairEnumerator f)

end

end Agafonov.Algthermo
