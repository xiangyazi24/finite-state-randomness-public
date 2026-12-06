module
public import Agafonov.Algthermo.Order.StretchSignNormalization
public import Agafonov.Algthermo.Order.StretchPhases
public import Agafonov.Algthermo.Order.StretchRootCounts
@[expose] public section

/-!
# Root observations of a multiplicative stretch

For item 7, Theorem 4, one finite vector of normalized root signs
suffices to read every active affine mask tuple. Its inactive entries
are set to zero before taking empirical laws.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A root is indexed by its original mask role and its normalized offset. -/
def StretchRoot {s : ℕ} (L : ℕ) (g : Fin s → AffineForm) :=
  Σ i : Fin s, (stretchRootOffsets L (g i).slope (g i).offset L.divisors : Type)

/-- The set of possible normalized roots is finite. -/
instance stretchRoot_fintype {s : ℕ} (L : ℕ) (g : Fin s → AffineForm) : Fintype (StretchRoot L g) := by
  unfold StretchRoot
  infer_instance

/-- The fixed affine address of a normalized root. -/
def stretchRootForm {s L : ℕ} (hL : 0 < L) (g : Fin s → AffineForm) (z : StretchRoot L g) : AffineForm :=
  ⟨L*(g z.1).slope, Nat.mul_pos hL (g z.1).positive, z.2.val⟩

/-- A root of a stretch and residue in the full set of windows. -/
def stretchRootAt {s L : ℕ} (g : Fin s → AffineForm) {a : ℕ} (ha : a ∈ L.divisors)
    (c : Fin a) (i : Fin s) : StretchRoot L g :=
  ⟨i, ⟨((L/a : ℕ) : ℤ)*(((g i).slope : ℤ)*c.val+(g i).offset),
    Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨c.val, Finset.mem_range.mpr c.isLt, rfl⟩⟩⟩⟩

/-- A root is active when its offset occurs in one of the active stretches. -/
def stretchRootActive {s L : ℕ} {g : Fin s → AffineForm} (V : Finset ℕ) (z : StretchRoot L g) : Prop :=
  z.2.val ∈ stretchRootOffsets L (g z.1).slope (g z.1).offset V

/-- A window in an active stretch reads only active roots. -/
theorem stretchRootAt_active {s L : ℕ} {g : Fin s → AffineForm} {a : ℕ} {ha : a ∈ L.divisors}
    {V : Finset ℕ} (h : a ∈ V) (c : Fin a) (i : Fin s) :
    stretchRootActive V (stretchRootAt g ha c i) :=
  Finset.mem_biUnion.mpr ⟨a, h, Finset.mem_image.mpr ⟨c.val, Finset.mem_range.mpr c.isLt, rfl⟩⟩

/-- Read an active root and use zero for the inactive root entries. -/
def stretchRootTape {s L : ℕ} (hL : 0 < L) (g : Fin s → AffineForm) (V : Finset ℕ)
    (m : ℕ → Fin 2) (t : ℕ) (z : StretchRoot L g) : Fin 2 :=
  if stretchRootActive V z then m ((stretchRootForm hL g z).cell t) else 0

/-- The normalized root bit recovers the bit at an active affine query. -/
theorem stretchRootTape_decodes {s L : ℕ} (hL : 0 < L) (g : Fin s → AffineForm)
    (m : ℕ → Fin 2) (hm : ∀ a b : ℕ, 0 < a → 0 < b → m (a*b) = m a + m b)
    {a : ℕ} (ha : a ∈ L.divisors) (c : Fin a) (i : Fin s) :
    ∀ᶠ t : ℕ in atTop, ∀ V : Finset ℕ, a ∈ V →
      m ((g i).cell (a*t+c.val)) = m (L/a) + stretchRootTape hL g V m t (stretchRootAt g ha c i) := by
  have H := multiplicative_sign_stretch_normalization m hm L hL (g i) (Nat.dvd_of_mem_divisors ha) c.val
  filter_upwards [H] with t ht V hv
  have hinj : Function.Injective kernelLetterSign := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [kernelLetterSign] at h ⊢ <;> norm_num at h
  apply hinj
  rw [letterSign_add, stretchRootTape, ite_eq_left (stretchRootAt_active hv c i)]
  exact ht

end

end Agafonov.Algthermo.Order
