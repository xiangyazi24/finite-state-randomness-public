module
public import Agafonov.Algthermo.Affine.MultiplicativeBoxes
@[expose] public section

/-!
# Dilation interiors for rational slope families

Separate generator slots for numerator and denominator make the
common multiplier and each of its rational images one-step products.
This supplies the dilation interior in note 35, Corollary B1.
-/

namespace Agafonov.Algthermo.Affine
noncomputable section

private theorem exponents_mem_box {I : Type*} [Fintype I] (g : I → ℕ) (n : ℕ)
    (e : I → Fin (n + 1)) : (∏ i, g i ^ (e i).val) ∈ multiplicativeBox g n := by
  classical
  exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩

private def dilationGenerators {J : Type*} (M : ℕ) (u v : J → ℕ) :
    (Unit ⊕ (Bool × J)) → ℕ
  | Sum.inl _ => M
  | Sum.inr (false, j) => v j
  | Sum.inr (true, j) => u j

private theorem product_generators {J : Type*} [Fintype J] (M : ℕ) (u v : J → ℕ)
    (e : (Unit ⊕ (Bool × J)) → Fin 2) :
    (∏ i, dilationGenerators M u v i ^ (e i).val) =
      M ^ (e (.inl ())).val *
        ((∏ j, v j ^ (e (.inr (false, j))).val) *
          ∏ j, u j ^ (e (.inr (true, j))).val) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [dilationGenerators, mul_comm]

/-- A common dilation box has a relatively large subset on which
every rational slope stays in the box and the modulus divides the dilation. -/
theorem exists_dilation_interior {J : Type*} [Fintype J] (M : ℕ) (hM : 0 < M)
    (u v : J → ℕ) (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ D E : Finset ℕ, D.Nonempty ∧ E ⊆ D ∧ (∀ a ∈ D, 0 < a) ∧
      (1 - ε) * (D.card : ℝ) ≤ E.card ∧
      ∀ a ∈ E, M ∣ a ∧ ∀ j, ∃ b ∈ D, v j * b = u j * a := by
  classical
  let g := dilationGenerators M u v
  let B := M * ∏ j, v j
  let germ (j : J) := M * ((∏ i ∈ Finset.univ.erase j, v i) * u j)
  have hg : ∀ i, 0 < g i := by
    rintro (_ | ⟨b, j⟩)
    · exact hM
    · cases b
      · exact hv j
      · exact hu j
  have hB : B ∈ multiplicativeBox g 1 := by
    let e : (Unit ⊕ (Bool × J)) → Fin 2
      | Sum.inl _ => 1
      | Sum.inr (false, _) => 1
      | Sum.inr (true, _) => 0
    have he : (∏ i, g i ^ (e i).val) = B := by
      dsimp only [g]
      rw [product_generators]
      simp [e, B]
    exact he ▸ exponents_mem_box g 1 e
  have hG (j : J) : germ j ∈ multiplicativeBox g 1 := by
    let e : (Unit ⊕ (Bool × J)) → Fin 2
      | Sum.inl _ => 1
      | Sum.inr (false, i) => if i = j then 0 else 1
      | Sum.inr (true, i) => if i = j then 1 else 0
    have hden :
        (∏ i : J, v i ^ (e (.inr (false, i))).val) =
          ∏ i ∈ Finset.univ.erase j, v i := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      simp only [e, ite_eq_left rfl, Fin.val_zero, pow_zero, mul_one]
      exact Finset.prod_congr rfl fun i hi => by
        simp [(Finset.mem_erase.mp hi).1]
    have hnum : (∏ i : J, u i ^ (e (.inr (true, i))).val) = u j := by
      rw [Finset.prod_eq_single j]
      · simp [e]
      · intro i _ hij
        simp [e, hij]
      · simp
    have he : (∏ i, g i ^ (e i).val) = germ j := by
      dsimp only [g]
      rw [product_generators, hnum, hden]
      simp [germ, e]
    exact he ▸ exponents_mem_box g 1 e
  obtain ⟨D, E, hD, hED, hpos, hcard, hInterior⟩ :=
    exists_relative_dilation_interior g hg M B germ hB (dvd_mul_right _ _) hG ε hε hε'
  refine ⟨D, E, hD, hED, hpos, hcard, ?_⟩
  intro a ha
  obtain ⟨hMa, b, rfl, hb⟩ := hInterior a ha
  refine ⟨hMa, fun j => ⟨germ j * b, hb j, ?_⟩⟩
  have he : (∏ i ∈ Finset.univ.erase j, v i) * v j = ∏ i, v i :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  dsimp only [germ, B]
  rw [← he]
  ac_rfl

end

end Agafonov.Algthermo.Affine
