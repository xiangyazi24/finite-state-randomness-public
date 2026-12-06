module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Multiplicative dilation boxes

A polynomially bounded product family has successive boxes with
arbitrarily small relative growth. This gives the finite dilation
sets required by the affine-past entropy upper estimate (note 35,
Corollary B1).
-/

namespace Agafonov.Algthermo.Affine
open Filter Topology
noncomputable section

/-- Products with one bounded exponent per generator slot. -/
def multiplicativeBox {I : Type*} [Fintype I] (g : I → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ : Finset (I → Fin (n+1))).image (fun e => ∏ i, g i ^ (e i).val)

/-- The zero exponent vector represents one in every box. -/
theorem one_mem_multiplicativeBox {I : Type*} [Fintype I] (g : I → ℕ) (n : ℕ) :
    1 ∈ multiplicativeBox g n := by
  classical
  exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, by simp⟩

/-- Each box has at most polynomially many distinct products. -/
theorem card_multiplicativeBox_le {I : Type*} [Fintype I] (g : I → ℕ) (n : ℕ) :
    (multiplicativeBox g n).card ≤ (n+1) ^ Fintype.card I := by
  classical
  unfold multiplicativeBox
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (I → Fin (n+1))))
      (f := fun e => ∏ i, g i ^ (e i).val))

/-- Adding exponent vectors places products in the sum-size box. -/
theorem mul_mem_multiplicativeBox {I : Type*} [Fintype I] (g : I → ℕ)
    {n m a b : ℕ} (ha : a ∈ multiplicativeBox g n) (hb : b ∈ multiplicativeBox g m) :
    a * b ∈ multiplicativeBox g (n+m) := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image.mpr ⟨fun i => ⟨(e i).val + (f i).val, ?_⟩,
    Finset.mem_univ _, ?_⟩
  · have h₁ := (e i).isLt
    have h₂ := (f i).isLt
    omega
  · simp only [pow_add, Finset.prod_mul_distrib]

/-- Positive generators give positive members. -/
theorem pos_of_mem_multiplicativeBox {I : Type*} [Fintype I]
    (g : I → ℕ) (hg : ∀ i, 0 < g i) {n a : ℕ}
    (ha : a ∈ multiplicativeBox g n) : 0 < a := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.prod_pos fun i _ => pow_pos (hg i) _

/-- Successive polynomial-size boxes can have arbitrarily small
relative growth, with repeated product representations allowed. -/
theorem exists_multiplicativeBox_slow_growth {I : Type*} [Fintype I]
    (g : I → ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ n, (1 - ε) * ((multiplicativeBox g (n+1)).card : ℝ) ≤
      ((multiplicativeBox g n).card : ℝ) := by
  by_contra! h
  let a (n : ℕ) : ℝ := ((multiplicativeBox g n).card : ℝ)
  let u := (1 - ε)⁻¹
  have hpos : 0 < 1 - ε := sub_pos.mpr hε'
  have hu : 1 < u := by
    rw [show u = 1 / (1 - ε) from (one_div _).symm]
    exact (lt_div_iff₀ hpos).mpr (by linarith)
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hstep (n : ℕ) : u * a n ≤ a (n+1) := by
    have hn : a n < (1-ε) * a (n+1) := h n
    rw [show u * a n = a n / (1 - ε) by simp only [u, div_eq_mul_inv, mul_comm]]
    apply (div_le_iff₀ hpos).mpr
    exact hn.le.trans_eq (mul_comm _ _)
  have hlower (n : ℕ) : u^n ≤ a n := by
    induction n with
    | zero =>
      rw [pow_zero]
      have h₁ : 1 ≤ (multiplicativeBox g 0).card :=
        Finset.card_pos.mpr ⟨1, one_mem_multiplicativeBox g 0⟩
      change (1 : ℝ) ≤ ((multiplicativeBox g 0).card : ℝ)
      exact_mod_cast h₁
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hu0.le).trans (hstep n)
  have hlim : Tendsto
      (fun n : ℕ => ((n+1 : ℕ) : ℝ) ^ Fintype.card I / u^n) atTop (𝓝 0) := by
    have H := (tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card I) hu).comp
      (tendsto_add_atTop_nat 1)
    rw [← mul_zero u]
    refine (H.const_mul u).congr fun n => ?_
    simp only [Function.comp_apply, pow_succ', Nat.cast_add, Nat.cast_one]
    field_simp [hu0.ne', pow_ne_zero _ hu0.ne']
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  have hupper : a n ≤ ((n+1 : ℕ) : ℝ) ^ Fintype.card I := by
    dsimp only [a]
    exact_mod_cast card_multiplicativeBox_le g n
  have H := (one_le_div (pow_pos hu0 n)).mpr ((hlower n).trans hupper)
  exact (not_le_of_gt hn) H

/-- If the modulus divides a box multiplier and each slope carries
that multiplier to another member of the first box, a nearly full
box admits all the slope operations and the modulus constraint. -/
theorem exists_relative_dilation_interior {I J : Type*} [Fintype I]
    (g : I → ℕ) (hg : ∀ i, 0 < g i) (M B₀ : ℕ) (μ : J → ℕ)
    (hB₀ : B₀ ∈ multiplicativeBox g 1) (hM : M ∣ B₀)
    (hμ : ∀ j, μ j ∈ multiplicativeBox g 1)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ D E : Finset ℕ, D.Nonempty ∧ E ⊆ D ∧ (∀ a ∈ D, 0 < a) ∧
      (1-ε) * (D.card : ℝ) ≤ E.card ∧
      ∀ a ∈ E, M ∣ a ∧ ∃ b, a = B₀ * b ∧ ∀ j, μ j * b ∈ D := by
  classical
  obtain ⟨n, hn⟩ := exists_multiplicativeBox_slow_growth g ε hε hε'
  let D := multiplicativeBox g (n+1)
  let E := (multiplicativeBox g n).image (fun a => B₀ * a)
  have hb : 0 < B₀ := pos_of_mem_multiplicativeBox g hg hB₀
  have hsubset : E ⊆ D := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa only [Nat.add_comm 1 n] using mul_mem_multiplicativeBox g hB₀ hb
  have hc : E.card = (multiplicativeBox g n).card := by
    apply Finset.card_image_of_injective
    intro a b he
    have hB : (B₀ : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
    have hmul : (B₀ : ℤ) * (a : ℤ) = (B₀ : ℤ) * (b : ℤ) := by exact_mod_cast he
    exact_mod_cast (Int.mul_eq_mul_left_iff hB).mp hmul
  refine ⟨D, E, ⟨1, one_mem_multiplicativeBox g _⟩, hsubset,
    fun _ h => pos_of_mem_multiplicativeBox g hg h, ?_, ?_⟩
  · rw [hc]
    exact hn
  · intro a ha
    obtain ⟨b, hmem, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨hM.trans (dvd_mul_right _ _), b, rfl, fun j => by
      simpa only [Nat.add_comm 1 n] using mul_mem_multiplicativeBox g (hμ j) hmem⟩

end

end Agafonov.Algthermo.Affine
