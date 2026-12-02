import Agafonov.MultiheadUnionCapital
import Agafonov.MultiheadGales
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shifted success for a finite-state union gambler

Theorem 7.1 of *Multi-Head Finite-State Dimension*
(arXiv:2509.22912v2). The finite-grid union machine is chosen from
the alphabet size and the exponent margin alone. Its capital bound
then transfers ordinary and strong success at every real parameter.
-/

namespace Agafonov
namespace MultiheadGambler

universe u v₁ v₂ w₁ w₂

variable {α : Type u} {T₁ : Type v₁} {T₂ : Type v₂}
variable {Q₁ : Type w₁} {Q₂ : Type w₂}
variable {m₁ m₂ : ℕ}
variable [Fintype α] [Fintype T₁] [Fintype T₂]
variable [Fintype Q₁] [Fintype Q₂]

private theorem gale_shift_factor (A : ℝ) (hA : 0 < A)
    (s ε ell : ℝ) (n : ℕ) (x : ℝ) :
    ((ell * A ^ ε) ^ n / 2) * (A ^ ((s - 1) * (n : ℝ)) * x) =
      A ^ (((s + ε) - 1) * (n : ℝ)) * ((ell ^ n / 2) * x) := by
  have hexp :
      A ^ (((s + ε) - 1) * (n : ℝ)) =
        A ^ ((s - 1) * (n : ℝ)) * (A ^ ε) ^ n := by
    calc
      _ = A ^ ((s - 1) * (n : ℝ) + ε * (n : ℝ)) := by
        congr 1
        ring
      _ = A ^ ((s - 1) * (n : ℝ)) * A ^ (ε * (n : ℝ)) :=
        Real.rpow_add hA _ _
      _ = A ^ ((s - 1) * (n : ℝ)) * (A ^ ε) ^ n := by
        rw [Real.rpow_mul_natCast hA.le ε n]
  rw [hexp, mul_pow]
  ring

variable (G₁ : MultiheadGambler α T₁ Q₁ m₁)
  (G₂ : MultiheadGambler α T₂ Q₂ m₂)
  (D : ℕ) (hD : 0 < D)
  (upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
  (j₀ : Fin (D + 1))

/-- Theorem 7.1: the shifted union gale dominates the average of
the two unit-start expert gales at every finite word. -/
theorem union_gale_shift_ge (ell s ε : ℝ)
    (he : UnionBudgetStep D upd ell)
    (hhalf : allocWeight D j₀ = 1 / 2)
    (hspeed : 1 ≤ ell * (Fintype.card α : ℝ) ^ ε)
    (w : List α) :
    (G₁.gale 1 s w + G₂.gale 1 s w) / 2 ≤
      (unionMachine G₁ G₂ D hD upd j₀).gale 1 (s + ε) w := by
  have hcard : 0 < Fintype.card α := by
    have := G₁.alphabet_card
    omega
  have hA : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast hcard
  have hcap := union_finiteNormalizedCapital_ge
    G₁ G₂ D hD upd j₀ ell he hhalf w
  have hsumCap :
      0 ≤ G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w :=
    add_nonneg (G₁.finiteNormalizedCapital_nonneg w)
      (G₂.finiteNormalizedCapital_nonneg w)
  have hsumG :
      G₁.gale 1 s w + G₂.gale 1 s w =
        (Fintype.card α : ℝ) ^ ((s - 1) * (w.length : ℝ)) *
          (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w) := by
    simp only [gale, finiteCapital, one_mul]
    ring
  have hU :
      (unionMachine G₁ G₂ D hD upd j₀).gale 1 (s + ε) w =
        (Fintype.card α : ℝ) ^ (((s + ε) - 1) * (w.length : ℝ)) *
          (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w := by
    simp only [gale, finiteCapital, one_mul]
  have hpower :
      1 ≤ (ell * (Fintype.card α : ℝ) ^ ε) ^ w.length := by
    induction w.length with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        calc
          1 = 1 * 1 := by ring
          _ ≤ (ell * (Fintype.card α : ℝ) ^ ε) ^ n *
              (ell * (Fintype.card α : ℝ) ^ ε) :=
            mul_le_mul ih hspeed (by norm_num) (le_trans zero_le_one ih)
  have hfactor :
      (1 : ℝ) / 2 ≤
        ((ell * (Fintype.card α : ℝ) ^ ε) ^ w.length) / 2 := by
    linarith [hpower]
  have hbaseSum :
      0 ≤ (Fintype.card α : ℝ) ^ ((s - 1) * (w.length : ℝ)) *
        (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w) :=
    mul_nonneg (Real.rpow_nonneg hA.le _) hsumCap
  have hshiftBase :
      0 ≤ (Fintype.card α : ℝ) ^ (((s + ε) - 1) * (w.length : ℝ)) :=
    Real.rpow_nonneg hA.le _
  calc
    (G₁.gale 1 s w + G₂.gale 1 s w) / 2 =
        (1 / 2) *
          ((Fintype.card α : ℝ) ^ ((s - 1) * (w.length : ℝ)) *
            (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w)) := by
      rw [hsumG]
      ring
    _ ≤ (((ell * (Fintype.card α : ℝ) ^ ε) ^ w.length) / 2) *
        ((Fintype.card α : ℝ) ^ ((s - 1) * (w.length : ℝ)) *
          (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w)) :=
      mul_le_mul_of_nonneg_right hfactor hbaseSum
    _ = (Fintype.card α : ℝ) ^ (((s + ε) - 1) * (w.length : ℝ)) *
        ((ell ^ w.length / 2) *
          (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w)) :=
      gale_shift_factor (Fintype.card α : ℝ) hA s ε ell w.length
        (G₁.finiteNormalizedCapital w + G₂.finiteNormalizedCapital w)
    _ ≤ (Fintype.card α : ℝ) ^ (((s + ε) - 1) * (w.length : ℝ)) *
        (unionMachine G₁ G₂ D hD upd j₀).finiteNormalizedCapital w :=
      mul_le_mul_of_nonneg_left hcap hshiftBase
    _ = (unionMachine G₁ G₂ D hD upd j₀).gale 1 (s + ε) w :=
      hU.symm

end MultiheadGambler

namespace Multihead

private theorem success_zero_never {α : Type*} (x : ℕ → α) :
    ¬ Success (fun _ : List α => (0 : ℝ)) x := by
  intro h
  obtain ⟨_, hn⟩ := h 1
  norm_num at hn

private theorem success_initial_to_unit
    {α T Q : Type*} {k : ℕ}
    [Fintype α] [Fintype T] [Fintype Q]
    (G : MultiheadGambler α T Q k) (c s : ℝ)
    (hc : 0 ≤ c) (x : ℕ → α)
    (h : Success (G.gale c s) x) :
    Success (G.gale 1 s) x := by
  by_cases hzero : c = 0
  · subst c
    have hzeroG : G.gale 0 s = fun _ : List α => (0 : ℝ) := by
      funext w
      exact G.gale_zero s w
    rw [hzeroG] at h
    exact False.elim (success_zero_never x h)
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hzero)
    exact (success_initial_scale_iff G c 1 s hcpos x).mp
      (by simpa using h)

private theorem strongSuccess_initial_to_unit
    {α T Q : Type*} {k : ℕ}
    [Fintype α] [Fintype T] [Fintype Q]
    (G : MultiheadGambler α T Q k) (c s : ℝ)
    (hc : 0 ≤ c) (x : ℕ → α)
    (h : StrongSuccess (G.gale c s) x) :
    StrongSuccess (G.gale 1 s) x := by
  by_cases hzero : c = 0
  · subst c
    have hzeroG : G.gale 0 s = fun _ : List α => (0 : ℝ) := by
      funext w
      exact G.gale_zero s w
    rw [hzeroG] at h
    exact False.elim
      (success_zero_never x (strongSuccess_implies_success _ _ h))
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hzero)
    exact (strongSuccess_initial_scale_iff G c 1 s hcpos x).mp
      (by simpa using h)

private theorem success_mono_pointwise
    {α : Type*} {d e : List α → ℝ} (x : ℕ → α)
    (hde : ∀ w, d w ≤ e w) (hd : Success d x) :
    Success e x := by
  intro B
  obtain ⟨n, hn⟩ := hd B
  exact ⟨n, le_trans hn (hde (prefixList x n))⟩

private theorem strongSuccess_mono_pointwise
    {α : Type*} {d e : List α → ℝ} (x : ℕ → α)
    (hde : ∀ w, d w ≤ e w) (hd : StrongSuccess d x) :
    StrongSuccess e x := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hd B
  exact ⟨N, fun n hn =>
    le_trans (hN n hn) (hde (prefixList x n))⟩

private theorem success_half_add_left
    {α : Type*} (d₁ d₂ : List α → ℝ) (x : ℕ → α)
    (hd₂ : ∀ w, 0 ≤ d₂ w) (h₁ : Success d₁ x) :
    Success (fun w => (d₁ w + d₂ w) / 2) x := by
  intro B
  obtain ⟨n, hn⟩ := h₁ (2 * B)
  refine ⟨n, ?_⟩
  have hnonneg := hd₂ (prefixList x n)
  linarith

private theorem success_half_add_right
    {α : Type*} (d₁ d₂ : List α → ℝ) (x : ℕ → α)
    (hd₁ : ∀ w, 0 ≤ d₁ w) (h₂ : Success d₂ x) :
    Success (fun w => (d₁ w + d₂ w) / 2) x := by
  intro B
  obtain ⟨n, hn⟩ := h₂ (2 * B)
  refine ⟨n, ?_⟩
  have hnonneg := hd₁ (prefixList x n)
  linarith

private theorem strongSuccess_half_add_left
    {α : Type*} (d₁ d₂ : List α → ℝ) (x : ℕ → α)
    (hd₂ : ∀ w, 0 ≤ d₂ w) (h₁ : StrongSuccess d₁ x) :
    StrongSuccess (fun w => (d₁ w + d₂ w) / 2) x := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp h₁ (2 * B)
  refine ⟨N, ?_⟩
  intro n hn
  have hnonneg := hd₂ (prefixList x n)
  have h := hN n hn
  show B ≤ (d₁ (prefixList x n) + d₂ (prefixList x n)) / 2
  linarith

private theorem strongSuccess_half_add_right
    {α : Type*} (d₁ d₂ : List α → ℝ) (x : ℕ → α)
    (hd₁ : ∀ w, 0 ≤ d₁ w) (h₂ : StrongSuccess d₂ x) :
    StrongSuccess (fun w => (d₁ w + d₂ w) / 2) x := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp h₂ (2 * B)
  refine ⟨N, ?_⟩
  intro n hn
  have hnonneg := hd₁ (prefixList x n)
  have h := hN n hn
  show B ≤ (d₁ (prefixList x n) + d₂ (prefixList x n)) / 2
  linarith

universe u v₁ v₂ w₁ w₂

variable {α : Type u} {T₁ : Type v₁} {T₂ : Type v₂}
variable {Q₁ : Type w₁} {Q₂ : Type w₂}
variable {m₁ m₂ : ℕ}
variable [Fintype α] [Fintype T₁] [Fintype T₂]
variable [Fintype Q₁] [Fintype Q₂]

/-- Theorem 7.1: one machine handles both success notions for every
real parameter, with its construction independent of that parameter. -/
theorem union_success_shift
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (ε : ℝ) (he₀ : 0 < ε) (_he₁ : ε < 1) :
    ∃ (D : ℕ) (hD : 0 < D)
      (upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
      (j₀ : Fin (D + 1)),
      let U := MultiheadGambler.unionMachine G₁ G₂ D hD upd j₀
      ∀ (s : ℝ) (x : ℕ → α) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
        ((Success (G₁.gale c₁ s) x ∨ Success (G₂.gale c₂ s) x) →
          Success (U.gale 1 (s + ε)) x) ∧
        ((StrongSuccess (G₁.gale c₁ s) x ∨
            StrongSuccess (G₂.gale c₂ s) x) →
          StrongSuccess (U.gale 1 (s + ε)) x) := by
  obtain ⟨r, hr, hprecision⟩ :=
    MultiheadUnionRounding.exists_rounding_precision
      (Fintype.card α) G₁.alphabet_card ε he₀
  let D : ℕ := MultiheadUnionRounding.D r
  have hD : 0 < D := by
    dsimp [D]
    exact MultiheadUnionRounding.D_pos r
  let upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1) :=
    MultiheadGambler.roundedUpdate r
  let j₀ : Fin (D + 1) := MultiheadGambler.roundedStart r
  let ell : ℝ := MultiheadUnionRounding.lossFactorReal r
  have hbudget : MultiheadGambler.UnionBudgetStep D upd ell := by
    dsimp [D, upd, ell]
    exact MultiheadGambler.roundedUpdate_budget r hr
  have hhalf : MultiheadGambler.allocWeight D j₀ = (1 : ℝ) / 2 := by
    dsimp [D, j₀]
    exact MultiheadGambler.roundedStart_half r hr
  have hspeed : 1 ≤ ell * (Fintype.card α : ℝ) ^ ε := by
    dsimp [ell]
    calc
      1 ≤ (Fintype.card α : ℝ) ^ ε *
          MultiheadUnionRounding.lossFactorReal r := le_of_lt hprecision
      _ = MultiheadUnionRounding.lossFactorReal r *
          (Fintype.card α : ℝ) ^ ε := by ring
  refine ⟨D, hD, upd, j₀, ?_⟩
  change
    ∀ (s : ℝ) (x : ℕ → α) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
      ((Success (G₁.gale c₁ s) x ∨ Success (G₂.gale c₂ s) x) →
        Success
          ((MultiheadGambler.unionMachine G₁ G₂ D hD upd j₀).gale
            1 (s + ε)) x) ∧
      ((StrongSuccess (G₁.gale c₁ s) x ∨
          StrongSuccess (G₂.gale c₂ s) x) →
        StrongSuccess
          ((MultiheadGambler.unionMachine G₁ G₂ D hD upd j₀).gale
            1 (s + ε)) x)
  intro s x c₁ c₂ hc₁ hc₂
  have hshift : ∀ w : List α,
      (G₁.gale 1 s w + G₂.gale 1 s w) / 2 ≤
        (MultiheadGambler.unionMachine G₁ G₂ D hD upd j₀).gale
          1 (s + ε) w := by
    intro w
    exact MultiheadGambler.union_gale_shift_ge
      G₁ G₂ D hD upd j₀ ell s ε hbudget hhalf hspeed w
  constructor
  · intro hs
    rcases hs with hs₁ | hs₂
    · have hunit := success_initial_to_unit G₁ c₁ s hc₁ x hs₁
      have hsum := success_half_add_left
        (G₁.gale 1 s) (G₂.gale 1 s) x
        (fun w => G₂.gale_nonneg 1 s (by norm_num) w) hunit
      exact success_mono_pointwise x hshift hsum
    · have hunit := success_initial_to_unit G₂ c₂ s hc₂ x hs₂
      have hsum := success_half_add_right
        (G₁.gale 1 s) (G₂.gale 1 s) x
        (fun w => G₁.gale_nonneg 1 s (by norm_num) w) hunit
      exact success_mono_pointwise x hshift hsum
  · intro hs
    rcases hs with hs₁ | hs₂
    · have hunit := strongSuccess_initial_to_unit G₁ c₁ s hc₁ x hs₁
      have hsum := strongSuccess_half_add_left
        (G₁.gale 1 s) (G₂.gale 1 s) x
        (fun w => G₂.gale_nonneg 1 s (by norm_num) w) hunit
      exact strongSuccess_mono_pointwise x hshift hsum
    · have hunit := strongSuccess_initial_to_unit G₂ c₂ s hc₂ x hs₂
      have hsum := strongSuccess_half_add_right
        (G₁.gale 1 s) (G₂.gale 1 s) x
        (fun w => G₁.gale_nonneg 1 s (by norm_num) w) hunit
      exact strongSuccess_mono_pointwise x hshift hsum

end Multihead
end Agafonov

#print axioms Agafonov.MultiheadGambler.union_gale_shift_ge
#print axioms Agafonov.Multihead.union_success_shift
