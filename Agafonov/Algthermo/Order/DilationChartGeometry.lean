module
public import Agafonov.Algthermo.Order.RankPatchCover
public import Agafonov.Algthermo.Order.RankDensity
@[expose] public section

/-!
# Recurrent rank charts for pure dilation tests

In item 7, Theorems 1 and 5, only charts which describe unboundedly
many anchors are needed. Such a chart has strictly ordered physical
slopes. Positive natural density identifies their ratios exactly.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Unshifted affine forms for the dilation test in the selected tape. -/
def dilationForms {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (i : Fin r) : AffineForm :=
  ⟨q i, hq i, 0⟩

/-- A dilation form reads the integer dilation itself. -/
theorem dilationForms_cell {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (i : Fin r) (t : ℕ) :
    (dilationForms q hq i).cell t = q i * t := by
  simp only [dilationForms, AffineForm.cell, add_zero, ← Nat.cast_mul, Int.toNat_natCast]

/-- The form giving the physical anchor of a chart. -/
def rankChartAnchorForm {r D : ℕ} (hD : 0 < D) (p : RankPatch r) : AffineForm :=
  ⟨D, hD, p.residue⟩

/-- The anchor form is nonnegative at all parameters. -/
theorem rankChartAnchorForm_cell {r D : ℕ} (hD : 0 < D) (p : RankPatch r) (n : ℕ) :
    (rankChartAnchorForm hD p).cell n = D*n+p.residue := by
  simp only [rankChartAnchorForm, AffineForm.cell, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

private theorem frequent_chart_anchor {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} (hD : 0 < D) (p : RankPatch r) (f : Fin r → AffineForm)
    (H : ∃ᶠ t : ℕ in atTop, p.describes D e f t) (T N : ℕ) :
    ∃ t n, T ≤ t ∧ N ≤ n ∧ e t = D*n+p.residue ∧
      ∀ i, e ((f i).cell t) = (p.queries i).cell n := by
  obtain ⟨t, ht, n, han, hq⟩ := frequently_atTop.mp H (max T (D*N+p.residue))
  have H' := (le_max_right T (D*N+p.residue)).trans (ht.trans (he.id_le t))
  rw [han] at H'
  have hN : N ≤ n := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right H') hD
  exact ⟨t, n, (le_max_left _ _).trans ht, hN, han, hq⟩

/-- A recurrent dilation chart has strictly increasing physical slopes. -/
theorem recurrent_dilationChart_slopes {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} (hD : 0 < D) (p : RankPatch r)
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (hm : StrictMono q)
    (H : ∃ᶠ t : ℕ in atTop, p.describes D e (dilationForms q hq) t) :
    StrictMono (fun i => (p.queries i).slope) := by
  intro i j hij
  have hjq : q i + 1 ≤ q j := hm hij
  have hpos := eventually_all.mpr (fun i : Fin r => eventually_nonnegative_slope_bases
    (fun _ : Unit => (p.queries i).slope) (fun _ => (p.queries i).offset) (fun _ => (p.queries i).positive))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  let T := (p.queries j).offset.natAbs + (p.queries i).offset.natAbs + 1
  obtain ⟨t, n, ht, hn, _, hh⟩ := frequent_chart_anchor he hD p _ H T N
  have hshift := Nat.mul_le_mul_right t hjq
  have htgap : t + e (q i*t) ≤ e (q j*t) :=
    (he.add_le_nat t (q i*t)).trans (he.monotone (by simpa [Nat.add_mul, Nat.add_comm] using hshift))
  have HI := hh i
  have HJ := hh j
  rw [dilationForms_cell] at HI HJ
  have hi : (e (q i*t) : ℤ) = ((p.queries i).slope : ℤ) * n + (p.queries i).offset :=
    (congrArg (fun x : ℕ => (x : ℤ)) HI).trans (Int.toNat_of_nonneg (hN n hn i ()))
  have hj : (e (q j*t) : ℤ) = ((p.queries j).slope : ℤ) * n + (p.queries j).offset :=
    (congrArg (fun x : ℕ => (x : ℤ)) HJ).trans (Int.toNat_of_nonneg (hN n hn j ()))
  have Hgap : (t : ℤ) + e (q i*t) ≤ e (q j*t) := by exact_mod_cast htgap
  rw [hi, hj] at Hgap
  by_contra! Hbad
  have Hbad' : ((p.queries j).slope : ℤ) ≤ (p.queries i).slope := by exact_mod_cast Hbad
  have hmul := mul_le_mul_of_nonneg_right Hbad' (Int.natCast_nonneg n)
  have h₁ : |(p.queries j).offset| = ((p.queries j).offset.natAbs : ℤ) := Int.abs_eq_natAbs _
  have h₂ : |(p.queries i).offset| = ((p.queries i).offset.natAbs : ℤ) := Int.abs_eq_natAbs _
  have hoff₁ := h₁ ▸ le_abs_self (p.queries j).offset
  have hoff₂ := h₂ ▸ neg_abs_le (p.queries i).offset
  have hT : ((T : ℕ) : ℤ) ≤ t := by exact_mod_cast ht
  push_cast [T] at hT
  omega

/-- When the first rank query is the anchor, its chart form is the
physical anchor progression. -/
theorem recurrent_dilationChart_anchor {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} (hD : 0 < D) (p : RankPatch r)
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (i : Fin r) (hq₀ : q i = 1)
    (H : ∃ᶠ t : ℕ in atTop, p.describes D e (dilationForms q hq) t) :
    p.queries i = rankChartAnchorForm hD p := by
  by_contra Hneq
  let F (b : Bool) := if b then p.queries i else rankChartAnchorForm hD p
  have hF : Function.Injective F := by
    intro a b h
    cases a <;> cases b <;> simp_all [F]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_injective_cells F hF)
  obtain ⟨t, n, _, hn, ha, h⟩ := frequent_chart_anchor he hD p _ H 0 N
  have hc := h i
  rw [dilationForms_cell, hq₀, one_mul, ha, ← rankChartAnchorForm_cell hD p] at hc
  have hEq := hN n hn (a₁ := true) (a₂ := false) (by simpa [F] using hc.symm)
  contradiction

/-- Recurrent charts of a positive-density selector have physical
slopes obtained by multiplying the output slopes by the anchor step. -/
theorem recurrent_dilationChart_naturalDensity {e : ℕ → ℕ} (he : StrictMono e)
    {δ : ℝ} (hδ : 0 < δ) (hden : Tendsto (frequency (fun n => n ∈ Set.range e)) atTop (𝓝 δ))
    {r D : ℕ} (hD : 0 < D) (p : RankPatch r) (q : Fin r → ℕ) (hq : ∀ i, 0 < q i)
    (H : ∃ᶠ t : ℕ in atTop, p.describes D e (dilationForms q hq) t) (i : Fin r) :
    (p.queries i).slope = D*q i := by
  let c : ℤ := D * (p.queries i).offset - (p.queries i).slope * p.residue
  have hpos := eventually_nonnegative_slope_bases (fun _ : Unit => (p.queries i).slope)
    (fun _ => (p.queries i).offset) (fun _ => (p.queries i).positive)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  have hf : ∃ᶠ t : ℕ in atTop, (D : ℤ)*e (q i*t) - (p.queries i).slope * (e t : ℤ) = c := by
    apply frequently_atTop.mpr
    intro T
    obtain ⟨t, n, ht, hn, ha, h⟩ := frequent_chart_anchor he hD p _ H T N
    have hc := h i
    rw [dilationForms_cell] at hc
    refine ⟨t, ht, ?_⟩
    have hc' : (e (q i*t) : ℤ) = ((p.queries i).slope : ℤ)*n+(p.queries i).offset :=
      (congrArg (fun x : ℕ => (x : ℤ)) hc).trans (Int.toNat_of_nonneg (hN n hn ()))
    rw [hc', ha]
    push_cast
    unfold c
    ring
  rw [Nat.mul_comm]
  exact (rankEquation_slope_of_naturalDensity he hδ hden (hq i) D (p.queries i).slope c hf).symm

end

end Agafonov.Algthermo.Order
