module
public import Agafonov.Algthermo.Order.ClockEntropy
public import Agafonov.Algthermo.Order.MaskProgressions
public import Agafonov.Algthermo.SortedSlopeGroups
public import Agafonov.Kamae1973.SectionFiveShiftedEmpiricalLaw
@[expose] public section

/-!
# Finite affine traces of deterministic masks

The patch tests of item 7, Theorem S observe finitely many affine
coordinates and eventually valid counting clocks.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Deleting a finite initial segment preserves the vanishing-block
criterion in both directions. -/
theorem vanishingBlockEntropy_shift_iff {A : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) (s : ℕ) :
    VanishingBlockEntropy (shiftSequence x s) ↔ VanishingBlockEntropy x := by
  have htransfer (u v : ℕ → A)
      (hdiff : ∀ L, Tendsto (fun N => finiteLawEntropy (empiricalLaw u N L) -
        finiteLawEntropy (empiricalLaw v N L)) atTop (𝓝 0))
      (hv : VanishingBlockEntropy v) : VanishingBlockEntropy u := by
    intro ε hε
    obtain ⟨L, hL, hsmall⟩ := hv (ε / 3) (by linarith)
    have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
    have hdiff' : Tendsto (fun N => (finiteLawEntropy (empiricalLaw u N L) -
        finiteLawEntropy (empiricalLaw v N L)) / (L : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_div] using (hdiff L).div_const (L : ℝ)
    have hsum : ∀ᶠ N : ℕ in atTop, finiteLawEntropy (empiricalLaw u N L) / (L : ℝ) ≤
        2 * ε / 3 := by
      have hvB : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun N =>
          finiteLawEntropy (empiricalLaw v N L) / (L : ℝ)) := by
        let c := (Fintype.card (Fin L → A) : ℝ)
        apply isBoundedUnder_of_eventually_le (a := c / L)
        apply Eventually.of_forall
        intro N
        apply div_le_div_of_nonneg_right _ hL'.le
        unfold finiteLawEntropy
        calc
          _ ≤ ∑ _w : Fin L → A, (1 : ℝ) := Finset.sum_le_sum fun w _ =>
            (Real.negMulLog_le_one_sub_self (empiricalLaw_nonneg _ _ _ _)).trans
              (sub_le_self _ (empiricalLaw_nonneg _ _ _ _))
          _ = c := by simp [c]
      filter_upwards [eventually_lt_of_limsup_lt hsmall hvB,
        hdiff'.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))] with N hN hD
      rw [sub_div] at hD
      linarith
    have hlo : ∀ᶠ N : ℕ in atTop, 0 ≤ finiteLawEntropy (empiricalLaw u N L) / (L : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact div_nonneg (finiteLawEntropy_nonneg _ (empiricalLaw_nonneg _ _ _)
        (empiricalLaw_sum_eq_one u (by omega : 0 < N) L)) hL'.le
    exact ⟨L, hL, (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo) hsum).trans_lt
      (by linarith)⟩
  constructor
  · apply htransfer x (shiftSequence x s)
    intro L
    simpa only [neg_sub, neg_zero] using (finiteLawEntropy_shift_sub_tendsto_zero x s L).neg
  · exact htransfer (shiftSequence x s) x (finiteLawEntropy_shift_sub_tendsto_zero x s)

/-- Agreeing in the tail preserves the empirical entropy criterion. -/
theorem VanishingBlockEntropy.congr_eventually {A : Type*} [Fintype A] [DecidableEq A]
    {x y : ℕ → A} (hx : VanishingBlockEntropy x) (h : ∀ᶠ t in atTop, x t = y t) :
    VanishingBlockEntropy y := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h
  have hshift : shiftSequence x s = shiftSequence y s := by
    funext n
    exact hs _ (Nat.le_add_right _ _)
  apply (vanishingBlockEntropy_shift_iff y s).mp
  rw [← hshift]
  exact (vanishingBlockEntropy_shift_iff x s).mpr hx

/-- Any fixed affine observation of a binary CD mask, with a fixed extra
physical offset, has vanishing empirical block entropy. -/
theorem cd_affine_read (x : ℕ → Bool) (hx : IsCompletelyDeterministic x)
    (f : AffineForm) (a : ℕ) :
    VanishingBlockEntropy (fun t => x (f.cell t + a)) := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (eventually_nonnegative_slope_bases
    (fun _ : Unit => f.slope) (fun _ => f.offset) (fun _ => f.positive))
  let b := f.cell s + a
  have hcell (t : ℕ) : f.cell (t + s) + a = f.slope * t + b := by
    have H : (f.slope : ℤ) * ((t + s : ℕ) : ℤ) + f.offset =
        ((f.slope * t + f.cell s : ℕ) : ℤ) := by
      push_cast
      have hs' : (f.cell s : ℤ) = (f.slope : ℤ) * s + f.offset :=
        Int.toNat_of_nonneg (hs s le_rfl ())
      rw [hs']
      ring
    unfold AffineForm.cell at ⊢
    change (((f.slope : ℤ) * ((t + s : ℕ) : ℤ) + f.offset).toNat) + a = _
    rw [H, Int.toNat_natCast]
    simp [b, add_assoc]
  apply (vanishingBlockEntropy_shift_iff _ s).mp
  have H : shiftSequence (fun t => x (f.cell t + a)) s = fun t => x (f.slope * t + b) := by
    funext t
    simpa only [shiftSequence, Nat.add_comm s t] using congrArg x (hcell t)
  rw [H]
  exact (binary_vanishingBlockEntropy_iff _).mpr
    (cd_arithmetic_subsequence x hx f.positive b)

/-- A finite vector of vanishing-entropy tapes has vanishing entropy. -/
theorem VanishingBlockEntropy.fin_vector {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (x : (i : Fin n) → ℕ → A i) (hx : ∀ i, VanishingBlockEntropy (x i)) :
    VanishingBlockEntropy (fun t i => x i t) := by
  induction n with
  | zero =>
    intro ε hε
    refine ⟨1, by decide, ?_⟩
    have H : ∀ N : ℕ, 0 < N →
        finiteLawEntropy (empiricalLaw (fun t i => x i t) N 1) = 0 := by
      intro N hN
      let : Unique (∀ i : Fin 0, A i) := ⟨⟨fun i => i.elim0⟩,
        fun a => funext fun i => i.elim0⟩
      have hlaw := empiricalLaw_sum_eq_one (fun t i => x i t) hN 1
      rw [Fintype.sum_unique] at hlaw
      simp only [finiteLawEntropy, Fintype.sum_unique, hlaw, Real.negMulLog_one]
    have HL : empiricalEntropyRatioLimsup (fun t i => x i t) 1 = 0 := by
      have HL' : Tendsto (fun N =>
          finiteLawEntropy (empiricalLaw (fun t i => x i t) N 1) / (1 : ℝ)) atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        rw [H N (by omega), zero_div]
      simpa only [empiricalEntropyRatioLimsup, Nat.cast_one] using HL'.limsup_eq
    rwa [HL]
  | succ n ih =>
    have H := (hx 0).pair (ih (fun i => x i.succ) (fun i => hx i.succ))
    have H' := H.map (fun w => Fin.cons w.1 w.2)
    convert H' using 1
    funext t i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- A clock with eventually valid increments preserves vanishing
block entropy after adjoining its zero test. -/
theorem VanishingBlockEntropy.clock_zero_eventually {A : Type*}
    [Fintype A] [DecidableEq A] {x : ℕ → A} (hx : VanishingBlockEntropy x)
    {step : A → ℤ} {clock : ℕ → ℤ}
    (h : ∀ᶠ t : ℕ in atTop, clock (t + 1) = clock t + step (x t)) :
    VanishingBlockEntropy (fun t => (x t, decide (clock t = 0))) := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h
  let D := Finset.univ.sup (fun a : A => (step a).natAbs)
  have hD (a : A) : |step a| ≤ (D : ℤ) := by
    have H : (step a).natAbs ≤ D := Finset.le_sup (f := fun a : A => (step a).natAbs)
      (Finset.mem_univ a)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast H
  have hshift : ClockIncrements (shiftSequence x s) step (shiftSequence clock s) := by
    intro t
    change clock (s + (t + 1)) = clock (s + t) + step (x (s + t))
    rw [← Nat.add_assoc]
    exact hs _ (Nat.le_add_right _ _)
  exact (vanishingBlockEntropy_shift_iff _ s).mp
    (((vanishingBlockEntropy_shift_iff x s).mpr hx).clock_zero hshift hD)

end

end Agafonov.Algthermo.Order
