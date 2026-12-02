import Agafonov.Algthermo.SelectionOrder
import Agafonov.Algthermo.SortedSlopeGroups
import Agafonov.NivenNormalization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Affine progressions of scalar null kernels

Finite initial exceptions do not affect a scalar mean. Splitting a bounded
scalar sequence into parameter phases gives the same vanishing criterion.
These facts allow both restriction and zero extension of affine null kernels.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The scalar mean uses the number of physical starting parameters. -/
def scalarCesaro (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ t ∈ Finset.range N, u t) / (N : ℝ)

private theorem constant_div_nat_tendsto (a : ℝ) :
    Tendsto (fun N : ℕ => a / (N : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul a

/-- Changing finitely many summands leaves a scalar Cesàro limit unchanged. -/
theorem scalarCesaro_eventually_congr {u v : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto (scalarCesaro u) atTop (𝓝 a))
    (he : ∀ᶠ t : ℕ in atTop, u t = v t) :
    Tendsto (scalarCesaro v) atTop (𝓝 a) := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp he
  let D : ℝ := (∑ t ∈ Finset.range B, v t) - ∑ t ∈ Finset.range B, u t
  have hlim : Tendsto (fun N : ℕ => scalarCesaro u N + D / (N : ℝ))
      atTop (𝓝 a) := by
    simpa only [add_zero] using hu.add (constant_div_nat_tendsto D)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop B] with N hN
  have hsplit (w : ℕ → ℝ) :
      (∑ t ∈ Finset.range N, w t) =
        (∑ t ∈ Finset.range B, w t) +
          ∑ t ∈ Finset.range (N - B), w (B + t) := by
    calc
      _ = ∑ t ∈ Finset.range (B + (N - B)), w t :=
        congrArg (fun n : ℕ => ∑ t ∈ Finset.range n, w t)
          (show B + (N - B) = N by omega).symm
      _ = _ := Finset.sum_range_add w B (N - B)
  have htail :
      (∑ t ∈ Finset.range (N - B), u (B + t)) =
        ∑ t ∈ Finset.range (N - B), v (B + t) :=
    Finset.sum_congr rfl (fun t _ => hB (B + t) (Nat.le_add_right B t))
  change (∑ t ∈ Finset.range N, u t) / (N : ℝ) +
      D / (N : ℝ) = (∑ t ∈ Finset.range N, v t) / (N : ℝ)
  rw [hsplit u, hsplit v, htail]
  dsimp only [D]
  ring

private theorem scalar_sum_blocks (u : ℕ → ℝ) (n P : ℕ) :
    (∑ t ∈ Finset.range (n * P), u t) =
      ∑ j ∈ Finset.range n, ∑ s ∈ Finset.range P, u (j * P + s) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Vanishing means on all parameter phases imply the ordinary mean
vanishes, including at cutoffs not divisible by the phase period. -/
theorem scalarCesaro_of_phases (u : ℕ → ℝ) (C : ℝ)
    (hu : ∀ t, |u t| ≤ C) (P : ℕ) (hP : 0 < P)
    (hphase : ∀ s < P,
      Tendsto (scalarCesaro (fun t => u (t * P + s))) atTop (𝓝 0)) :
    Tendsto (scalarCesaro u) atTop (𝓝 0) := by
  let A (n : ℕ) : ℝ :=
    ∑ s ∈ Finset.range P, scalarCesaro (fun t => u (t * P + s)) n
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range P)
        (fun s hs => hphase s (Finset.mem_range.mp hs)))
  have hq := Nat.tendsto_div_const_atTop (Nat.ne_of_gt hP)
  have hmain : Tendsto
      (fun N : ℕ => A (N / P) * (((N / P : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (hA.comp hq).mul (nat_div_frequency_tendsto hP)
  let E (N : ℕ) : ℝ :=
    (∑ t ∈ Finset.range (N % P), u ((N / P) * P + t)) / (N : ℝ)
  have hC : 0 ≤ C := (abs_nonneg (u 0)).trans (hu 0)
  have hEbound (N : ℕ) : |E N| ≤ (P : ℝ) * C / (N : ℝ) := by
    change |(∑ t ∈ Finset.range (N % P), u ((N / P) * P + t)) / (N : ℝ)| ≤ _
    have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [abs_div, hNabs]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    calc
      _ ≤ ∑ t ∈ Finset.range (N % P), |u ((N / P) * P + t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range (N % P), C :=
        Finset.sum_le_sum (fun t _ => hu ((N / P) * P + t))
      _ = ((N % P : ℕ) : ℝ) * C := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (P : ℝ) * C :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mod_lt N hP).le) hC
  have hvan := constant_div_nat_tendsto ((P : ℝ) * C)
  have hneg : Tendsto (fun N : ℕ => -((P : ℝ) * C / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [neg_zero] using hvan.neg
  have hE : Tendsto E atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hvan
      (Eventually.of_forall (fun N => (abs_le.mp (hEbound N)).1))
      (Eventually.of_forall (fun N => (abs_le.mp (hEbound N)).2))
  have hsum : Tendsto
      (fun N : ℕ => A (N / P) * (((N / P : ℕ) : ℝ) / (N : ℝ)) + E N)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hmain.add hE
  apply hsum.congr'
  filter_upwards [hq.eventually (eventually_ge_atTop (1 : ℕ))] with N hN
  have hqpos : 0 < N / P := hN
  have hqne : ((N / P : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqpos).ne'
  have hsplit : N / P * P + N % P = N := by
    rw [Nat.mul_comm (N / P) P, Nat.div_add_mod]
  have hS : (∑ t ∈ Finset.range N, u t) =
      (∑ t ∈ Finset.range (N / P * P), u t) +
        ∑ t ∈ Finset.range (N % P), u (N / P * P + t) := by
    calc
      _ = ∑ t ∈ Finset.range (N / P * P + N % P), u t :=
        congrArg (fun n : ℕ => ∑ t ∈ Finset.range n, u t) hsplit.symm
      _ = _ := Finset.sum_range_add u _ _
  have hAeq : A (N / P) =
      (∑ t ∈ Finset.range (N / P * P), u t) / ((N / P : ℕ) : ℝ) := by
    dsimp only [A, scalarCesaro]
    rw [← Finset.sum_div, scalar_sum_blocks, Finset.sum_comm]
  rw [hAeq]
  change ((∑ t ∈ Finset.range (N / P * P), u t) / ((N / P : ℕ) : ℝ)) *
      (((N / P : ℕ) : ℝ) / (N : ℝ)) +
      (∑ t ∈ Finset.range (N % P), u (N / P * P + t)) / (N : ℝ) =
        (∑ t ∈ Finset.range N, u t) / (N : ℝ)
  rw [hS, add_div]
  congr 1
  rw [← mul_div_assoc, div_mul_cancel₀ _ hqne]

/-- Affine forms are determined by their slope and offset. -/
theorem forms_eq_of_coordinates (a b : AffineForm)
    (hs : a.slope = b.slope) (hc : a.offset = b.offset) : a = b := by
  cases a
  cases b
  cases hs
  cases hc
  rfl

/-- Composing all tested addresses with a positive affine progression
does not increase their number of distinct slopes. -/
theorem nullKernel_affineRestriction {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) (P s : ℕ) (hP : 0 < P) :
    NullKernel h (fun n => v (n * P + s)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hv.1
    exact ⟨C, fun t => hC (t * P + s)⟩
  · intro r hr f hf hs
    let g (i : Fin r) : AffineForm :=
      ⟨P * (f i).slope, Nat.mul_pos hP (f i).positive,
        (P : ℤ) * (f i).offset + (s : ℤ)⟩
    have hg : Function.Injective g := by
      intro i j hij
      apply hf
      apply forms_eq_of_coordinates
      · exact Nat.mul_left_cancel hP (congrArg AffineForm.slope hij)
      · have he : (P : ℤ) * (f i).offset + (s : ℤ) =
            (P : ℤ) * (f j).offset + (s : ℤ) :=
          congrArg AffineForm.offset hij
        have hp : (P : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP
        exact (Int.mul_eq_mul_left_iff hp).mp (add_right_cancel he)
    have hcard :
        (Finset.univ.image (fun i => (g i).slope)).card ≤
          (Finset.univ.image (fun i => (f i).slope)).card := by
      change (Finset.univ.image (fun i : Fin r => P * (f i).slope)).card ≤ _
      have he : ((Finset.univ.image (fun i : Fin r => (f i).slope)).image
          (fun a : ℕ => P * a)) =
          Finset.univ.image (fun i : Fin r => P * (f i).slope) := by
        exact Finset.image_image
      rw [← he]
      exact Finset.card_image_le
    have hgs : ∀ j ∈ h, (Finset.univ.image (fun i => (g i).slope)).card ≤ j :=
      fun j hj => hcard.trans (hs j hj)
    have hlim : Tendsto (scalarCesaro (fun t : ℕ =>
        ∏ i : Fin r, v ((g i).cell t))) atTop (𝓝 0) := hv.2 r hr g hg hgs
    change Tendsto (scalarCesaro (fun t : ℕ =>
      ∏ i : Fin r, v ((f i).cell t * P + s))) atTop (𝓝 0)
    have hbase := eventually_nonnegative_slope_bases
      (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive)
    apply scalarCesaro_eventually_congr hlim
    filter_upwards [hbase] with t ht
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg v
    have he : ((g i).slope : ℤ) * (t : ℤ) + (g i).offset =
        (((f i).slope : ℤ) * (t : ℤ) + (f i).offset) * (P : ℤ) + (s : ℤ) := by
      dsimp only [g]
      push_cast
      ring
    have hn : 0 ≤ ((g i).slope : ℤ) * (t : ℤ) + (g i).offset := by
      rw [he]
      exact add_nonneg (mul_nonneg (ht i) (Int.natCast_nonneg P)) (Int.natCast_nonneg s)
    have hc : ((g i).cell t : ℤ) =
        ((g i).slope : ℤ) * (t : ℤ) + (g i).offset := Int.toNat_of_nonneg hn
    have hc' : ((f i).cell t : ℤ) =
        ((f i).slope : ℤ) * (t : ℤ) + (f i).offset := Int.toNat_of_nonneg (ht i)
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_mul, hc, hc', he]

/-- Extend a scalar sequence by zero off a specified progression. -/
def progressionKernel (P s : ℕ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % P = s then v (n / P) else 0

private theorem progressionKernel_bound (P s : ℕ) (v : ℕ → ℝ) (C : ℝ)
    (hv : ∀ n, |v n| ≤ C) (n : ℕ) :
    |progressionKernel P s v n| ≤ C := by
  unfold progressionKernel
  split_ifs
  · exact hv _
  · rw [abs_zero]
    exact (abs_nonneg (v 0)).trans (hv 0)

/-- Zero extension along one positive arithmetic progression
preserves every admissible affine product test. -/
theorem nullKernel_progressionExtension {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) (P s : ℕ) (hP : 0 < P) :
    NullKernel h (progressionKernel P s v) := by
  classical
  obtain ⟨C, hC⟩ := hv.1
  refine ⟨⟨C, progressionKernel_bound P s v C hC⟩, ?_⟩
  intro r hr f hf hs
  let u (t : ℕ) : ℝ := ∏ i, progressionKernel P s v ((f i).cell t)
  have hu (t : ℕ) : |u t| ≤ C ^ r := by
    change |∏ i : Fin r, progressionKernel P s v ((f i).cell t)| ≤ _
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _i : Fin r, C :=
        Finset.prod_le_prod (fun _i _ => abs_nonneg _)
          (fun i _ => progressionKernel_bound P s v C hC ((f i).cell t))
      _ = _ := by simp
  apply scalarCesaro_of_phases u (C ^ r) hu P hP
  intro θ _hθ
  let c (i : Fin r) : ℤ := ((f i).slope : ℤ) * (θ : ℤ) + (f i).offset
  let rem (i : Fin r) : ℕ := (c i % (P : ℤ)).toNat
  let g (i : Fin r) : AffineForm :=
    ⟨(f i).slope, (f i).positive, c i / (P : ℤ)⟩
  have hPI : (0 : ℤ) < P := by exact_mod_cast hP
  have hrem (i : Fin r) : (rem i : ℤ) = c i % (P : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hPI.ne')
  have hrem_lt (i : Fin r) : rem i < P := by
    have H : (rem i : ℤ) < (P : ℤ) := by
      rw [hrem]
      exact Int.emod_lt_of_pos _ hPI
    exact_mod_cast H
  have hc (i : Fin r) :
      (c i / (P : ℤ)) * (P : ℤ) + (rem i : ℤ) = c i := by
    rw [hrem]
    exact Int.ediv_mul_add_emod _ _
  have hbase := eventually_nonnegative_slope_bases
    (fun i => (g i).slope) (fun i => (g i).offset) (fun i => (g i).positive)
  have hcell : ∀ᶠ t : ℕ in atTop, ∀ i : Fin r,
      (f i).cell (t * P + θ) = (g i).cell t * P + rem i := by
    filter_upwards [hbase] with t ht
    intro i
    have hgcast : ((g i).cell t : ℤ) =
        ((g i).slope : ℤ) * (t : ℤ) + (g i).offset :=
      Int.toNat_of_nonneg (ht i)
    have he : ((f i).slope : ℤ) * ((t * P + θ : ℕ) : ℤ) + (f i).offset =
        ((g i).cell t : ℤ) * (P : ℤ) + (rem i : ℤ) := by
      rw [hgcast]
      calc
        _ = ((f i).slope : ℤ) * (t : ℤ) * (P : ℤ) + c i := by
          dsimp only [c]
          push_cast
          ring
        _ = ((f i).slope : ℤ) * (t : ℤ) * (P : ℤ) +
            ((c i / (P : ℤ)) * (P : ℤ) + (rem i : ℤ)) :=
          congrArg (fun a : ℤ => ((f i).slope : ℤ) * (t : ℤ) * (P : ℤ) + a)
            (hc i).symm
        _ = _ := by dsimp only [g]; ring
    have hn : 0 ≤ ((f i).slope : ℤ) * ((t * P + θ : ℕ) : ℤ) + (f i).offset := by
      rw [he]
      positivity
    have hfcast : ((f i).cell (t * P + θ) : ℤ) =
        ((f i).slope : ℤ) * ((t * P + θ : ℕ) : ℤ) + (f i).offset :=
      Int.toNat_of_nonneg hn
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_mul, hfcast, he]
  have hmod (t : ℕ) (ht : ∀ i : Fin r,
      (f i).cell (t * P + θ) = (g i).cell t * P + rem i) (i : Fin r) :
      (f i).cell (t * P + θ) % P = rem i := by
    rw [ht i, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hrem_lt i)]
  have hdiv (t : ℕ) (ht : ∀ i : Fin r,
      (f i).cell (t * P + θ) = (g i).cell t * P + rem i) (i : Fin r) :
      (f i).cell (t * P + θ) / P = (g i).cell t := by
    rw [ht i, Nat.add_comm ((g i).cell t * P) (rem i),
      Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (hrem_lt i), Nat.zero_add]
  by_cases hall : ∀ i, rem i = s
  · have hg : Function.Injective g := by
      intro i j hij
      apply hf
      have hgslope : (g i).slope = (g j).slope := congrArg AffineForm.slope hij
      have hgoffset : (g i).offset = (g j).offset := congrArg AffineForm.offset hij
      have hslope : (f i).slope = (f j).slope := hgslope
      have hquot : c i / (P : ℤ) = c j / (P : ℤ) := hgoffset
      have hremij : rem i = rem j := (hall i).trans (hall j).symm
      have hci : c i = c j := by
        calc
          _ = (c i / (P : ℤ)) * (P : ℤ) + (rem i : ℤ) := (hc i).symm
          _ = (c j / (P : ℤ)) * (P : ℤ) + (rem j : ℤ) := by rw [hquot, hremij]
          _ = _ := hc j
      apply forms_eq_of_coordinates _ _ hslope
      change ((f i).slope : ℤ) * (θ : ℤ) + (f i).offset =
        ((f j).slope : ℤ) * (θ : ℤ) + (f j).offset at hci
      rw [hslope] at hci
      exact add_left_cancel hci
    have hlim : Tendsto (scalarCesaro (fun t : ℕ =>
        ∏ i : Fin r, v ((g i).cell t))) atTop (𝓝 0) := hv.2 r hr g hg hs
    apply scalarCesaro_eventually_congr hlim
    filter_upwards [hcell] with t ht
    apply Finset.prod_congr rfl
    intro i _
    rw [progressionKernel, hmod t ht i, if_pos (hall i), hdiv t ht i]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hz : Tendsto (scalarCesaro (fun _ => (0 : ℝ))) atTop (𝓝 0) := by
      have H : scalarCesaro (fun _ => (0 : ℝ)) = fun _ => 0 := by
        funext N
        simp [scalarCesaro]
      rw [H]
      exact tendsto_const_nhds
    apply scalarCesaro_eventually_congr hz
    filter_upwards [hcell] with t ht
    symm
    change (∏ j : Fin r, progressionKernel P s v ((f j).cell (t * P + θ))) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [progressionKernel, hmod t ht i, if_neg hi]

/-- Keeping a null kernel on a single residue class and assigning zero
elsewhere is again a null kernel. -/
theorem nullKernel_residueMask {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) (P s : ℕ) (hP : 0 < P) :
    NullKernel h (fun n => if n % P = s then v n else 0) := by
  have H := nullKernel_progressionExtension
    (nullKernel_affineRestriction hv P s hP) P s hP
  have he : progressionKernel P s (fun n => v (n * P + s)) =
      fun n => if n % P = s then v n else 0 := by
    funext n
    unfold progressionKernel
    by_cases hn : n % P = s
    · simp only [if_pos hn]
      have hsum : n / P * P + s = n := by
        rw [Nat.mul_comm (n / P) P, ← hn, Nat.div_add_mod]
      rw [hsum]
    · simp only [if_neg hn]
  rw [he] at H
  exact H

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.scalarCesaro_eventually_congr
#print axioms Agafonov.Algthermo.scalarCesaro_of_phases
#print axioms Agafonov.Algthermo.forms_eq_of_coordinates
#print axioms Agafonov.Algthermo.nullKernel_affineRestriction
#print axioms Agafonov.Algthermo.nullKernel_progressionExtension
#print axioms Agafonov.Algthermo.nullKernel_residueMask
