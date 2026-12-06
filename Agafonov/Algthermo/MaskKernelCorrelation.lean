module
public import Agafonov.Algthermo.NullKernelSelection
public import Agafonov.Algthermo.NullKernelBlockTests
public import Agafonov.Algthermo.NullKernelGroupLaw
@[expose] public section

/-!
# Correlation on disjoint affine mask windows

A correlated mask observable can be replaced by one exact word indicator,
retaining correlation on disjoint translates of its window.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The box of range indicators at successive physical input times. -/
def rangeMaskWord (e : ℕ → ℕ) (D t : ℕ) : Fin D → Bool :=
  fun i => Kamae1973.rangeIndicator e (t + i.val)

/-- The signed scalar test restricted to one exact mask word. -/
def kernelWordCorrelation (e : ℕ → ℕ) (v : ℕ → ℝ) {D : ℕ}
    (w : Fin D → Bool) (t : ℕ) : ℝ :=
  if rangeMaskWord e D t = w then v t else 0

private theorem scalarCesaro_finite_sum {I : Type*} (S : Finset I) (u : I → ℕ → ℝ)
    (H : ∀ i ∈ S, Tendsto (scalarCesaro (u i)) atTop (𝓝 0)) :
    Tendsto (scalarCesaro (fun t => ∑ i ∈ S, u i t)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum S H
  simp only [Finset.sum_const_zero] at h
  have eq (N : ℕ) : (∑ i ∈ S, scalarCesaro (u i) N) =
      scalarCesaro (fun t => ∑ i ∈ S, u i t) N := by
    unfold scalarCesaro
    rw [← Finset.sum_div, Finset.sum_comm]
  simpa only [eq] using h

private theorem scalarCesaro_const_mul (a : ℝ) (v : ℕ → ℝ)
    (hv : Tendsto (scalarCesaro v) atTop (𝓝 0)) :
    Tendsto (scalarCesaro (fun t => a * v t)) atTop (𝓝 0) := by
  have h := hv.const_mul a
  have E (N : ℕ) : scalarCesaro (fun t => a * v t) N = a * scalarCesaro v N := by
    unfold scalarCesaro
    rw [← Finset.mul_sum]
    ring
  rw [show scalarCesaro (fun t => a * v t) =
    (fun N => a * scalarCesaro v N) from funext E]
  simpa only [mul_zero] using h

/-- Some finite mask word retains nonvanishing correlation, with a null
kernel normalized to absolute value at most one. -/
theorem biasedKernel_exists_mask_word {e : ℕ → ℕ} {h : Option ℕ}
    (H : BiasedKernel e h) :
    ∃ (v : ℕ → ℝ), NullKernel h v ∧ (∀ t, |v t| ≤ 1) ∧
      ∃ (D : ℕ), 0 < D ∧ ∃ w : Fin D → Bool,
        ¬ Tendsto (scalarCesaro (kernelWordCorrelation e v w)) atTop (𝓝 0) := by
  classical
  obtain ⟨v, hv, D, hD, G, hpos⟩ := H
  obtain ⟨a, ha, hscaled, hnorm⟩ := nullKernelNormalization hv
  refine ⟨_, hscaled, hnorm, D, hD, ?_⟩
  by_cases hword : ∀ w : Fin D → Bool,
      Tendsto (scalarCesaro (kernelWordCorrelation e (fun t => a * v t) w)) atTop (𝓝 0)
  · exfalso
    have hsum := scalarCesaro_finite_sum Finset.univ
      (fun w : Fin D → Bool => fun t => G w * kernelWordCorrelation e
        (fun t => a * v t) w t)
      (fun w _ => scalarCesaro_const_mul (G w) _ (hword w))
    have point (t : ℕ) : (∑ w : Fin D → Bool,
        G w * kernelWordCorrelation e (fun t => a * v t) w t) =
        a * (v t * G (rangeMaskWord e D t)) := by
      rw [Finset.sum_eq_single (rangeMaskWord e D t)]
      · rw [kernelWordCorrelation, ite_eq_left rfl]
        ring
      · intro w _ hne
        rw [kernelWordCorrelation, ite_eq_right (Ne.symm hne), mul_zero]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    simp only [point] at hsum
    have hu := scalarCesaro_const_mul a⁻¹ _ hsum
    have hcancel (t : ℕ) : a⁻¹ * (a * (v t * G (rangeMaskWord e D t))) =
        v t * G (rangeMaskWord e D t) := by
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    simp only [hcancel] at hu
    have habs := hu.abs
    rw [abs_zero] at habs
    have hlim := habs.limsup_eq
    change 0 < limsup (fun N => |scalarCesaro (fun t => v t * G (rangeMaskWord e D t)) N|)
      atTop at hpos
    rw [hlim] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  · exact not_forall.mp hword

/-- For any chosen positive period, some single residue retains the
nonvanishing signed correlation of a mask word. -/
theorem maskWordCorrelation_exists_phase {e : ℕ → ℕ} {v : ℕ → ℝ}
    {D : ℕ} (w : Fin D → Bool) (hv : ∀ t, |v t| ≤ 1)
    (H : ¬ Tendsto (scalarCesaro (kernelWordCorrelation e v w)) atTop (𝓝 0))
    (P : ℕ) (hP : 0 < P) :
    ∃ s < P, ¬ Tendsto (scalarCesaro (fun t => kernelWordCorrelation e v w (t * P + s)))
      atTop (𝓝 0) := by
  classical
  have bound (t : ℕ) : |kernelWordCorrelation e v w t| ≤ 1 := by
    unfold kernelWordCorrelation
    split
    · exact hv _
    · simp
  by_cases hs : ∀ s < P, Tendsto
    (scalarCesaro (fun t => kernelWordCorrelation e v w (t * P + s))) atTop (𝓝 0)
  · exact (H (scalarCesaro_of_phases _ 1 bound P hP hs)).elim
  · obtain ⟨s, hs⟩ := not_forall.mp hs
    have HH := Classical.not_imp.mp hs
    exact ⟨s, HH.1, HH.2⟩

/-- A single progression with window length no greater than its period
is enough to witness the mask correlation. -/
theorem biasedKernel_exists_spaced_mask {e : ℕ → ℕ} {h : Option ℕ}
    (H : BiasedKernel e h) :
    ∃ (D : ℕ) (s : ℕ) (v : ℕ → ℝ) (w : Fin D → Bool),
      0 < D ∧ s < D ∧ NullKernel h v ∧ (∀ t, |v t| ≤ 1) ∧
      ¬ Tendsto (scalarCesaro (fun t =>
        if rangeMaskWord e D (t * D + s) = w then v t else 0)) atTop (𝓝 0) := by
  obtain ⟨v, hv, hnorm, D, hD, w, hw⟩ := biasedKernel_exists_mask_word H
  obtain ⟨s, hs, hc⟩ := maskWordCorrelation_exists_phase w hnorm hw D hD
  exact ⟨D, s, fun t => v (t * D + s), w, hD, hs,
    nullKernel_affineRestriction hv D s hD, fun t => hnorm _, hc⟩

/-- Match a word of the raw selection mask starting at a specified address. -/
def rangeMaskMatches (e : ℕ → ℕ) (t : ℕ) : List Bool → Prop
  | [] => True
  | a :: w => Kamae1973.rangeIndicator e t = a ∧ rangeMaskMatches e (t+1) w

private theorem rangeMaskMatches_append (e : ℕ → ℕ) (u w : List Bool) (t : ℕ) :
    rangeMaskMatches e t (u ++ w) ↔
      rangeMaskMatches e t u ∧ rangeMaskMatches e (t+u.length) w := by
  induction u generalizing t with
  | nil => simp [rangeMaskMatches]
  | cons a u ih =>
    simp only [List.cons_append, rangeMaskMatches, List.length_cons, ih, and_assoc]
    rw [show t + 1 + u.length = t + (u.length + 1) by omega]

private theorem rangeMaskMatches_ofFn (e : ℕ → ℕ) (t D : ℕ) (u : Fin D → Bool) :
    rangeMaskMatches e t (List.ofFn u) ↔ rangeMaskWord e D t = u := by
  induction D generalizing t with
  | zero =>
    simp only [List.ofFn_zero, rangeMaskMatches, true_iff]
    exact Subsingleton.elim _ _
  | succ D ih =>
    rw [List.ofFn_succ]
    simp only [rangeMaskMatches, ih]
    constructor
    · intro h
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [rangeMaskWord] using h.1
      · have H := congrFun h.2 j
        simpa [rangeMaskWord, Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using H
    · intro h
      constructor
      · simpa [rangeMaskWord] using congrFun h (0 : Fin (D+1))
      · funext j
        have H := congrFun h j.succ
        simpa [rangeMaskWord, Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using H

/-- A kernel tested against a list pattern in a translated mask window. -/
def kernelCoreCorrelation (e : ℕ → ℕ) (v : ℕ → ℝ) (s : ℕ) (u : List Bool) (t : ℕ) : ℝ :=
  if rangeMaskMatches e (t+s) u then v t else 0

private theorem scalarCesaro_sub {u v : ℕ → ℝ}
    (hu : Tendsto (scalarCesaro u) atTop (𝓝 0))
    (hv : Tendsto (scalarCesaro v) atTop (𝓝 0)) :
    Tendsto (scalarCesaro (fun t => u t - v t)) atTop (𝓝 0) := by
  have E (N : ℕ) : scalarCesaro (fun t => u t - v t) N =
      scalarCesaro u N - scalarCesaro v N := by
    simp [scalarCesaro, Finset.sum_sub_distrib, sub_div]
  rw [show scalarCesaro (fun t => u t - v t) =
    (fun N => scalarCesaro u N - scalarCesaro v N) from funext E]
  simpa only [sub_zero] using hu.sub hv

private theorem kernelCoreCorrelation_cons_false (e : ℕ → ℕ) (v : ℕ → ℝ)
    (s : ℕ) (u : List Bool) (t : ℕ) :
    kernelCoreCorrelation e v s (false :: u) t =
      kernelCoreCorrelation e v (s+1) u t - kernelCoreCorrelation e v s (true :: u) t := by
  unfold kernelCoreCorrelation
  simp only [rangeMaskMatches, Nat.add_assoc]
  cases Kamae1973.rangeIndicator e (t+s) <;>
    by_cases hw : rangeMaskMatches e (t + (s + 1)) u <;> simp [hw]

private theorem kernelCoreCorrelation_snoc_false (e : ℕ → ℕ) (v : ℕ → ℝ)
    (s : ℕ) (u : List Bool) (t : ℕ) :
    kernelCoreCorrelation e v s (u ++ [false]) t =
      kernelCoreCorrelation e v s u t - kernelCoreCorrelation e v s (u ++ [true]) t := by
  unfold kernelCoreCorrelation
  simp only [rangeMaskMatches_append, rangeMaskMatches, and_true]
  cases Kamae1973.rangeIndicator e (t+s+u.length) <;>
    by_cases hw : rangeMaskMatches e (t+s) u <;> simp [hw]

/-- A correlated mask word can be shortened to one beginning and ending
in a selected position. The removed leading coordinates become a fixed
translation of the mask observable, not of the kernel. -/
theorem biasedKernel_exists_core_mask {e : ℕ → ℕ} {h : Option ℕ}
    (hh : ∀ j ∈ h, 0 < j) (H : BiasedKernel e h) :
    ∃ (v : ℕ → ℝ), NullKernel h v ∧ (∀ t, |v t| ≤ 1) ∧
      ∃ (s : ℕ) (w : List Bool), w.head? = some true ∧ w.getLast? = some true ∧
        ¬ Tendsto (scalarCesaro (kernelCoreCorrelation e v s w)) atTop (𝓝 0) := by
  classical
  obtain ⟨v, hv, hnorm, D, _hD, w, Hword⟩ := biasedKernel_exists_mask_word H
  refine ⟨v, hv, hnorm, ?_⟩
  let Corr (s : ℕ) (u : List Bool) : Prop :=
    Tendsto (scalarCesaro (kernelCoreCorrelation e v s u)) atTop (𝓝 0)
  by_cases Hcore : ∀ (s : ℕ) (u : List Bool), u.head? = some true →
      u.getLast? = some true → Corr s u
  · exfalso
    have Hfront (u : List Bool) : ∀ s, Corr s (true :: u) := by
      induction u using List.reverseRecOn with
      | nil => intro s; exact Hcore s [true] rfl rfl
      | append_singleton u a ih =>
        intro s
        cases a with
        | false =>
          have htrue : Corr s ((true :: u) ++ [true]) :=
            Hcore s ((true :: u) ++ [true]) (by rfl) (by simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or])
          have h := scalarCesaro_sub (ih s) htrue
          change Corr s ((true :: u) ++ [false])
          unfold Corr
          rw [funext (kernelCoreCorrelation_snoc_false e v s (true :: u))]
          exact h
        | true =>
          change Corr s ((true :: u) ++ [true])
          exact Hcore s ((true :: u) ++ [true]) (by rfl) (by simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or])
    have Hall (u : List Bool) : ∀ s, Corr s u := by
      induction u with
      | nil =>
        intro s
        change Tendsto (scalarCesaro (kernelCoreCorrelation e v s [])) atTop (𝓝 0)
        rw [show kernelCoreCorrelation e v s [] = v from funext (fun t => by
          simp [kernelCoreCorrelation, rangeMaskMatches])]
        exact nullKernelMean hv hh
      | cons a u ih =>
        intro s
        cases a with
        | false =>
          have h := scalarCesaro_sub (ih (s+1)) (Hfront u s)
          change Tendsto (scalarCesaro (kernelCoreCorrelation e v s (false :: u))) atTop (𝓝 0)
          rw [funext (kernelCoreCorrelation_cons_false e v s u)]
          exact h
        | true => exact Hfront u s
    apply Hword
    have h := Hall (List.ofFn w) 0
    have E (t : ℕ) : kernelCoreCorrelation e v 0 (List.ofFn w) t =
        kernelWordCorrelation e v w t := by
      simp only [kernelCoreCorrelation, kernelWordCorrelation, Nat.add_zero,
        rangeMaskMatches_ofFn]
    change Tendsto (scalarCesaro (kernelCoreCorrelation e v 0 (List.ofFn w))) atTop (𝓝 0) at h
    rw [funext E] at h
    exact h
  · obtain ⟨s, Hs⟩ := not_forall.mp Hcore
    obtain ⟨u, Hu⟩ := not_forall.mp Hs
    have Hhead := Classical.not_imp.mp Hu
    have Hlast := Classical.not_imp.mp Hhead.2
    exact ⟨s, u, Hhead.1, Hlast.1, Hlast.2⟩

/-- Every biased kernel yields a normalized correlation on nonoverlapping
copies of a core mask word. The offset of the core is fixed. -/
theorem biasedKernel_exists_disjoint_core {e : ℕ → ℕ} {h : Option ℕ}
    (hh : ∀ j ∈ h, 0 < j) (H : BiasedKernel e h) :
    ∃ (P a s : ℕ) (v : ℕ → ℝ) (u : List Bool),
      0 < P ∧ a < P ∧ u.length ≤ P ∧
      NullKernel h v ∧ (∀ t, |v t| ≤ 1) ∧
      u.head? = some true ∧ u.getLast? = some true ∧
      ¬ Tendsto (scalarCesaro (fun t =>
        if rangeMaskMatches e (t * P + a + s) u then v t else 0)) atTop (𝓝 0) := by
  classical
  obtain ⟨v, hv, hnorm, s, u, hhead, hlast, Hcore⟩ :=
    biasedKernel_exists_core_mask hh H
  let P := max 1 u.length
  have hP : 0 < P := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have bound (t : ℕ) : |kernelCoreCorrelation e v s u t| ≤ 1 := by
    unfold kernelCoreCorrelation
    split
    · exact hnorm t
    · simp
  have Hphase : ∃ a < P, ¬ Tendsto
      (scalarCesaro (fun t => kernelCoreCorrelation e v s u (t * P + a))) atTop (𝓝 0) := by
    by_cases Hall : ∀ a < P, Tendsto
        (scalarCesaro (fun t => kernelCoreCorrelation e v s u (t * P + a)))
          atTop (𝓝 0)
    · exact (Hcore (scalarCesaro_of_phases _ 1 bound P hP Hall)).elim
    · obtain ⟨a, Ha⟩ := not_forall.mp Hall
      have h := Classical.not_imp.mp Ha
      exact ⟨a, h.1, h.2⟩
  obtain ⟨a, ha, Hphase⟩ := Hphase
  exact ⟨P, a, s, fun t => v (t * P + a), u, hP, ha, le_max_right _ _,
    nullKernel_affineRestriction hv P a hP, fun t => hnorm _, hhead, hlast, Hphase⟩

/-- Cells from different translates of a core window are distinct. -/
theorem coreWindowCell_injective {P a s L : ℕ} (hL : L ≤ P) :
    Function.Injective (fun x : ℕ × Fin L => x.1 * P + a + s + x.2.val) := by
  intro x y E
  have ordered (x y : ℕ × Fin L) (h : x.1 < y.1) :
      x.1 * P + a + s + x.2.val < y.1 * P + a + s + y.2.val := by
    have H := Nat.mul_le_mul_right P (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at H
    have hx := x.2.isLt
    omega
  have H : x.1 = y.1 :=
    le_antisymm (le_of_not_gt fun h => (ne_of_lt (ordered y x h)) E.symm)
      (le_of_not_gt fun h => (ne_of_lt (ordered x y h)) E)
  apply Prod.ext H
  apply Fin.ext
  change x.1 * P + a + s + x.2.val = y.1 * P + a + s + y.2.val at E
  rw [H] at E
  omega

/-- Along a fixed parameter phase, an affine query has a fixed slot
modulo the group period. Its group index has the original query slope. -/
theorem affineCell_group_phase (f : AffineForm) (P origin phase : ℕ) (hP : 0 < P) :
    ∃ g : AffineForm, ∃ i : Fin P, g.slope = f.slope ∧
    ∀ᶠ t : ℕ in atTop,
      f.cell (t * P + phase) = g.cell t * P + origin + i.val := by
  let z : ℤ := (f.slope : ℤ) * phase + f.offset - origin
  let g : AffineForm := ⟨f.slope, f.positive, z / P⟩
  have hPz : (0 : ℤ) < P := by exact_mod_cast hP
  have hrem : 0 ≤ z % (P : ℤ) := Int.emod_nonneg _ hPz.ne'
  have hremLt : z % (P : ℤ) < P := Int.emod_lt_of_pos _ hPz
  let i : Fin P := ⟨(z % (P : ℤ)).toNat, by
    have hc := Int.toNat_of_nonneg hrem
    exact_mod_cast hc.symm ▸ hremLt⟩
  refine ⟨g, i, rfl, ?_⟩
  have hbase := eventually_nonnegative_slope_bases
      (fun _ : Unit => g.slope) (fun _ : Unit => g.offset) (fun _ => g.positive)
  filter_upwards [hbase] with t ht
  have hc : ((g.cell t : ℕ) : ℤ) = (f.slope : ℤ) * t + z / P :=
    Int.toNat_of_nonneg (ht ())
  have hi : (i.val : ℤ) = z % (P : ℤ) := Int.toNat_of_nonneg hrem
  have he : (f.slope : ℤ) * ((t * P + phase : ℕ) : ℤ) + f.offset =
      ((g.cell t * P + origin + i.val : ℕ) : ℤ) := by
    have h := Int.ediv_mul_add_emod z (P : ℤ)
    push_cast
    rw [hc, hi]
    calc
      _ = (f.slope : ℤ) * t * P + z + origin := by dsimp [z]; ring
      _ = (f.slope : ℤ) * t * P + (z / P * P + z % P) + origin := by rw [h]
      _ = _ := by ring
  change (((f.slope : ℤ) * ((t * P + phase : ℕ) : ℤ) + f.offset).toNat) = _
  rw [he, Int.toNat_natCast]

private theorem nullKernel_product_on_nonempty {I : Type*} [Fintype I]
    [DecidableEq I] {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) (f : I → AffineForm) (hf : Function.Injective f)
    (hs : ∀ j ∈ h, (Finset.univ.image fun i => (f i).slope).card ≤ j)
    (B : Finset I) (hB : B.Nonempty) :
    Tendsto (scalarCesaro (fun t => ∏ i ∈ B, v ((f i).cell t))) atTop (𝓝 0) := by
  classical
  let r := Fintype.card B
  let E : Fin r ≃ B := (Fintype.equivFin B).symm
  let g (i : Fin r) := f (E i).val
  have hr : 0 < r := by
    obtain ⟨i, hi⟩ := hB
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have hg : Function.Injective g := by
    intro i j H
    exact E.injective (Subtype.ext (hf H))
  have hG : ∀ j ∈ h, (Finset.univ.image fun i => (g i).slope).card ≤ j := by
    intro j hj
    apply (Finset.card_le_card ?_).trans (hs j hj)
    intro a ha
    obtain ⟨i, _, hia⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨(E i).val, Finset.mem_univ _, hia⟩
  have H : Tendsto (scalarCesaro (fun t => ∏ i : Fin r, v ((g i).cell t)))
      atTop (𝓝 0) := hv.2 r hr g hg hG
  have eq (t : ℕ) : (∏ i : Fin r, v ((g i).cell t)) =
      ∏ i ∈ B, v ((f i).cell t) := by
    calc
      _ = ∏ i : B, v ((f i.val).cell t) :=
        E.prod_comp (fun i : B => v ((f i.val).cell t))
      _ = _ := Finset.prod_coe_sort B (fun i => v ((f i).cell t))
  rwa [funext eq] at H

/-- A product of affine bias factors contributes only its empty term
to the limiting empirical expectation, under the null-kernel tests. -/
theorem nullKernel_mean_affine_bias_product {I : Type*} [Fintype I]
    {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) (f : I → AffineForm) (hf : Function.Injective f)
    (hs : ∀ j ∈ h, (Finset.univ.image fun i => (f i).slope).card ≤ j)
    (a : I → ℝ) :
    Tendsto (scalarCesaro (fun t => ∏ i, (1 + a i * v ((f i).cell t)))) atTop (𝓝 1) := by
  classical
  let U : Finset (Finset I) := Finset.univ.powerset.erase ∅
  have hterms (B : Finset I) (mem : B ∈ U) :
      Tendsto (scalarCesaro (fun t => ∏ i ∈ B, a i * v ((f i).cell t))) atTop (𝓝 0) := by
    have hB : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp mem).1
    simp only [Finset.prod_mul_distrib]
    exact scalarCesaro_const_mul _ _ (nullKernel_product_on_nonempty hv f hf hs B hB)
  have H := scalarCesaro_finite_sum U _ hterms
  have E (t : ℕ) : (∏ i, (1 + a i * v ((f i).cell t))) =
      1 + ∑ B ∈ U, ∏ i ∈ B, a i * v ((f i).cell t) := by
    rw [Finset.prod_one_add]
    rw [show (Finset.univ : Finset I).powerset = insert ∅ U by
      exact (Finset.insert_erase (Finset.mem_powerset.mpr (Finset.empty_subset _))).symm,
      Finset.sum_insert (by simp [U]), Finset.prod_empty]
  rw [funext E]
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).add H
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  unfold scalarCesaro
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [add_div, div_self (by exact_mod_cast (show N ≠ 0 by omega))]

/-- A nonzero limiting discrepancy of a consecutive selected parity test
is enough to contradict order-one preservation on the binary alphabet. -/
theorem notPreservesOrder_of_selected_parity {e : ℕ → ℕ} {h : Option ℕ}
    {r : ℕ} (hr : 0 < r) {x : ℕ → Fin 2} (hx : AtOrder h x)
    (hn : ¬ Tendsto (scalarCesaro (fun t =>
      kernelGroupParity (fun i : Fin r => x (e (t + i.val))))) atTop (𝓝 0)) :
    ¬ PreservesOrder e h (some 1) := by
  classical
  intro H
  have Hjoint : JointNormal 1 (x ∘ e) := H 2 (by decide) x hx
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let y (t : ℕ) (i : Fin r) : Fin 2 := x (e (t + i.val))
  have htuple (w : Fin r → Fin 2) : Tendsto (frequency fun t => y t = w)
      atTop (𝓝 (((2 : ℝ)^r)⁻¹)) := by
    have Q := affine_tuple_uniform_of_grouped_words (A := Fin r) (by decide : 0 < 2) (x ∘ e)
      (by simpa only [JointNormal, prefixList] using Hjoint)
      (fun _ => 1) (fun i => (i.val : ℤ)) (fun _ => by decide)
      (fun i j h => by
        have H := congrArg Prod.snd h
        change (i.val : ℤ) = (j.val : ℤ) at H
        exact Fin.ext (by exact_mod_cast H))
      (by
        have hs : (Finset.univ : Finset (Fin r)).image (fun _ => 1) ⊆
            ({1} : Finset ℕ) := by
          intro a ha
          obtain ⟨i, _hm, hi⟩ := Finset.mem_image.mp ha
          exact Finset.mem_singleton.mpr hi.symm
        simpa only [Finset.card_singleton] using Finset.card_le_card hs) w
    simpa only [y, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, one_mul,
      ← Int.natCast_add, Int.toNat_natCast, Function.comp_apply] using Q
  exact hn (scalarCesaro_uniform_centered y kernelGroupParity _ htuple (kernelGroupParity_sum hr))

end
end Agafonov.Algthermo
