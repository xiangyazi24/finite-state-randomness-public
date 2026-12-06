module
public import Agafonov.Algthermo.MaskKernelCorrelation
@[expose] public section

/-!
# Affine query families and their cylinder tests

Item 7, §1.2 and Lemma X use distinct affine cells, with the number
of distinct slopes determining the order. The corresponding cylinder
criterion tests the same joint normality as the contiguous-word definition.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- Distinct affine forms have distinct addresses at all sufficiently large times. -/
theorem eventually_injective_cells {I : Type*} [Finite I] (f : I → AffineForm)
    (hf : Function.Injective f) :
    ∀ᶠ t : ℕ in atTop, Function.Injective (fun i => (f i).cell t) := by
  classical
  have hnonneg := eventually_nonnegative_slope_bases
    (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive)
  have hpair : ∀ i j, ∀ᶠ t : ℕ in atTop, (f i).cell t = (f j).cell t → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    by_cases hs : (f i).slope = (f j).slope
    · filter_upwards [hnonneg] with t ht h
      have he := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [AffineForm.cell, Int.toNat_of_nonneg (ht i), Int.toNat_of_nonneg (ht j)] at he
      rw [hs] at he
      exact hf (forms_eq_of_coordinates _ _ hs (add_left_cancel he))
    · have hlarge : ∀ᶠ t : ℕ in atTop,
          |(f j).offset - (f i).offset| < (t : ℤ) := by
        filter_upwards [eventually_ge_atTop (|(f j).offset - (f i).offset|.toNat + 1)] with t ht
        omega
      filter_upwards [hnonneg, hlarge] with t ht hl h
      have he := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [AffineForm.cell, Int.toNat_of_nonneg (ht i), Int.toNat_of_nonneg (ht j)] at he
      have he' : ((f i).slope - (f j).slope : ℤ) * (t : ℤ) =
          (f j).offset - (f i).offset := by
        rw [sub_mul]
        linarith
      have ha : 1 ≤ |((f i).slope - (f j).slope : ℤ)| := by
        have hp := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hs :
          ((f i).slope : ℤ) ≠ (f j).slope))
        omega
      have hge : (t : ℤ) ≤ |(f j).offset - (f i).offset| := by
        rw [← he', abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
        simpa using mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg t)
      exact (not_lt_of_ge hge hl).elim
  simpa only [eventually_all, Function.Injective] using hpair

/-- A fixed positive-slope query meets each physical cell a bounded number
of times. The bound absorbs the initial addresses clipped to zero. -/
theorem affine_query_fiber_bound {I : Type*} [Finite I] (f : I → AffineForm) :
    ∃ B : ℕ, ∀ N a i,
      ((Finset.range N).filter (fun t => (f i).cell t = a)).card ≤ B := by
  classical
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_nonnegative_slope_bases
      (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive))
  refine ⟨T + 1, fun N a i => ?_⟩
  let S := (Finset.range N).filter fun t => (f i).cell t = a
  let H := S.filter fun t => T ≤ t
  have hone : H.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have huT := (Finset.mem_filter.mp hu).2
    have hvT := (Finset.mem_filter.mp hv).2
    have hcell : (f i).cell u = (f i).cell v :=
      ((Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2).symm
    have h := congrArg (fun n : ℕ => (n : ℤ)) hcell
    simp only [AffineForm.cell, Int.toNat_of_nonneg (hT u huT i),
      Int.toNat_of_nonneg (hT v hvT i), add_left_inj] at h
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast (f i).positive.ne') h
  have hcover : S ⊆ Finset.range T ∪ H := by
    intro t ht
    by_cases h : T ≤ t
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (lt_of_not_ge h))
  change S.card ≤ T + 1
  calc
    _ ≤ (Finset.range T ∪ H).card := Finset.card_le_card hcover
    _ ≤ (Finset.range T).card + H.card := Finset.card_union_le _ _
    _ ≤ T + 1 := by simpa using hone

/-- A finite affine cylinder of specified letters. -/
def affineCylinder {b k : ℕ} (x : ℕ → Fin b) (f : Fin k → AffineForm) (v : Fin k → Fin b)
    (n : ℕ) : Prop :=
  ∀ i, x ((f i).cell n) = v i

/-- Uniform limits for all admissible affine cylinders imply joint normality
at the corresponding order, including the unbounded order. -/
theorem atOrder_of_affine_cylinders {b : ℕ} {h : Option ℕ} {x : ℕ → Fin b}
    (H : ∀ k, 0 < k → ∀ f : Fin k → AffineForm, Function.Injective f →
      (∀ j ∈ h, (Finset.univ.image (fun i => (f i).slope)).card ≤ j) →
      ∀ w : Fin k → Fin b,
      Tendsto (frequency (affineCylinder x f w)) atTop (𝓝 (((b : ℝ)^k)⁻¹))) :
    AtOrder h x := by
  classical
  have test (j : ℕ) (hj : ∀ q ∈ h, j ≤ q) : JointNormal j x := by
    intro r hr hrj a ha hmono c w hw
    let J := Σ i : Fin r, Fin (w i).length
    let k := Fintype.card J
    let E : Fin k ≃ J := (Fintype.equivFin J).symm
    let g (i : J) : AffineForm := ⟨a i.1, ha i.1, c i.1 + i.2.val⟩
    let f (i : Fin k) := g (E i)
    let v (i : Fin k) := (w (E i).1).get (E i).2
    have hk : 0 < k := by
      let i : Fin r := ⟨0, hr⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨i, ⟨0, List.ne_nil_iff_length_pos.mp (hw i)⟩⟩⟩
    have hg : Function.Injective g := by
      rintro ⟨i, l⟩ ⟨i', l'⟩ h
      have hh : i = i' := hmono.injective (congrArg AffineForm.slope h)
      subst i'
      have hh' : l = l' := by
        apply Fin.ext
        have h' : c i + (l.val : ℤ) = c i + (l'.val : ℤ) :=
          congrArg AffineForm.offset h
        omega
      subst l'
      rfl
    have hs : ∀ q ∈ h, (Finset.univ.image fun i => (f i).slope).card ≤ q := by
      intro q hq
      have hd : (Finset.univ.image fun i => (f i).slope) ⊆ Finset.univ.image a := by
        intro l hl
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hl
        exact Finset.mem_image.mpr ⟨(E i).1, Finset.mem_univ _, hi⟩
      exact (Finset.card_le_card hd).trans
        (Finset.card_image_le.trans (by simpa using hrj.trans (hj q hq)))
    have HL := H k hk f (hg.comp E.injective) hs v
    have hcard : k = ∑ i, (w i).length := by simp [k, J, Fintype.card_sigma]
    rw [show ((b : ℝ)^k)⁻¹ = ((b : ℝ)^(∑ i, (w i).length))⁻¹ by rw [hcard]] at HL
    apply event_frequency_limit_of_eventually_iff _ _ ?_ HL
    filter_upwards [eventually_nonnegative_slope_bases a c ha] with t ht
    let V (i : J) : Fin b := (w i.1).get i.2
    have hgroup := grouped_word_event a c (fun i => (w i).length) x t V ht
    have hword (i : Fin r) : (List.ofFn fun j => V ⟨i, j⟩) = w i := List.ofFn_get _
    simp only [hword, Fin.val_cast] at hgroup
    simp only [prefixList, hgroup]
    rw [funext_iff]
    have hcell (i : J) :
        (g i).cell t = (((a i.1 : ℤ) * t + c i.1).toNat + i.2.val) := by
      change ((a i.1 : ℤ) * t + (c i.1 + (i.2.val : ℤ))).toNat = _
      exact rectangle_cell_add _ _ _ _ (ht i.1)
    constructor
    · intro H' i
      have hi := H' (E.symm i)
      change x ((g (E (E.symm i))).cell t) = V (E (E.symm i)) at hi
      rw [E.apply_symm_apply] at hi
      simpa only [hcell] using hi
    · intro H' i
      simpa [affineCylinder, f, v, hcell, V] using H' (E i)
  cases h with
  | none =>
      intro j _
      exact test j (by simp)
  | some j =>
      exact test j (by simp +contextual)

end Agafonov.Algthermo.Order
