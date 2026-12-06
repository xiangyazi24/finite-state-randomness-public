module
public import Agafonov.Algthermo.NullKernelGroupLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
@[expose] public section

/-!
# Independent laws for grouped tape coordinates

Grouping the coordinates of a finite tape event by their independent
labels gives a product of the corresponding single-label probabilities.
-/

namespace Agafonov.Algthermo

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Read one component of the tape from the label assigned to its group. -/
def groupedTape {I A B : Type*}
    (group : ℕ → I) (read : ℕ → A → B) (labels : I → A) (t : ℕ) : B :=
  read t (labels (group t))

/-- The local label event for a finite family of tape queries. -/
def queriedLabelEvent {I A B : Type*}
    (group : ℕ → I) (read : ℕ → A → B)
    (Q : Finset ℕ) (word : ℕ → B) (j : I) : Set A :=
  {a | ∀ t ∈ Q, group t = j → read t a = word t}

/-- A finite word event factors into its one-label marginal masses under
the product law, even when several queried positions share a label. -/
theorem groupedTape_cylinder_mass {I A B : Type*} [DecidableEq I]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : I → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (group : ℕ → I) (read : ℕ → A → B) (Q : Finset ℕ) (word : ℕ → B) :
    (Measure.infinitePi μ) {x | ∀ t ∈ Q, groupedTape group read x t = word t} =
      ∏ j ∈ Q.image group, μ j (queriedLabelEvent group read Q word j) := by
  have he : {x | ∀ t ∈ Q, groupedTape group read x t = word t} =
      Set.pi (Q.image group : Set I) (queriedLabelEvent group read Q word) := by
    ext x
    constructor
    · intro hx j hj t ht hgroup
      simpa only [groupedTape, hgroup] using hx t ht
    · intro hx t ht
      exact hx (group t) (Finset.mem_image.mpr ⟨t, ht, rfl⟩) t ht rfl
  rw [he]
  exact Measure.infinitePi_pi μ (fun j _ => (Set.toFinite _).measurableSet)

/-- The finite probability law whose full parity has assigned mean. -/
def biasedParityGroupPMF {r : ℕ} (hr : 0 < r) (a : ℝ) (ha : |a| ≤ 1) :
    PMF (Fin r → Fin 2) :=
  PMF.ofFintype (fun w => ENNReal.ofReal (biasedParityGroupMass a w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun w _ => biasedParityGroupMass_nonneg a ha w), biasedParityGroupMass_sum hr a,
      ENNReal.ofReal_one])

@[simp] theorem biasedParityGroupPMF_apply {r : ℕ} (hr : 0 < r) (a : ℝ) (ha : |a| ≤ 1)
    (w : Fin r → Fin 2) :
    biasedParityGroupPMF hr a ha w = ENNReal.ofReal (biasedParityGroupMass a w) :=
  PMF.ofFintype_apply _ _

/-- A group's label is indexed by its translate, and a filler label by its
own physical address. -/
def parityTapeLabel {r : ℕ} (embed : ℕ × Fin r → ℕ) (t : ℕ) : Sum ℕ ℕ := by
  classical
  exact if ht : t ∈ Set.range embed then Sum.inl (Classical.choose ht).1 else Sum.inr t

/-- Select the slot of a group label, or the first slot of a filler label. -/
def parityTapeSlot {r : ℕ} (hr : 0 < r) (embed : ℕ × Fin r → ℕ) (t : ℕ) : Fin r := by
  classical
  exact if ht : t ∈ Set.range embed then (Classical.choose ht).2 else ⟨0, hr⟩

/-- Read the binary tape determined by the parity-group labels. -/
def parityGroupTape {r : ℕ} (hr : 0 < r) (embed : ℕ × Fin r → ℕ)
    (labels : Sum ℕ ℕ → Fin r → Fin 2) : ℕ → Fin 2 :=
  groupedTape (parityTapeLabel embed) (fun t w => w (parityTapeSlot hr embed t)) labels

/-- Read the specified role at a cell in a nonoverlapping group. -/
theorem parityGroupTape_group_apply {r : ℕ} (hr : 0 < r) {embed : ℕ × Fin r → ℕ}
    (he : Function.Injective embed) (labels : Sum ℕ ℕ → Fin r → Fin 2)
    (n : ℕ) (i : Fin r) :
    parityGroupTape hr embed labels (embed (n, i)) = labels (Sum.inl n) i := by
  classical
  have H : embed (n,i) ∈ Set.range embed := ⟨(n,i), rfl⟩
  have Hchoose : Classical.choose H = (n,i) := he (Classical.choose_spec H)
  simp only [parityGroupTape, groupedTape, parityTapeLabel, parityTapeSlot,
    dite_eq_left H, Hchoose]

/-- A filler cell uses a distinct label's first slot. -/
theorem parityGroupTape_filler_apply {r : ℕ} (hr : 0 < r) {embed : ℕ × Fin r → ℕ}
    (labels : Sum ℕ ℕ → Fin r → Fin 2) {t : ℕ} (ht : t ∉ Set.range embed) :
    parityGroupTape hr embed labels t = labels (Sum.inr t) ⟨0,hr⟩ := by
  simp only [parityGroupTape, groupedTape, parityTapeLabel, parityTapeSlot, dite_eq_right ht]

/-- The label probabilities assign a biased law to a full group and the
uniform word law to a filler label. Only one slot of a filler is used. -/
def parityLabelPMF {r : ℕ} (hr : 0 < r) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    Sum ℕ ℕ → PMF (Fin r → Fin 2)
  | Sum.inl n => biasedParityGroupPMF hr (a n) (ha n)
  | Sum.inr _ => biasedParityGroupPMF hr 0 (by simp)

/-- The joint law of independent group and filler labels. -/
def parityTapeMeasure {r : ℕ} (hr : 0 < r) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    Measure (Sum ℕ ℕ → Fin r → Fin 2) :=
  Measure.infinitePi (fun j => (parityLabelPMF hr a ha j).toMeasure)

instance {r : ℕ} (hr : 0 < r) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) :
    IsProbabilityMeasure (parityTapeMeasure hr a ha) := by
  unfold parityTapeMeasure
  infer_instance

/-- Factor the finite cylinder masses of the concrete parity tape into
finite sums of the prescribed per-label masses. -/
theorem parityGroupTape_cylinder_mass {r : ℕ} (hr : 0 < r)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (embed : ℕ × Fin r → ℕ)
    (Q : Finset ℕ) (word : ℕ → Fin 2) :
    parityTapeMeasure hr a ha {labels | ∀ t ∈ Q,
      parityGroupTape hr embed labels t = word t} =
      ∏ j ∈ Q.image (parityTapeLabel embed),
        ∑ w ∈ Finset.univ.filter
            (fun w => w ∈ queriedLabelEvent (parityTapeLabel embed)
              (fun t (v : Fin r → Fin 2) => v (parityTapeSlot hr embed t)) Q word j),
          parityLabelPMF hr a ha j w := by
  classical
  unfold parityTapeMeasure parityGroupTape
  rw [groupedTape_cylinder_mass]
  apply Finset.prod_congr rfl
  intro j _hj
  let E := queriedLabelEvent (parityTapeLabel embed)
    (fun t (v : Fin r → Fin 2) => v (parityTapeSlot hr embed t)) Q word j
  have hE : (Finset.univ.filter (fun w => w ∈ E) : Set (Fin r → Fin 2)) = E := by
    ext w
    simp
  rw [← (parityLabelPMF hr a ha j).toMeasure_apply_finset, hE]

end
end Agafonov.Algthermo
