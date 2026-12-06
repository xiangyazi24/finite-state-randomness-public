module
public import Agafonov.Algthermo.Order.AffineGroupPhases
@[expose] public section

/-!
# Symbolic affine group labels on one phase

For item 7, Theorem P a symbolic group label is an affine index form.
A symbolic private label is the affine physical address of the query.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Evaluate a symbolic group label or private label at a parameter. -/
def evaluateGroupLabel (t : ℕ) : AffineForm ⊕ AffineForm → ℕ ⊕ ℕ :=
  Sum.map (fun f => f.cell t) (fun f => f.cell t)

private def scaledPhaseForm (f : AffineForm) (P : ℕ) (hP : 0 < P) (θ : ℕ) : AffineForm :=
  ⟨P*f.slope, Nat.mul_pos hP f.positive, (f.slope : ℤ) * θ + f.offset⟩

private theorem scaledPhaseForm_eval (f : AffineForm) (P : ℕ) (hP : 0 < P) (θ t : ℕ) :
    (scaledPhaseForm f P hP θ).cell t = f.cell (t*P+θ) := by
  unfold AffineForm.cell scaledPhaseForm
  congr 1
  push_cast
  ring

/-- On each parameter phase, all source queries have fixed slots and
symbolic labels. The group-index slope times the slot slope is the
scaled source slope of that query. -/
theorem affineGroup_phase_labels {r k : ℕ} (hr : 0 < r) (g : Fin r → AffineForm)
    (hg : Function.Injective (fun a : ℕ × Fin r => (g a.2).cell a.1))
    (f : Fin k → AffineForm) (P : ℕ) (hP : 0 < P) (hdiv : ∀ i, (g i).slope ∣ P) (θ : ℕ) :
    ∃ (L : Fin k → AffineForm ⊕ AffineForm) (slot : Fin k → Fin r),
      (∀ j a, L j = Sum.inl a → (g (slot j)).slope * a.slope = P * (f j).slope) ∧
      ∀ᶠ t : ℕ in atTop, ∀ j,
        affineGroupAddress hr g ((f j).cell (t*P+θ)) = (evaluateGroupLabel t (L j), slot j) := by
  choose v active hsl hs using
    fun (j : Fin k) (i : Fin r) => affineGroup_phase_coordinate (g i) (f j) hP (hdiv i) θ
  let slot (j : Fin k) : Fin r :=
    if p : ∃ i, active j i then p.choose else ⟨0, hr⟩
  let L (j : Fin k) : AffineForm ⊕ AffineForm :=
    if ∃ i, active j i then Sum.inl (v j (slot j)) else Sum.inr (scaledPhaseForm (f j) P hP θ)
  refine ⟨L, slot, ?_, ?_⟩
  · intro j a ha
    unfold L at ha
    split_ifs at ha
    injection ha with h'
    rw [← h']
    exact hsl j (slot j)
  have H : ∀ᶠ t : ℕ in atTop, ∀ j i n,
      (g i).cell n = (f j).cell (t*P+θ) ↔ active j i ∧ n = (v j i).cell t :=
    eventually_all.mpr (fun j => eventually_all.mpr (fun i => hs j i))
  filter_upwards [H] with t ht j
  by_cases hj : ∃ i, active j i
  · have hc : (g (slot j)).cell ((v j (slot j)).cell t) = (f j).cell (t*P+θ) :=
      (ht j (slot j) _).mpr ⟨by simpa [slot, hj] using hj.choose_spec, rfl⟩
    rw [← hc, affineGroupAddress_in_group hr g hg]
    simp [L, hj, evaluateGroupLabel]
  · have hc (n : ℕ) (i : Fin r) : (g i).cell n ≠ (f j).cell (t*P+θ) :=
      fun H => hj ⟨i, ((ht j i n).mp H).1⟩
    rw [affineGroupAddress_outside hr g _ hc]
    simp [L, slot, hj, evaluateGroupLabel, scaledPhaseForm_eval]

/-- Evaluating symbolic labels is eventually injective on every fixed
finite support. -/
theorem eventually_evaluateGroupLabel_injOn (T : Finset (AffineForm ⊕ AffineForm)) :
    ∀ᶠ t : ℕ in atTop, Set.InjOn (evaluateGroupLabel t) T := by
  let p : AffineForm ⊕ AffineForm → AffineForm := Sum.elim id id
  let T' := T.image p
  filter_upwards [eventually_injective_cells (fun a : T' => a.val) Subtype.val_injective] with t ht
  intro a ha b hb h
  have hEq : (p a).cell t = (p b).cell t := by
    cases a <;> cases b <;> simp_all [evaluateGroupLabel, p]
  have H : p a = p b := congrArg Subtype.val
    (ht (a₁ := ⟨p a, Finset.mem_image_of_mem _ ha⟩) (a₂ := ⟨p b, Finset.mem_image_of_mem _ hb⟩) hEq)
  cases a <;> cases b <;> simp_all [evaluateGroupLabel, p]

end

end Agafonov.Algthermo.Order
