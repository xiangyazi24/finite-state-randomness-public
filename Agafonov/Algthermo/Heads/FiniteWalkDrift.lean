module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# The drift and bounded potential of a finite free walk

The paired timing estimates in *Selection-based multi-head
Kamae–Weiss* (§3.14) use a common retained-count drift on
each closed communicating class. The finite Poisson equation
supplies a martingale correction for its physical-time counts.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

private def freeWalkMean {A Q : Type} [Fintype A] (step : Q → A → Q)
    (f : Q → ℝ) (s : Q) : ℝ := (∑ a, f (step s a))/(Fintype.card A : ℝ)

private theorem freeWalkMean_lower {A Q : Type} [Fintype A] [Nonempty A] (step : Q → A → Q)
    (f : Q → ℝ) (s : Q) {l : ℝ} (hl : ∀ a, l ≤ f (step s a)) : l ≤ freeWalkMean step f s := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ _a : A, l) = l*(Fintype.card A : ℝ) := by
    simp [nsmul_eq_mul,mul_comm]
  apply (le_div_iff₀ hA).2
  rw [← hsum]
  exact Finset.sum_le_sum (fun a _ => hl a)

private theorem freeWalkMean_upper {A Q : Type} [Fintype A] [Nonempty A] (step : Q → A → Q)
    (f : Q → ℝ) (s : Q) {u : ℝ} (hu : ∀ a, f (step s a) ≤ u) : freeWalkMean step f s ≤ u := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ _a : A, u) = u*(Fintype.card A : ℝ) := by
    simp [nsmul_eq_mul,mul_comm]
  apply (div_le_iff₀ hA).2
  rw [← hsum]
  exact Finset.sum_le_sum (fun a _ => hu a)

private theorem freeWalk_superharmonic_constant {A Q : Type} [Fintype A] [Nonempty A] [Fintype Q]
    (step : Q → A → Q) (reach : ∀ s t, ∃ w : List A, w.foldl step s = t)
    (t : Q) (f : Q → ℝ) (hf : ∀ s, freeWalkMean step f s ≤ f s) : ∀ s, f s = f t := by
  obtain ⟨s₀,_,hmin⟩ := Finset.exists_min_image Finset.univ f ⟨t,Finset.mem_univ _⟩
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hstep (s : Q) (hs : f s = f s₀) (a : A) : f (step s a) = f s₀ := by
    apply le_antisymm _ (hmin _ (Finset.mem_univ _))
    by_contra! h
    have hsum : (∑ _b : A, f s₀) < ∑ b : A, f (step s b) :=
      Finset.sum_lt_sum (fun b _ => hmin _ (Finset.mem_univ _)) ⟨a,Finset.mem_univ _,h⟩
    have H := (div_le_iff₀ hA).1 (hf s)
    change (∑ a, f (step s a)) ≤ f s*(Fintype.card A : ℝ) at H
    rw [hs] at H
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
    linarith only [H,hsum]
  have hr (s : Q) (hs : f s = f s₀) (w : List A) : f (w.foldl step s) = f s₀ := by
    induction w generalizing s with
    | nil => exact hs
    | cons a w ih => exact ih (step s a) (hstep s hs a)
  have hflat (s : Q) : f s = f s₀ := by
    obtain ⟨w,rfl⟩ := reach s₀ s
    exact hr s₀ rfl w
  exact fun s => (hflat s).trans (hflat t).symm

private def freeWalkPoissonMap {A Q : Type} [Fintype A] (step : Q → A → Q) (t : Q) :
    (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun f s := f s-freeWalkMean step f s+f t
  map_add' f g := by
    funext s
    simp only [Pi.add_apply,freeWalkMean,Finset.sum_add_distrib,add_div]
    ring
  map_smul' c f := by
    funext s
    simp only [Pi.smul_apply,smul_eq_mul,freeWalkMean,← Finset.mul_sum,RingHom.id_apply]
    ring

/-- A nonnegative state reward which is positive somewhere
in a finite irreducible uniformly labeled walk has positive
constant drift and a bounded Poisson potential. -/
theorem freeWalk_exists_positive_drift {A Q : Type} [Fintype A] [Nonempty A] [Fintype Q]
    (step : Q → A → Q) (reach : ∀ s t, ∃ w : List A, w.foldl step s = t)
    (r : Q → ℝ) (hr : ∀ s, 0 ≤ r s) (t : Q) (ht : 0 < r t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ h : Q → ℝ,
      ∀ s, r s = δ+h s-(∑ a, h (step s a))/(Fintype.card A : ℝ) := by
  let L := freeWalkPoissonMap step t
  have hint : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    have h0 (s : Q) : f s-freeWalkMean step f s+f t = 0 := by
      exact congrFun (LinearMap.mem_ker.mp hf) s
    obtain ⟨lo,_,hl⟩ := Finset.exists_min_image Finset.univ f ⟨t,Finset.mem_univ _⟩
    obtain ⟨hi,_,hh⟩ := Finset.exists_max_image Finset.univ f ⟨t,Finset.mem_univ _⟩
    have hlo := freeWalkMean_lower step f lo (fun a => hl (step lo a) (Finset.mem_univ _))
    have hhi := freeWalkMean_upper step f hi (fun a => hh (step hi a) (Finset.mem_univ _))
    have hz : f t = 0 := by linarith only [h0 lo,h0 hi,hlo,hhi]
    have hsuper (s : Q) : freeWalkMean step f s ≤ f s := by linarith only [h0 s,hz]
    funext s
    exact (freeWalk_superharmonic_constant step reach t f hsuper s).trans hz
  obtain ⟨f,hf⟩ := LinearMap.injective_iff_surjective.mp hint r
  have he (s : Q) : f s-freeWalkMean step f s+f t = r s := congrFun hf s
  obtain ⟨lo,_,hl⟩ := Finset.exists_min_image Finset.univ f ⟨t,Finset.mem_univ _⟩
  have hlu := freeWalkMean_lower step f lo (fun a => hl (step lo a) (Finset.mem_univ _))
  have hp : 0 ≤ f t := by linarith only [hlu,he lo,hr lo]
  have hp' : 0 < f t := by
    by_contra! hn
    have hz : f t = 0 := le_antisymm hn hp
    have hsuper (s : Q) : freeWalkMean step f s ≤ f s := by linarith only [he s,hr s,hz]
    have hflat := freeWalk_superharmonic_constant step reach t f hsuper
    have H : freeWalkMean step f t = f t := le_antisymm (hsuper t)
      (freeWalkMean_lower step f t (fun a => (hflat (step t a)).ge))
    linarith only [he t,H,hz,ht]
  exact ⟨f t,hp',f,fun s => by unfold freeWalkMean at he; linarith only [he s]⟩

end
end Agafonov.Algthermo.Heads
