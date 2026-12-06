module
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section

/-!
# Combining lag occupancy tails over residue classes

In the flag-and-copy and causal one-head sources of *Selection-based
multi-head Kamae–Weiss* (§§3.7.2, 3.9.3), windows in one residue
class can be separated. The estimate for all starts follows by a
finite union over the classes. No probabilistic relation between
different classes is used.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

/-- The block indices of one residue class in the given interval. -/
def residueIndices (a L d : ℕ) (r : Fin d) : Finset ℕ :=
  (Finset.Ico a (a+L)).filter (fun j => j%d = r.val)

private theorem sum_residueCards (a L d : ℕ) (hd : 0 < d) :
    (∑ r : Fin d, (residueIndices a L d r).card) = L := by
  let f (j : ℕ) : Fin d := ⟨j%d,Nat.mod_lt _ hd⟩
  have he (r : Fin d) : residueIndices a L d r =
      (Finset.Ico a (a+L)).filter (fun j => f j = r) := by
    ext j
    simp only [residueIndices,Finset.mem_filter,Fin.ext_iff,f]
  have H : (Finset.Ico a (a+L)).card =
      ∑ r : Fin d, ((Finset.Ico a (a+L)).filter (fun j => f j = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  simpa only [← he,Nat.card_Ico,Nat.add_sub_cancel_left] using H.symm

private theorem sum_residueHits (a L d : ℕ) (hd : 0 < d) (P : ℕ → Prop) :
    (∑ r : Fin d, ((residueIndices a L d r).filter P).card) =
      ((Finset.Ico a (a+L)).filter P).card := by
  let S := (Finset.Ico a (a+L)).filter P
  let f (j : ℕ) : Fin d := ⟨j%d,Nat.mod_lt _ hd⟩
  have he (r : Fin d) : (residueIndices a L d r).filter P =
      S.filter (fun j => f j = r) := by
    ext j
    simp only [S,residueIndices,Finset.mem_filter,Fin.ext_iff,f]
    tauto
  have H : S.card = ∑ r : Fin d, (S.filter (fun j => f j = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  simpa only [← he] using H.symm

/-- If each residue class exceeds its linear bound plus `t` with
probability at most `b`, then the whole interval exceeds its linear
bound plus `d*t` with probability at most `d*b`. -/
theorem lagOccupancy_of_residue_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hit : Ω → ℕ → Prop) (a L d : ℕ) (hd : 0 < d) (q t : ℝ) (b : ℝ≥0∞)
    (hrow : ∀ r : Fin d, μ {x | q*((residueIndices a L d r).card : ℝ)+t ≤
      (((residueIndices a L d r).filter (hit x)).card : ℝ)} ≤ b) :
    μ {x | q*(L : ℝ)+(d : ℝ)*t <
      (((Finset.Ico a (a+L)).filter (hit x)).card : ℝ)} ≤ (d : ℝ≥0∞)*b := by
  let E (r : Fin d) : Set Ω :=
    {x | q*((residueIndices a L d r).card : ℝ)+t ≤
      (((residueIndices a L d r).filter (hit x)).card : ℝ)}
  have hsub : {x | q*(L : ℝ)+(d : ℝ)*t < (((Finset.Ico a (a+L)).filter (hit x)).card : ℝ)} ⊆
      ⋃ r, E r := by
    intro x hx
    by_contra h
    have hlt (r : Fin d) : x ∉ E r := fun he => h (Set.mem_iUnion.mpr ⟨r,he⟩)
    have hbound (r : Fin d) : (((residueIndices a L d r).filter (hit x)).card : ℝ) ≤
        q*((residueIndices a L d r).card : ℝ)+t := (not_le.mp (hlt r)).le
    have H := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin d))) => hbound r)
    have hcard : (∑ r : Fin d, ((residueIndices a L d r).card : ℝ)) = L := by
      exact_mod_cast sum_residueCards a L d hd
    have htotal : (∑ r : Fin d, (((residueIndices a L d r).filter (hit x)).card : ℝ)) =
        (((Finset.Ico a (a+L)).filter (hit x)).card : ℝ) := by
      exact_mod_cast sum_residueHits a L d hd (hit x)
    rw [htotal,Finset.sum_add_distrib,← Finset.mul_sum,hcard,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    exact (not_lt_of_ge H) hx
  calc
    _ ≤ μ (⋃ r, E r) := measure_mono hsub
    _ ≤ ∑ r, μ (E r) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _r : Fin d, b := Finset.sum_le_sum (fun r _ => hrow r)
    _ = _ := by simp [nsmul_eq_mul]

end Agafonov.Algthermo.Heads
