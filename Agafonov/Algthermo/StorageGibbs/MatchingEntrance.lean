module
public import Agafonov.Algthermo.StorageGibbs.EntranceLimits
public import Agafonov.Algthermo.StorageGibbs.GenericShifts
@[expose] public section

/-!
# First entrances into a matching class

For *Gibbs-generic likelihood ratios*, §3, a fixed entrance uses the
state likelihood along the shifted tape and one reverse cylinder ratio.
Quasi-Bernoulli domination makes the sum of the entrance limits valid.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter Topology
open scoped BigOperators

noncomputable section

/-- The finite first-entrance sums converge for a matching class if
the normalized entrance weights have summable total mass. -/
theorem matchingEntrance_tendsto {b : ℕ} {I : Type*} [Fintype I]
    (P : List (Fin b) → ℝ) (hP : ∀ w, 0 < P w) (D : ℝ) (hD : 0 < D)
    (hQB : ∀ u v, P u * P v / D ≤ P (u++v))
    (N : I → List (Fin b) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hN : ∀ i w, 0 ≤ N i w ∧ N i w ≤ C * P w)
    (κ : ℕ → I → ℝ) (hκ : ∀ t i, 0 ≤ κ t i) (x : ℕ → Fin b)
    (hMajor : Summable (fun t => (∑ i, κ t i) / P (prefixList x t)))
    (hShift : ∀ t i, ∃ l : ℝ, Tendsto (fun n : ℕ =>
      N i (prefixList (tapeShift t x) n) / P (prefixList (tapeShift t x) n)) atTop (𝓝 l))
    (hRev : ∀ t, ∃ l : ℝ, 0 < l ∧ Tendsto (fun n : ℕ =>
      P (prefixList x t ++ prefixList (tapeShift t x) n) /
        P (prefixList (tapeShift t x) n)) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ t ∈ Finset.range (n+1),
      (∑ i, κ t i * N i (prefixList (tapeShift t x) (n-t))) /
        P (prefixList x n)) atTop (𝓝 l) := by
  let A (n t : ℕ) := if t ≤ n then
    (∑ i, κ t i * N i (prefixList (tapeShift t x) (n-t))) / P (prefixList x n)
    else 0
  let G (t : ℕ) := D*C*((∑ i,κ t i) / P (prefixList x t))
  have hG : Summable G := hMajor.mul_left (D*C)
  have hzero (n t : ℕ) : 0 ≤ A n t := by
    unfold A
    split
    · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hκ t i) (hN i _).1) (hP _).le
    · exact le_rfl
  have hbound (n t : ℕ) : A n t ≤ G t := by
    unfold A
    split
    next htn =>
      let u := prefixList x t
      let v := prefixList (tapeShift t x) (n-t)
      have he : prefixList x n = u++v := by
        have h : prefixList x (t+(n-t)) = u++v := prefix_add x t (n-t)
        rwa [Nat.add_sub_of_le htn] at h
      change (∑ i, κ t i * N i v) / P (prefixList x n) ≤ _
      rw [he]
      have hsum : (∑ i, κ t i * N i v) ≤ (∑ i, κ t i) * (C * P v) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hN i v).2 (hκ t i)
      have hNonneg : 0 ≤ ∑ i, κ t i := Finset.sum_nonneg fun i _ => hκ t i
      have hQ : 0 < P u * P v / D := div_pos (mul_pos (hP u) (hP v)) hD
      calc
        _ ≤ ((∑ i, κ t i) * (C * P v)) / P (u++v) :=
          div_le_div_of_nonneg_right hsum (hP _).le
        _ ≤ ((∑ i, κ t i) * (C * P v)) / (P u * P v / D) :=
          div_le_div_of_nonneg_left (mul_nonneg hNonneg (mul_nonneg hC (hP v).le)) hQ (hQB u v)
        _ = G t := by
          change _ = D*C*((∑ i,κ t i)/P u)
          field_simp [(hP u).ne',(hP v).ne',hD.ne']
    next =>
      exact mul_nonneg (mul_nonneg hD.le hC) (div_nonneg
        (Finset.sum_nonneg fun i _ => hκ t i) (hP _).le)
  have ht (t : ℕ) : ∃ l, Tendsto (fun n => A n t) atTop (𝓝 l) := by
    choose L hL using hShift t
    obtain ⟨a,ha,hTa⟩ := hRev t
    let z := tapeShift t x
    let u := prefixList x t
    have hsum := tendsto_finsetSum (Finset.univ : Finset I)
      (fun i _ => (hL i).const_mul (κ t i))
    refine ⟨(∑ i, κ t i * L i)/a,?_⟩
    apply (tendsto_add_atTop_iff_nat t).mp
    refine (hsum.div hTa ha.ne').congr (fun n => ?_)
    dsimp only [Function.comp_apply,A]
    rw [ite_eq_left (by omega : t ≤ n+t), show n+t-t = n by omega]
    rw [show prefixList x (n+t) = u++prefixList z n by rw [Nat.add_comm]; exact prefix_add x t n]
    change ((∑ i, κ t i * (N i (prefixList z n) / P (prefixList z n))) /
      (P (u ++ prefixList z n) / P (prefixList z n))) = _
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    field_simp [(hP (prefixList z n)).ne', (hP (u ++ prefixList z n)).ne']
    rfl
  choose L hL using ht
  refine ⟨∑' t, L t,(entranceSum_tendsto A G L hG hzero hbound hL).congr (fun n => ?_)⟩
  apply Finset.sum_congr rfl
  intro t ht
  have htn : t ≤ n := by
    have := Finset.mem_range.mp ht
    omega
  simp only [A, ite_eq_left htn]

end

end Agafonov.Algthermo.StorageGibbs
