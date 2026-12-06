module
public import Agafonov.Algthermo.StorageGibbs.HiddenSupport
public import Agafonov.Algthermo.StorageGibbs.FirstEntrance
public import Agafonov.Algthermo.StorageGibbs.EmissionMarginals
@[expose] public section

/-!
# Uniform escape of the transient hidden path weights

In the first-entrance expansion of *Gibbs-generic likelihood ratios*,
§3, restricting each pretransition state to the complement of the
closed classes yields a matrix with a strict row bound at some power.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

/-- Zero the rows of the hidden transition that already reached a closed class. -/
def outsideRows {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (1-stateProjection S)*A

/-- Outside rows are unaltered and rows of the selected states vanish. -/
theorem outsideRows_apply {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : outsideRows S A i j = if i ∈ S then 0 else A i j := by
  classical
  have hdiag : (1-stateProjection S : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun i => if i ∈ S then 0 else 1) := by
    ext q r
    by_cases h : q=r
    · subst r
      by_cases hm : q ∈ S <;> simp [stateProjection,hm]
    · simp [stateProjection,h]
  rw [outsideRows, hdiag, Matrix.diagonal_mul]
  split <;> simp

/-- Nonnegative matrices with bounded row sums multiply their row bounds. -/
theorem matrix_rowSum_mul_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r s : ℝ}
    (ha : ∀ i, (∑ j, A i j) ≤ r) (hb : ∀ i, (∑ j, B i j) ≤ s) (hs : 0 ≤ s)
    (i : Fin d) : (∑ j, (A*B) i j) ≤ r*s := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ j, A i j * s := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hb j) (hA i j)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (ha i) hs

/-- All words of one length sum to the hidden power after deleting rows. -/
theorem hiddenTransition_outsideRows {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin d)) :
    hiddenTransition (fun a => outsideRows S (M a)) = outsideRows S (hiddenTransition M) := by
  unfold hiddenTransition outsideRows
  rw [Finset.mul_sum]

/-- There is a common time after which the transient survival is
strictly below one for every initial state. -/
theorem outsideRows_uniform_pow {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin d)) :
    let S := (closedClasses (fun i j => 0 < P i j)).biUnion id
    ∃ (L : ℕ) (r : ℝ), 0 < L ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ i, (∑ j, (outsideRows S P ^ L) i j) ≤ r := by
  classical
  let S := (closedClasses (fun i j => 0 < P i j)).biUnion id
  let T := outsideRows S P
  have hp (i j : Fin d) : 0 ≤ P i j := Matrix.nonneg_of_mem_rowStochastic hP
  have ht (i j : Fin d) : 0 ≤ T i j := by
    simp only [T,outsideRows_apply]
    split <;> simp [hp]
  have hle (i j : Fin d) : T i j ≤ P i j := by
    simp only [T,outsideRows_apply]
    split <;> simp [hp]
  have hpow (L : ℕ) (i j : Fin d) : (T^L) i j ≤ (P^L) i j := by
    induction L generalizing i j with
    | zero => simp
    | succ n ih =>
        simp only [pow_succ, Matrix.mul_apply]
        exact Finset.sum_le_sum fun k _ => mul_le_mul (ih i k) (hle k j) (ht k j)
          (Matrix.pow_apply_nonneg hp _ _ _)
  have hClosed (i : Fin d) (hi : i ∈ S) (j : Fin d) (hej : 0 < P i j) : j ∈ S :=
    closedClasses_biUnion_closed _ hi hej
  have hHit (i : Fin d) : ∃ L : ℕ, 0 < ∑ j ∈ S, (P^L) i j := by
    obtain ⟨J,hJ,j,hj,hReach⟩ := exists_reached_closedClass (fun i j => 0 < P i j) i
    obtain ⟨L,hL⟩ := positive_power_of_reaches P hp hReach
    have hjs : j ∈ S := Finset.mem_biUnion.mpr ⟨J,(mem_closedClasses _).mpr hJ,hj⟩
    exact ⟨L,hL.trans_le (Finset.single_le_sum (fun z _ => Matrix.pow_apply_nonneg hp L i z) hjs)⟩
  choose ell hell using hHit
  let N := ∑ i, ell i
  have hAll (i : Fin d) : 0 < ∑ j ∈ S, (P^N) i j :=
    (hell i).trans_le (closedMass_mono P hP S hClosed i
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  have hLoss (i : Fin d) : (∑ j, (T^(N+1)) i j) < 1 := by
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hrows (k : Fin d) : (∑ j, T k j) = if k ∈ S then 0 else 1 := by
      by_cases hk : k ∈ S
      · simp [T,outsideRows_apply,hk]
      · simp only [T,outsideRows_apply,hk,ite_false]
        exact Matrix.sum_row_of_mem_rowStochastic hP k
    simp_rw [hrows, mul_ite, mul_zero, mul_one]
    let C := Finset.univ.filter fun k : Fin d => k ∉ S
    have hfilter : (∑ k, if k ∈ S then 0 else (T^N) i k) = ∑ k ∈ C, (T^N) i k := by
      change _ = ∑ k ∈ Finset.univ.filter (fun k : Fin d => k ∉ S), (T^N) i k
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ∈ S <;> simp [hk]
    rw [hfilter]
    have hc := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun k : Fin d => k ∈ S) (f := fun k => (P^N) i k)
    have htotal : (∑ k, (P^N) i k) = 1 :=
      Matrix.sum_row_of_mem_rowStochastic ((Matrix.rowStochastic ℝ (Fin d)).pow_mem hP N) i
    have hS' : Finset.univ.filter (fun k : Fin d => k ∈ S) = S := by ext k; simp
    rw [htotal, hS'] at hc
    apply lt_of_le_of_lt (Finset.sum_le_sum fun k _ => hpow N i k)
    linarith only [hc,hAll i]
  by_cases hd : d = 0
  · subst d
    exact ⟨1,0,by decide,le_rfl,by norm_num,fun i => i.elim0⟩
  · have hI : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,Nat.pos_of_ne_zero hd⟩,Finset.mem_univ _⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ∑ j, (T^(N+1)) i j) hI
    exact ⟨N+1,∑ j, (T^(N+1)) i j,Nat.succ_pos _,
      Finset.sum_nonneg (fun j _ => Matrix.pow_apply_nonneg ht (N+1) i j),
      hLoss i,fun j => hi j (Finset.mem_univ _)⟩

end

end Agafonov.Algthermo.StorageGibbs
