module
public import Agafonov.Algthermo.ReturnChannels
@[expose] public section

/-!
# Orbit energy and full energy

In §4 of *Partition functions of finite-state energies and loss of
normality*, a channel observable is bounded by the full energy.
The comparison follows from inclusion of the families of legal runs.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

/-- Enlarging a nonempty family of legal runs can only increase its size. -/
theorem runSize_le_of_imp {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (w : List (Fin b))
    (p q : (Fin (w.length + 1) → Fin d) → Prop)
    (hn : ∃ x, M.Legal w x ∧ p x) (hpq : ∀ x, p x → q x) :
    M.runSize mode w p ≤ M.runSize mode w q := by
  let L (p : (Fin (w.length + 1) → Fin d) → Prop) :=
    Finset.univ.filter fun x => M.Legal w x ∧ p x
  let W (x : Fin (w.length + 1) → Fin d) :=
    ∑ i : Fin w.length, (M.weight (x i.castSucc) (w.get i) (x i.succ)).getD 0
  have hsub : L p ⊆ L q := by
    intro x hx
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hpq x hx.2⟩
  obtain ⟨x, hx, hxp⟩ := hn
  have hmem : x ∈ L p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxp⟩
  cases mode with
  | matrixProduct =>
      change logBits (∑ x ∈ L p, (2 : ℝ)^W x) ≤ logBits (∑ x ∈ L q, (2 : ℝ)^W x)
      have hnneg (x : Fin (w.length + 1) → Fin d) : 0 ≤ (2 : ℝ)^W x :=
        Real.rpow_nonneg (by norm_num) _
      have hpos : 0 < ∑ x ∈ L p, (2 : ℝ)^W x :=
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (W x)).trans_le
          (Finset.single_le_sum (fun z _ => hnneg z) hmem)
      unfold logBits
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hpos
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hnneg z)))
        (Real.log_pos (by norm_num)).le
  | tropical =>
      change sSup (W '' (L p : Set _)) ≤ sSup (W '' (L q : Set _))
      have hp : (W '' (L p : Set _)).Nonempty := ⟨_, x, hmem, rfl⟩
      have hbounded : BddAbove (W '' (L q : Set _)) :=
        ((Finset.finite_toSet _).image _).bddAbove
      exact csSup_le_csSup hbounded hp (Set.image_mono hsub)

/-- The energy of an orbit with a nonempty family of runs from each
starting cluster is bounded by the full energy. -/
theorem orbitEnergy_le_energy {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (J : Finset (Fin d)) (O : Finset (Finset (Fin d)))
    (hO : O.Nonempty) (w : List (Fin b))
    (hr : ∀ C ∈ O, ∃ x : Fin (w.length + 1) → Fin d,
      M.Legal w x ∧ x 0 ∈ C ∧ ∀ t, x t ∈ J) :
    M.orbitEnergy mode J O w ≤ M.energy mode w := by
  cases w with
  | nil => exact le_rfl
  | cons a w =>
      change (∑ C ∈ O, M.runSize mode (a :: w) (fun x => x 0 ∈ C ∧ ∀ t, x t ∈ J)) /
        (O.card : ℝ) ≤ M.runSize mode (a :: w) (fun _ => True)
      apply (div_le_iff₀ (Nat.cast_pos.mpr hO.card_pos)).mpr
      calc
        _ ≤ ∑ _C ∈ O, M.runSize mode (a :: w) (fun _ => True) :=
          Finset.sum_le_sum (fun C hC => runSize_le_of_imp M mode _ _ _ (hr C hC)
            (fun _ _ => trivial))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Averaging a uniform channel cut bound over an orbit preserves
the same cut bound because the destination clusters are permuted. -/
theorem orbitEnergy_cut_of_runSize {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (J : Finset (Fin d)) (O : Finset (Finset (Fin d)))
    (hO : O.Nonempty) (u v : List (Fin b)) (hu : u ≠ []) (hv : v ≠ [])
    (σ : Equiv.Perm ↥O) (K : ℝ)
    (hcut : ∀ C : ↥O,
      let a := M.runSize mode u (fun x => x 0 ∈ C.val ∧ ∀ t, x t ∈ J)
      let b := M.runSize mode v (fun x => x 0 ∈ (σ C).val ∧ ∀ t, x t ∈ J)
      let c := M.runSize mode (u ++ v) (fun x => x 0 ∈ C.val ∧ ∀ t, x t ∈ J)
      c ≤ a + b ∧ a + b ≤ c + K) :
    M.orbitEnergy mode J O (u ++ v) ≤ M.orbitEnergy mode J O u + M.orbitEnergy mode J O v ∧
      M.orbitEnergy mode J O u + M.orbitEnergy mode J O v ≤
        M.orbitEnergy mode J O (u ++ v) + K := by
  let r (w : List (Fin b)) (C : ↥O) :=
    M.runSize mode w (fun x => x 0 ∈ C.val ∧ ∀ t, x t ∈ J)
  let S (w : List (Fin b)) := ∑ C : ↥O, r w C
  have hrep (z : List (Fin b)) (hz : z ≠ []) :
      M.orbitEnergy mode J O z = S z / (O.card : ℝ) := by
    cases z with
    | nil => exact (hz rfl).elim
    | cons a z =>
        change _ / (O.card : ℝ) = _ / (O.card : ℝ)
        congr 1
        simp only [S, r, Finset.univ_eq_attach]
        exact (Finset.sum_attach O (fun C => M.runSize mode (a :: z)
          (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J))).symm
  have hperm : (∑ C, r v (σ C)) = S v := Equiv.sum_comp σ _
  have hupper : S (u ++ v) ≤ S u + S v := by
    calc
      _ ≤ ∑ C : ↥O, (r u C + r v (σ C)) := Finset.sum_le_sum (fun C _ => (hcut C).1)
      _ = _ := by rw [Finset.sum_add_distrib, hperm]
  have hlower : S u + S v ≤ S (u ++ v) + (O.card : ℝ) * K := by
    calc
      _ = ∑ C : ↥O, (r u C + r v (σ C)) := by rw [Finset.sum_add_distrib, hperm]
      _ ≤ ∑ C : ↥O, (r (u ++ v) C + K) := Finset.sum_le_sum (fun C _ => (hcut C).2)
      _ = _ := by simp [S, Finset.sum_add_distrib, nsmul_eq_mul]
  have hpos : 0 < (O.card : ℝ) := Nat.cast_pos.mpr hO.card_pos
  have huv : u ++ v ≠ [] := fun h => hu (List.append_eq_nil_iff.mp h).1
  rw [hrep u hu, hrep v hv, hrep (u ++ v) huv, ← add_div]
  refine ⟨div_le_div_of_nonneg_right hupper hpos.le, ?_⟩
  have h := div_le_div_of_nonneg_right hlower hpos.le
  simpa only [add_div, mul_comm (O.card : ℝ) K,
    mul_div_cancel_right₀ _ hpos.ne'] using h

end Agafonov.Algthermo.Energy
