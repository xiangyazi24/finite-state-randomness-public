import Agafonov.Algthermo.AffineNormality
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Ordered marginal laws and conditional defects

A nonuniform joint law of finitely many ordered tracks has a
nonuniform conditional law of one track given all earlier tracks.
Marginalizing a faster track preserves total mass and nonnegativity.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

noncomputable section

/-- Sum over the last, hence fastest, track. -/
def dropLastTrack {r k : ℕ} (p : (Fin (r+1) → Fin k) → ℝ)
    (u : Fin r → Fin k) : ℝ :=
  ∑ a : Fin k, p (Fin.snoc u a)

/-- An earlier-track law is obtained by deleting zero or more last tracks. -/
inductive OrderedTrackMarginal (k : ℕ) :
    {r s : ℕ} → ((Fin r → Fin k) → ℝ) → ((Fin s → Fin k) → ℝ) → Prop
  | same {r : ℕ} (p : (Fin r → Fin k) → ℝ) :
      OrderedTrackMarginal k p p
  | drop {r s : ℕ} {p : (Fin (r+1) → Fin k) → ℝ}
      {q : (Fin s → Fin k) → ℝ} :
      OrderedTrackMarginal k (dropLastTrack p) q →
        OrderedTrackMarginal k p q

/-- Deleting the last coordinate preserves total mass. -/
theorem dropLastTrack_sum {r k : ℕ} (p : (Fin (r+1) → Fin k) → ℝ) :
    (∑ u : Fin r → Fin k, dropLastTrack p u) = ∑ w, p w := by
  classical
  let e : (Fin k × (Fin r → Fin k)) ≃ (Fin (r+1) → Fin k) :=
    Fin.snocEquiv (fun _ => Fin k)
  calc
    _ = ∑ a : Fin k, ∑ u : Fin r → Fin k, p (Fin.snoc u a) := by
      unfold dropLastTrack
      rw [Finset.sum_comm]
    _ = ∑ z : Fin k × (Fin r → Fin k), p (e z) := by
      rw [Fintype.sum_prod_type]; rfl
    _ = _ := e.sum_comp p

/-- If the earlier-track marginal is uniform and every conditional
row is uniform, the joint law must be uniform. -/
theorem track_uniform_of_marginal_and_rows {r k : ℕ} (hk : 0 < k)
    (p : (Fin (r+1) → Fin k) → ℝ)
    (hm : ∀ u, dropLastTrack p u = ((k : ℝ)^r)⁻¹)
    (hrow : ∀ u a, (k : ℝ)*p (Fin.snoc u a) = dropLastTrack p u) :
    ∀ w, p w = ((k : ℝ)^(r+1))⁻¹ := by
  intro w
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have H := hrow (Fin.init w) (w (Fin.last r))
  rw [Fin.snoc_init_self,hm] at H
  apply mul_left_cancel₀ hkR
  calc
    (k : ℝ)*p w = ((k : ℝ)^r)⁻¹ := H
    _ = (k : ℝ)*(((k : ℝ)^(r+1))⁻¹) := by
      rw [pow_succ,mul_inv_rev]
      rw [← mul_assoc,mul_inv_cancel₀ hkR,one_mul]

/-- A normalized nonuniform joint law has a nonuniform conditional
row on an actual earlier-track marginal. -/
theorem orderedTrack_conditional_defect {k : ℕ} (hk : 0 < k) :
    ∀ (r : ℕ) (p : (Fin r → Fin k) → ℝ),
      (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 →
      (∃ w, p w ≠ ((k : ℝ)^r)⁻¹) →
      ∃ j < r, ∃ q : (Fin (j+1) → Fin k) → ℝ,
        OrderedTrackMarginal k p q ∧ (∀ w, 0 ≤ q w) ∧
        (∑ w,q w) = 1 ∧
        ∃ u : Fin j → Fin k, ∃ a : Fin k,
          (k : ℝ)*q (Fin.snoc u a) ≠ dropLastTrack q u := by
  classical
  intro r
  induction r with
  | zero =>
      intro p _ hsum hbad
      obtain ⟨w,hw⟩ := hbad
      have H : (∑ v, p v) = p w := by
        apply Finset.sum_eq_single w
        · intro v _ hv
          exact (hv (Subsingleton.elim v w)).elim
        · intro hn
          exact (hn (Finset.mem_univ w)).elim
      rw [H] at hsum
      exact (hw (by simpa using hsum)).elim
  | succ r ih =>
      intro p hp hsum hbad
      by_cases hd : ∃ u : Fin r → Fin k, ∃ a : Fin k,
        (k : ℝ)*p (Fin.snoc u a) ≠ dropLastTrack p u
      · exact ⟨r,Nat.lt_succ_self r,p,OrderedTrackMarginal.same p,
          hp,hsum,hd⟩
      · have hrow (u : Fin r → Fin k) (a : Fin k) :
          (k : ℝ)*p (Fin.snoc u a) = dropLastTrack p u := by
          by_cases he : (k : ℝ)*p (Fin.snoc u a) = dropLastTrack p u
          · exact he
          · exact (hd ⟨u,a,he⟩).elim
        have hm : ∃ u, dropLastTrack p u ≠ ((k : ℝ)^r)⁻¹ := by
          by_cases he : ∃ u, dropLastTrack p u ≠ ((k : ℝ)^r)⁻¹
          · exact he
          · have hu (u : Fin r → Fin k) :
                dropLastTrack p u = ((k : ℝ)^r)⁻¹ := by
              by_cases ht : dropLastTrack p u = ((k : ℝ)^r)⁻¹
              · exact ht
              · exact (he ⟨u,ht⟩).elim
            obtain ⟨w,hw⟩ := hbad
            exact (hw (track_uniform_of_marginal_and_rows hk p hu hrow w)).elim
        have hnonneg (u : Fin r → Fin k) : 0 ≤ dropLastTrack p u :=
          Finset.sum_nonneg (fun a _ => hp (Fin.snoc u a))
        have hmass : (∑ u, dropLastTrack p u) = 1 :=
          (dropLastTrack_sum p).trans hsum
        obtain ⟨j,hj,q,hq,hqn,hqs,hqd⟩ := ih _ hnonneg hmass hm
        exact ⟨j,Nat.lt_succ_of_lt hj,q,OrderedTrackMarginal.drop hq,
          hqn,hqs,hqd⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.dropLastTrack_sum
#print axioms Agafonov.Algthermo.track_uniform_of_marginal_and_rows
#print axioms Agafonov.Algthermo.orderedTrack_conditional_defect
