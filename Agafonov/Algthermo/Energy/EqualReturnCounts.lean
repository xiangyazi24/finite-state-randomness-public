module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Common return counts for finite planting distributions

This supports the active-channel alternative in Theorem C.

Item 7 of the energy closing plan uses a finite distribution whose
mean is negative in every active channel. Repetition puts all support
words at the same return count. Length-biased weights preserve and
amplify the negative means.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

private theorem equalReturnCounts_replicate_length {Ω : Type*} (w : List Ω) (m : ℕ) :
    (List.replicate m w).flatten.length = m * w.length := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
      exact Nat.add_comm _ _

private theorem equalReturnCounts_replicate_energy {Ω : Type*} (F : List Ω → ℝ)
    (hsub : ∀ x y, F (x ++ y) ≤ F x + F y) (hzero : F [] = 0)
    (w : List Ω) (m : ℕ) :
    F (List.replicate m w).flatten ≤ (m : ℝ) * F w := by
  induction m with
  | zero => simp only [List.replicate_zero, List.flatten_nil, hzero, Nat.cast_zero, zero_mul, le_refl]
  | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons]
      calc
        _ ≤ F w + F (List.replicate m w).flatten := hsub _ _
        _ ≤ F w + (m : ℝ) * F w := add_le_add_right ih _
        _ = _ := by rw [Nat.cast_succ]; ring

/-- A finite simplex distribution with a strictly negative mean in each
channel can be amplified to any prescribed deficit while making every
support word have the same positive return count. The replacement words
use only entries from their corresponding support words. -/
theorem exists_equalReturnCounts_deficit {Ω ι C : Type*} [Fintype ι] [Fintype C]
    (F : C → List Ω → ℝ)
    (hsub : ∀ c x y, F c (x ++ y) ≤ F c x + F c y)
    (hzero : ∀ c, F c [] = 0)
    (U : ι → List Ω) (hU : ∀ i, U i ≠ [])
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (hneg : ∀ c, (∑ i, a i * F c (U i)) < 0) (K : ℝ) :
    ∃ (p : ℕ) (W : ι → List Ω) (ω : ι → ℝ),
      0 < p ∧
      (∀ i, W i = (List.replicate (p / (U i).length) (U i)).flatten) ∧
      (∀ i, (W i).length = p) ∧
      (∀ i x, x ∈ W i → x ∈ U i) ∧
      (∀ i, ω i = a i * ((U i).length : ℝ) / (∑ j, a j * ((U j).length : ℝ))) ∧
      (∀ i, 0 ≤ ω i) ∧ (∑ i, ω i) = 1 ∧
      (∀ c, (∑ i, ω i * F c (W i)) < -K) := by
  classical
  let ℓ := fun i : ι => (U i).length
  let L : ℕ := ∏ i, ℓ i
  let T : ℝ := ∑ i, a i * (ℓ i : ℝ)
  let D : C → ℝ := fun c => ∑ i, a i * F c (U i)
  let g : C → ℝ := fun c => -((L : ℝ) / T * D c)
  have hℓ (i : ι) : 0 < ℓ i := List.length_pos_iff.mpr (hU i)
  have hL : 0 < L := Finset.prod_pos fun i _ => hℓ i
  have hT1 : 1 ≤ T := by
    calc
      1 = ∑ i, a i := ha1.symm
      _ = ∑ i, a i * 1 := by simp only [mul_one]
      _ ≤ T := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show 1 ≤ ℓ i from Nat.succ_le_of_lt (hℓ i))) (ha i)
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hg (c : C) : 0 < g c :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr hL) hT) (hneg c))
  have hchoose (c : C) : ∃ k : ℕ, K / g c < (k : ℝ) :=
    exists_nat_gt (K / g c)
  let k : C → ℕ := fun c => Classical.choose (hchoose c)
  have hk (c : C) : K / g c < (k c : ℝ) := Classical.choose_spec (hchoose c)
  let N := (Finset.univ.sup k) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hlarge (c : C) : K < (N : ℝ) * g c := by
    have hc : k c ≤ N := (Finset.le_sup (f := k) (Finset.mem_univ c)).trans (Nat.le_succ _)
    exact (div_lt_iff₀ (hg c)).mp ((hk c).trans_le (by exact_mod_cast hc))
  let p := N * L
  let W := fun i : ι => (List.replicate (p / ℓ i) (U i)).flatten
  let ω := fun i : ι => a i * (ℓ i : ℝ) / T
  have hWlen (i : ι) : p / ℓ i * ℓ i = p := by
    apply Nat.div_mul_cancel
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem ℓ (Finset.mem_univ i)) N
  have hω (i : ι) : 0 ≤ ω i :=
    div_nonneg (mul_nonneg (ha i) (Nat.cast_nonneg _)) hT.le
  have hωsum : ∑ i, ω i = 1 := by
    unfold ω
    rw [← Finset.sum_div]
    exact div_self hT.ne'
  refine ⟨p, W, ω, Nat.mul_pos hN hL, fun _ => rfl, ?_, ?_, fun _ => rfl, hω, hωsum, ?_⟩
  · intro i
    exact (equalReturnCounts_replicate_length (U i) (p / ℓ i)).trans (hWlen i)
  · intro i x hx
    obtain ⟨z, hz, hxz⟩ := List.mem_flatten.mp hx
    exact (List.eq_of_mem_replicate hz) ▸ hxz
  · intro c
    have hpoint (i : ι) : ω i * F c (W i) ≤ ((p : ℝ) / T) * (a i * F c (U i)) := by
      have hpR : ((p / ℓ i : ℕ) : ℝ) * (ℓ i : ℝ) = p := by
        exact_mod_cast hWlen i
      calc
        _ ≤ ω i * (((p / ℓ i : ℕ) : ℝ) * F c (U i)) :=
          mul_le_mul_of_nonneg_left
            (equalReturnCounts_replicate_energy (F c) (hsub c) (hzero c) (U i) (p / ℓ i)) (hω i)
        _ = _ := by
          unfold ω
          rw [← hpR]
          simp only [div_eq_mul_inv]
          ring
    calc
      (∑ i, ω i * F c (W i)) ≤ ∑ i, ((p : ℝ) / T) * (a i * F c (U i)) :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = (p : ℝ) / T * D c := (Finset.mul_sum _ _ _).symm
      _ = -((N : ℝ) * g c) := by
        dsimp only [p, g]
        rw [Nat.cast_mul]
        simp only [div_eq_mul_inv]
        ring
      _ < -K := neg_lt_neg (hlarge c)


end Agafonov.Algthermo.Energy
