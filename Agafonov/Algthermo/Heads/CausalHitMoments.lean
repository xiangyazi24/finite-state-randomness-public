module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Agafonov.Stream
@[expose] public section

/-!
# Finite moment bounds for adapted hit counts

The lag-band and permission bounds in *Selection-based multi-head
Kamae–Weiss* (§3.9.3) and the restricted blind separator (§2.3)
condition on the available past. A uniform row bound on the next
hit factor gives the exponential moment of the total hit count.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

/-- A hit at a new letter can depend on all previously revealed letters. -/
def causalHitCount {A : Type*} (hit : List A → A → Bool) : List A → List A → ℕ
  | _, [] => 0
  | u, a::w => (hit u a).toNat + causalHitCount hit (u++[a]) w

private theorem causalHitCount_append_one {A : Type*} (hit : List A → A → Bool)
    (u w : List A) (a : A) :
    causalHitCount hit u (w++[a]) = causalHitCount hit u w+(hit (u++w) a).toNat := by
  induction w generalizing u with
  | nil => simp [causalHitCount]
  | cons b w ih =>
    simp only [List.cons_append,causalHitCount,ih,List.append_assoc,List.nil_append,Nat.add_assoc]

/-- The causal count is the sum of the hit indicators at the
corresponding prefix and next coordinate of a stream. -/
theorem causalHitCount_prefix_sum {A : Type*} (hit : List A → A → Bool) (x : ℕ → A) (n : ℕ) :
    causalHitCount hit [] (prefixList x n) =
      ∑ i ∈ Finset.range n, (hit (prefixList x i) (x i)).toNat := by
  induction n with
  | zero => simp [causalHitCount]
  | succ n ih =>
    rw [prefix_add x n 1,show prefixList (fun i => x (n+i)) 1 = [x n] by simp [prefixList],
      causalHitCount_append_one,List.nil_append,ih,Finset.sum_range_succ]

/-- Summing the exponential moment over finite words multiplies
the uniform row bound once per new letter. -/
theorem causalHitCount_moment_le {A : Type*} [Fintype A]
    (hit : List A → A → Bool) (r B : ℝ) (hr : 0 ≤ r)
    (hrow : ∀ u, (∑ a : A, r^(hit u a).toNat) ≤ B) (n : ℕ) (u : List A) :
    (∑ w : Fin n → A, r^causalHitCount hit u (List.ofFn w)) ≤ B^n := by
  have hB : 0 ≤ B := (Finset.sum_nonneg (fun _ _ => pow_nonneg hr _)).trans (hrow [])
  induction n generalizing u with
  | zero => simp [causalHitCount]
  | succ n ih =>
    calc
      _ = ∑ a : A, ∑ w : Fin n → A,
          r^(hit u a).toNat * r^causalHitCount hit (u++[a]) (List.ofFn w) := by
        rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp
          (fun w => r^causalHitCount hit u (List.ofFn w)),Fintype.sum_prod_type]
        change (∑ a : A, ∑ w : Fin n → A, r^causalHitCount hit u (List.ofFn (Fin.cons a w))) = _
        simp only [List.ofFn_cons,causalHitCount,pow_add]
      _ ≤ ∑ a : A, r^(hit u a).toNat*B^n := by
        apply Finset.sum_le_sum
        intro a _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih (u++[a])) (pow_nonneg hr _)
      _ ≤ _ := by
        rw [← Finset.sum_mul,pow_succ,mul_comm (B^n)]
        exact mul_le_mul_of_nonneg_right (hrow u) (pow_nonneg hB _)

/-- The finite upper tail bound from a uniform upper bound on
conditional hit probabilities under the uniform next-letter law. -/
theorem causalHitCount_upper_tail {A : Type*} [Fintype A] [Nonempty A]
    (hit : List A → A → Bool) (p : ℝ)
    (hrow : ∀ u, (((Finset.univ : Finset A).filter (fun a => hit u a = true)).card : ℝ)
      ≤ p*(Fintype.card A : ℝ)) (n K : ℕ) (u : List A) :
    (((Finset.univ : Finset (Fin n → A)).filter (fun w => K ≤ causalHitCount hit u (List.ofFn w))).card : ℝ)
        / (Fintype.card A : ℝ)^n ≤
      (1+p)^n/(2 : ℝ)^K := by
  let c := (Fintype.card A : ℝ)
  let E := (Finset.univ : Finset (Fin n → A)).filter (fun w => K ≤ causalHitCount hit u (List.ofFn w))
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hm (u : List A) : (∑ a : A, (2 : ℝ)^(hit u a).toNat) ≤ c*(1+p) := by
    have he (a : A) : (2 : ℝ)^(hit u a).toNat = 1 + if hit u a = true then 1 else 0 := by
      cases hit u a <;> norm_num
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      ← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    dsimp [c]
    linarith only [hrow u]
  have h := causalHitCount_moment_le hit 2 (c*(1+p)) (by norm_num) hm n u
  have htest : (E.card : ℝ)*(2 : ℝ)^K ≤ (c*(1+p))^n := by
    calc
      _ = ∑ _w ∈ E, (2 : ℝ)^K := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ E, (2 : ℝ)^causalHitCount hit u (List.ofFn w) := Finset.sum_le_sum (fun w hw =>
        pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hw).2)
      _ ≤ ∑ w : Fin n → A, (2 : ℝ)^causalHitCount hit u (List.ofFn w) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := h
  change (E.card : ℝ)/c^n ≤ _
  apply (div_le_div_iff₀ (pow_pos hc _) (by positivity)).2
  rwa [mul_pow,mul_comm (c^n)] at htest

/-- A uniform lower bound on conditional hit probabilities gives the
corresponding lower tail by applying the moment bound with base one half. -/
theorem causalHitCount_lower_tail {A : Type*} [Fintype A] [Nonempty A]
    (hit : List A → A → Bool) (p : ℝ)
    (hrow : ∀ u, p*(Fintype.card A : ℝ) ≤
      (((Finset.univ : Finset A).filter (fun a => hit u a = true)).card : ℝ))
    (n K : ℕ) (u : List A) :
    (((Finset.univ : Finset (Fin n → A)).filter (fun w => causalHitCount hit u (List.ofFn w) ≤ K)).card : ℝ)
        / (Fintype.card A : ℝ)^n ≤
      (1-p/2)^n/(1/2 : ℝ)^K := by
  let c := (Fintype.card A : ℝ)
  let E := (Finset.univ : Finset (Fin n → A)).filter (fun w => causalHitCount hit u (List.ofFn w) ≤ K)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hm (u : List A) : (∑ a : A, (1/2 : ℝ)^(hit u a).toNat) ≤ c*(1-p/2) := by
    have he (a : A) : (1/2 : ℝ)^(hit u a).toNat = 1-(if hit u a = true then (1/2 : ℝ) else 0) := by
      cases hit u a <;> norm_num
    simp_rw [he]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      ← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    dsimp [c]
    linarith only [hrow u]
  have h := causalHitCount_moment_le hit (1/2) (c*(1-p/2)) (by norm_num) hm n u
  have htest : (E.card : ℝ)*(1/2 : ℝ)^K ≤ (c*(1-p/2))^n := by
    calc
      _ = ∑ _w ∈ E, (1/2 : ℝ)^K := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ E, (1/2 : ℝ)^causalHitCount hit u (List.ofFn w) := Finset.sum_le_sum (fun w hw =>
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hw).2)
      _ ≤ ∑ w : Fin n → A, (1/2 : ℝ)^causalHitCount hit u (List.ofFn w) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := h
  change (E.card : ℝ)/c^n ≤ _
  apply (div_le_div_iff₀ (pow_pos hc _) (by positivity)).2
  rwa [mul_pow,mul_comm (c^n)] at htest

end Agafonov.Algthermo.Heads
