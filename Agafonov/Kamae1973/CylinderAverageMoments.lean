import Agafonov.Kamae1973.CylinderErgodicity
import Agafonov.Kamae1973.BlockWindowMarginal

/-!
# Moments of finite cylinder averages

The empirical cylinder average and its squared deviation are finite-block
quantities. Prefix marginalization preserves expectations of functions
depending only on an initial segment. These are the finite-cylinder
conventions in Kamae (1973), §1.1.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The empirical frequency of a cylinder among the possible starting
positions in a block of length N + r. Kamae (1973), §1.1. -/
noncomputable def cylinderAverageMass {C : Type*} [Fintype C]
    (r : ℕ) (u : Fin r → C) (N : ℕ)
    (w : Fin (N + r) → C) : ℝ := by
  classical
  exact
    (∑ i : Fin N,
      if ∀ j : Fin r, w ⟨i.val + j.val, by omega⟩ = u j
      then (1 : ℝ) else 0) / (N : ℝ)

/-- The squared mean deviation of the empirical cylinder frequency from its
stationary block-law mass. Kamae (1973), §1.1. -/
noncomputable def cylinderL2DeviationSq {C : Type*} [Fintype C]
    (μ : BlockFamily C) (r : ℕ) (u : Fin r → C) (N : ℕ) : ℝ :=
  ∑ w : Fin (N + r) → C,
    μ.law (N + r) w *
      (cylinderAverageMass r u N w - μ.law r u)^2

/-- A cylinder specified on the initial s coordinates has the same mass
when evaluated in any longer block. This is the prefix marginal identity
from Kamae (1973), §1.1. -/
theorem cylinder_prefix_indicator_mass {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) {s : ℕ} (v : Fin s → C) (L : ℕ) :
    (∑ w : Fin (s + L) → C,
      μ.law (s + L) w *
        (if ∀ j : Fin s,
          w (Fin.castLE (Nat.le_add_right s L) j) = v j
        then (1 : ℝ) else 0)) = μ.law s v := by
  classical
  have h := BlockFamily.sum_law_mul_prefix μ
    (L := s + L) (M := s) (Nat.le_add_right s L)
    (fun z : Fin s → C => if z = v then 1 else 0)
  have hfun (w : Fin (s + L) → C) :
      (fun j : Fin s =>
        w (Fin.castLE (Nat.le_add_right s L) j)) = v ↔
      ∀ j : Fin s,
        w (Fin.castLE (Nat.le_add_right s L) j) = v j := by
    constructor
    · intro h j
      exact congrFun h j
    · intro h
      funext j
      exact h j
  calc
    (∑ w : Fin (s + L) → C,
        μ.law (s + L) w *
          (if ∀ j : Fin s,
            w (Fin.castLE (Nat.le_add_right s L) j) = v j
          then (1 : ℝ) else 0)) =
      ∑ w : Fin (s + L) → C,
        μ.law (s + L) w *
          (if (fun j : Fin s =>
            w (Fin.castLE (Nat.le_add_right s L) j)) = v
          then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [if_congr (hfun w) rfl rfl]
    _ = ∑ z : Fin s → C, μ.law s z * (if z = v then 1 else 0) := h
    _ = μ.law s v := by simp

/-- Extending a block by an initial segment does not change the expectation
of a squared deviation that depends only on the remaining prefix. This is
the prefix marginal identity in Kamae (1973), §1.1. -/
theorem cylinder_extend_deviation {C : Type*} [Fintype C]
    (μ : BlockFamily C) (s r : ℕ) (u : Fin r → C) (N : ℕ) :
    (∑ w : Fin (s + (N + r)) → C,
      μ.law (s + (N + r)) w *
        (cylinderAverageMass r u N
          (fun t => w (Fin.castLE (Nat.le_add_left (N + r) s) t)) -
          μ.law r u)^2) = cylinderL2DeviationSq μ r u N := by
  classical
  have h := BlockFamily.sum_law_mul_prefix μ
    (L := s + (N + r)) (M := N + r)
    (Nat.le_add_left (N + r) s)
    (fun z : Fin (N + r) → C =>
      (cylinderAverageMass r u N z - μ.law r u)^2)
  calc
    (∑ w : Fin (s + (N + r)) → C,
        μ.law (s + (N + r)) w *
          (cylinderAverageMass r u N
            (fun t => w (Fin.castLE (Nat.le_add_left (N + r) s) t)) -
            μ.law r u)^2) =
      ∑ w : Fin (s + (N + r)) → C,
        μ.law (s + (N + r)) w *
          (fun z : Fin (N + r) → C =>
            (cylinderAverageMass r u N z - μ.law r u)^2)
            (fun t => w (Fin.castLE (Nat.le_add_left (N + r) s) t)) := by
              rfl
    _ = ∑ z : Fin (N + r) → C,
          μ.law (N + r) z *
            (cylinderAverageMass r u N z - μ.law r u)^2 := h
    _ = cylinderL2DeviationSq μ r u N := rfl

open Classical in
/-- The indicator that a word of length `L` carries `u` at position `a`. -/
private noncomputable def hitInd {C : Type*} {L r : ℕ} (a : ℕ) (u : Fin r → C)
    (h : a + r ≤ L) (w : Fin L → C) : ℝ :=
  if ∀ j : Fin r, w ⟨a + j.val, by omega⟩ = u j then 1 else 0

/-- The expectation of the indicator of `u` at position `a` is its mass. -/
private theorem sum_law_mul_hitInd {C : Type*} [Fintype C]
    (μ : BlockFamily C) {L r a : ℕ} (u : Fin r → C) (h : a + r ≤ L) :
    ∑ w : Fin L → C, μ.law L w * hitInd a u h w = μ.law r u := by
  classical
  have hw := BlockFamily.sum_law_mul_window μ (i := a) (M := r) (L := L) h
    (fun z : Fin r → C => if z = u then (1 : ℝ) else 0)
  have hpt : ∀ w : Fin L → C, hitInd a u h w =
      (fun z : Fin r → C => if z = u then (1 : ℝ) else 0)
        (fun j => w ⟨a + j.val, by omega⟩) := by
    intro w
    unfold hitInd
    exact if_congr ⟨fun hh => funext hh, fun hh j => congrFun hh j⟩ rfl rfl
  rw [Finset.sum_congr rfl (fun w _ => by rw [hpt w]), hw]
  simp

/-- The expectation of the product of the indicators of `u` at `a` and of
`v` at `b ≥ a` is the cylinder-pair mass at shift `b - a`. -/
private theorem sum_law_mul_hitInd_pair {C : Type*} [Fintype C]
    (μ : BlockFamily C) {L r s a b : ℕ} (u : Fin r → C) (v : Fin s → C)
    (hab : a ≤ b) (ha : a + r ≤ L) (hb : b + s ≤ L) :
    ∑ w : Fin L → C, μ.law L w * (hitInd a u ha w * hitInd b v hb w) =
      cylinderPairMass μ u v (b - a) := by
  classical
  have hM : a + max r (b - a + s) ≤ L := by
    have : max r (b - a + s) ≤ L - a := max_le (by omega) (by omega)
    omega
  have hw := BlockFamily.sum_law_mul_window μ (i := a)
    (M := max r (b - a + s)) hM
    (fun z => if cylinderPairCompatible r s (b - a) u v z then (1 : ℝ) else 0)
  have hpt : ∀ w : Fin L → C, hitInd a u ha w * hitInd b v hb w =
      (fun z : Fin (max r (b - a + s)) → C =>
        if cylinderPairCompatible r s (b - a) u v z then (1 : ℝ) else 0)
        (fun j => w ⟨a + j.val, by omega⟩) := by
    intro w
    have hiff : cylinderPairCompatible r s (b - a) u v
          (fun j : Fin (max r (b - a + s)) => w ⟨a + j.val, by omega⟩) ↔
        ((∀ j : Fin r, w ⟨a + j.val, by omega⟩ = u j) ∧
          (∀ j : Fin s, w ⟨b + j.val, by omega⟩ = v j)) := by
      unfold cylinderPairCompatible
      refine and_congr Iff.rfl (forall_congr' fun j => ?_)
      have hidx : (⟨a + (b - a + j.val), by omega⟩ : Fin L) =
          ⟨b + j.val, by omega⟩ :=
        Fin.ext (show a + (b - a + j.val) = b + j.val by omega)
      show w ⟨a + (b - a + j.val), by omega⟩ = v j ↔ w ⟨b + j.val, by omega⟩ = v j
      rw [hidx]
    show hitInd a u ha w * hitInd b v hb w =
      if cylinderPairCompatible r s (b - a) u v
          (fun j : Fin (max r (b - a + s)) => w ⟨a + j.val, by omega⟩)
      then 1 else 0
    rw [if_congr hiff rfl rfl]
    unfold hitInd
    by_cases hA : ∀ j : Fin r, w ⟨a + j.val, by omega⟩ = u j <;>
      by_cases hB : ∀ j : Fin s, w ⟨b + j.val, by omega⟩ = v j <;>
      simp [hA, hB]
  rw [Finset.sum_congr rfl (fun w _ => by rw [hpt w]), hw]
  unfold cylinderPairMass
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hz : cylinderPairCompatible r s (b - a) u v z <;> simp [hz]

private theorem cylinderAverageMass_eq_sum_hitInd {C : Type*} [Fintype C]
    (r : ℕ) (u : Fin r → C) (N : ℕ) (w : Fin (N + r) → C) :
    cylinderAverageMass r u N w =
      (∑ i : Fin N, hitInd i.val u (by omega) w) / (N : ℝ) := by
  unfold cylinderAverageMass
  congr 1

/-- The squared deviation equals the normalized double sum of the
self-pair masses minus the squared mass. Kamae (1973), §1.1. -/
theorem cylinderL2DeviationSq_eq_pair {C : Type*} [Fintype C]
    (μ : BlockFamily C) (r : ℕ) (u : Fin r → C) {N : ℕ} (hN : 0 < N) :
    cylinderL2DeviationSq μ r u N =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        cylinderPairMass μ u u (max i j - min i j)) / (N : ℝ) ^ 2 -
        μ.law r u ^ 2 := by
  classical
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set p := μ.law r u with hp
  let S : (Fin (N + r) → C) → ℝ := fun w => ∑ i : Fin N, hitInd i.val u (by omega) w
  have E0 : ∑ w : Fin (N + r) → C, μ.law (N + r) w = 1 := μ.normalized (N + r)
  have E1 : ∑ w : Fin (N + r) → C, μ.law (N + r) w * S w = N * p := by
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_law_mul_hitInd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hp]
  have E2 : ∑ w : Fin (N + r) → C, μ.law (N + r) w * S w ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        cylinderPairMass μ u u (max i.val j.val - min i.val j.val) := by
    have h1 : ∀ w : Fin (N + r) → C, μ.law (N + r) w * S w ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, μ.law (N + r) w *
          (hitInd i.val u (by omega) w * hitInd j.val u (by omega) w) := by
      intro w
      simp only [S]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases le_total i.val j.val with hij | hji
    · rw [max_eq_right hij, min_eq_left hij]
      exact sum_law_mul_hitInd_pair μ u u hij _ _
    · rw [max_eq_left hji, min_eq_right hji]
      rw [← sum_law_mul_hitInd_pair μ u u (L := N + r) (a := j.val) (b := i.val) hji
        (by omega) (by omega)]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mul_comm (hitInd i.val u _ w)]
  have hpt : ∀ w : Fin (N + r) → C,
      μ.law (N + r) w * (cylinderAverageMass r u N w - p) ^ 2 =
        (1 / (N : ℝ) ^ 2) * (μ.law (N + r) w * S w ^ 2) -
          (2 * p / N) * (μ.law (N + r) w * S w) + p ^ 2 * μ.law (N + r) w := by
    intro w
    rw [cylinderAverageMass_eq_sum_hitInd]
    field_simp
    ring
  unfold cylinderL2DeviationSq
  rw [Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    E2, E1, E0]
  simp only [Finset.sum_range]
  field_simp
  ring

/-- The cross moment of the indicator of `v` at the start and the average of
`u` over the first `N` starts is the Cesàro mean of the pair masses.
Kamae (1973), §1.1. -/
theorem cylinder_cross_moment {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) {s r : ℕ} (v : Fin s → C) (u : Fin r → C) {N : ℕ}
    (hN : 0 < N) :
    (∑ w : Fin (s + (N + r)) → C,
      μ.law (s + (N + r)) w *
        ((if ∀ j : Fin s, w (Fin.castLE (Nat.le_add_right s (N + r)) j) = v j
          then (1 : ℝ) else 0) *
          cylinderAverageMass r u N
            (fun t => w (Fin.castLE (Nat.le_add_left (N + r) s) t)))) =
      (∑ k ∈ Finset.range N, cylinderPairMass μ v u k) / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hv : ∀ w : Fin (s + (N + r)) → C,
      (if ∀ j : Fin s, w (Fin.castLE (Nat.le_add_right s (N + r)) j) = v j
        then (1 : ℝ) else 0) = hitInd 0 v (by omega) w := by
    intro w
    have hiff : (∀ j : Fin s, w (Fin.castLE (Nat.le_add_right s (N + r)) j) = v j) ↔
        (∀ j : Fin s, w ⟨0 + j.val, by omega⟩ = v j) := by
      refine forall_congr' fun j => ?_
      have hidx : Fin.castLE (Nat.le_add_right s (N + r)) j =
          (⟨0 + j.val, by omega⟩ : Fin (s + (N + r))) :=
        Fin.ext (show j.val = 0 + j.val by omega)
      rw [hidx]
    unfold hitInd
    by_cases h : ∀ j : Fin s, w (Fin.castLE (Nat.le_add_right s (N + r)) j) = v j
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hu : ∀ w : Fin (s + (N + r)) → C,
      cylinderAverageMass r u N
          (fun t => w (Fin.castLE (Nat.le_add_left (N + r) s) t)) =
        (∑ i : Fin N, hitInd i.val u (by omega) w) / (N : ℝ) := by
    intro w
    unfold cylinderAverageMass
    congr 1
  have hpt : ∀ w : Fin (s + (N + r)) → C,
      μ.law (s + (N + r)) w *
        ((if ∀ j : Fin s, w (Fin.castLE (Nat.le_add_right s (N + r)) j) = v j
          then (1 : ℝ) else 0) *
          cylinderAverageMass r u N
            (fun t => w (Fin.castLE (Nat.le_add_left (N + r) s) t))) =
        (1 / (N : ℝ)) * ∑ i : Fin N, μ.law (s + (N + r)) w *
          (hitInd 0 v (by omega) w * hitInd i.val u (by omega) w) := by
    intro w
    rw [hv w, hu w, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun w _ => hpt w), ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_range]
  have hk : ∀ i : Fin N, ∑ w : Fin (s + (N + r)) → C, μ.law (s + (N + r)) w *
      (hitInd 0 v (by omega) w * hitInd i.val u (by omega) w) =
        cylinderPairMass μ v u i.val := by
    intro i
    rw [sum_law_mul_hitInd_pair μ v u (L := s + (N + r)) (a := 0) (b := i.val)
      (Nat.zero_le _) (by omega) (by omega), Nat.sub_zero]
  rw [Finset.sum_congr rfl (fun i _ => hk i)]
  field_simp

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.cylinder_prefix_indicator_mass
#print axioms Agafonov.Kamae1973.cylinder_extend_deviation
#print axioms Agafonov.Kamae1973.cylinderL2DeviationSq_eq_pair
#print axioms Agafonov.Kamae1973.cylinder_cross_moment
