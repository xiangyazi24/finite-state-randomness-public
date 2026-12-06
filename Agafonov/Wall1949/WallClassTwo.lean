module
public import Agafonov.Closing.Umbrella.WallRadixCylinderCounts
@[expose] public section

/-!
# Class II normality and radix orbit equidistribution

Wall (1949), Section 3.
-/

open Filter Topology Classical
open scoped BigOperators
namespace Agafonov.Wall1949

private theorem wallGrid_indexCard_le (r k P Q : ℕ) :
    ((Finset.univ : Finset (Fin k → Fin r)).filter
      (fun w => P ≤ wallWordIndex r k w ∧
        wallWordIndex r k w < Q)).card ≤ Q - P := by
  rw [wallGrid_indexCard]
  calc
    _ ≤ (Finset.Ico P Q).card := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    _ = Q - P := Nat.card_Ico P Q

private theorem wallGrid_indexCard_eq (r k P Q : ℕ)
    (hQ : Q ≤ r ^ k) :
    ((Finset.univ : Finset (Fin k → Fin r)).filter
      (fun w => P ≤ wallWordIndex r k w ∧
        wallWordIndex r k w < Q)).card = Q - P := by
  rw [wallGrid_indexCard]
  have hset :
      (Finset.range (r ^ k)).filter (fun i => P ≤ i ∧ i < Q) =
        Finset.Ico P Q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · exact And.right
    · intro hi
      exact ⟨lt_of_lt_of_le hi.2 hQ, hi⟩
  rw [hset, Nat.card_Ico]

/-- The left and right endpoints of a length-k radix cell. -/
private noncomputable def wallCellLeft (r k : ℕ)
    (w : Fin k → Fin r) : ℝ :=
  (wallWordIndex r k w : ℝ) / (r : ℝ) ^ k

private noncomputable def wallCellRight (r k : ℕ)
    (w : Fin k → Fin r) : ℝ :=
  ((wallWordIndex r k w : ℝ) + 1) / (r : ℝ) ^ k

/-- All length-k radix cells fully contained in the target interval. -/
private noncomputable def wallGridInner (r k : ℕ) (u v : ℝ) :
    Finset (Fin k → Fin r) := by
  classical
  exact Finset.univ.filter
    (fun w => u ≤ wallCellLeft r k w ∧ wallCellRight r k w ≤ v)

/-- All length-k radix cells actually meeting the target interval.
The condition u < v excludes the empty interval. -/
private noncomputable def wallGridOuter (r k : ℕ) (u v : ℝ) :
    Finset (Fin k → Fin r) := by
  classical
  exact Finset.univ.filter
    (fun w => u < v ∧ wallCellLeft r k w < v ∧
      u < wallCellRight r k w)

/-- The lower grid uses all index cells from floor(r^k u)+1
through floor(r^k v)-1.  At most two boundary cells are lost. -/
private theorem wallGridInner_mass (r : ℕ) (hr : 2 ≤ r)
    (k : ℕ) (u v : ℝ) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) :
    v - u - 2 * ((r : ℝ) ^ k)⁻¹ ≤
      ∑ _w ∈ wallGridInner r k u v, ((r : ℝ) ^ k)⁻¹ := by
  classical
  let R : ℝ := (r : ℝ) ^ k
  let P : ℕ := Nat.floor (R * u)
  let Q : ℕ := Nat.floor (R * v)
  have hR : 0 < R := by
    dsimp [R]
    exact pow_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)) k
  have hP :
      (P : ℝ) ≤ R * u ∧ R * u < (P : ℝ) + 1 :=
    (Nat.floor_eq_iff (mul_nonneg hR.le hu)).mp rfl
  have hvnonneg : 0 ≤ v := hu.trans huv
  have hQ :
      (Q : ℝ) ≤ R * v ∧ R * v < (Q : ℝ) + 1 :=
    (Nat.floor_eq_iff (mul_nonneg hR.le hvnonneg)).mp rfl
  have hQbound : Q ≤ r ^ k := by
    calc
      Q = Nat.floor (R * v) := rfl
      _ ≤ Nat.floor R := Nat.floor_mono (by
        simpa using mul_le_mul_of_nonneg_left hv hR.le)
      _ = r ^ k := by
        dsimp [R]
        rw [← Nat.cast_pow, Nat.floor_natCast]
  have hsub :
      ((Finset.univ : Finset (Fin k → Fin r)).filter
        (fun w => P + 1 ≤ wallWordIndex r k w ∧
          wallWordIndex r k w < Q)) ⊆
        wallGridInner r k u v := by
    intro w hw
    have hi := (Finset.mem_filter.mp hw).2
    have hlo :
        R * u ≤ (wallWordIndex r k w : ℝ) := by
      have hnat :
          (P : ℝ) + 1 ≤ (wallWordIndex r k w : ℝ) := by
        exact_mod_cast hi.1
      linarith [hP.2]
    have hhi :
        (wallWordIndex r k w : ℝ) + 1 ≤ R * v := by
      have hnat : wallWordIndex r k w + 1 ≤ Q :=
        Nat.succ_le_of_lt hi.2
      have hnatR :
          (wallWordIndex r k w : ℝ) + 1 ≤ (Q : ℝ) := by
        exact_mod_cast hnat
      linarith [hQ.1]
    change w ∈ ((Finset.univ : Finset (Fin k → Fin r)).filter
      (fun w => u ≤ wallCellLeft r k w ∧
        wallCellRight r k w ≤ v))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ w, ?_⟩
    constructor
    · change u ≤ (wallWordIndex r k w : ℝ) / R
      apply (le_div_iff₀ hR).mpr
      nlinarith [hlo]
    · change ((wallWordIndex r k w : ℝ) + 1) / R ≤ v
      apply (div_le_iff₀ hR).mpr
      nlinarith [hhi]
  have hcardN :
      Q - (P + 1) ≤ (wallGridInner r k u v).card := by
    have hh := Finset.card_le_card hsub
    rw [wallGrid_indexCard_eq r k (P + 1) Q hQbound] at hh
    exact hh
  have hcardR :
      ((Q - (P + 1) : ℕ) : ℝ) ≤
        ((wallGridInner r k u v).card : ℝ) :=
    Nat.cast_le.mpr hcardN
  have hfloor :
      R * (v - u) - 2 ≤ ((Q - (P + 1) : ℕ) : ℝ) := by
    by_cases hpq : P + 1 ≤ Q
    · have hcast :
          ((Q - (P + 1) : ℕ) : ℝ) =
            (Q : ℝ) - ((P : ℝ) + 1) := by
        rw [Nat.cast_sub hpq]
        push_cast
        ring
      rw [hcast]
      nlinarith [hP.1, hQ.2]
    · have hqp : Q ≤ P := by omega
      have hqpR : (Q : ℝ) ≤ (P : ℝ) := by exact_mod_cast hqp
      have hzero : Q - (P + 1) = 0 := by omega
      rw [hzero]
      push_cast
      nlinarith [hP.1, hQ.2, hqpR]
  have hsum :
      (∑ _w ∈ wallGridInner r k u v, R⁻¹) =
        ((wallGridInner r k u v).card : ℝ) * R⁻¹ := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  change v - u - 2 * R⁻¹ ≤
    ∑ _w ∈ wallGridInner r k u v, R⁻¹
  rw [hsum]
  calc
    v - u - 2 * R⁻¹ =
        (R * (v - u) - 2) / R := by
      field_simp [ne_of_gt hR]
    _ ≤ ((wallGridInner r k u v).card : ℝ) / R :=
      div_le_div_of_nonneg_right (hfloor.trans hcardR) hR.le
    _ = ((wallGridInner r k u v).card : ℝ) * R⁻¹ := by
      rw [div_eq_mul_inv]

/-- The upper grid uses only indices between floor(r^k u)
and floor(r^k v), at most two boundary cells too many. -/
private theorem wallGridOuter_mass (r : ℕ) (hr : 2 ≤ r)
    (k : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    (∑ _w ∈ wallGridOuter r k u v, ((r : ℝ) ^ k)⁻¹) ≤
      v - u + 2 * ((r : ℝ) ^ k)⁻¹ := by
  classical
  let R : ℝ := (r : ℝ) ^ k
  let P : ℕ := Nat.floor (R * u)
  let Q : ℕ := Nat.floor (R * v)
  have hR : 0 < R := by
    dsimp [R]
    exact pow_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)) k
  have hP :
      (P : ℝ) ≤ R * u ∧ R * u < (P : ℝ) + 1 :=
    (Nat.floor_eq_iff (mul_nonneg hR.le hu)).mp rfl
  have hQ :
      (Q : ℝ) ≤ R * v ∧ R * v < (Q : ℝ) + 1 :=
    (Nat.floor_eq_iff (mul_nonneg hR.le (hu.trans huv))).mp rfl
  have hpq : P ≤ Q :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left huv hR.le)
  have hsub :
      wallGridOuter r k u v ⊆
        ((Finset.univ : Finset (Fin k → Fin r)).filter
          (fun w => P ≤ wallWordIndex r k w ∧
            wallWordIndex r k w < Q + 1)) := by
    intro w hw
    have hi :
        u < v ∧ wallCellLeft r k w < v ∧
          u < wallCellRight r k w :=
      (Finset.mem_filter.mp hw).2
    have hlo : P ≤ wallWordIndex r k w := by
      by_contra h
      have hnat : wallWordIndex r k w + 1 ≤ P := by omega
      have hnatR :
          (wallWordIndex r k w : ℝ) + 1 ≤ (P : ℝ) := by
        exact_mod_cast hnat
      have hlt :
          R * u < (wallWordIndex r k w : ℝ) + 1 := by
        have hupper :
            u < ((wallWordIndex r k w : ℝ) + 1) / R := hi.2.2
        have hh := (lt_div_iff₀ hR).mp hupper
        nlinarith [hh]
      linarith [hP.1]
    have hhi : wallWordIndex r k w < Q + 1 := by
      by_contra h
      have hnat : Q + 1 ≤ wallWordIndex r k w := by omega
      have hnatR :
          (Q : ℝ) + 1 ≤ (wallWordIndex r k w : ℝ) := by
        exact_mod_cast hnat
      have hlt :
          (wallWordIndex r k w : ℝ) < R * v := by
        have hleft :
            (wallWordIndex r k w : ℝ) / R < v := hi.2.1
        have hh := (div_lt_iff₀ hR).mp hleft
        nlinarith [hh]
      linarith [hQ.2]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, ⟨hlo, hhi⟩⟩
  have hcardN :
      (wallGridOuter r k u v).card ≤ (Q + 1) - P :=
    (Finset.card_le_card hsub).trans
      (wallGrid_indexCard_le r k P (Q + 1))
  have hcardR :
      ((wallGridOuter r k u v).card : ℝ) ≤
        (((Q + 1) - P : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcardN
  have hcast :
      (((Q + 1) - P : ℕ) : ℝ) =
        (Q : ℝ) + 1 - (P : ℝ) := by
    rw [Nat.cast_sub (by omega : P ≤ Q + 1)]
    push_cast
    ring
  have hfloor :
      ((wallGridOuter r k u v).card : ℝ) ≤
        R * (v - u) + 2 := by
    rw [hcast] at hcardR
    nlinarith [hcardR, hQ.1, hP.2]
  have hsum :
      (∑ _w ∈ wallGridOuter r k u v, R⁻¹) =
        ((wallGridOuter r k u v).card : ℝ) * R⁻¹ := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  change (∑ _w ∈ wallGridOuter r k u v, R⁻¹) ≤
    v - u + 2 * R⁻¹
  rw [hsum]
  calc
    ((wallGridOuter r k u v).card : ℝ) * R⁻¹ =
        ((wallGridOuter r k u v).card : ℝ) / R := by
      rw [div_eq_mul_inv]
    _ ≤ (R * (v - u) + 2) / R :=
      div_le_div_of_nonneg_right hfloor hR.le
    _ = v - u + 2 * R⁻¹ := by
      field_simp [ne_of_gt hR]

/-- A fractional part belongs to exactly its own digit cylinder,
including terminating expansions and length zero. -/
private theorem wallGrid_indicator_sum (r : ℕ) (hr : 2 ≤ r)
    (k : ℕ) (s : Finset (Fin k → Fin r)) (y : ℝ) :
    (∑ w ∈ s, if WallCylinder r k w y then (1 : ℝ) else 0) =
      if (fun i : Fin k => wallDigit r hr y i.val) ∈ s then 1 else 0 := by
  classical
  let w₀ : Fin k → Fin r := fun i => wallDigit r hr y i.val
  have hiff (w : Fin k → Fin r) :
      WallCylinder r k w y ↔ w = w₀ := by
    constructor
    · intro hw
      have hd : ∀ i : Fin k, wallDigit r hr y (0 + i.val) = w i :=
        (wallWord_iff_cylinder r hr y 0 k w).mpr (by simpa using hw)
      funext i
      simpa only [w₀, Nat.zero_add] using (hd i).symm
    · intro hw
      subst w
      have hd : ∀ i : Fin k, wallDigit r hr y (0 + i.val) = w₀ i := by
        intro i
        simp only [w₀, Nat.zero_add]
      simpa using (wallWord_iff_cylinder r hr y 0 k w₀).mp hd
  simp_rw [hiff]
  simp [w₀, Finset.sum_ite_eq']

/-- The interior cells have their whole cylinder inside [u,v);
every point of [u,v) has its unique cylinder in the outer grid. -/
private theorem wallGrid_pointwise (r : ℕ) (hr : 2 ≤ r)
    (k : ℕ) (u v y : ℝ) :
    (∑ w ∈ wallGridInner r k u v,
      if WallCylinder r k w y then (1 : ℝ) else 0) ≤
        (if u ≤ Int.fract y ∧ Int.fract y < v then 1 else 0) ∧
    (if u ≤ Int.fract y ∧ Int.fract y < v then (1 : ℝ) else 0) ≤
      ∑ w ∈ wallGridOuter r k u v,
        if WallCylinder r k w y then 1 else 0 := by
  classical
  let w₀ : Fin k → Fin r := fun i => wallDigit r hr y i.val
  have hcyl : WallCylinder r k w₀ y := by
    have hd : ∀ i : Fin k, wallDigit r hr y (0 + i.val) = w₀ i := by
      intro i
      simp only [w₀, Nat.zero_add]
    simpa using (wallWord_iff_cylinder r hr y 0 k w₀).mp hd
  have hmemInner :
      w₀ ∈ wallGridInner r k u v →
        u ≤ Int.fract y ∧ Int.fract y < v := by
    intro h
    have hi := (Finset.mem_filter.mp h).2
    change u ≤ wallCellLeft r k w₀ ∧
      wallCellRight r k w₀ ≤ v at hi
    change wallCellLeft r k w₀ ≤ Int.fract y ∧
      Int.fract y < wallCellRight r k w₀ at hcyl
    exact ⟨hi.1.trans hcyl.1, hcyl.2.trans_le hi.2⟩
  have hmemOuter :
      u ≤ Int.fract y ∧ Int.fract y < v →
        w₀ ∈ wallGridOuter r k u v := by
    intro h
    change w₀ ∈ ((Finset.univ : Finset (Fin k → Fin r)).filter
      (fun w => u < v ∧ wallCellLeft r k w < v ∧
        u < wallCellRight r k w))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ w₀, ?_⟩
    change wallCellLeft r k w₀ ≤ Int.fract y ∧
      Int.fract y < wallCellRight r k w₀ at hcyl
    exact ⟨lt_of_le_of_lt h.1 h.2,
      lt_of_le_of_lt hcyl.1 h.2,
      lt_of_le_of_lt h.1 hcyl.2⟩
  rw [wallGrid_indicator_sum r hr k _ y,
    wallGrid_indicator_sum r hr k _ y]
  change
    (if w₀ ∈ wallGridInner r k u v then (1 : ℝ) else 0) ≤
      (if u ≤ Int.fract y ∧ Int.fract y < v then 1 else 0) ∧
    (if u ≤ Int.fract y ∧ Int.fract y < v then (1 : ℝ) else 0) ≤
      (if w₀ ∈ wallGridOuter r k u v then 1 else 0)
  constructor
  · by_cases hi : w₀ ∈ wallGridInner r k u v
    · have hy := hmemInner hi
      simp only [ite_eq_left hi, ite_eq_left hy, le_refl]
    · by_cases hy : u ≤ Int.fract y ∧ Int.fract y < v <;> simp [hi, hy]
  · by_cases hy : u ≤ Int.fract y ∧ Int.fract y < v
    · have ho := hmemOuter hy
      simp only [ite_eq_left hy, ite_eq_left ho, le_refl]
    · by_cases ho : w₀ ∈ wallGridOuter r k u v <;> simp [hy, ho]

/-- The radix-grid squeeze: every cell is half-open, the complete-cell
lower approximation loses at most two cells, and the meeting-cell upper
approximation gains at most two cells. This is the missing finite grid
step in Wall (1949), Part One, lines 7–9. -/
private theorem wallRadix_grid_squeeze
    (r : ℕ) (hr : 2 ≤ r) (k : ℕ) (_hk : 1 ≤ k)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (v - u - 2 * ((r : ℝ) ^ k)⁻¹ ≤
      ∑ _w ∈ wallGridInner r k u v, ((r : ℝ) ^ k)⁻¹) ∧
    ((∑ _w ∈ wallGridOuter r k u v, ((r : ℝ) ^ k)⁻¹) ≤
      v - u + 2 * ((r : ℝ) ^ k)⁻¹) ∧
    (∀ y : ℝ,
      (∑ w ∈ wallGridInner r k u v,
        if WallCylinder r k w y then (1 : ℝ) else 0) ≤
          (if u ≤ Int.fract y ∧ Int.fract y < v then 1 else 0) ∧
      (if u ≤ Int.fract y ∧ Int.fract y < v then (1 : ℝ) else 0) ≤
        ∑ w ∈ wallGridOuter r k u v,
          if WallCylinder r k w y then 1 else 0) := by
  exact ⟨wallGridInner_mass r hr k u v hu huv hv,
    wallGridOuter_mass r hr k u v hu huv,
    wallGrid_pointwise r hr k u v⟩



/-- Visit count of one level-k radix cylinder in Wall's one-based orbit. -/
private noncomputable def wallGridCellCount
    (r k : ℕ) (f : ℕ → ℝ) (N : ℕ)
    (w : Fin k → Fin r) : ℕ :=
  wallIntervalCount f N
    (wallCellLeft r k w) (wallCellRight r k w)

private theorem wallGridCellCount_as_sum
    (r k : ℕ) (f : ℕ → ℝ) (N : ℕ)
    (w : Fin k → Fin r) :
    (wallGridCellCount r k f N w : ℝ) =
      ∑ j ∈ Finset.range N,
        if WallCylinder r k w (f (j + 1)) then (1 : ℝ) else 0 := by
  classical
  unfold wallGridCellCount wallIntervalCount
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro j _
  exact if_congr Iff.rfl rfl rfl

private theorem wallGrid_intervalCount_as_sum
    (f : ℕ → ℝ) (N : ℕ) (u v : ℝ) :
    (wallIntervalCount f N u v : ℝ) =
      ∑ j ∈ Finset.range N,
        if u ≤ Int.fract (f (j + 1)) ∧
          Int.fract (f (j + 1)) < v then (1 : ℝ) else 0 := by
  classical
  unfold wallIntervalCount
  rw [Finset.natCast_card_filter]

private theorem wallGrid_sumCellCount (r k : ℕ)
    (f : ℕ → ℝ) (N : ℕ) (s : Finset (Fin k → Fin r)) :
    (∑ w ∈ s, (wallGridCellCount r k f N w : ℝ)) =
      ∑ j ∈ Finset.range N,
        (∑ w ∈ s,
          if WallCylinder r k w (f (j + 1)) then (1 : ℝ) else 0) := by
  classical
  simp_rw [wallGridCellCount_as_sum]
  rw [Finset.sum_comm]

/-- The finite observation counts are sandwiched by the sums of
the complete and meeting radix-cell counts. -/
private theorem wallGrid_count_bounds
    (r : ℕ) (hr : 2 ≤ r) (k : ℕ)
    (f : ℕ → ℝ) (N : ℕ) (u v : ℝ) :
    (∑ w ∈ wallGridInner r k u v,
      (wallGridCellCount r k f N w : ℝ)) ≤
        (wallIntervalCount f N u v : ℝ) ∧
    (wallIntervalCount f N u v : ℝ) ≤
      ∑ w ∈ wallGridOuter r k u v,
        (wallGridCellCount r k f N w : ℝ) := by
  classical
  constructor
  · calc
      (∑ w ∈ wallGridInner r k u v,
          (wallGridCellCount r k f N w : ℝ)) =
        ∑ j ∈ Finset.range N,
          (∑ w ∈ wallGridInner r k u v,
            if WallCylinder r k w (f (j + 1)) then (1 : ℝ) else 0) :=
          wallGrid_sumCellCount r k f N (wallGridInner r k u v)
      _ ≤ ∑ j ∈ Finset.range N,
            (if u ≤ Int.fract (f (j + 1)) ∧
              Int.fract (f (j + 1)) < v then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun j (_hj : j ∈ Finset.range N) =>
            (wallGrid_pointwise r hr k u v (f (j + 1))).1)
      _ = (wallIntervalCount f N u v : ℝ) :=
        (wallGrid_intervalCount_as_sum f N u v).symm
  · calc
      (wallIntervalCount f N u v : ℝ) =
        ∑ j ∈ Finset.range N,
          (if u ≤ Int.fract (f (j + 1)) ∧
            Int.fract (f (j + 1)) < v then (1 : ℝ) else 0) :=
          wallGrid_intervalCount_as_sum f N u v
      _ ≤ ∑ j ∈ Finset.range N,
          (∑ w ∈ wallGridOuter r k u v,
            if WallCylinder r k w (f (j + 1)) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun j (_hj : j ∈ Finset.range N) =>
            (wallGrid_pointwise r hr k u v (f (j + 1))).2)
      _ = (∑ w ∈ wallGridOuter r k u v,
            (wallGridCellCount r k f N w : ℝ)) :=
          (wallGrid_sumCellCount r k f N (wallGridOuter r k u v)).symm

private theorem wallGrid_frequency_bounds
    (r : ℕ) (hr : 2 ≤ r) (k : ℕ)
    (f : ℕ → ℝ) (N : ℕ) (u v : ℝ) :
    (∑ w ∈ wallGridInner r k u v,
      (wallGridCellCount r k f N w : ℝ) / (N : ℝ)) ≤
        (wallIntervalCount f N u v : ℝ) / (N : ℝ) ∧
    (wallIntervalCount f N u v : ℝ) / (N : ℝ) ≤
      ∑ w ∈ wallGridOuter r k u v,
        (wallGridCellCount r k f N w : ℝ) / (N : ℝ) := by
  have h := wallGrid_count_bounds r hr k f N u v
  constructor
  · calc
      (∑ w ∈ wallGridInner r k u v,
        (wallGridCellCount r k f N w : ℝ) / (N : ℝ)) =
        (∑ w ∈ wallGridInner r k u v,
          (wallGridCellCount r k f N w : ℝ)) / (N : ℝ) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ (wallIntervalCount f N u v : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right h.1 (Nat.cast_nonneg N)
  · calc
      (wallIntervalCount f N u v : ℝ) / (N : ℝ) ≤
        (∑ w ∈ wallGridOuter r k u v,
          (wallGridCellCount r k f N w : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg N)
      _ = (∑ w ∈ wallGridOuter r k u v,
          (wallGridCellCount r k f N w : ℝ) / (N : ℝ)) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]

/-- A normal digit stream has the correct frequency in each exact
half-open radix cylinder, with Wall's positive-indexed observations.
Wall (1949), Part One, lines 7–9. -/
private theorem wallGridCell_frequency_of_normal
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hn : Agafonov.IsNormal (wallDigit r hr x))
    (k : ℕ) (w : Fin k → Fin r) :
    Tendsto
      (fun N : ℕ =>
        (wallGridCellCount r k
          (fun j : ℕ => x * (r : ℝ) ^ j) N w : ℝ) / (N : ℝ))
      atTop (𝓝 (((r : ℝ) ^ k)⁻¹)) := by
  have hnorm :=
    (Agafonov.isNormal_iff_all_word_frequencies
      (lt_of_lt_of_le (by decide : 0 < 2) hr)
      (wallDigit r hr x)).mp hn k w
  have hshift :
      Tendsto
        (fun N : ℕ =>
          (Agafonov.blockCount
            (fun j : ℕ => wallDigit r hr x (1 + j))
            (List.ofFn w) N : ℝ) / (N : ℝ))
        atTop (𝓝 (((r : ℝ) ^ k)⁻¹)) :=
    (Agafonov.frequency_tendsto_iff_bounded_difference
      (fun N : ℕ =>
        (Agafonov.blockCount
          (fun j : ℕ => wallDigit r hr x (1 + j))
          (List.ofFn w) N : ℝ))
      (fun N : ℕ =>
        (Agafonov.blockCount (wallDigit r hr x)
          (List.ofFn w) N : ℝ))
      1 (((r : ℝ) ^ k)⁻¹)
      (by simpa only [Nat.cast_one] using
        (Agafonov.blockCount_shift_bound
          (wallDigit r hr x) (List.ofFn w) 1))).mpr hnorm
  have hcount (N : ℕ) :
      wallGridCellCount r k
        (fun j : ℕ => x * (r : ℝ) ^ j) N w =
      Agafonov.blockCount
        (fun j : ℕ => wallDigit r hr x (1 + j))
        (List.ofFn w) N := by
    change wallIntervalCount (fun j : ℕ => x * (r : ℝ) ^ j) N
      ((wallWordIndex r k w : ℝ) / (r : ℝ) ^ k)
      (((wallWordIndex r k w : ℝ) + 1) / (r : ℝ) ^ k) =
      Agafonov.blockCount
        (fun j : ℕ => wallDigit r hr x (1 + j))
        (List.ofFn w) N
    simpa only [Nat.add_comm] using
      (wallCylinderCount_eq_shiftBlockCount r hr x k w N)
  simpa only [hcount] using hshift

private theorem wallGrid_sum_frequency_of_normal
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hn : Agafonov.IsNormal (wallDigit r hr x))
    (k : ℕ) (s : Finset (Fin k → Fin r)) :
    Tendsto
      (fun N : ℕ =>
        ∑ w ∈ s,
          (wallGridCellCount r k
            (fun j : ℕ => x * (r : ℝ) ^ j) N w : ℝ) / (N : ℝ))
      atTop (𝓝 (∑ _w ∈ s, ((r : ℝ) ^ k)⁻¹)) := by
  exact tendsto_finsetSum s
    (fun w _ => wallGridCell_frequency_of_normal r hr x hn k w)

/-- The geometric width of the radix cells tends to zero. -/
private theorem wallGrid_width_tendsto_zero
    (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun k : ℕ => ((r : ℝ) ^ k)⁻¹)
      atTop (𝓝 0) := by
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hrgtr : (1 : ℝ) < r := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hr)
  have hinvnonneg : (0 : ℝ) ≤ (r : ℝ)⁻¹ :=
    (inv_pos.mpr hrpos).le
  have hinvlt : (r : ℝ)⁻¹ < 1 :=
    (inv_lt_one₀ hrpos).mpr hrgtr
  simpa only [inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hinvnonneg hinvlt)

/-- The reverse implication: normal digit-word frequencies force
uniform distribution of the positive radix-power orbit. The two-cell
grid squeeze implements the approximation in Wall (1949),
Part One, lines 7–9, including every endpoint. -/
private theorem wallIsNormal_to_ClassII
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hn : Agafonov.IsNormal (wallDigit r hr x)) :
    WallClassII r hr x := by
  change WallUD (fun j : ℕ => x * (r : ℝ) ^ j)
  apply (wallUD_iff_intervalUD _).mpr
  intro u v hu huv hv
  let f : ℕ → ℝ := fun j => x * (r : ℝ) ^ j
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp
      (wallGrid_width_tendsto_zero r hr)
      (ε / 8) (by positivity)
  let k : ℕ := K + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hsmall : 2 * ((r : ℝ) ^ k)⁻¹ < ε / 4 := by
    have hwidth := hK k (by dsimp [k]; omega)
    have hnonneg : (0 : ℝ) ≤ ((r : ℝ) ^ k)⁻¹ := by
      apply inv_nonneg.mpr
      have hrnonneg : (0 : ℝ) ≤ r := by exact_mod_cast (Nat.zero_le r)
      exact pow_nonneg hrnonneg k
    have hdist : |((r : ℝ) ^ k)⁻¹| < ε / 8 := by
      simpa only [Real.dist_eq, sub_zero] using hwidth
    rw [abs_of_nonneg hnonneg] at hdist
    linarith
  let A : Finset (Fin k → Fin r) := wallGridInner r k u v
  let B : Finset (Fin k → Fin r) := wallGridOuter r k u v
  have hgrid := wallRadix_grid_squeeze r hr k hk u v hu huv hv
  have hinnerMass :
      v - u - 2 * ((r : ℝ) ^ k)⁻¹ ≤
        ∑ _w ∈ A, ((r : ℝ) ^ k)⁻¹ := hgrid.1
  have houterMass :
      (∑ _w ∈ B, ((r : ℝ) ^ k)⁻¹) ≤
        v - u + 2 * ((r : ℝ) ^ k)⁻¹ := hgrid.2.1
  have hinnerLimit :=
    wallGrid_sum_frequency_of_normal r hr x hn k A
  have houterLimit :=
    wallGrid_sum_frequency_of_normal r hr x hn k B
  obtain ⟨NA, hNA⟩ :=
    Metric.tendsto_atTop.mp hinnerLimit (ε / 4) (by positivity)
  obtain ⟨NB, hNB⟩ :=
    Metric.tendsto_atTop.mp houterLimit (ε / 4) (by positivity)
  refine ⟨max NA NB, ?_⟩
  intro N hN
  have hAN : NA ≤ N := le_trans (Nat.le_max_left _ _) hN
  have hBN : NB ≤ N := le_trans (Nat.le_max_right _ _) hN
  have hinnerClose :
      (∑ _w ∈ A, ((r : ℝ) ^ k)⁻¹) - ε / 4 <
        ∑ w ∈ A, (wallGridCellCount r k f N w : ℝ) / (N : ℝ) := by
    have hdist :
        |(∑ w ∈ A, (wallGridCellCount r k f N w : ℝ) / (N : ℝ)) -
          (∑ _w ∈ A, ((r : ℝ) ^ k)⁻¹)| < ε / 4 := by
      simpa only [Real.dist_eq] using hNA N hAN
    linarith [(abs_lt.mp hdist).1]
  have houterClose :
      (∑ w ∈ B, (wallGridCellCount r k f N w : ℝ) / (N : ℝ)) <
        (∑ _w ∈ B, ((r : ℝ) ^ k)⁻¹) + ε / 4 := by
    have hdist :
        |(∑ w ∈ B, (wallGridCellCount r k f N w : ℝ) / (N : ℝ)) -
          (∑ _w ∈ B, ((r : ℝ) ^ k)⁻¹)| < ε / 4 := by
      simpa only [Real.dist_eq] using hNB N hBN
    linarith [(abs_lt.mp hdist).2]
  have hcount := wallGrid_frequency_bounds r hr k f N u v
  have hLower :
      (v - u) - ε <
        (wallIntervalCount f N u v : ℝ) / (N : ℝ) := by
    have hL := hcount.1
    change (∑ w ∈ A,
      (wallGridCellCount r k f N w : ℝ) / (N : ℝ)) ≤
      (wallIntervalCount f N u v : ℝ) / (N : ℝ) at hL
    linarith [hinnerMass, hsmall, hinnerClose, hL]
  have hUpper :
      (wallIntervalCount f N u v : ℝ) / (N : ℝ) <
        (v - u) + ε := by
    have hU := hcount.2
    change (wallIntervalCount f N u v : ℝ) / (N : ℝ) ≤
      ∑ w ∈ B,
        (wallGridCellCount r k f N w : ℝ) / (N : ℝ) at hU
    linarith [houterMass, hsmall, houterClose, hU]
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

/-- W1-T: Wall's Class II has the repository's symbolic IsNormal stream.
Wall (1949), Introduction L30–32 and Part One L3–10. -/
theorem wallClassII_iff_isNormal
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    WallClassII r hr x ↔ Agafonov.IsNormal (wallDigit r hr x) := by
  exact ⟨wallClassII_to_isNormal r hr x,
    wallIsNormal_to_ClassII r hr x⟩

/-- W1-T restated on the UD side, to freeze the exact power/index convention.
Wall (1949), Introduction L30–32 and Part One L3–10. -/
theorem wallDigitNormal_iff_orbitUD
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    Agafonov.IsNormal (wallDigit r hr x) ↔
      WallUD (fun j : ℕ => x * (r : ℝ) ^ j) := by
  change Agafonov.IsNormal (wallDigit r hr x) ↔ WallClassII r hr x
  exact (wallClassII_iff_isNormal r hr x).symm

/-- Class II is by definition the uniform distribution of the
positive radix orbit. Wall (1949), Introduction, lines 30–32. -/
theorem wallClassII_iff_orbitUD
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    WallClassII r hr x ↔
      WallUD (fun j : ℕ => x * (r : ℝ) ^ j) :=
  Iff.rfl

/-- W1-C: every Class-II number is simply normal.
Wall (1949), Introduction L26–32 and Part One L14–20. -/
theorem wallClassII_implies_classI
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    WallClassII r hr x → WallClassI r hr x := by
  intro h d
  have hnormal : Agafonov.IsNormal (wallDigit r hr x) :=
    (wallClassII_iff_isNormal r hr x).mp h
  have hwords :=
    (Agafonov.isNormal_iff_all_word_frequencies
      (lt_of_lt_of_le (by decide : 0 < 2) hr)
      (wallDigit r hr x)).mp hnormal
  have hone : List.ofFn (fun _ : Fin 1 => d) = [d] := by
    simp
  have hfreq := hwords 1 (fun _ : Fin 1 => d)
  simpa only [hone, pow_one] using hfreq

end Agafonov.Wall1949
