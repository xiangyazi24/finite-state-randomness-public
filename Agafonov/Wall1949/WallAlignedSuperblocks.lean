module
public import Agafonov.Wall1949.WallDigitExtraction
public import Agafonov.UniformFrequency
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Aligned superblock frequencies in radix expansions

Wall (1949), Section 3, Theorem 7.
-/

open Filter Topology Classical
open scoped BigOperators
namespace Agafonov.Wall1949
noncomputable section

/-- A one-letter word has its digit as positional value.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_singletonIndex
    (B : ℕ) (d : Fin B) :
    wallWordIndex B 1 (fun _ : Fin 1 => d) = d.val := by
  unfold wallWordIndex
  rw [Fin.sum_univ_castSucc]
  simp

/-- One length-K source block at arbitrary offset A is the same
event as a one-digit cylinder in radix r^K.
Wall (1949), Section 3, Theorem 7. -/
theorem wallSeven_superblock_iff_groupedDigit
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A K : ℕ) (hK : 0 < K) (v : Fin K → Fin r)
    (t : ℕ) :
    (∀ i : Fin K,
      wallDigit r hr x (A + K * t + i.val) = v i) ↔
      wallDigit (r ^ K) (wall_two_le_pow r K hr (by omega))
        (x * (r : ℝ) ^ A) t =
      (⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩ : Fin (r ^ K)) := by
  let hB : 2 ≤ r ^ K := wall_two_le_pow r K hr (by omega)
  let d : Fin (r ^ K) :=
    ⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩
  have hCylinder (z : ℝ) :
      WallCylinder r K v z ↔
        WallCylinder (r ^ K) 1 (fun _ : Fin 1 => d) z := by
    simp only [WallCylinder, wallSeven_singletonIndex,
      pow_one, Nat.cast_pow]
    exact Iff.rfl
  have hPower :
      (x * (r : ℝ) ^ A) * ((r ^ K : ℕ) : ℝ) ^ t =
        x * (r : ℝ) ^ (A + K * t) := by
    simp only [Nat.cast_pow, pow_mul, pow_add]
    ring
  constructor
  · intro hv
    have hSource :
        WallCylinder r K v (x * (r : ℝ) ^ (A + K * t)) :=
      (wallWord_iff_cylinder r hr x (A + K * t) K v).mp hv
    have hLarge :
        WallCylinder (r ^ K) 1 (fun _ : Fin 1 => d)
          ((x * (r : ℝ) ^ A) * ((r ^ K : ℕ) : ℝ) ^ t) := by
      rw [hPower]
      exact (hCylinder _).mp hSource
    have hword :=
      (wallWord_iff_cylinder (r ^ K) hB
        (x * (r : ℝ) ^ A) t 1 (fun _ : Fin 1 => d)).mpr hLarge
    change wallDigit (r ^ K) hB (x * (r : ℝ) ^ A) t = d
    simpa only [Fin.val_zero, Nat.add_zero] using hword (0 : Fin 1)
  · intro hv
    have hword :
        ∀ j : Fin 1,
          wallDigit (r ^ K) hB
            (x * (r : ℝ) ^ A) (t + j.val) = d := by
      intro j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa only [Fin.val_zero, Nat.add_zero] using hv
    have hLarge :
        WallCylinder (r ^ K) 1 (fun _ : Fin 1 => d)
          ((x * (r : ℝ) ^ A) * ((r ^ K : ℕ) : ℝ) ^ t) :=
      (wallWord_iff_cylinder (r ^ K) hB
        (x * (r : ℝ) ^ A) t 1 (fun _ : Fin 1 => d)).mp hword
    have hSource :
        WallCylinder r K v (x * (r : ℝ) ^ (A + K * t)) := by
      rw [← hPower]
      exact (hCylinder _).mpr hLarge
    exact (wallWord_iff_cylinder r hr x (A + K * t) K v).mpr hSource

/-- A one-letter sliding count is the cardinality of its exact
position predicate. Wall (1949), Section 3, Theorem 7. -/
theorem wallSeven_singletonBlockCount
    (B : ℕ) (z : ℕ → Fin B) (d : Fin B) (Q : ℕ) :
    Agafonov.blockCount z [d] Q =
      ((Finset.range Q).filter (fun t => z t = d)).card := by
  classical
  rw [← Nat.count_eq_card_filter_range (fun t => z t = d) Q]
  rw [Nat.count]
  unfold Agafonov.blockCount
  apply List.countP_congr
  intro t _
  simp [Agafonov.prefixList, List.ofFn_succ]

/-- The exact superblock count is a one-symbol count in the
larger radix, including arbitrary initial offsets.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_superblock_eq_singletonCount
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A K : ℕ) (hK : 0 < K) (v : Fin K → Fin r)
    (Q : ℕ) :
    wallSuperblockCount r hr x A K v Q =
      Agafonov.blockCount
        (wallDigit (r ^ K) (wall_two_le_pow r K hr (by omega))
          (x * (r : ℝ) ^ A))
        [⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩] Q := by
  classical
  rw [wallSeven_singletonBlockCount]
  unfold wallSuperblockCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right
    (fun _ => wallSeven_superblock_iff_groupedDigit
      r hr x A K hK v t)

/-- Every complete source superblock has the uniform radix-power
frequency, even after an arbitrary initial source shift.
Wall (1949), Section 3, Theorem 7. -/
theorem wallSuperblock_frequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (A K : ℕ) (hK : 0 < K) (v : Fin K → Fin r) :
    Tendsto
      (fun Q : ℕ =>
        (wallSuperblockCount r hr x A K v Q : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ K)⁻¹)) := by
  let hB : 2 ≤ r ^ K := wall_two_le_pow r K hr (by omega)
  let d : Fin (r ^ K) :=
    ⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩
  have hClassII : WallClassII (r ^ K) hB
      (x * (r : ℝ) ^ A) :=
    (wallClassIII_iff_shifted_classII r hr x).mp hx A K (by omega)
  have hNormal : Agafonov.IsNormal
      (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A)) :=
    (wallClassII_iff_isNormal (r ^ K) hB
      (x * (r : ℝ) ^ A)).mp hClassII
  have hBpos : 0 < r ^ K := by omega
  have hFreq :=
    ((Agafonov.isNormal_iff_all_word_frequencies hBpos
      (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A))).mp hNormal)
        1 (fun _ : Fin 1 => d)
  have hList : List.ofFn (fun _ : Fin 1 => d) = [d] := by
    simp [List.ofFn_succ]
  have hCount (Q : ℕ) :
      wallSuperblockCount r hr x A K v Q =
        Agafonov.blockCount
          (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A))
          [d] Q :=
    wallSeven_superblock_eq_singletonCount r hr x A K hK v Q
  have hFun :
      (fun Q : ℕ =>
        (wallSuperblockCount r hr x A K v Q : ℝ) / (Q : ℝ)) =
      (fun Q : ℕ =>
        (Agafonov.blockCount
          (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A))
          (List.ofFn (fun _ : Fin 1 => d)) Q : ℝ) / (Q : ℝ)) := by
    funext Q
    rw [hCount Q, hList]
  rw [hFun]
  simpa only [Nat.cast_pow, pow_one] using hFreq



/-- If k phase counts have the same limiting frequency and the
unaccounted-for phase remainder consists of at most one item per phase,
the original ungrouped count has that limiting frequency.
Wall (1949), Section 3, Theorem 7, quotient/remainder step. -/
theorem wallSeven_phase_frequency
    (k : ℕ) (hk : 0 < k)
    (p q : ℕ → Fin k → ℕ) (f : ℕ → ℕ) (L : ℝ)
    (hphase : ∀ s : Fin k,
      Tendsto (fun M : ℕ => (p M s : ℝ) / (M : ℝ))
        atTop (𝓝 L))
    (hq : ∀ N : ℕ, ∀ s : Fin k, q N s ≤ 1)
    (heq : ∀ N : ℕ,
      f N = (∑ s : Fin k, p (N / k) s) +
        ∑ s : Fin k, q N s) :
    Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ))
      atTop (𝓝 L) := by
  have hkR : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hk
  have hfactor :
      Tendsto
        (fun N : ℕ =>
          (k : ℝ)⁻¹ *
            (1 - ((N % k : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 (k : ℝ)⁻¹) := by
    simpa only [sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hmod).const_mul ((k : ℝ)⁻¹))
  have hfrac (N : ℕ) (hN : 0 < N) :
      ((N / k : ℕ) : ℝ) / (N : ℝ) =
        (k : ℝ)⁻¹ *
          (1 - ((N % k : ℕ) : ℝ) / (N : ℝ)) := by
    have hnat : N % k + k * (N / k) = N := Nat.mod_add_div N k
    have hreal :
        ((N % k : ℕ) : ℝ) + (k : ℝ) * ((N / k : ℕ) : ℝ) =
          (N : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hnat]
    have hN0 : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp [hkR, hN0]
    nlinarith [hreal]
  have hratio :
      Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 (k : ℝ)⁻¹) := by
    apply hfactor.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (hfrac N hN).symm
  have hsum :
      Tendsto
        (fun M : ℕ => ∑ s : Fin k, (p M s : ℝ) / (M : ℝ))
        atTop (𝓝 ((k : ℝ) * L)) := by
    have ht := tendsto_finsetSum
      (Finset.univ : Finset (Fin k)) (fun s _ => hphase s)
    have hc : (∑ _s : Fin k, L) = (k : ℝ) * L := by simp
    simpa only [hc] using ht
  have hdivTop : Tendsto (fun N : ℕ => N / k) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.ne_of_gt hk)
  have hsumN := hsum.comp hdivTop
  have hsumScaled :
      Tendsto
        (fun N : ℕ =>
          (∑ s : Fin k,
            (p (N / k) s : ℝ) / ((N / k : ℕ) : ℝ)) *
            (((N / k : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 L) := by
    have ht := hsumN.mul hratio
    have hl : ((k : ℝ) * L) * (k : ℝ)⁻¹ = L := by
      calc
        ((k : ℝ) * L) * (k : ℝ)⁻¹ =
            L * ((k : ℝ) * (k : ℝ)⁻¹) := by ring
        _ = L := by simp [hkR]
    simpa only [hl, Function.comp_apply] using ht
  have hphaseScaled :
      Tendsto
        (fun N : ℕ =>
          ∑ s : Fin k, (p (N / k) s : ℝ) / (N : ℝ))
        atTop (𝓝 L) := by
    apply hsumScaled.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    have hm : 0 < N / k := Nat.div_pos hN hk
    have hm0 : ((N / k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    simp only [div_eq_mul_inv]
    calc
      ((p (N / k) s : ℝ) * ((N / k : ℕ) : ℝ)⁻¹) *
          (((N / k : ℕ) : ℝ) * (N : ℝ)⁻¹) =
          ((p (N / k) s : ℝ) *
            (((N / k : ℕ) : ℝ)⁻¹ * ((N / k : ℕ) : ℝ))) *
              (N : ℝ)⁻¹ := by ring
      _ = (p (N / k) s : ℝ) * (N : ℝ)⁻¹ := by simp [hm0]
  have hbound (N : ℕ) :
      (∑ s : Fin k, q N s) ≤ k := by
    calc
      (∑ s : Fin k, q N s) ≤
          ∑ _s : Fin k, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro s _
            exact hq N s
      _ = k := by simp
  have hrem :
      Tendsto
        (fun N : ℕ =>
          (((∑ s : Fin k, q N s) : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (.of_forall (fun N => Nat.cast_nonneg
        (∑ s : Fin k, q N s)))
      (.of_forall (fun N => Nat.cast_le.mpr (hbound N)))
      tendsto_natCast_atTop_atTop
  have hdecomp (N : ℕ) :
      (f N : ℝ) / (N : ℝ) =
        (∑ s : Fin k, (p (N / k) s : ℝ) / (N : ℝ)) +
          (((∑ s : Fin k, q N s) : ℕ) : ℝ) / (N : ℝ) := by
    simp only [heq N, Nat.cast_add, Nat.cast_sum,
      div_eq_mul_inv, Finset.sum_mul, add_mul]
  have ht := hphaseScaled.add hrem
  rw [add_zero] at ht
  exact ht.congr' (.of_forall (fun N => (hdecomp N).symm))

end

end Agafonov.Wall1949
