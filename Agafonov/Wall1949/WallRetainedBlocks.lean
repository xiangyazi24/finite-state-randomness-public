module
public import Agafonov.Closing.Umbrella.WallRetainedPhaseCounts
@[expose] public section

/-!
# Wall 1949, Section 3: retained blocks, the extension of Theorem 7

D. D. Wall, *Normal numbers* (1949), Section 3, the extension of Theorem 7:
for `x` of Class III in radix `r`, `1 ≤ m ≤ k` and any offset `s`, the real
whose digits are the first `m` digits of each consecutive packet of `k` digits
of `x`, after the offset `s` (digit `j` is the digit of `x` at
`s + k (j / m) + j % m`), is again of Class III (`wallRetainedBlocks_classIII`).
Theorem 7 is the case `m = 1`. The hypothesis
`m ≤ k` is needed: for `m > k` the retained windows overlap, and with
`r = 2`, `k = 1`, `m = 2` the word `01` has frequency `1/8`.
-/

open Filter Topology Classical
open scoped BigOperators
namespace Agafonov.Wall1949
noncomputable section

/-- A finite phase decomposition with at most one remainder item
per residue passes a common phase frequency to all starts.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_phase_frequency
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




/-- The retained all-start predicate counts exactly the sliding
occurrences of its output stream.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_startCount_eq_blockCount
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (s k m L : ℕ) (w : Fin L → Fin r) (N : ℕ) :
    wallRetainedStartCount r hr x s k m L w N =
      Agafonov.blockCount (wallRetainedDigit r hr x s k m)
        (List.ofFn w) N := by
  classical
  unfold wallRetainedStartCount
  rw [← Nat.count_eq_card_filter_range
    (fun j : ℕ => ∀ i : Fin L,
      wallRetainedDigit r hr x s k m (j + i.val) = w i) N]
  rw [Nat.count]
  unfold Agafonov.blockCount
  apply List.countP_congr
  intro j _
  simp only [Agafonov.prefixList, List.length_ofFn,
    beq_iff_eq, decide_eq_true_eq, List.ofFn_inj, funext_iff]
  exact Iff.rfl

/-- Every length-L word has the correct all-start frequency in
the retained digit stream. The proof uses all mL residue phases,
not just packet-aligned observations.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
theorem wallRetainedBlocks_wordFrequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k m : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (L : ℕ) :
    Agafonov.WordFrequencyUniform
      (wallRetainedDigit r hr x s k m) L := by
  classical
  by_cases hLzero : L = 0
  · subst L
    exact Agafonov.wordFrequencyUniform_zero _
  have hL : 0 < L := Nat.pos_of_ne_zero hLzero
  let P : ℕ := m * L
  have hP : 0 < P := Nat.mul_pos hm hL
  intro w
  let p : ℕ → Fin P → ℕ := fun Q t =>
    ∑ v ∈ wallRetainedFillers r k m L hm hmk t.val w,
      wallSuperblockCount r hr x (s + k * (t.val / m))
        (k * L) v Q
  let q : ℕ → Fin P → ℕ := fun N t =>
    if t.val < N % P then
      (if ∀ i : Fin L,
        wallRetainedDigit r hr x s k m
          (P * (N / P) + t.val + i.val) = w i
      then 1 else 0)
    else 0
  let f : ℕ → ℕ := wallRetainedStartCount r hr x s k m L w
  have hphase (t : Fin P) :
      Tendsto (fun Q : ℕ => (p Q t : ℝ) / (Q : ℝ))
        atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) := by
    change Tendsto
      (fun Q : ℕ =>
        ((∑ v ∈ wallRetainedFillers r k m L hm hmk t.val w,
          wallSuperblockCount r hr x (s + k * (t.val / m))
            (k * L) v Q : ℕ) : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ L)⁻¹))
    exact wallRetained_phase_limit
      r hr x hx s k m L hm hmk hL w t.val
  have hq (N : ℕ) (t : Fin P) : q N t ≤ 1 := by
    dsimp [q]
    split_ifs <;> omega
  have hFull (N : ℕ) :
      (∑ t : Fin P, p (N / P) t) =
        ∑ t ∈ Finset.range P,
          ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
            wallSuperblockCount r hr x (s + k * (t / m))
              (k * L) v (N / P) := by
    change
      (∑ t : Fin P, ∑ v ∈ wallRetainedFillers
        r k m L hm hmk t.val w,
        wallSuperblockCount r hr x (s + k * (t.val / m))
          (k * L) v (N / P)) =
      ∑ t ∈ Finset.range P,
        ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          wallSuperblockCount r hr x (s + k * (t / m))
            (k * L) v (N / P)
    exact Fin.sum_univ_eq_sum_range
      (fun t : ℕ =>
        ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          wallSuperblockCount r hr x (s + k * (t / m))
            (k * L) v (N / P)) P
  have hTail (N : ℕ) :
      (∑ t : Fin P, q N t) =
        ∑ t ∈ Finset.range (N % P),
          if ∀ i : Fin L,
            wallRetainedDigit r hr x s k m
              (P * (N / P) + t + i.val) = w i
          then 1 else 0 := by
    calc
      (∑ t : Fin P, q N t) =
          ∑ t ∈ Finset.range P,
            if t < N % P then
              (if ∀ i : Fin L,
                wallRetainedDigit r hr x s k m
                  (P * (N / P) + t + i.val) = w i
              then 1 else 0)
            else 0 := by
              change
                (∑ t : Fin P,
                  if t.val < N % P then
                    (if ∀ i : Fin L,
                      wallRetainedDigit r hr x s k m
                        (P * (N / P) + t.val + i.val) = w i
                    then 1 else 0)
                  else 0) =
                ∑ t ∈ Finset.range P,
                  if t < N % P then
                    (if ∀ i : Fin L,
                      wallRetainedDigit r hr x s k m
                        (P * (N / P) + t + i.val) = w i
                    then 1 else 0)
                  else 0
              exact Fin.sum_univ_eq_sum_range
                (fun t : ℕ =>
                  if t < N % P then
                    (if ∀ i : Fin L,
                      wallRetainedDigit r hr x s k m
                        (P * (N / P) + t + i.val) = w i
                    then 1 else 0)
                  else 0) P
      _ = ∑ t ∈ (Finset.range P).filter (fun t => t < N % P),
            if ∀ i : Fin L,
              wallRetainedDigit r hr x s k m
                (P * (N / P) + t + i.val) = w i
            then 1 else 0 := by
              rw [Finset.sum_filter]
      _ = ∑ t ∈ Finset.range (N % P),
            if ∀ i : Fin L,
              wallRetainedDigit r hr x s k m
                (P * (N / P) + t + i.val) = w i
            then 1 else 0 := by
              congr 1
              ext t
              simp only [Finset.mem_filter, Finset.mem_range]
              have hmod := Nat.mod_lt N hP
              omega
  have heq (N : ℕ) :
      f N =
        (∑ t : Fin P, p (N / P) t) +
          ∑ t : Fin P, q N t := by
    change wallRetainedStartCount r hr x s k m L w N = _
    rw [wallRetainedBlocks_projectedCounts
      r hr x s k m L N hm hmk hL w, ← hFull N, ← hTail N]
  have hlimit :
      Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ))
        atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) :=
    wallRetained_phase_frequency P hP p q f
      (((r : ℝ) ^ L)⁻¹) hphase hq heq
  have hCount (N : ℕ) :
      f N = Agafonov.blockCount (wallRetainedDigit r hr x s k m)
        (List.ofFn w) N :=
    wallRetained_startCount_eq_blockCount r hr x s k m L w N
  have hFun :
      (fun N : ℕ =>
        (Agafonov.blockCount (wallRetainedDigit r hr x s k m)
          (List.ofFn w) N : ℝ) / (N : ℝ)) =
      (fun N : ℕ => (f N : ℝ) / (N : ℝ)) := by
    funext N
    rw [hCount N]
  rw [hFun]
  exact hlimit



/-- The incomplete final phase of the exact count is bounded by
fewer than mL output starts.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_remainder_lt
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (s k m L N : ℕ) (hm : 0 < m) (_hmk : m ≤ k) (hL : 0 < L)
    (w : Fin L → Fin r) :
    (∑ t ∈ Finset.range (N % (m * L)),
      if ∀ i : Fin L,
        wallRetainedDigit r hr x s k m
          (m * L * (N / (m * L)) + t + i.val) = w i
      then 1 else 0) < m * L := by
  have hP : 0 < m * L := Nat.mul_pos hm hL
  calc
    _ ≤ ∑ _t ∈ Finset.range (N % (m * L)), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs <;> omega
    _ = N % (m * L) := by simp
    _ < m * L := Nat.mod_lt N hP

/-- A grouped digit is the unique radix-power symbol encoding
its complete radix-r source block.
Wall (1949), Section 3, Theorem 7 and its retained-block extension. -/
private theorem wallRetained_singletonIndex
    (B : ℕ) (d : Fin B) :
    wallWordIndex B 1 (fun _ : Fin 1 => d) = d.val := by
  unfold wallWordIndex
  rw [Fin.sum_univ_castSucc]
  simp

/-- One length-K source block at arbitrary offset A is the same
event as a one-digit cylinder in radix r^K.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallRetained_superblock_iff_groupedDigit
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
    simp only [WallCylinder, wallRetained_singletonIndex,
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
private theorem wallRetained_singletonBlockCount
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


/-- Recover a positional word from its reversed finite-radix encoding.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_wordIndex_reverse
    (B n : ℕ) (v : Fin n → Fin B) :
    wallWordIndex B n v =
      (finFunctionFinEquiv
        (fun i : Fin n => v (Fin.rev i))).val := by
  rw [finFunctionFinEquiv_apply]
  unfold wallWordIndex
  apply Fintype.sum_equiv (Fin.revPerm (n := n))
    (fun i : Fin n => (v i).val * B ^ (n - (i.val + 1)))
    (fun i : Fin n => (v (Fin.rev i)).val * B ^ i.val)
  intro i
  have hi : n - (i.val + 1) = (Fin.rev i).val := by
    dsimp [Fin.rev]
  simp only [Fin.revPerm_apply, Fin.rev_rev, hi]


/-- Counting a radix-power symbol is exactly counting the
corresponding nonoverlapping length-L blocks at any source shift.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_stepBlock_eq_groupedCount
    (r : ℕ) (hr : 2 ≤ r) (y : ℝ)
    (A L : ℕ) (hL : 0 < L) (v : Fin L → Fin r) (Q : ℕ) :
    Agafonov.stepBlockCount (wallDigit r hr y) (List.ofFn v) L A Q =
      Agafonov.blockCount
        (wallDigit (r ^ L) (wall_two_le_pow r L hr (by omega))
          (y * (r : ℝ) ^ A))
        [⟨wallWordIndex r L v, wallWordIndex_lt_pow r L v⟩] Q := by
  classical
  rw [wallRetained_singletonBlockCount]
  simp only [Finset.card_filter]
  unfold Agafonov.stepBlockCount
  apply Finset.sum_congr rfl
  intro t _
  unfold Agafonov.blockIndicator
  simp only [Agafonov.prefixList, List.length_ofFn,
    beq_iff_eq, List.ofFn_inj, funext_iff]
  have hmatch :=
    wallRetained_superblock_iff_groupedDigit
      r hr y A L hL v t
  have hindex (i : Fin L) :
      A + t * L + i.val = A + L * t + i.val := by ring
  have hpred :
      (∀ i : Fin L,
        wallDigit r hr y (A + t * L + i.val) = v i) ↔
      (∀ i : Fin L,
        wallDigit r hr y (A + L * t + i.val) = v i) := by
    apply forall_congr'
    intro i
    rw [hindex i]
  exact if_congr (hpred.trans hmatch) rfl rfl

/-- Keeping m digits from each length-k packet preserves Class III:
normality of the canonical retained digit stream supplies blocking
frequencies at every shift and power radix.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
theorem wallRetainedBlocks_classIII
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    WallClassIII r hr (wallRetainedBlockReal r hr x s k m) := by
  classical
  let y : ℝ := wallRetainedBlockReal r hr x s k m
  have hCanonical :
      wallDigit r hr y = wallRetainedDigit r hr x s k m := by
    funext n
    have h := wallRetainedBlockReal_digit r hr x hx s k m hm hmk n
    rw [Nat.add_assoc] at h
    exact h
  have hNormal : Agafonov.IsNormal (wallDigit r hr y) := by
    apply (Agafonov.isNormal_iff_all_word_frequencies
      (by omega : 0 < r) (wallDigit r hr y)).2
    intro L
    have hFreq :=
      wallRetainedBlocks_wordFrequency r hr x hx s k m hm hmk L
    rw [hCanonical]
    exact hFreq
  apply (wallClassIII_iff_shifted_classI r hr y).2
  intro A L hL
  let hB : 2 ≤ r ^ L := wall_two_le_pow r L hr hL
  change WallClassI (r ^ L) hB (y * (r : ℝ) ^ A)
  intro d
  let v : Fin L → Fin r :=
    fun i => (finFunctionFinEquiv.symm d) (Fin.rev i)
  have hIndex : wallWordIndex r L v = d.val := by
    rw [wallRetained_wordIndex_reverse]
    change
      (finFunctionFinEquiv
        (fun i : Fin L =>
          (finFunctionFinEquiv.symm d) (Fin.rev (Fin.rev i)))).val =
        d.val
    simp only [Fin.rev_rev, Equiv.apply_symm_apply]
  have hEncoded :
      (⟨wallWordIndex r L v, wallWordIndex_lt_pow r L v⟩ :
        Fin (r ^ L)) = d :=
    Fin.ext hIndex
  have hLpos : 0 < L := by omega
  have hStep :=
    Agafonov.IsNormal.stepBlockFrequency_tendsto
      (by omega : 0 < r) hNormal (List.ofFn v)
      (by simpa only [List.length_ofFn] using hLpos) A
  have hCount (Q : ℕ) :
      Agafonov.blockCount
        (wallDigit (r ^ L) hB (y * (r : ℝ) ^ A))
        [d] Q =
      Agafonov.stepBlockCount (wallDigit r hr y) (List.ofFn v)
        L A Q := by
    have h := wallRetained_stepBlock_eq_groupedCount
      r hr y A L hLpos v Q
    rw [hEncoded] at h
    exact h.symm
  have hFun :
      (fun Q : ℕ =>
        (Agafonov.blockCount
          (wallDigit (r ^ L) hB (y * (r : ℝ) ^ A))
          [d] Q : ℝ) / (Q : ℝ)) =
      (fun Q : ℕ =>
        (Agafonov.stepBlockCount (wallDigit r hr y) (List.ofFn v)
          L A Q : ℝ) / (Q : ℝ)) := by
    funext Q
    rw [hCount Q]
  change Tendsto
    (fun Q : ℕ =>
      (Agafonov.blockCount
        (wallDigit (r ^ L) hB (y * (r : ℝ) ^ A))
        [d] Q : ℝ) / (Q : ℝ))
    atTop (𝓝 (((r ^ L : ℕ) : ℝ)⁻¹))
  rw [hFun]
  simpa only [Nat.cast_pow, List.length_ofFn] using hStep

end

end Agafonov.Wall1949
