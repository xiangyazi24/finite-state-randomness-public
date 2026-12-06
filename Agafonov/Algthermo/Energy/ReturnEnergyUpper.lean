module
public import Agafonov.Algthermo.Energy.ReturnEnergyGrid
public import Agafonov.Algthermo.Energy.CoarseCellEvents
public import Agafonov.Algthermo.Energy.ReturnClusterConcentration
@[expose] public section

/-!
# The upper return-energy rate from good coarse cells

The finite-grid argument of §4 of *Partition functions of finite-state
energies and loss of normality* bounds the rate of the full word by the
rates of the complete components.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

/-- A finite union of two tuple events is bounded by the sum of their
probabilities. -/
theorem tupleProbability_union2_le {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ)
    (P Q : (Fin n → Ω) → Prop) :
    tupleProbability p n (fun x => P x ∨ Q x) ≤ tupleProbability p n P + tupleProbability p n Q := by
  let R : Bool → (Fin n → Ω) → Prop := fun b x => if b then P x else Q x
  have h := tupleProbability_union_le p hℓ n (Finset.univ : Finset Bool) R
  have he : (fun x => ∃ i ∈ (Finset.univ : Finset Bool), R i x) =
      (fun x => P x ∨ Q x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨i,_,hi⟩
      cases i
      · exact Or.inr (by simpa [R] using hi)
      · exact Or.inl (by simpa [R] using hi)
    · rintro (hx | hx)
      · exact ⟨true,Finset.mem_univ _,hx⟩
      · exact ⟨false,Finset.mem_univ _,hx⟩
  rw [he] at h
  simpa [R, Fintype.sum_bool, add_comm] using h

/-- The failure probability on a grid is at most the number of cells
times the per-cell failure probability. -/
theorem tupleProbability_grid_le {Ω : Type*} {ℓ : Ω → ℝ}
    (μ : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (L t : ℕ)
    (P : (Fin t → Ω) → Prop) (Q : (Fin (L*t) → Ω) → Prop)
    (h : ∀ X : Fin L → Fin t → Ω, Q (returnTupleUngrouping L t X) → ∃ j, P (X j)) :
    tupleProbability μ (L*t) Q ≤ (L : ℝ) * tupleProbability μ t P := by
  classical
  let p := plantingIIDTupleLaw μ hℓ t
  have hp (Y : Fin t → Ω) : 0 ≤ ((List.ofFn Y).map ℓ).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_nonneg (fun i _ => hℓ (Y i))
  rw [tupleProbability_ungrouping μ hℓ]
  exact (tupleProbability_mono p hp L h).trans (tupleProbability_anySlot_le p hp L P)

/-- The letter length of a grouped return word is the sum of its macro
lengths. -/
theorem returnMacroConcat_length {b p n : ℕ} {v : List (Fin b)}
    (X : Fin n → Fin p → ReturnLetter v) :
    (((List.ofFn X).map returnMacroLetterWord).flatten.length : ℝ) =
      ∑ i, returnMacroLength (X i) := by
  rw [List.map_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
  rfl

/-- Good length estimates on a cell and its tail bound the head length.
This allows the first macro to be charged as a small rate error. -/
theorem returnMacro_headLength_le {b p t : ℕ} {v : List (Fin b)}
    (X : Fin (t+1) → Fin p → ReturnLetter v) (m δ : ℝ)
    (hW : |(∑ i, returnMacroLength (X i)) - ((t+1 : ℕ) : ℝ)*m| ≤ δ * (t+1 : ℕ))
    (hT : |(∑ i : Fin t, returnMacroLength (X i.succ)) - (t : ℝ)*m| ≤ δ*t) :
    returnMacroLength (X 0) ≤ m + δ + (2*δ) * (t : ℝ) := by
  have hW' := (abs_le.mp hW).2
  have hT' := (abs_le.mp hT).1
  rw [Fin.sum_univ_succ] at hW'
  push_cast at hW'
  nlinarith only [hW', hT']

/-- Cell failure comprises the whole-cell and tail length deviations,
absence of the common forbidden factor, or an excessive tail channel
energy in some complete component. -/
def ReturnRateCellBad {b d p t : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    {v : List (Fin b)} (bad : List (Fin b)) (m τ r δ : ℝ)
    (X : Fin (t+1) → Fin p → ReturnLetter v) : Prop :=
  τ * ((t+1 : ℕ) : ℝ) ≤ |(∑ i, returnMacroLength (X i)) - ((t+1 : ℕ) : ℝ) * m| ∨
  τ * (t : ℝ) ≤ |(∑ i : Fin t, returnMacroLength (X i.succ)) - (t : ℝ) * m| ∨
  (¬∃ u w, ((List.ofFn fun i : Fin t => X i.succ).map returnMacroLetterWord).flatten =
    u ++ bad ++ w) ∨
  ∃ J C, M.CompleteComponent J ∧ C ∈ M.columnClusters J v ∧
    (r+δ) * (t : ℝ) <
      groupedReturnClusterEnergy M mode J C (List.ofFn fun i : Fin t => X i.succ)

/-- The cost of crossing components is small for a sufficiently large
fixed number of cells. The rate error from the assignment count and
the first macro in each cell vanishes as the width grows. -/
theorem eventually_returnEnergy_grid_upper {b d p : ℕ}
    (M : WeightedEdges b d) (hM : M.Complete) (mode : EnergyAggregation)
    {v : List (Fin b)} (hv : M.ReturnMarker v) (hp : 0 < p)
    (bad : List (Fin b))
    (hbad : ∀ s : Fin d, ¬ M.CompleteComponent (M.tropicalClassStates s) →
      ∀ i j, ¬ M.supports (M.tropicalClassStates s) bad i j)
    (m r ε : ℝ) (hm : 0 ≤ m) (hε : 0 < ε) (k : ℕ) (hk : 0 < k) :
    ∃ (τ : ℝ) (L : ℕ), 0 < τ ∧ 0 < L ∧ k ∣ L ∧
      ∀ᶠ t : ℕ in atTop, ∀ X : Fin L → Fin (t+1) → Fin p → ReturnLetter v,
        (∀ j, ¬ ReturnRateCellBad M mode bad m τ r (ε/8) (X j)) →
        M.energy mode ((List.ofFn (returnTupleUngrouping L (t+1) X)).map
          returnMacroLetterWord).flatten ≤ (r+ε) * (L*(t+1) : ℕ) := by
  classical
  obtain ⟨B, hB⟩ := (show IsWordEnergy (M.energy mode) from by
    cases mode with
    | matrixProduct => exact matrixWordEnergy M hM
    | tropical => exact M.tropical_isWordEnergy hM).2.2
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hA (w : List (Fin b)) : M.energy mode w ≤ C * (w.length : ℝ) :=
    (le_abs_self _).trans ((hB w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
  let τ := ε / (32 * (C + 1))
  have hτ : 0 < τ := div_pos hε (by positivity)
  have hτC : 2 * C * τ ≤ ε / 16 := by
    dsimp only [τ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 32 * (C + 1))]
    nlinarith only [hε.le]
  let S := 2 * C * (m + τ)
  let G := max 0 (S - (r + ε / 4))
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (((d - 1 : ℕ) : ℝ) * G / (ε / 8))
  let L := k * (L₀ + 1)
  have hL : 0 < L := Nat.mul_pos hk (Nat.succ_pos _)
  have hLG : ((d - 1 : ℕ) : ℝ) * G ≤ (L : ℝ) * (ε / 8) := by
    have hLL : L₀ ≤ L := by
      dsimp [L]
      calc
        L₀ ≤ L₀ + 1 := Nat.le_succ _
        _ = 1 * (L₀ + 1) := by rw [one_mul]
        _ ≤ k * (L₀ + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr hk)
    exact ((div_lt_iff₀ (by positivity : 0 < ε/8)).1 hL₀).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLL) (by positivity))
  let cost : ℝ := logBits ((1 + 2^d : ℕ) : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (16 * C * (m + τ) / ε) ((cost - r - ε) / (ε / 2)))
  refine ⟨τ, L, hτ, hL, ⟨L₀+1, rfl⟩, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 N)] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htR : 1 ≤ (t : ℝ) := by
    have ht' : ((1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht1
    simpa only [Nat.cast_one] using ht'
  have htN : (N : ℝ) ≤ t := Nat.cast_le.mpr ((le_max_right _ _).trans ht)
  have hhead : C * (m + τ) ≤ ε / 16 * (t : ℝ) := by
    have h := ((le_max_left _ _).trans_lt hN).trans_le htN
    have h' := (div_lt_iff₀ hε).1 h
    linarith only [h']
  have hcost : cost ≤ r + ε + (ε / 2) * (t : ℝ) := by
    have h := ((le_max_right _ _).trans_lt hN).trans_le htN
    have h' := (div_lt_iff₀ (by positivity : 0 < ε / 2)).1 h
    linarith only [h']
  intro X hg
  have hwhole (j : Fin L) := (not_or.mp (hg j)).1
  have hrest (j : Fin L) := not_or.mp (not_or.mp (hg j)).2
  have htail (j : Fin L) := (hrest j).1
  have hf (j : Fin L) := not_or.mp (hrest j).2
  have hfirst (j : Fin L) : M.energy mode (returnMacroLetterWord (X j 0)) ≤
      ε / 8 * (t : ℝ) := by
    have hm' := returnMacro_headLength_le (X j) m τ
      (le_of_lt (lt_of_not_ge (hwhole j))) (le_of_lt (lt_of_not_ge (htail j)))
    calc
      _ ≤ C * returnMacroLength (X j 0) := hA _
      _ ≤ C * (m + τ + (2*τ) * (t : ℝ)) := mul_le_mul_of_nonneg_left hm' hC
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hτC (Nat.cast_nonneg t)
        nlinarith only [h, hhead]
  have hlength (j : Fin L) : M.energy mode ((List.ofFn (X j)).map
      returnMacroLetterWord).flatten ≤ S * (t : ℝ) := by
    have h := (abs_lt.mp (lt_of_not_ge (hwhole j))).2
    rw [← returnMacroConcat_length] at h
    have hl : (((List.ofFn (X j)).map returnMacroLetterWord).flatten.length : ℝ) ≤
        ((t : ℝ) + 1) * (m + τ) := by push_cast at h; nlinarith only [h]
    have hz : ((t : ℝ) + 1) * (m + τ) ≤ 2 * (t : ℝ) * (m + τ) :=
      mul_le_mul_of_nonneg_right (by linarith only [htR]) (add_nonneg hm hτ.le)
    exact (hA _).trans ((mul_le_mul_of_nonneg_left (hl.trans hz) hC).trans_eq (by dsimp [S]; ring))
  have hsuf (j : Fin L) (I D) (hI : M.CompleteComponent I)
      (hD : D ∈ M.columnClusters I v) :
      groupedReturnClusterEnergy M mode I D (List.ofFn fun i : Fin t => X j i.succ) ≤
        (r + ε/8) * (t : ℝ) :=
    le_of_not_gt (fun h => (hf j).2 ⟨I, D, hI, hD, h⟩)
  have h := returnEnergy_grid_le M hM mode hv hp hL (Nat.succ_le_iff.mp ht1)
    X bad hbad (fun j => not_not.mp (hf j).1)
    (ε/8 * t) ((r+ε/8) * t) (S*t) hfirst hlength hsuf
  have hfactor : max 0 (S * (t : ℝ) - (ε/8 * t + (r+ε/8)*t)) = G * t := by
    dsimp only [G]
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg t), zero_mul]
    congr 1
    ring
  rw [hfactor] at h
  have hcross := mul_le_mul_of_nonneg_right hLG (Nat.cast_nonneg t)
  have hcost' := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg L)
  have hcharge := mul_nonneg (mul_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg t)) hε.le
  push_cast
  nlinarith only [h, hcross, hcost', hcharge]

/-- The one-cell failure probability vanishes when forbidden factors
and upper channel-rate estimates hold in probability on its tail. -/
theorem eventually_returnRateCellBad_lt {b d p : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) {v : List (Fin b)} (bad : List (Fin b))
    (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (h₂ : Summable (fun x => μ.mass x * (returnMacroLength x)^2))
    (r δ τ η : ℝ) (hτ : 0 < τ) (hη : 0 < η) (k : ℕ) (hk : 0 < k)
    (hf : ∀ η > 0, ∀ᶠ n : ℕ in atTop, tupleProbability μ (n*k) (fun X =>
      ¬∃ u w, ((List.ofFn X).map returnMacroLetterWord).flatten = u ++ bad ++ w) < η)
    (hc : ∀ η > 0, ∀ᶠ n : ℕ in atTop, tupleProbability μ (n*k) (fun X =>
      ∃ J C, M.CompleteComponent J ∧ C ∈ M.columnClusters J v ∧
        (r+δ) * (n*k : ℕ) < groupedReturnClusterEnergy M mode J C (List.ofFn X)) < η) :
    ∀ᶠ n : ℕ in atTop,
      tupleProbability μ (n*k+1) (ReturnRateCellBad M mode bad μ.meanLength τ r δ) < η := by
  let Ω := Fin p → ReturnLetter v
  have hℓ (x : Ω) : 0 ≤ returnMacroLength x := Nat.cast_nonneg _
  have hη4 : 0 < η/4 := by positivity
  have ht (a : ℕ) : Tendsto (fun n => n*k+a) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    have hnk : n * 1 ≤ n*k := Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hk)
    rw [Nat.mul_one] at hnk
    exact hnk.trans (Nat.le_add_right _ _)
  let P (q : ℕ) (X : Fin q → Ω) :=
    τ * (q : ℝ) ≤ |(∑ i, returnMacroLength (X i)) - (q : ℝ) * μ.meanLength|
  let Good (q : ℕ) : Prop := tupleProbability μ q (P q) < η/4
  have hlen' : ∀ᶠ n : ℕ in atTop, Good (n * 1) :=
    tupleProbability_length_deviation_eventually μ hℓ h₂ 1 Nat.one_pos τ (η/4) hτ hη4
  have hlen : ∀ᶠ n : ℕ in atTop, tupleProbability μ n (P n) < η/4 :=
    hlen'.mono fun n hn => Eq.mp (congrArg Good (Nat.mul_one n)) hn
  filter_upwards [(ht 1).eventually hlen, (ht 0).eventually hlen, hf _ hη4, hc _ hη4]
    with n hw hs hf' hc'
  let t := n*k
  let F (X : Fin t → Ω) := ¬∃ u w, ((List.ofFn X).map returnMacroLetterWord).flatten =
    u ++ bad ++ w
  let A (X : Fin t → Ω) := ∃ J C, M.CompleteComponent J ∧ C ∈ M.columnClusters J v ∧
    (r+δ) * (t : ℝ) < groupedReturnClusterEnergy M mode J C (List.ofFn X)
  let T (X : Fin (t+1) → Ω) (P : (Fin t → Ω) → Prop) := P (fun i => X i.succ)
  have h₁ := tupleProbability_union2_le μ hℓ (t+1) (P (t+1))
    (fun X => T X (P t) ∨ T X F ∨ T X A)
  have h₂ := tupleProbability_union2_le μ hℓ (t+1) (fun X => T X (P t))
    (fun X => T X F ∨ T X A)
  have h₃ := tupleProbability_union2_le μ hℓ (t+1) (fun X => T X F) (fun X => T X A)
  dsimp only [T] at h₁ h₂ h₃
  rw [tupleProbability_tail μ hℓ] at h₂
  rw [tupleProbability_tail μ hℓ, tupleProbability_tail μ hℓ] at h₃
  change tupleProbability μ (t+1) (ReturnRateCellBad M mode bad μ.meanLength τ r δ) ≤ _ at h₁
  change tupleProbability μ (t+1) (ReturnRateCellBad M mode bad μ.meanLength τ r δ) < η
  simp only [Nat.add_zero] at hs
  change tupleProbability μ t (P t) < η/4 at hs
  change tupleProbability μ (t+1) (P (t+1)) < η/4 at hw
  change tupleProbability μ t F < η/4 at hf'
  change tupleProbability μ t A < η/4 at hc'
  linarith only [h₁, h₂, h₃, hw, hs, hf', hc']

/-- Passing the one-cell upper bound through the grid gives an upper
full-energy bound in probability at the affine tuple counts. -/
theorem returnEnergy_upper_probability {b d p : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (mode : EnergyAggregation) {v : List (Fin b)}
    (hv : M.ReturnMarker v) (hp : 0 < p) (bad : List (Fin b))
    (hb : ∀ s : Fin d, ¬ M.CompleteComponent (M.tropicalClassStates s) →
      ∀ i j, ¬ M.supports (M.tropicalClassStates s) bad i j)
    (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (h₂ : Summable (fun x => μ.mass x * (returnMacroLength x)^2))
    (r ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : 0 < k)
    (hf : ∀ η > 0, ∀ᶠ n : ℕ in atTop, tupleProbability μ (n*k) (fun X =>
      ¬∃ u w, ((List.ofFn X).map returnMacroLetterWord).flatten = u ++ bad ++ w) < η)
    (hc : ∀ η > 0, ∀ᶠ n : ℕ in atTop, tupleProbability μ (n*k) (fun X =>
      ∃ J C, M.CompleteComponent J ∧ C ∈ M.columnClusters J v ∧
        (r+ε/8) * (n*k : ℕ) < groupedReturnClusterEnergy M mode J C (List.ofFn X)) < η) :
    ∃ L : ℕ, 0 < L ∧ k ∣ L ∧
      ∀ η > 0, ∀ᶠ n : ℕ in atTop, tupleProbability μ (L*(n*k+1)) (fun X =>
        (r+ε) * (L*(n*k+1) : ℕ) <
          M.energy mode ((List.ofFn X).map returnMacroLetterWord).flatten) < η := by
  let Ω := Fin p → ReturnLetter v
  have hℓ (x : Ω) : 0 ≤ returnMacroLength x := Nat.cast_nonneg _
  have hm : 0 ≤ μ.meanLength := tsum_nonneg (fun x => mul_nonneg (μ.nonneg x) (hℓ x))
  obtain ⟨τ, L, hτ, hL, hdvd, hdet⟩ :=
    eventually_returnEnergy_grid_upper M hM mode hv hp bad hb μ.meanLength r ε hm hε k hk
  refine ⟨L, hL, hdvd, fun η hη => ?_⟩
  have ht : Tendsto (fun n => n*k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ n*k
    have hnk : n * 1 ≤ n*k := Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hk)
    rwa [Nat.mul_one] at hnk
  have hηL : 0 < η / (L : ℝ) := div_pos hη (Nat.cast_pos.mpr hL)
  filter_upwards [ht.eventually hdet, eventually_returnRateCellBad_lt M mode bad μ h₂
    r (ε/8) τ (η/L) hτ hηL k hk hf hc] with n hn hcn
  let Q (Y : Fin (L*(n*k+1)) → Ω) : Prop :=
    (r+ε) * (L*(n*k+1) : ℕ) <
      M.energy mode ((List.ofFn Y).map returnMacroLetterWord).flatten
  have h := tupleProbability_grid_le μ hℓ L (n*k+1)
    (ReturnRateCellBad M mode bad μ.meanLength τ r (ε/8)) Q (fun X hX => by
      by_contra! hgood
      exact (not_lt_of_ge (hn X hgood)) hX)
  exact h.trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ (Nat.cast_pos.mpr hL)).1 hcn)


end Agafonov.Algthermo.Energy
