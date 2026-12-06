module
public import Agafonov.Algthermo.Energy.AllReturnClusterRates
public import Agafonov.Algthermo.Energy.ReturnEnergyUpper
@[expose] public section

/-!
# Full-word rates under a full-support return law

The rate reduction of §4 of *Partition functions of finite-state energies
and loss of normality* identifies the full-word rate as the largest orbit
rate. Positive affine counts permit one reserved macro in each grid cell.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

/-- Finite subfamilies approximate the event probability from below. -/
theorem exists_tupleFamily_of_lt_probability {Ω : Type*} {ℓ : Ω → ℝ}
    (μ : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ)
    (P : (Fin n → Ω) → Prop) (a : ℝ) (ha : a < tupleProbability μ n P) :
    ∃ T : Finset (Fin n → Ω), (∀ Y ∈ T, P Y) ∧ a < ∑ Y ∈ T, plantingTupleWeight μ Y := by
  classical
  let f : (Fin n → Ω) → ℝ := fun Y => if P Y then plantingTupleWeight μ Y else 0
  have h : Tendsto (fun S : Finset (Fin n → Ω) => ∑ Y ∈ S, f Y)
      atTop (𝓝 (tupleProbability μ n P)) := (tupleProbability_summable μ hℓ n P).hasSum
  obtain ⟨S, hS⟩ := ((tendsto_order.1 h).1 a ha).exists
  refine ⟨S.filter P, fun Y hY => (Finset.mem_filter.mp hY).2, ?_⟩
  simpa only [Finset.sum_filter, f] using hS

private theorem returnCount_mul_add_tendsto (k a : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => n*k+a) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  change n ≤ n*k+a
  have hk₁ : (1 : ℕ) ≤ k := Nat.succ_le_iff.mpr hk
  calc
    n = n * 1 := (Nat.mul_one n).symm
    _ ≤ n*k := Nat.mul_le_mul_left n hk₁
    _ ≤ n*k+a := Nat.le_add_right _ _

/-- On positive affine tuple counts, the length and energy both
concentrate at their predicted rates under a full-support macro law. -/
theorem returnFullRates {b d p : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    (hb : 0 < b) (hM : M.Complete) {v : List (Fin b)} (hv : M.ReturnMarker v) (hp : 0 < p)
    (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (hfull : ∀ x, 0 < μ.mass x) (h₂ : Summable (fun x => μ.mass x * (returnMacroLength x)^2)) :
    ∃ (θ : ↥(returnClasses M v) → ℝ) (best : ↥(returnClasses M v)),
      (∀ c, θ c ≤ θ best) ∧
      (∀ c, Tendsto (fun n : ℕ => plantingWeightedExpect (List.replicate n μ)
        (returnClassGroupedOrbitEnergy M mode c) / n) atTop (𝓝 (θ c))) ∧
      ∀ ε > (0 : ℝ), ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        ∃ T : Finset (Fin (L*(n*k+1)) → Fin p → ReturnLetter v),
          1-η < ∑ Y ∈ T, plantingTupleWeight μ Y ∧
          ∀ Y ∈ T,
            let N : ℝ := (L*(n*k+1) : ℕ)
            let w := ((List.ofFn Y).map returnMacroLetterWord).flatten
            |(w.length : ℝ) - N * μ.meanLength| ≤ ε*N ∧
            |M.energy mode w - N * θ best| ≤ ε*N := by
  classical
  let Ω := Fin p → ReturnLetter v
  have hℓ (x : Ω) : 0 ≤ returnMacroLength x := Nat.cast_nonneg _
  obtain ⟨θ, best, C, _, hmax, hθ, hconc⟩ := allReturnClusterRates M mode hb hM hv hp μ hfull h₂
  refine ⟨θ, best, hmax, hθ, ?_⟩
  intro ε hε
  let r := θ best
  have hε8 : 0 < ε/8 := by positivity
  obtain ⟨k₁, V, hk₁, _, hdev⟩ := hconc (ε/8) hε8
  obtain ⟨bad, k₂, _, hk₂, hbad, hav⟩ :=
    exists_returnMacroLength_and_forbidden_concentration M hb hv.1 hp μ hfull h₂
  let k := k₁*k₂
  have hk : 0 < k := Nat.mul_pos hk₁ hk₂
  let A (q : ℕ) (Y : Fin q → Ω) :=
    M.energy mode ((List.ofFn Y).map returnMacroLetterWord).flatten
  have hVbound (η : ℝ) (hη : 0 < η) :
      ∀ᶠ j : ℕ in atTop, 0 < j ∧ V / (j : ℝ) < η := by
    obtain ⟨J, hJ⟩ := exists_nat_gt (V/η)
    filter_upwards [eventually_ge_atTop (max 1 J)] with j hj
    have hjpos : 0 < j := Nat.succ_le_iff.mp ((le_max_left _ _).trans hj)
    have hJV := hJ.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hj))
    exact ⟨hjpos, (div_lt_iff₀ (Nat.cast_pos.mpr hjpos)).2
      (by simpa only [mul_comm] using (div_lt_iff₀ hη).1 hJV)⟩
  have hfc (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n : ℕ in atTop, tupleProbability μ (n*k) (fun X =>
        ¬∃ u w, ((List.ofFn X).map returnMacroLetterWord).flatten = u ++ bad ++ w) < η := by
    let Missing (q : ℕ) := tupleProbability μ q (fun X =>
      ¬∃ u w, ((List.ofFn X).map returnMacroLetterWord).flatten = u ++ bad ++ w)
    filter_upwards [(returnCount_mul_add_tendsto k₁ 0 hk₁).eventually (hav ε η hε hη)]
      with n hn
    have hmissing : Missing ((n*k₁+0)*k₂) < η := hn.2
    have he : (n*k₁+0)*k₂ = n*k := by
      change (n*k₁+0)*k₂ = n*(k₁*k₂)
      rw [Nat.add_zero, Nat.mul_assoc]
    show Missing (n*k) < η
    exact he ▸ hmissing
  have hcc (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n : ℕ in atTop, tupleProbability μ (n*k) (fun X =>
        ∃ J D, M.CompleteComponent J ∧ D ∈ M.columnClusters J v ∧
          (r+ε/8) * (n*k : ℕ) < groupedReturnClusterEnergy M mode J D (List.ofFn X)) < η := by
    filter_upwards [(returnCount_mul_add_tendsto k₂ 0 hk₂).eventually (hVbound η hη)]
      with n hn
    have hn' : 0 < n*k₂ ∧ V / ((n*k₂ : ℕ) : ℝ) < η := by simpa only [Nat.add_zero] using hn
    have he : (n*k₂)*k₁ = n*k := by dsimp only [k]; ac_rfl
    let Upper (q : ℕ) := tupleProbability μ q (fun Y =>
      ∃ J, M.CompleteComponent J ∧ ∃ D, D ∈ M.columnClusters J v ∧
        (r+ε/8)*(q : ℝ) ≤ groupedReturnClusterEnergy M mode J D (List.ofFn Y))
    have hu₀ : Upper ((n*k₂)*k₁) ≤ V / ((n*k₂ : ℕ) : ℝ) := (hdev (n*k₂) hn'.1).1
    have hu : Upper (n*k) ≤ V / ((n*k₂ : ℕ) : ℝ) := he ▸ hu₀
    refine (tupleProbability_mono μ hℓ _ ?_).trans_lt (hu.trans_lt hn'.2)
    rintro Y ⟨J,D,hJ,hD,hlo⟩
    exact ⟨J,hJ,D,hD,hlo.le⟩
  obtain ⟨L, hL, hLk, hup⟩ := returnEnergy_upper_probability M hM mode hv hp bad hbad μ h₂
    r ε hε k hk hfc hcc
  refine ⟨L, k, hL, hk, ?_⟩
  intro η hη
  have hη4 : 0 < η/4 := by positivity
  let N (n : ℕ) := L*(n*k+1)
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono _ (returnCount_mul_add_tendsto k 1 hk)
    intro n
    change n*k+1 ≤ L*(n*k+1)
    have hL₁ : (1 : ℕ) ≤ L := Nat.succ_le_iff.mpr hL
    calc
      n*k+1 = 1*(n*k+1) := (Nat.one_mul _).symm
      _ ≤ L*(n*k+1) := Nat.mul_le_mul_right _ hL₁
  let LengthBad (q : ℕ) := tupleProbability μ q (fun Y =>
    ε * (q : ℝ) ≤ |(∑ i, returnMacroLength (Y i)) - (q : ℝ)*μ.meanLength|)
  have hlen₁ : ∀ᶠ q : ℕ in atTop, LengthBad (q*1) < η/4 :=
    tupleProbability_length_deviation_eventually μ hℓ h₂ 1 Nat.one_pos ε (η/4) hε hη4
  have hlen : ∀ᶠ q : ℕ in atTop, LengthBad q < η/4 := by
    filter_upwards [hlen₁] with q hq
    exact (Nat.mul_one q) ▸ hq
  obtain ⟨S, hL'⟩ : k₁ ∣ L := ((dvd_mul_right k₁ k₂).trans hLk)
  let j (n : ℕ) := S*(n*k+1)
  have hS : 0 < S := by
    by_contra! hS
    have hz : S = 0 := by omega
    exact hL.ne' (by simp [hL', hz])
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop_mono _ (returnCount_mul_add_tendsto k 1 hk)
    intro n
    change n*k+1 ≤ S*(n*k+1)
    have hS₁ : (1 : ℕ) ≤ S := Nat.succ_le_iff.mpr hS
    calc
      n*k+1 = 1*(n*k+1) := (Nat.one_mul _).symm
      _ ≤ S*(n*k+1) := Nat.mul_le_mul_right _ hS₁
  filter_upwards [hup _ hη4, hN.eventually hlen, hj.eventually (hVbound _ hη4)]
    with n hu hl hv'
  have he : j n * k₁ = N n := by
    dsimp only [j, N]
    rw [hL']
    ac_rfl
  let Lower (q : ℕ) := tupleProbability μ q (fun Y =>
    (r-ε/8)*(q : ℝ) ≤ groupedReturnClusterEnergy M mode best.val.1 C.val (List.ofFn Y))
  have hb₀ : 1 - V / (j n : ℝ) ≤ Lower (j n * k₁) := (hdev (j n) hv'.1).2
  have hb' : 1 - V / (j n : ℝ) ≤ Lower (N n) := he ▸ hb₀
  have hJ : M.CompleteComponent best.val.1 := (Finset.mem_filter.mp best.property).2.1
  let U (Y : Fin (N n) → Ω) := A (N n) Y > (r+ε) * (N n : ℝ)
  let D (Y : Fin (N n) → Ω) := A (N n) Y < (r-ε) * (N n : ℝ)
  let G (Y : Fin (N n) → Ω) :=
    ε * (N n : ℝ) ≤ |(∑ i, returnMacroLength (Y i)) - (N n : ℝ)*μ.meanLength|
  have hd : tupleProbability μ (N n) D < η/4 := by
    let P (Y : Fin (N n) → Ω) :=
      (r-ε/8)*(N n : ℝ) ≤ groupedReturnClusterEnergy M mode best.val.1 C.val (List.ofFn Y)
    have hmono : tupleProbability μ (N n) D ≤ tupleProbability μ (N n) (fun Y => ¬P Y) := by
      apply tupleProbability_mono μ hℓ
      intro Y hD hP
      have hle := returnClusterEnergy_le_energy M mode hJ hv C ((List.ofFn Y).map List.ofFn).flatten
      rw [returnMacroConcat_eq] at hle
      change groupedReturnClusterEnergy M mode best.val.1 C.val (List.ofFn Y) ≤ A (N n) Y at hle
      have horder : (r-ε)*(N n : ℝ) ≤ (r-ε/8)*(N n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε]) (Nat.cast_nonneg _)
      exact (not_lt_of_ge (horder.trans (hP.trans hle))) hD
    rw [tupleProbability_complement μ hℓ] at hmono
    change 1 - V / (j n : ℝ) ≤ tupleProbability μ (N n) P at hb'
    linarith only [hmono, hb', hv'.2]
  let Bad (Y : Fin (N n) → Ω) := U Y ∨ D Y ∨ G Y
  have hbad' : tupleProbability μ (N n) Bad < η := by
    have h₁ := tupleProbability_union2_le μ hℓ (N n) U (fun Y => D Y ∨ G Y)
    have h₂ := tupleProbability_union2_le μ hℓ (N n) D G
    change tupleProbability μ (N n) Bad ≤ _ at h₁
    change tupleProbability μ (N n) U < η/4 at hu
    change tupleProbability μ (N n) G < η/4 at hl
    linarith only [h₁,h₂,hu,hd,hl,hη]
  obtain ⟨T,hT,hmass⟩ := exists_tupleFamily_of_lt_probability μ hℓ (N n) (fun Y => ¬Bad Y)
    (1-η) (by rw [tupleProbability_complement μ hℓ]; linarith only [hbad'])
  refine ⟨T, hmass, fun Y hy => ?_⟩
  have hn := not_or.mp (hT Y hy)
  have hh := not_or.mp hn.2
  constructor
  · rw [returnMacroConcat_length]
    exact (lt_of_not_ge hh.2).le
  · apply abs_le.mpr
    constructor
    · have h : (r - ε) * (N n : ℝ) ≤ A (N n) Y := le_of_not_gt hh.1
      change -(ε * (N n : ℝ)) ≤ A (N n) Y - (N n : ℝ) * r
      nlinarith only [h]
    · have h : A (N n) Y ≤ (r + ε) * (N n : ℝ) := le_of_not_gt hn.1
      change A (N n) Y - (N n : ℝ) * r ≤ ε * (N n : ℝ)
      nlinarith only [h]


end Agafonov.Algthermo.Energy
