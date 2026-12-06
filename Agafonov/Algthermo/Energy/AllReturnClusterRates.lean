module
public import Agafonov.Algthermo.Energy.ReturnClusterConcentration
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Simultaneous rates of all return classes

This gives the simultaneous finite-horizon version of Lemma Rates(a).

One limiting mean is selected for every complete-component return orbit.
Taking a product of the finitely many comparison widths gives simultaneous
bounds at the same lengths. The upper bound ranges over every possible
starting cluster, and the lower bound uses a center of a maximizing orbit.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The orbit observable of an actual return class, read on a macro word. -/
def returnClassGroupedOrbitEnergy {b d p : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) {v : List (Fin b)}
    (c : ↥(returnClasses M v)) (X : List (Fin p → ReturnLetter v)) : ℝ :=
  M.orbitEnergy mode c.val.1 c.val.2
    (((X.map List.ofFn).flatten).map Subtype.val).flatten

private theorem returnClass_component_center {b d : ℕ} (M : WeightedEdges b d)
    {v : List (Fin b)} (c : ↥(returnClasses M v)) :
    M.CompleteComponent c.val.1 ∧
      ∃ C : ↥(M.columnClusters c.val.1 v), c.val.2 = M.returnOrbit c.val.1 v C.val := by
  have hc := (Finset.mem_filter.mp c.property).2
  obtain ⟨C, hC, hO⟩ := hc.2
  exact ⟨hc.1, ⟨⟨C, hC⟩, hO⟩⟩

private theorem tupleProbability_bound_on_common_multiples {I Ω : Type*} [Fintype I]
    {ℓ : Ω → ℝ} (μ : PlantingLaw Ω ℓ) (P : (N : ℕ) → I → (Fin N → Ω) → Prop)
    (k : I → ℕ) (V : I → ℝ) (hk : ∀ i, 0 < k i) (hV : ∀ i, 0 ≤ V i)
    (h : ∀ i (n : ℕ), 0 < n → tupleProbability μ (n * k i) (P (n * k i) i) ≤ V i / (n : ℝ)) :
    let K := ∏ i, k i
    0 < K ∧ ∀ i (n : ℕ), 0 < n →
      tupleProbability μ (n * K) (P (n * K) i) ≤ V i / (n : ℝ) := by
  classical
  let K := ∏ i, k i
  have hK : 0 < K := Finset.prod_pos fun i _ => hk i
  refine ⟨hK, ?_⟩
  intro i n hn
  obtain ⟨s, hs⟩ : k i ∣ K := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
  have hs0 : 0 < s := by
    by_contra hzero
    have hz : s = 0 := Nat.eq_zero_of_not_pos hzero
    rw [hz, Nat.mul_zero] at hs
    exact hK.ne' hs
  have he : (n * s) * k i = n * K := by rw [hs]; ac_rfl
  have hh := h i (n * s) (Nat.mul_pos hn hs0)
  have hh' : tupleProbability μ (n * K) (P (n * K) i) ≤ V i / ((n * s : ℕ) : ℝ) := he ▸ hh
  exact hh'.trans (div_le_div_of_nonneg_left (hV i) (Nat.cast_pos.mpr hn)
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n hs0)))

/-- Select all orbit rates at once. For each tolerance a common positive
width gives a simultaneous upper tail bound for all complete-component
clusters, and a lower energy event from the center of a maximizing class. -/
theorem allReturnClusterRates {b d p : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    (hb : 0 < b) (hM : M.Complete) {v : List (Fin b)} (hv : M.ReturnMarker v) (hp : 0 < p)
    (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (hfull : ∀ x, 0 < μ.mass x) (h₂ : Summable (fun x => μ.mass x * (returnMacroLength x)^2)) :
    ∃ (θ : ↥(returnClasses M v) → ℝ) (best : ↥(returnClasses M v))
      (C : ↥(M.columnClusters best.val.1 v)),
      best.val.2 = M.returnOrbit best.val.1 v C.val ∧
      (∀ c, θ c ≤ θ best) ∧
      (∀ c, Tendsto (fun n : ℕ => plantingWeightedExpect (List.replicate n μ)
        (returnClassGroupedOrbitEnergy M mode c) / n) atTop (𝓝 (θ c))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (V : ℝ), 0 < k ∧ 0 ≤ V ∧
        ∀ n : ℕ, 0 < n →
          tupleProbability μ (n * k) (fun Y =>
            ∃ J : Finset (Fin d), M.CompleteComponent J ∧
              ∃ D ∈ M.columnClusters J v,
                (θ best + ε) * ((n * k : ℕ) : ℝ) ≤
                  groupedReturnClusterEnergy M mode J D (List.ofFn Y)) ≤ V / (n : ℝ) ∧
          1 - V / (n : ℝ) ≤
            tupleProbability μ (n * k) (fun Y =>
              (θ best - ε) * ((n * k : ℕ) : ℝ) ≤
                groupedReturnClusterEnergy M mode best.val.1 C.val (List.ofFn Y)) := by
  classical
  let I := ↥(returnClasses M v)
  let Ω := Fin p → ReturnLetter v
  obtain ⟨c₀, hc₀⟩ := returnClasses_nonempty M hb hM v
  let : Nonempty I := ⟨⟨c₀, hc₀⟩⟩
  have hcomponent (c : I) := (returnClass_component_center M c).1
  have hcent (c : I) : ∃ C : ↥(M.columnClusters c.val.1 v),
      c.val.2 = M.returnOrbit c.val.1 v C.val :=
    (returnClass_component_center M c).2
  choose center hcenter using hcent
  have hrates (c : I) :
      ∃ θ : ℝ,
        Tendsto (fun n : ℕ => plantingWeightedExpect (List.replicate n μ)
          (returnClassGroupedOrbitEnergy M mode c) / n) atTop (𝓝 θ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (V : ℝ), 0 < k ∧ 0 ≤ V ∧
          ∀ n : ℕ, 0 < n →
            tupleProbability μ (n * k) (fun Y => ∃ D : ↥c.val.2,
              ε * ((n * k : ℕ) : ℝ) ≤
                |groupedReturnClusterEnergy M mode c.val.1 D.val (List.ofFn Y) -
                  θ * ((n * k : ℕ) : ℝ)|) ≤ V / (n : ℝ) := by
    obtain ⟨θ, hθ, hc⟩ := groupedReturnCluster_concentration M mode hM
      (hcomponent c) hv (center c) hp μ hfull h₂
    refine ⟨θ, ?_, ?_⟩
    · have he : returnClassGroupedOrbitEnergy (p := p) M mode c =
          groupedReturnOrbitEnergy M mode c.val.1 (center c) := by
        funext X
        unfold returnClassGroupedOrbitEnergy groupedReturnOrbitEnergy
        rw [hcenter c]
      rw [he]
      exact hθ
    · intro ε hε
      let P (O : Finset (Finset (Fin d))) := ∃ (k : ℕ) (V : ℝ), 0 < k ∧ 0 ≤ V ∧
        ∀ n : ℕ, 0 < n →
          tupleProbability μ (n * k) (fun Y => ∃ D : ↥O,
            ε * ((n * k : ℕ) : ℝ) ≤
              |groupedReturnClusterEnergy M mode c.val.1 D.val (List.ofFn Y) -
                θ * ((n * k : ℕ) : ℝ)|) ≤ V / (n : ℝ)
      have hP : P (M.returnOrbit c.val.1 v (center c).val) := hc ε hε
      exact (hcenter c).symm ▸ hP
  choose θ hθ hconc using hrates
  obtain ⟨best, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I) θ Finset.univ_nonempty
  let C := center best
  have hbest (c : I) : θ c ≤ θ best := hmax c (Finset.mem_univ c)
  refine ⟨θ, best, C, hcenter best, hbest, hθ, ?_⟩
  intro ε hε
  choose widths costs hw hcost hbound using fun c : I => hconc c ε hε
  let Q (N : ℕ) (c : I) (Y : Fin N → Ω) :=
    ∃ D : ↥c.val.2, ε * (N : ℝ) ≤
      |groupedReturnClusterEnergy M mode c.val.1 D.val (List.ofFn Y) - θ c * (N : ℝ)|
  let k := ∏ c, widths c
  obtain ⟨hk, hQ⟩ := tupleProbability_bound_on_common_multiples μ Q widths costs hw hcost hbound
  let V := ∑ c, costs c
  have hV : 0 ≤ V := Finset.sum_nonneg fun c _ => hcost c
  have hℓ (x : Ω) : 0 ≤ returnMacroLength x := Nat.cast_nonneg _
  refine ⟨k, V, hk, hV, ?_⟩
  intro n hn
  have hUnion : tupleProbability μ (n * k) (fun Y => ∃ c : I, Q (n * k) c Y) ≤ V / (n : ℝ) := by
    calc
      _ ≤ ∑ c : I, tupleProbability μ (n * k) (Q (n * k) c) := by
        simpa only [Finset.mem_univ, true_and] using
          tupleProbability_union_le μ hℓ (n * k) (Finset.univ : Finset I) (Q (n * k))
      _ ≤ ∑ c : I, costs c / (n : ℝ) := Finset.sum_le_sum (fun c _ => hQ c n hn)
      _ = _ := by rw [← Finset.sum_div]
  constructor
  · apply le_trans _ hUnion
    apply tupleProbability_mono μ hℓ (n * k)
    intro Y hY
    obtain ⟨J, hJ, D, hD, hup⟩ := hY
    let D' : ↥(M.columnClusters J v) := ⟨D, hD⟩
    let c : I := ⟨(J, M.returnOrbit J v D), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hJ, D, hD, rfl⟩⟩
    let d' : ↥c.val.2 := ⟨D, returnOrbit_self_mem M hJ hv D'⟩
    refine ⟨c, d', ?_⟩
    have hrate := mul_le_mul_of_nonneg_right (hbest c) (Nat.cast_nonneg (n * k) : (0 : ℝ) ≤ ↑(n * k))
    have hh : ε * ((n * k : ℕ) : ℝ) ≤
        groupedReturnClusterEnergy M mode J D (List.ofFn Y) - θ c * ((n * k : ℕ) : ℝ) := by
      rw [add_mul] at hup
      linarith only [hup, hrate]
    exact hh.trans (le_abs_self _)
  · let Good (Y : Fin (n * k) → Ω) :=
      (θ best - ε) * ((n * k : ℕ) : ℝ) ≤
        groupedReturnClusterEnergy M mode best.val.1 C.val (List.ofFn Y)
    have hbad : tupleProbability μ (n * k) (fun Y => ¬ Good Y) ≤ V / (n : ℝ) := by
      apply le_trans _ hUnion
      apply tupleProbability_mono μ hℓ (n * k)
      intro Y hY
      have hc : C.val ∈ best.val.2 := by
        rw [hcenter best]
        exact returnOrbit_self_mem M (hcomponent best) hv C
      refine ⟨best, ⟨C.val, hc⟩, ?_⟩
      have hlow := (lt_of_not_ge hY).le
      have hh : ε * ((n * k : ℕ) : ℝ) ≤
          -(groupedReturnClusterEnergy M mode best.val.1 C.val (List.ofFn Y) -
            θ best * ((n * k : ℕ) : ℝ)) := by
        rw [sub_mul] at hlow
        linarith only [hlow]
      exact hh.trans (neg_le_abs _)
    rw [tupleProbability_complement μ hℓ (n * k) Good] at hbad
    change 1 - V / (n : ℝ) ≤ tupleProbability μ (n * k) Good
    linarith only [hbad]

end
end Agafonov.Algthermo.Energy
