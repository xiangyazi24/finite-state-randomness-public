module
public import Agafonov.Algthermo.Heads.FlagBlockGrid
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# Accumulating negligible exceptional lengths

In the flag-and-copy proof of *Selection-based multi-head
Kamae–Weiss* (§3.7.2), phase budgets are uniform over partial
intervals. A vanishing phase coefficient and a polynomial
per-phase error give a negligible total physical length.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- An interval of grid indices has total block length equal to
the physical distance between its two boundaries. -/
theorem flagGrid_interval_length (s m : ℕ) :
    (∑ b ∈ Finset.range m, (flagBlockLength (flagBlockStart (s+b)) : ℝ)) =
      (flagBlockStart (s+m) : ℝ)-flagBlockStart s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,show s+(m+1)=s+m+1 by omega,flagBlockStart,Nat.cast_add]
    ring

/-- A fixed polynomial in the dyadic phase number is sublinear
in the physical cutoff. -/
theorem phase_poly_tendsto (p : ℕ) :
    Tendsto (fun n : ℕ => ((copyPhase n+1 : ℕ) : ℝ)^p/(n : ℝ)) atTop (𝓝 0) := by
  have hs : Summable (fun j : ℕ => (j : ℝ)^p*((1/2 : ℝ)^j)) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by norm_num [Real.norm_eq_abs])
  have hbase : Tendsto (fun j : ℕ => (j : ℝ)^p/(2 : ℝ)^j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, one_div, one_mul] using hs.tendsto_atTop_zero
  have hsub := hbase.comp ((tendsto_add_atTop_nat 1).comp copyPhase_tendsto)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun _ => ha.trans_le (by positivity))
  · intro a ha
    filter_upwards [(tendsto_order.1 hsub).2 (a/4) (by positivity),
      eventually_ge_atTop (1 : ℕ)] with n hn hpos
    let j := copyPhase n+1
    change (j : ℝ)^p/(2 : ℝ)^j < a/4 at hn
    have hpow_nat : (2 : ℕ)^j ≤ 4*n := by
      have H := (copyPhase_bounds n).1
      change (2 : ℕ)^(copyPhase n+1) ≤ 4*n
      rw [pow_succ]
      omega
    have hpow : (2 : ℝ)^j ≤ 4*(n : ℝ) := by exact_mod_cast hpow_nat
    apply (div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))).2
    exact ((div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^j)).1 hn).trans_le
      (calc
        _ ≤ (a/4)*(4*(n : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring)

private theorem phaseFiber_interval (φ : ℕ → ℕ) (hφ : Monotone φ) (n j : ℕ)
    (hj : j ∈ (Finset.range n).image φ) :
    ∃ s m, s+m ≤ n ∧
      (Finset.range n).filter (fun t => φ t = j) = (Finset.range m).image (s+·) := by
  let S := (Finset.range n).filter (fun t => φ t = j)
  obtain ⟨b,hb,hbj⟩ := Finset.mem_image.mp hj
  have hS : S.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,hbj⟩⟩
  let a := S.min' hS
  let c := S.max' hS
  have ha := Finset.mem_filter.mp (S.min'_mem hS)
  have hc := Finset.mem_filter.mp (S.max'_mem hS)
  have hac := S.min'_le c (S.max'_mem hS)
  have hcn := Finset.mem_range.mp hc.1
  refine ⟨a,c+1-a,by omega,?_⟩
  ext u
  constructor
  · intro hu
    have hlo := S.min'_le u hu
    have hhi := S.le_max' u hu
    exact Finset.mem_image.mpr ⟨u-a,Finset.mem_range.mpr (by omega),Nat.add_sub_of_le hlo⟩
  · intro hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have hv' := Finset.mem_range.mp hv
    have h₁ : j ≤ φ (a+v) := ha.2 ▸ hφ (by omega)
    have h₂ : φ (a+v) ≤ j := hc.2 ▸ hφ (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_antisymm h₂ h₁⟩

/-- For a nonnegative charge on blocks, eventual phase-interval
budgets give a sublinear accumulated charge. -/
theorem flagGrid_sublinear_charge (φ : ℕ → ℕ) (hφ : Monotone φ)
    (hφt : Tendsto φ atTop atTop)
    (hφlog : ∀ i, φ i ≤ copyPhase (flagBlockStart i))
    (fee : ℕ → ℝ) (hfee₀ : ∀ i, 0 ≤ fee i) (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbudget : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ s m,
      (∀ b < m, φ (s+b) = j) →
      (∑ b ∈ Finset.range m, fee (s+b)) ≤
        ε*((flagBlockStart (s+m) : ℝ)-flagBlockStart s)+C*((j : ℝ)+1)^p) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, fee i) /
        (flagBlockStart n : ℝ)) atTop (𝓝 0) := by
  let len (i : ℕ) := (flagBlockLength (flagBlockStart i) : ℝ)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (div_nonneg
      (Finset.sum_nonneg (fun i _ => hfee₀ i)) (Nat.cast_nonneg _)))
  · intro a ha
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (hbudget (a/3) (by positivity))
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_atTop.mp hφt) J)
    let early := ∑ i ∈ Finset.range T, fee i
    have ht₀ : Tendsto (fun n : ℕ => early/(flagBlockStart n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp flagBlockStart_strictMono.tendsto_atTop)
    have hsmall := ((phase_poly_tendsto (p+1)).comp
      flagBlockStart_strictMono.tendsto_atTop).const_mul C
    rw [mul_zero] at hsmall
    filter_upwards [(tendsto_order.1 ht₀).2 (a/3) (by positivity),
      (tendsto_order.1 hsmall).2 (a/3) (by positivity),
      eventually_ge_atTop (1 : ℕ)] with n hn₀ hn₁ hn
    let P := (Finset.range n).image φ
    let U (j : ℕ) := (Finset.range n).filter (fun i => φ i = j)
    have hmap : ((Finset.range n : Finset ℕ) : Set ℕ).MapsTo φ P :=
      fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩
    have hsum (f : ℕ → ℝ) : (∑ j ∈ P, ∑ i ∈ U j, f i) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_fiberwise_of_maps_to hmap f
    have hphase (j : ℕ) (hj : j ∈ P) :
        (∑ i ∈ U j, fee i) ≤
          (∑ i ∈ U j, if φ i < J then fee i else 0) +
            (a/3)*(∑ i ∈ U j, len i)+C*((j : ℝ)+1)^p := by
      by_cases hjJ : J ≤ j
      · obtain ⟨s,m,_,he⟩ := phaseFiber_interval φ hφ n j hj
        have hE (b : ℕ) (hb : b < m) : s+b ∈ U j := by
          change s+b ∈ (Finset.range n).filter (fun t => φ t = j)
          rw [he]
          exact Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr hb,rfl⟩
        have hcongr (f : ℕ → ℝ) : (∑ i ∈ U j, f i) = ∑ b ∈ Finset.range m, f (s+b) := by
          change (∑ i ∈ (Finset.range n).filter (fun t => φ t = j),f i) = _
          rw [he,Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
        have H := hJ j hjJ s m (fun b hb => (Finset.mem_filter.mp (hE b hb)).2)
        change (∑ b ∈ Finset.range m, fee (s+b)) ≤ _ at H
        rw [← flagGrid_interval_length s m] at H
        change _ ≤ (a/3)*(∑ b ∈ Finset.range m, len (s+b))+C*((j : ℝ)+1)^p at H
        rw [← hcongr fee,← hcongr len] at H
        exact H.trans (by
          have h₀ : 0 ≤ ∑ i ∈ U j, if φ i < J then fee i else 0 := by
            apply Finset.sum_nonneg
            intro i _
            split
            · exact hfee₀ i
            · exact le_rfl
          linarith)
      · have H : (∑ i ∈ U j, fee i) ≤ ∑ i ∈ U j, if φ i < J then fee i else 0 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [ite_eq_left ((Finset.mem_filter.mp hi).2 ▸ (lt_of_not_ge hjJ))]
        exact H.trans (by
          have h₁ : 0 ≤ (a/3)*(∑ i ∈ U j, len i) := by positivity
          have h₂ : 0 ≤ C*((j : ℝ)+1)^p := by positivity
          linarith)
    have hcharges := Finset.sum_le_sum hphase
    rw [hsum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hsum,hsum] at hcharges
    have hearly : (∑ i ∈ Finset.range n, if φ i < J then fee i else 0) ≤ early := by
      rw [← Finset.sum_filter]
      have hsub : (Finset.range n).filter (fun i => φ i < J) ⊆ Finset.range T := by
        intro i hi
        exact Finset.mem_range.mpr (lt_of_not_ge (fun h => ((Finset.mem_filter.mp hi).2).not_ge (hT i h)))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hfee₀ i)
    have htotal : (∑ i ∈ Finset.range n, len i) ≤ flagBlockStart n := by
      rw [show (∑ i ∈ Finset.range n, len i) = (flagBlockStart n : ℝ)-2 from
        by simpa [len,flagBlockStart] using flagGrid_interval_length 0 n]
      linarith
    have hpoly : (∑ j ∈ P, C*((j : ℝ)+1)^p) ≤
        C*((copyPhase (flagBlockStart n)+1 : ℕ) : ℝ)^(p+1) := by
      let b := copyPhase (flagBlockStart n)+1
      have hP : P ⊆ Finset.range b := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        have hh := (hφlog i).trans (copyPhase_mono
          (flagBlockStart_strictMono.monotone (Finset.mem_range.mp hi).le))
        exact Finset.mem_range.mpr (by dsimp [b]; omega)
      calc
        _ ≤ ∑ j ∈ Finset.range b, C*((j : ℝ)+1)^p :=
          Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity)
        _ ≤ ∑ _j ∈ Finset.range b, C*(b : ℝ)^p := by
          apply Finset.sum_le_sum
          intro j hj
          have h := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          gcongr
          exact_mod_cast h
        _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ]; ring
    have hpos : 0 < (flagBlockStart n : ℝ) := Nat.cast_pos.mpr (hn.trans (flagBlockStart_strictMono.id_le n))
    have hn₀' := (div_lt_iff₀ hpos).mp hn₀
    change (∑ i ∈ Finset.range n, fee i)/(flagBlockStart n : ℝ) < a
    apply (div_lt_iff₀ hpos).2
    have hchargeTotal := mul_le_mul_of_nonneg_left htotal (show 0 ≤ a/3 by positivity)
    have htail : C*((copyPhase (flagBlockStart n)+1 : ℕ) : ℝ)^(p+1) <
        (a/3)*(flagBlockStart n : ℝ) := by
      apply (div_lt_iff₀ hpos).mp
      simpa only [Function.comp_apply,mul_div_assoc] using hn₁
    linarith only [hcharges,hearly,hn₀',hpoly,htail,hchargeTotal]

/-- An eventual interval budget of `ε` times physical length plus
a fixed polynomial phase error gives a sublinear exception total. -/
theorem flagGrid_sublinear_of_phase_budget (φ : ℕ → ℕ) (hφ : Monotone φ)
    (hφt : Tendsto φ atTop atTop)
    (hφlog : ∀ i, φ i ≤ copyPhase (flagBlockStart i))
    (bad : ℕ → Prop) (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbudget : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ s m,
      (∀ b < m, φ (s+b) = j) →
      (∑ b ∈ Finset.range m, if bad (s+b) then (flagBlockLength (flagBlockStart (s+b)) : ℝ) else 0) ≤
        ε*((flagBlockStart (s+m) : ℝ)-flagBlockStart s)+C*((j : ℝ)+1)^p) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, if bad i then (flagBlockLength (flagBlockStart i) : ℝ) else 0) /
        (flagBlockStart n : ℝ)) atTop (𝓝 0) :=
  flagGrid_sublinear_charge φ hφ hφt hφlog
    (fun i => if bad i then (flagBlockLength (flagBlockStart i) : ℝ) else 0)
    (fun _ => by split <;> positivity) p C hC hbudget

end
end Agafonov.Algthermo.Heads
