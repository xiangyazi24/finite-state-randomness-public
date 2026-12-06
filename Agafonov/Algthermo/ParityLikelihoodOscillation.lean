module
public import Agafonov.Algthermo.ParityLikelihoodDiscrimination
public import Agafonov.Algthermo.ParityLikelihoodSplice
@[expose] public section

/-!
# Alternating phase odds on one generic tape

A joining bit chooses the phase, then a sufficiently long generic
template segment forces odds close to zero or arbitrarily large.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

noncomputable section

theorem parityLikelihood_state_append
    (i : Fin 2) (u v : ParityLikelihoodWord) :
    parityState i (u ++ v) = parityState (parityState i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons a u ih =>
      simp only [List.cons_append, parityState, ih]

theorem parityLikelihood_choose_phase
    (u : ParityLikelihoodWord) (i : Fin 2) :
    ∃ d : ParityLikelihoodWord, d.length ≤ 1 ∧
      parityState 0 (u ++ d) = i := by
  by_cases h : parityState 0 u = i
  · exact ⟨[], by simp, by simpa only [List.append_nil] using h⟩
  · refine ⟨[1], by simp, ?_⟩
    rw [parityLikelihood_state_append]
    generalize ha : parityState 0 u = a at h ⊢
    fin_cases a <;> fin_cases i <;> simp_all [parityState]

private theorem parityLikelihood_osc_odds_append
    (p q : ℝ) (u v : ParityLikelihoodWord) :
    parityLikelihoodOdds p q (u ++ v) =
      parityLikelihoodOdds p q u *
        (if parityState 0 u = 0 then parityLikelihoodOdds p q v
         else (parityLikelihoodOdds p q v)⁻¹) := by
  simpa only [parityLikelihoodOdds, inv_div] using parity_odds_append p q u v

-- parity_odds_append exchanges continuation odds when the
-- current phase is one. In that case take the reciprocal
-- of the positive template odds tending to zero.
theorem parityLikelihood_extension
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (y : ParityLikelihoodTape)
    (hy : Tendsto (fun n => parityLikelihoodOdds p q (prefixList y n))
      atTop (𝓝 0))
    (u : ParityLikelihoodWord) (large : Bool) (r : ℕ) :
    ∃ (d : ParityLikelihoodWord) (m : ℕ),
      d.length ≤ 1 ∧ r+1 ≤ m ∧
      (if large then
        (r : ℝ)+1 ≤ parityLikelihoodOdds p q (u ++ d ++ prefixList y m)
      else
        parityLikelihoodOdds p q (u ++ d ++ prefixList y m) ≤ 1/((r : ℝ)+1)) := by
  let R : ℝ := (r : ℝ)+1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  cases large with
  | false =>
      obtain ⟨d,hd,hphase⟩ := parityLikelihood_choose_phase u 0
      let A := parityLikelihoodOdds p q (u ++ d)
      have hA : 0 < A := parityLikelihood_odds_pos p q hp hq (u ++ d)
      have hε : 0 < (1/R)/A := div_pos (div_pos zero_lt_one hR) hA
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hy).2 _ hε)
      let m := max N (r+1)
      have hsmall : parityLikelihoodOdds p q (prefixList y m) < (1/R)/A :=
        hN m (le_max_left _ _)
      refine ⟨d,m,hd,le_max_right _ _,?_⟩
      change parityLikelihoodOdds p q ((u ++ d) ++ prefixList y m) ≤ 1/R
      rw [parityLikelihood_osc_odds_append p q (u ++ d) (prefixList y m),
        hphase, ite_eq_left rfl]
      change A * parityLikelihoodOdds p q (prefixList y m) ≤ 1/R
      have hh := (lt_div_iff₀ hA).mp hsmall
      exact (mul_comm A _).le.trans hh.le
  | true =>
      obtain ⟨d,hd,hphase⟩ := parityLikelihood_choose_phase u 1
      let A := parityLikelihoodOdds p q (u ++ d)
      have hA : 0 < A := parityLikelihood_odds_pos p q hp hq (u ++ d)
      have hε : 0 < A/R := div_pos hA hR
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hy).2 _ hε)
      let m := max N (r+1)
      have hsmall : parityLikelihoodOdds p q (prefixList y m) < A/R :=
        hN m (le_max_left _ _)
      have hpos := parityLikelihood_odds_pos p q hp hq (prefixList y m)
      refine ⟨d,m,hd,le_max_right _ _,?_⟩
      change R ≤ parityLikelihoodOdds p q ((u ++ d) ++ prefixList y m)
      rw [parityLikelihood_osc_odds_append p q (u ++ d) (prefixList y m),
        hphase, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      change R ≤ A * (parityLikelihoodOdds p q (prefixList y m))⁻¹
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hpos).mpr
      have hh := (lt_div_iff₀ hR).mp hsmall
      exact (mul_comm R _).le.trans hh.le

-- Recursively apply the extension leaf. Choose the bit before
-- choosing the length of each template segment.
theorem parityLikelihood_alternating_stages
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (y : ParityLikelihoodTape)
    (hy : Tendsto (fun n => parityLikelihoodOdds p q (prefixList y n))
      atTop (𝓝 0)) :
    ∃ (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ),
      ParityLikelihoodSplice y U d L ∧
      ∀ j : ℕ,
        if j % 2 = 0 then
          (j : ℝ)+1 ≤ parityLikelihoodOdds p q (U (j+1))
        else
          parityLikelihoodOdds p q (U (j+1)) ≤ 1/((j : ℝ)+1) := by
  classical
  have hext (w : ParityLikelihoodWord) (j : ℕ) :
      ∃ (e : ParityLikelihoodWord) (m : ℕ),
        e.length ≤ 1 ∧ j+1 ≤ m ∧
        (if j % 2 = 0 then
          (j : ℝ)+1 ≤ parityLikelihoodOdds p q (w ++ e ++ prefixList y m)
        else
          parityLikelihoodOdds p q (w ++ e ++ prefixList y m) ≤
            1/((j : ℝ)+1)) := by
    by_cases hj : j % 2 = 0
    · simpa [hj] using parityLikelihood_extension p q hp hq y hy w true j
    · simpa [hj] using parityLikelihood_extension p q hp hq y hy w false j
  choose D M hD hM hscore using hext
  let U : ℕ → ParityLikelihoodWord :=
    Nat.rec [] (fun j w => w ++ D w j ++ prefixList y (M w j))
  let d (j : ℕ) : ParityLikelihoodWord := D (U j) j
  let L (j : ℕ) : ℕ := M (U j) j
  have hstep (j : ℕ) : U (j+1) = U j ++ d j ++ prefixList y (L j) := rfl
  refine ⟨U,d,L,?_,?_⟩
  · exact ⟨rfl, fun j => ⟨hD (U j) j,hM (U j) j,hstep j⟩⟩
  · intro j
    rw [hstep j]
    exact hscore (U j) j

-- Use lengths of U(2*n+1) and U(2*n+2) as cofinal subsequences.
theorem parityLikelihood_endpoint_odds
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (x : ParityLikelihoodTape) (U : ℕ → ParityLikelihoodWord)
    (hx : ∀ j, prefixList x (U j).length = U j)
    (hmono : StrictMono (fun j => (U j).length))
    (hodd : ∀ j : ℕ,
      if j % 2 = 0 then
        (j : ℝ)+1 ≤ parityLikelihoodOdds p q (U (j+1))
      else
        parityLikelihoodOdds p q (U (j+1)) ≤ 1/((j : ℝ)+1)) :
    ∃ u v : ℕ → ℕ,
      Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
      Tendsto (fun n => parityLikelihoodOdds p q (prefixList x (u n)))
        atTop atTop ∧
      Tendsto (fun n => parityLikelihoodOdds p q (prefixList x (v n)))
        atTop (𝓝 0) := by
  let u (n : ℕ) := (U (2*n+1)).length
  let v (n : ℕ) := (U ((2*n+1)+1)).length
  have hlen (j : ℕ) : j ≤ (U j).length := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        have hs : (U j).length < (U (j+1)).length :=
          hmono (Nat.lt_succ_self j)
        omega
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b,?_⟩
    intro n hn
    change b ≤ (U (2*n+1)).length
    have h := hlen (2*n+1)
    omega
  have hv : Tendsto v atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b,?_⟩
    intro n hn
    change b ≤ (U ((2*n+1)+1)).length
    have h := hlen ((2*n+1)+1)
    omega
  have hlarge (n : ℕ) :
      ((2*n : ℕ) : ℝ)+1 ≤ parityLikelihoodOdds p q (prefixList x (u n)) := by
    change _ ≤ parityLikelihoodOdds p q (prefixList x (U (2*n+1)).length)
    rw [hx (2*n+1)]
    have hm : (2*n) % 2 = 0 := by omega
    simpa only [ite_eq_left hm] using hodd (2*n)
  have hsmall (n : ℕ) :
      parityLikelihoodOdds p q (prefixList x (v n)) ≤
        1/(((2*n+1 : ℕ) : ℝ)+1) := by
    change parityLikelihoodOdds p q (prefixList x (U ((2*n+1)+1)).length) ≤ _
    rw [hx ((2*n+1)+1)]
    have hm : (2*n+1) % 2 ≠ 0 := by omega
    simpa only [ite_eq_right hm] using hodd (2*n+1)
  refine ⟨u,v,hu,hv,?_,?_⟩
  · apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨N,hN⟩ := exists_nat_gt b
    refine ⟨N,?_⟩
    intro n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have H := hlarge n
    push_cast at H
    linarith
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n =>
        ha.trans (parityLikelihood_odds_pos p q hp hq (prefixList x (v n))))
    · intro a ha
      obtain ⟨N,hN⟩ := exists_nat_gt (1/a)
      apply eventually_atTop.mpr
      refine ⟨N,?_⟩
      intro n hn
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : (0 : ℝ) < ((2*n+1 : ℕ) : ℝ)+1 := by positivity
      have hb : 1/a < ((2*n+1 : ℕ) : ℝ)+1 := by
        push_cast
        linarith
      have hmul := (div_lt_iff₀ ha).mp hb
      have hrecip : 1/(((2*n+1 : ℕ) : ℝ)+1) < a :=
        (div_lt_iff₀ hden).mpr (by simpa only [mul_comm] using hmul)
      exact (hsmall n).trans_lt hrecip

theorem parityLikelihood_oscillating_generic
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (y : ParityLikelihoodTape) (hgeneric : CylinderGeneric μ y)
    (hy : Tendsto (fun n => parityLikelihoodOdds p q (prefixList y n))
      atTop (𝓝 0)) :
    ∃ (x : ParityLikelihoodTape) (u v : ℕ → ℕ),
      CylinderGeneric μ x ∧
      Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
      Tendsto (fun n => parityLikelihoodOdds p q (prefixList x (u n)))
        atTop atTop ∧
      Tendsto (fun n => parityLikelihoodOdds p q (prefixList x (v n)))
        atTop (𝓝 0) := by
  obtain ⟨U,d,L,hs,hodd⟩ := parityLikelihood_alternating_stages p q hp hq y hy
  have hmono := parityLikelihood_splice_lengths_strict y U d L hs
  have hnest (j : ℕ) : ∃ w : ParityLikelihoodWord, U (j+1) = U j ++ w := by
    refine ⟨d j ++ prefixList y (L j),?_⟩
    exact ((hs.2 j).2.2).trans (List.append_assoc _ _ _)
  obtain ⟨x,hx⟩ := parityLikelihood_nested_tape U hmono hnest
  obtain ⟨u,v,hu,hv,hlarge,hsmall⟩ :=
    parityLikelihood_endpoint_odds p q hp hq x U hx hmono hodd
  exact ⟨x,u,v,parityLikelihood_splice_generic μ x y hgeneric U d L hs hx,
    hu,hv,hlarge,hsmall⟩

end

end Agafonov.Algthermo
