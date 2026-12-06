module
public import Agafonov.Algthermo.Heads.BlockExceptionRates
public import Agafonov.Algthermo.Heads.SelectorCorridorGate
@[expose] public section

/-!
# Upper capital rates from uniform finite geometric stage budgets

For the input of *Selection-based multi-head Kamae–Weiss*
(§3.14.15), every complete noncontact block has a small logarithmic
increment. Exceptional blocks and a final incomplete block have
a deterministic unit-step upper bound. Geometric stage budgets
then give the upper logarithmic rate at every prefix.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology
open scoped Classical BigOperators

private theorem stageStepIterate (u : ℕ → ℝ) (C : ℝ) (hstep : ∀ n, u (n+1) ≤ u n+C)
    (a L : ℕ) : u (a+L) ≤ u a+C*(L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Nat.add_succ,Nat.cast_succ]
      linarith only [hstep (a+L),ih]

/-- The log gain at any cutoff of a fixed stage is bounded by its
complete good-block charges and the total exceptional block length. -/
theorem selectorStagePrefix_log_le (u : ℕ → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hstep : ∀ n, u (n+1) ≤ u n+C) (a stop L : ℕ) (hL : 0 < L)
    (bad : ℕ → Prop) (E : ℕ)
    (hbad : ((Finset.range ((stop-a)/L)).filter bad).card ≤ E)
    (hgood : ∀ i < (stop-a)/L, ¬ bad i → u (a+(i+1)*L) ≤ u (a+i*L)+D)
    (n : ℕ) (han : a ≤ n) (hns : n ≤ stop) :
    u n ≤ u a+D*((stop-a)/L : ℕ)+C*(L : ℝ)*(E+1) := by
  let k := (n-a)/L
  let m := (stop-a)/L
  let B (j : ℕ) := ((Finset.range j).filter bad).card
  have hkm : k ≤ m := Nat.div_le_div_right (Nat.sub_le_sub_right hns _)
  have hsum (j : ℕ) (hj : j ≤ m) : u (a+j*L) ≤ u a+D*(j : ℝ)+C*(L : ℝ)*(B j : ℝ) := by
    induction j with
    | zero => simp [B]
    | succ j ih =>
        have h := ih (Nat.le_of_succ_le hj)
        have hB : B (j+1) = B j + if bad j then 1 else 0 := by
          simp only [B,Finset.card_filter,Finset.sum_range_succ]
        rw [Nat.cast_succ,hB,Nat.cast_add]
        by_cases hb : bad j
        · have H := stageStepIterate u C hstep (a+j*L) L
          rw [show a+j*L+L = a+(j+1)*L by ring] at H
          rw [ite_eq_left hb,Nat.cast_one]
          nlinarith only [H,h,hD]
        · have H := hgood j (Nat.lt_of_succ_le hj) hb
          rw [ite_eq_right hb,Nat.cast_zero]
          linarith only [H,h]
  have hB : B k ≤ E := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hkm))).trans hbad
  have hdiv := Nat.mod_add_div (n-a) L
  have hmod := Nat.mod_lt (n-a) hL
  have hcut : a+k*L ≤ n := by
    dsimp [k]
    exact (Nat.add_le_add_left (Nat.div_mul_le_self (n-a) L) a).trans_eq (Nat.add_sub_of_le han)
  have hrem : n-(a+k*L) ≤ L := by
    change (n-a)%L+L*k = n-a at hdiv
    rw [Nat.mul_comm] at hdiv
    omega
  have hpartial := stageStepIterate u C hstep (a+k*L) (n-(a+k*L))
  rw [Nat.add_sub_of_le hcut] at hpartial
  have h₁ := hsum k hkm
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkm) hD
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) (mul_nonneg hC (Nat.cast_nonneg L))
  have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrem) hC
  linarith only [hpartial,h₁,h₂,h₃,h₄]

/-- If the budget at every cutoff of the current geometric stage
is at most a vanishing multiple of its entrance, the logarithmic
capital has upper rate zero over all physical cutoffs. -/
theorem selectorGeometric_logRate (u : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (hstage : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ n,
      corridorStageStart K j ≤ n → n ≤ corridorStageStart K (j+1) →
      u n ≤ u (corridorStageStart K j)+ε*(corridorStageStart K j : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, u n/(n : ℝ) < ε := by
  intro ε hε
  let A := corridorStageStart K
  let e := ε/4
  have he : 0 < e := by positivity
  have hA : StrictMono A := by
    intro i j hij
    exact pow_right_strictMono₀ (by omega : 1 < K) (by omega : i+1 < j+1)
  have hdouble (j : ℕ) : 2*A j ≤ A (j+1) := by
    unfold A corridorStageStart
    rw [show K^((j+1)+1) = K*K^(j+1) from pow_succ' _ _]
    exact Nat.mul_le_mul_right _ hK
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hstage e he)
  let D := max 0 (u (A J))
  have hD : 0 ≤ D := le_max_left _ _
  have hbound (j : ℕ) (hj : J ≤ j) : u (A j) ≤ D+e*(A j : ℝ) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => simp only [Nat.add_zero]; linarith [le_max_right 0 (u (A J)),mul_nonneg he.le (Nat.cast_nonneg (A J))]
    | succ d ih =>
        let j := J+d
        have H := hJ j (Nat.le_add_right _ _) (A (j+1)) (hA.monotone (Nat.le_succ _)) le_rfl
        have H' : 2*(A j : ℝ) ≤ A (j+1) := by exact_mod_cast hdouble j
        have hb := mul_le_mul_of_nonneg_left H' he.le
        have hi := ih (Nat.le_add_right _ _)
        change u (A (j+1)) ≤ u (A j)+e*(A j : ℝ) at H
        change u (A j) ≤ D+e*(A j : ℝ) at hi
        change u (A (j+1)) ≤ D+e*(A (j+1) : ℝ)
        linarith only [H,hi,hb]
  obtain ⟨N,hN⟩ := exists_nat_gt (D/e)
  filter_upwards [eventually_ge_atTop (max (A J) (max N 1))] with n hn
  have hnA : A J ≤ n := (le_max_left _ _).trans hn
  have hbase : A 0 ≤ n := (hA.monotone (Nat.zero_le J)).trans hnA
  have hex : ∃ j, n < A j := ⟨n+1,(Nat.lt_succ_self n).trans_le (hA.id_le _)⟩
  let j := Nat.find hex-1
  have hpos : 0 < Nat.find hex := by
    by_contra! H
    have heq : Nat.find hex = 0 := by omega
    have h := Nat.find_spec hex
    rw [heq] at h
    exact (not_lt_of_ge hbase) h
  have hj₀ : A j ≤ n := le_of_not_gt (Nat.find_min hex (by dsimp [j]; omega))
  have hj₁ : n ≤ A (j+1) := by
    have H := Nat.find_spec hex
    rw [show j+1 = Nat.find hex by dsimp [j]; omega]
    exact H.le
  have hj : J ≤ j := by
    by_contra! H
    exact (not_lt_of_ge ((hA.monotone (Nat.succ_le_of_lt H)).trans hnA)) (by
      have H' := Nat.find_spec hex
      rwa [show Nat.find hex = j+1 by dsimp [j]; omega] at H')
  have H := hJ j hj n hj₀ hj₁
  have h₀ := hbound j hj
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj₀) he.le
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast ((le_max_left N 1).trans ((le_max_right (A J) (max N 1)).trans hn))
  have hconst : D < e*(n : ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ he).mp (hN.trans_le hnN)
  have hnp : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from Nat.zero_lt_one.trans_le ((le_max_right N 1).trans ((le_max_right (A J) (max N 1)).trans hn)))
  apply (div_lt_iff₀ hnp).2
  have hεn : 0 < ε*(n : ℝ) := mul_pos hε hnp
  dsimp [e] at hconst h₁ h₀ H
  linarith only [H,h₀,h₁,hconst,hεn]

end Agafonov.Algthermo.Heads
