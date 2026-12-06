module
public import Agafonov.Algthermo.BlindFeedback
public import Mathlib.Topology.Algebra.Order.Field
@[expose] public section

/-!
# Prefix discrepancies and endpoint correlation across stages

The diagonal for the restricted blind separator (§2.5) controls
discrepancy uniformly inside each appended stage. Endpoint
correlation has an additive positive lower bound. The analytic
conclusions below combine these two kinds of stage estimates.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology

private theorem stage_contains {N : ℕ → ℕ} (hN : StrictMono N) {n : ℕ} (h : N 0 ≤ n) :
    ∃ s, N s ≤ n ∧ n < N (s+1) := by
  let P (s : ℕ) := n < N s
  have hex : ∃ s, P s := ⟨n+1,(Nat.lt_succ_self n).trans_le (hN.id_le _)⟩
  let k := Nat.find hex
  have hk : n < N k := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra! hsmall
    have he : k = 0 := by omega
    rw [he] at hk
    omega
  have hprev : N (k-1) ≤ n := le_of_not_gt (Nat.find_min hex (by omega : k-1 < k))
  exact ⟨k-1,hprev,by rwa [Nat.sub_add_cancel hkpos]⟩

/-- Uniform within-stage error, with stages no longer than a fixed
multiple of the entering prefix, gives vanishing normalized
discrepancy at all prefixes. -/
theorem blindStage_prefix_rate (u : ℕ → ℝ) (N : ℕ → ℕ) (hN : StrictMono N)
    (C : ℝ) (hC : 0 ≤ C)
    (hsize : ∀ᶠ s : ℕ in atTop, (N (s+1) : ℝ)-(N s : ℝ) ≤ C*(N s : ℝ))
    (hstage : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop, ∀ n, N s ≤ n → n ≤ N (s+1) →
      |u n-u (N s)| ≤ ε*((N (s+1) : ℝ)-(N s : ℝ))) :
    Tendsto (fun n : ℕ => u n/(n : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  let a := ε/(4*(C+1))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((hstage a ha).and hsize)
  let K := max J 1
  have hK : ∀ s ≥ K, ∀ n, N s ≤ n → n ≤ N (s+1) →
      |u n-u (N s)| ≤ a*((N (s+1) : ℝ)-(N s : ℝ)) :=
    fun s hs => (hJ s ((le_max_left _ _).trans hs)).1
  have hbound (s : ℕ) (hs : K ≤ s) :
      |u (N s)-u (N K)| ≤ a*((N s : ℝ)-(N K : ℝ)) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simp
    | succ d ih =>
      let s := K+d
      have hwin := hK s (Nat.le_add_right _ _) (N (s+1)) (hN.monotone (Nat.le_succ s)) le_rfl
      have hold := ih (Nat.le_add_right _ _)
      change |u (N (s+1))-u (N K)| ≤ a*((N (s+1) : ℝ)-(N K : ℝ))
      calc
        _ ≤ |u (N (s+1))-u (N s)|+|u (N s)-u (N K)| := by
          rw [← show u (N (s+1))-u (N s)+(u (N s)-u (N K)) =
            u (N (s+1))-u (N K) by ring]
          exact abs_add_le _ _
        _ ≤ _ := by linarith only [hwin,hold]
  obtain ⟨L,hL⟩ := exists_nat_gt (2*|u (N K)|/ε)
  refine ⟨max (N K) (max L 1),fun n hn => ?_⟩
  have hnK : N K ≤ n := (le_max_left _ _).trans hn
  obtain ⟨s,hs,hns⟩ := stage_contains hN ((hN.monotone (Nat.zero_le K)).trans hnK)
  have hKs : K ≤ s := by
    by_contra! h
    exact (not_le_of_gt hns) ((hN.monotone (Nat.succ_le_of_lt h)).trans hnK)
  have hfirst := hbound s hKs
  have hnext := hK s hKs n hs hns.le
  have hlength := (hJ s ((le_max_left _ _).trans hKs)).2
  have hEs : (N s : ℝ) ≤ n := Nat.cast_le.mpr hs
  have hsum : |u n| ≤ |u (N K)|+a*(C+1)*(n : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hlength ha.le
    have h₂ := mul_le_mul_of_nonneg_left hEs (by positivity : 0 ≤ a*(C+1))
    have h₃ := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (N K))
    have he : |u n| ≤ |u (N K)|+|u n-u (N s)|+|u (N s)-u (N K)| := by
      calc
        |u n| = |u (N K)+(u n-u (N s)+(u (N s)-u (N K)))| := by congr 1; ring
        _ ≤ |u (N K)|+|u n-u (N s)+(u (N s)-u (N K))| :=
          abs_add_le (u (N K)) (u n-u (N s)+(u (N s)-u (N K)))
        _ ≤ _ := by
          rw [add_assoc]
          exact add_le_add le_rfl (abs_add_le (u n-u (N s)) (u (N s)-u (N K)))
    nlinarith only [h₁,h₂,h₃,he,hfirst,hnext]
  have hcoef : a*(C+1) = ε/4 := by
    dsimp [a]
    field_simp
  rw [hcoef] at hsum
  have hnL : (L : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hinit := (div_lt_iff₀ hε).mp (hL.trans_le hnL)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr
    ((le_max_right L 1).trans ((le_max_right _ _).trans hn))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg hnpos.le]
  apply (div_lt_iff₀ hnpos).mpr
  nlinarith only [hsum,hinit,mul_pos hε hnpos]

/-- A positive additive correlation per late stage implies half
that rate at all sufficiently late stage endpoints. -/
theorem blindStage_endpoint_rate (u : ℕ → ℝ) (N : ℕ → ℕ) (hN : StrictMono N)
    (c : ℝ) (hc : 0 < c)
    (hstage : ∀ᶠ s : ℕ in atTop, c*((N (s+1) : ℝ)-(N s : ℝ)) ≤ u (N (s+1))-u (N s)) :
    ∀ᶠ s : ℕ in atTop, c/2 ≤ u (N s)/(N s : ℝ) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hstage
  have hbound (s : ℕ) (hs : J ≤ s) : c*((N s : ℝ)-(N J : ℝ)) ≤ u (N s)-u (N J) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simp
    | succ d ih =>
      have hn := hJ (J+d) (Nat.le_add_right _ _)
      have hprev := ih (Nat.le_add_right _ _)
      change c*((N ((J+d)+1) : ℝ)-(N J : ℝ)) ≤ u (N ((J+d)+1))-u (N J)
      linarith only [hn,hprev]
  obtain ⟨A,hA⟩ := exists_nat_gt (2*(c*(N J : ℝ)-u (N J))/c)
  filter_upwards [eventually_ge_atTop (max J (max A 1))] with s hs
  have hJs : J ≤ s := (le_max_left _ _).trans hs
  have hAs : (A : ℝ) ≤ N s := Nat.cast_le.mpr
    ((le_max_left _ _).trans ((le_max_right _ _).trans (hs.trans (hN.id_le _))))
  have hs₀ : 0 < (N s : ℝ) := Nat.cast_pos.mpr
    ((le_max_right A 1).trans ((le_max_right _ _).trans (hs.trans (hN.id_le _))))
  apply (le_div_iff₀ hs₀).mpr
  have hinit := (div_lt_iff₀ hc).mp (hA.trans_le hAs)
  linarith only [hbound s hJs,hinit]

end Agafonov.Algthermo.Heads
