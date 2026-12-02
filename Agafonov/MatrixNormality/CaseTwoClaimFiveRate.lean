import Agafonov.MatrixNormality.CaseTwoClaimFiveProbability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 2, Claim 5 with a fixed exponential rate

Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, Claim 5 as printed: one
fixed `α > 0` serves every `η > 0` and all large `N`. The visit density of the
bottom support has a deterministic positive lower bound, the minimum over the
finitely many closed support states (`bottomVisitDensity_uniform_ae`); with
the fixed contraction coefficient of the pseudo-mixing word this fixes the
Hilbert contraction rate `κ` outside the almost-sure quantifier
(`caseTwo_claimFive_exponential_uniform_ae`). Only the prefactor depends on the
path, and it is absorbed by halving the rate, which gives
`rowLive ≤ exp(-α N) · RowMass` on every basis row with probability at least
`1 - η` (`caseTwo_claimFive_rate`); the paper's constant 4 is not needed.
-/

open Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace Agafonov

/-- The positive density of visits to a fixed reachable bottom support
can be bounded below uniformly over all singleton starts and almost
every input. The lower bound is deterministic because the collection
of closed support states is finite.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Case 2, Claim 5. -/
theorem bottomVisitDensity_uniform_ae {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F)
    (w : List (Fin q)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ i : Fin m,
          (∃ t : ℕ,
            (supportSelector M).run {i} (prefixList x t) = ∅ ∧
              ∀ n : ℕ, t ≤ n →
                (supportSelector M).run {i} (prefixList x n) = ∅) ∨
          ∃ ρ : ℝ, 0 < ρ ∧ ρ₀ ≤ ρ ∧
            Tendsto
              (fun N : ℕ =>
                (∑ n ∈ Finset.range N,
                  if (supportSelector M).run {i} (prefixList x n) = F ∧
                      (∀ j : Fin w.length, x (n + j.val) = w.get j)
                  then (1 : ℝ) else 0) / (N : ℝ))
              atTop (𝓝 ρ) := by
  classical
  let A := supportSelector M
  obtain ⟨π, hπ, hrestart⟩ :=
    closedState_restart_occupation_ae (b := q) (ell := w.length) hq A
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) ^ w.length := pow_pos hqpos _
  let B : Finset (Fin m) → ℝ := fun e =>
    if he : A.ClosedState e ∧ A.Reaches e F
    then π e F / (q : ℝ) ^ w.length else 1
  have hBpos (e : Finset (Fin m)) : 0 < B e := by
    dsimp [B]
    split_ifs with he
    · exact div_pos (hπ e F he.1 he.2) hden
    · norm_num
  obtain ⟨e_min, hmin⟩ := Finite.exists_min B
  let ρ₀ : ℝ := B e_min
  have hρ₀ : 0 < ρ₀ := hBpos e_min
  have hentrance := closedState_entrance_ae hq A
  refine ⟨ρ₀, hρ₀, ?_⟩
  filter_upwards [hentrance, hrestart] with x hxEntrance hxRestart i
  obtain ⟨t, ht⟩ := hxEntrance ({i} : Finset (Fin m))
  let e : Finset (Fin m) := A.run {i} (prefixList x t)
  have heClosed : A.ClosedState e := ht
  have heReach : A.Reaches {i} e := ⟨prefixList x t, rfl⟩
  by_cases heEmpty : e = ∅
  · left
    refine ⟨t, heEmpty, ?_⟩
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [prefix_add x t d, Selector.run_append]
    change A.run e (prefixList (fun k => x (t + k)) d) = ∅
    rw [heEmpty]
    exact supportSelector_run_empty M _
  · right
    have heF : A.Reaches e F :=
      hreturn i e heReach heClosed heEmpty
    have hπpos : 0 < π e F := hπ e F heClosed heF
    have hbound : ρ₀ ≤ π e F / (q : ℝ) ^ w.length := by
      have hm := hmin e
      have hh : A.ClosedState e ∧ A.Reaches e F := ⟨heClosed, heF⟩
      simpa only [ρ₀, B, dif_pos hh] using hm
    refine ⟨π e F / (q : ℝ) ^ w.length,
      div_pos hπpos hden, hbound, ?_⟩
    exact hxRestart ({i} : Finset (Fin m)) t ht F heF
      (fun j : Fin w.length => w.get j)


/-- A lower bound on the visit density gives a fixed Hilbert
contraction rate for every surviving aligned pair, even when its
actual limiting density is larger. This separates the deterministic
coefficient from the path-dependent prefactor.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claim 5. -/
private theorem caseTwo_uniformPackedHilbert {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (τ : ℝ) (hτpos : 0 < τ) (hτlt : τ < 1)
    (hcontract : ∀ u v : Fin m → ℝ,
      HasPosSupport F u → HasPosSupport F v →
        HasPosSupport F (Matrix.vecMul u (wordMatrixList M w)) ∧
        HasPosSupport F (Matrix.vecMul v (wordMatrixList M w)) ∧
        HilbertDist F
          (Matrix.vecMul u (wordMatrixList M w))
          (Matrix.vecMul v (wordMatrixList M w)) ≤
            τ * HilbertDist F u v)
    (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport F u) (hv : HasPosSupport F v)
    (x : ℕ → Fin q)
    (hSurvive : ∀ n : ℕ,
      (windowContractionSupport M F x n).Nonempty)
    (ρ : ℝ) (hLower : ρ₀ ≤ ρ)
    (hFreq : Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n =>
            windowContractionSupport M F x n = F ∧
              ∀ j : Fin w.length, x (n + j.val) = w.get j)).card : ℝ) /
        (N : ℝ))
      atTop (𝓝 ρ)) :
    ∀ᶠ N : ℕ in atTop,
      HilbertDist (windowContractionSupport M F x N)
        (windowContractionRow M x u N)
        (windowContractionRow M x v N) ≤
          Real.exp
            (-(ρ₀ / (2 * (w.length : ℝ)) * (-Real.log τ)) * (N : ℝ)) *
            HilbertDist F u v := by
  classical
  have hL : (0 : ℝ) < (w.length : ℝ) := by exact_mod_cast hw
  let eps : ℝ := ρ₀ / (2 * (w.length : ℝ))
  have heps : 0 < eps := by
    dsimp [eps]
    exact div_pos hρ₀ (mul_pos (by norm_num) hL)
  have hlog : Real.log τ < 0 := Real.log_neg hτpos hτlt
  let κ : ℝ := eps * (-Real.log τ)
  let P : ℕ → Prop := fun n =>
    windowContractionSupport M F x n = F ∧
      ∀ j : Fin w.length, x (n + j.val) = w.get j
  have hFreqP :
      Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
        atTop (𝓝 ρ) := by
    simpa only [P] using hFreq
  have hPacking :=
    caseTwo_pack_density w.length hw P ρ (by convert hFreqP) eps heps
  have hDiv : ρ₀ / (w.length : ℝ) ≤ ρ / (w.length : ℝ) :=
    div_le_div_of_nonneg_right hLower hL.le
  have hTwo : 2 * eps = ρ₀ / (w.length : ℝ) := by
    dsimp [eps]
    calc
      2 * (ρ₀ / (2 * (w.length : ℝ))) =
          (2 * ρ₀) / (2 * (w.length : ℝ)) := by ring
      _ = ρ₀ / (w.length : ℝ) := by
        apply (div_eq_div_iff
          (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hL.ne')
          hL.ne').2
        ring
  have hEpsLe : eps ≤ ρ / (w.length : ℝ) - eps := by
    linarith
  change ∀ᶠ N : ℕ in atTop,
    HilbertDist (windowContractionSupport M F x N)
      (windowContractionRow M x u N)
      (windowContractionRow M x v N) ≤
        Real.exp (-κ * (N : ℝ)) * HilbertDist F u v
  filter_upwards [hPacking, eventually_gt_atTop (0 : ℕ)]
    with N hPack hNpos
  obtain ⟨S, hStart, hSeparated, hCompleted⟩ := hPack
  have hFit : ∀ t ∈ S, t + w.length ≤ N := by
    intro t ht
    exact (hStart t ht).2
  have hStarts : ∀ t ∈ S,
      windowContractionSupport M F x t = F ∧
        ∀ j : Fin w.length, x (t + j.val) = w.get j := by
    intro t ht
    exact (hStart t ht).1
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hCard : eps * (N : ℝ) ≤ (S.card : ℝ) := by
    exact (le_div_iff₀ hNR).mp (hEpsLe.trans hCompleted)
  have hExponent :
      (S.card : ℝ) * Real.log τ ≤ -κ * (N : ℝ) := by
    calc
      (S.card : ℝ) * Real.log τ ≤
          (eps * (N : ℝ)) * Real.log τ :=
        mul_le_mul_of_nonpos_right hCard hlog.le
      _ = -κ * (N : ℝ) := by
        dsimp [κ]
        ring
  have hPow :
      τ ^ S.card = Real.exp ((S.card : ℝ) * Real.log τ) := by
    rw [Real.exp_nat_mul, Real.exp_log hτpos]
  have hExp :
      τ ^ S.card ≤ Real.exp (-κ * (N : ℝ)) := by
    rw [hPow]
    exact Real.exp_le_exp.mpr hExponent
  have hHilbert : 0 ≤ HilbertDist F u v :=
    hilbert_nonneg F hF u v
  have hPath :=
    window_packed_pathwise M hM F hF u v hu hv x
      hSurvive F w τ hτpos.le hcontract N S
      hStarts hSeparated hFit
  exact hPath.trans (mul_le_mul_of_nonneg_right hExp hHilbert)

private theorem caseTwo_rate_positiveDensity_hasHit
    (P : ℕ → Prop) (ρ : ℝ) (hρ : 0 < ρ)
    (hfreq : Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
      atTop (𝓝 ρ)) :
    ∃ n : ℕ, P n := by
  classical
  by_contra hnone
  have hp : ∀ n, ¬ P n := by
    intro n hn
    exact hnone ⟨n, hn⟩
  have hzero (N : ℕ) : (Finset.range N).filter P = ∅ := by
    ext n
    simp [hp n]
  have hEq :
      (fun N : ℕ =>
        (((Finset.range N).filter P).card : ℝ) / (N : ℝ)) =
      (fun _ : ℕ => (0 : ℝ)) := by
    funext N
    rw [hzero N]
    simp
  have hzeroLimit :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ρ) := by
    rw [hEq] at hfreq
    exact hfreq
  have hρzero : ρ = 0 :=
    tendsto_nhds_unique hzeroLimit tendsto_const_nhds
  linarith

private theorem caseTwo_rate_notExtinct_survives {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin q) (i : Fin m)
    (hnot : ¬ ∃ t : ℕ,
      (supportSelector M).run {i} (prefixList x t) = ∅ ∧
        ∀ n : ℕ, t ≤ n →
          (supportSelector M).run {i} (prefixList x n) = ∅) :
    ∀ n : ℕ,
      (windowContractionSupport M ({i} : Finset (Fin m)) x n).Nonempty := by
  intro n
  change ((supportSelector M).run {i} (prefixList x n)).Nonempty
  by_cases he : (supportSelector M).run {i} (prefixList x n) = ∅
  · exfalso
    apply hnot
    refine ⟨n, he, ?_⟩
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [prefix_add x n d, Selector.run_append, he]
    exact supportSelector_run_empty M _
  · exact Finset.nonempty_iff_ne_empty.mpr he

private theorem caseTwo_rate_prefixAverage_tail
    {f g : ℕ → ℝ} (t : ℕ) (L : ℝ)
    (hfg : ∀ k : ℕ, f (t + k) = g k)
    (hf : Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, f n) / (N : ℝ))
      atTop (𝓝 L)) :
    Tendsto
      (fun k : ℕ => (∑ n ∈ Finset.range k, g n) / (k : ℝ))
      atTop (𝓝 L) := by
  let C : ℝ := ∑ n ∈ Finset.range t, f n
  have hsum (k : ℕ) :
      (∑ n ∈ Finset.range (t + k), f n) =
        C + ∑ n ∈ Finset.range k, g n := by
    calc
      (∑ n ∈ Finset.range (t + k), f n) =
          (∑ n ∈ Finset.range t, f n) +
            ∑ n ∈ Finset.range k, f (t + n) :=
        Finset.sum_range_add f t k
      _ = C + ∑ n ∈ Finset.range k, g n := by
        rw [show (∑ n ∈ Finset.range k, f (t + n)) =
          (∑ n ∈ Finset.range k, g n) from
            Finset.sum_congr rfl (fun n _ => hfg n)]
  have hHeadShift :
      Tendsto
        (fun k : ℕ =>
          (∑ n ∈ Finset.range (t + k), f n) /
            ((t + k : ℕ) : ℝ))
        atTop (𝓝 L) := by
    have hh :
        Tendsto
          (fun k : ℕ =>
            (∑ n ∈ Finset.range (k + t), f n) /
              ((k + t : ℕ) : ℝ))
          atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat t).mpr hf
    simpa only [Nat.add_comm] using hh
  have hPrefix :
      Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hFactor :
      Tendsto (fun k : ℕ => (1 : ℝ) + (t : ℝ) / (k : ℝ))
        atTop (𝓝 (1 : ℝ)) := by
    have hh := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
        (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ))
    simpa only [add_zero] using hh
  have hLimit :
      Tendsto
        (fun k : ℕ =>
          ((∑ n ∈ Finset.range (t + k), f n) /
              ((t + k : ℕ) : ℝ)) *
            ((1 : ℝ) + (t : ℝ) / (k : ℝ)) -
              C / (k : ℝ))
        atTop (𝓝 L) := by
    have hh := (hHeadShift.mul hFactor).sub hPrefix
    simpa only [mul_one, sub_zero] using hh
  have hEq :
      (fun k : ℕ =>
        ((∑ n ∈ Finset.range (t + k), f n) /
            ((t + k : ℕ) : ℝ)) *
          ((1 : ℝ) + (t : ℝ) / (k : ℝ)) -
            C / (k : ℝ)) =ᶠ[atTop]
      (fun k : ℕ => (∑ n ∈ Finset.range k, g n) / (k : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    rw [hsum, Nat.cast_add]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    have htpos : 0 < (t : ℝ) + (k : ℝ) :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg t) hkpos
    have htne : (t : ℝ) + (k : ℝ) ≠ 0 := htpos.ne'
    (field_simp [hkne, htne]; ring)
  exact hLimit.congr' hEq

private theorem caseTwo_rate_eventualExp_global
    (D : ℕ → ℝ) (A κ : ℝ) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hUniform : ∀ n : ℕ, D n ≤ A)
    (hEvent : ∀ᶠ n : ℕ in atTop,
      D n ≤ Real.exp (-κ * (n : ℝ)) * A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, D n ≤ C * Real.exp (-κ * (n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEvent
  let C : ℝ := (A + 1) * Real.exp (κ * (N : ℝ))
  have hApos : 0 < A + 1 := by linarith
  have hCpos : 0 < C := mul_pos hApos (Real.exp_pos _)
  have hExpN : 1 ≤ Real.exp (κ * (N : ℝ)) := by
    have hp : 0 ≤ κ * (N : ℝ) :=
      mul_nonneg hκ.le (Nat.cast_nonneg N)
    have hh := Real.add_one_le_exp (κ * (N : ℝ))
    linarith
  have hCge : A ≤ C := by
    have hh := mul_nonneg hApos.le (sub_nonneg.mpr hExpN)
    dsimp [C]
    nlinarith
  refine ⟨C, hCpos, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · calc
      D n ≤ Real.exp (-κ * (n : ℝ)) * A := hN n hn
      _ ≤ Real.exp (-κ * (n : ℝ)) * C :=
        mul_le_mul_of_nonneg_left hCge (Real.exp_pos _).le
      _ = C * Real.exp (-κ * (n : ℝ)) := by ring
  · have hnle : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hn)
    have hExp : 1 ≤ Real.exp (κ * ((N : ℝ) - (n : ℝ))) := by
      have hp : 0 ≤ κ * ((N : ℝ) - (n : ℝ)) :=
        mul_nonneg hκ.le (sub_nonneg.mpr hnle)
      have hh := Real.add_one_le_exp (κ * ((N : ℝ) - (n : ℝ)))
      linarith
    have hLarge :
        A ≤ (A + 1) * Real.exp (κ * ((N : ℝ) - (n : ℝ))) := by
      have hh := mul_nonneg hApos.le (sub_nonneg.mpr hExp)
      nlinarith
    have hIdentity :
        (A + 1) * Real.exp (κ * ((N : ℝ) - (n : ℝ))) =
          C * Real.exp (-κ * (n : ℝ)) := by
      calc
        (A + 1) * Real.exp (κ * ((N : ℝ) - (n : ℝ))) =
            (A + 1) *
              Real.exp (κ * (N : ℝ) + -κ * (n : ℝ)) := by
                congr 1
                ring
        _ = ((A + 1) * Real.exp (κ * (N : ℝ))) *
              Real.exp (-κ * (n : ℝ)) := by
                rw [Real.exp_add]
                ring
        _ = C * Real.exp (-κ * (n : ℝ)) := rfl
    calc
      D n ≤ A := hUniform n
      _ ≤ (A + 1) * Real.exp (κ * ((N : ℝ) - (n : ℝ))) :=
        hLarge
      _ = C * Real.exp (-κ * (n : ℝ)) := hIdentity



private theorem caseTwo_rate_basis_hasPosSupport {m : ℕ} (i : Fin m) :
    HasPosSupport ({i} : Finset (Fin m))
      (fun j => if j = i then (1 : ℝ) else 0) := by
  classical
  constructor
  · intro j hj
    have hji : j = i := Finset.mem_singleton.mp hj
    subst j
    simp
  · intro j hj
    have hji : j ≠ i := by
      intro h
      apply hj
      simp [h]
    simp [hji]


/-- In the non-null bottom-component branch, the first-hit
projective comparison has one deterministic exponential rate for all
basis rows and almost every input; only its prefactor depends on the
trajectory. Bienvenu–Cifuentes–Gimbert (2026), Proposition 30,
Case 2, Claim 5. -/
private theorem caseTwo_firstHit_uniformHilbert_ae {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (y : Fin m → ℝ) (hy : HasPosSupport F y)
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ i : Fin m,
          (∃ t : ℕ,
            (supportSelector M).run {i} (prefixList x t) = ∅ ∧
              ∀ n : ℕ, t ≤ n →
                (supportSelector M).run {i} (prefixList x n) = ∅) ∨
          ∃ t : ℕ, ∃ C : ℝ,
            (supportSelector M).run {i} (prefixList x t) = F ∧
              0 < C ∧
              (∀ n : ℕ,
                (windowContractionSupport M
                  ({i} : Finset (Fin m)) x n).Nonempty) ∧
              ∀ n : ℕ, t ≤ n →
                HilbertDist
                  (windowContractionSupport M ({i} : Finset (Fin m)) x n)
                  (windowContractionRow M x
                    (fun j => if j = i then (1 : ℝ) else 0) n)
                  (windowContractionRow M
                    (fun k => x (t + k)) y (n - t)) ≤
                  C * Real.exp (-κ * (n : ℝ)) := by
  classical
  obtain ⟨τ, hτpos, hτlt, hcontract⟩ :=
    window_pseudoMixes_contraction M hM F hF w hpseudo
  obtain ⟨ρ₀, hρ₀, hAE⟩ :=
    bottomVisitDensity_uniform_ae hq M F hreturn w
  have hLength : (0 : ℝ) < (w.length : ℝ) := by
    exact_mod_cast hw
  let κ : ℝ :=
    (ρ₀ / (2 * (w.length : ℝ))) * (-Real.log τ)
  have hκ : 0 < κ := by
    dsimp [κ]
    exact mul_pos
      (div_pos hρ₀ (mul_pos (by norm_num) hLength))
      (neg_pos.mpr (Real.log_neg hτpos hτlt))
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hAE] with x hx
  intro i
  by_cases hExtinct : ∃ t : ℕ,
      (supportSelector M).run {i} (prefixList x t) = ∅ ∧
        ∀ n : ℕ, t ≤ n →
          (supportSelector M).run {i} (prefixList x n) = ∅
  · exact Or.inl hExtinct
  · right
    obtain ⟨rho, hrho, hLower, hfreq⟩ :=
      (hx i).resolve_left hExtinct
    let P : ℕ → Prop := caseTwoEligibleStart M F w x i
    have hFreqP :
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
          atTop (𝓝 rho) := by
      simpa only [P, caseTwoEligibleStart, Finset.sum_boole] using hfreq
    obtain ⟨t, hEligible⟩ :=
      caseTwo_rate_positiveDensity_hasHit P rho hrho hFreqP
    have htF :
        (supportSelector M).run {i} (prefixList x t) = F :=
      (show caseTwoEligibleStart M F w x i t from hEligible).1
    let e : Fin m → ℝ :=
      fun j => if j = i then (1 : ℝ) else 0
    let u : Fin m → ℝ := windowContractionRow M x e t
    let xs : ℕ → Fin q := fun k => x (t + k)
    have he : HasPosSupport ({i} : Finset (Fin m)) e :=
      caseTwo_rate_basis_hasPosSupport i
    have hu : HasPosSupport F u :=
      (caseTwo_firstHit_alignment M hM F x i e y he hy t htF).1
    have hSurviveOriginal :=
      caseTwo_rate_notExtinct_survives M x i hExtinct
    have hSurviveShift :
        ∀ n : ℕ, (windowContractionSupport M F xs n).Nonempty := by
      intro n
      have hs := hSurviveOriginal (t + n)
      rw [caseTwo_firstHit_support_shift M {i} F x t htF n] at hs
      exact hs
    have hFreqSum :
        Tendsto
          (fun N : ℕ =>
            (∑ n ∈ Finset.range N,
              if P n then (1 : ℝ) else 0) / (N : ℝ))
          atTop (𝓝 rho) := by
      simpa only [Finset.sum_boole] using hFreqP
    have hTailSum :
        Tendsto
          (fun N : ℕ =>
            (∑ n ∈ Finset.range N,
              if P (t + n) then (1 : ℝ) else 0) / (N : ℝ))
          atTop (𝓝 rho) :=
      caseTwo_rate_prefixAverage_tail t rho (fun k => rfl) hFreqSum
    have hTailFreq :
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun k => P (t + k))).card : ℝ) / (N : ℝ))
          atTop (𝓝 rho) := by
      simpa only [Finset.sum_boole] using hTailSum
    have hFilter (N : ℕ) :
        (Finset.range N).filter (fun k => P (t + k)) =
          (Finset.range N).filter
            (fun k =>
              windowContractionSupport M F xs k = F ∧
                ∀ j : Fin w.length, xs (k + j.val) = w.get j) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hp⟩
        exact ⟨hk,
          (caseTwo_firstHit_window_shift M F w x i t k htF).mp hp⟩
      · rintro ⟨hk, hp⟩
        exact ⟨hk,
          (caseTwo_firstHit_window_shift M F w x i t k htF).mpr hp⟩
    have hShiftFreq :
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun k =>
                windowContractionSupport M F xs k = F ∧
                  ∀ j : Fin w.length,
                    xs (k + j.val) = w.get j)).card : ℝ) / (N : ℝ))
          atTop (𝓝 rho) := by
      have hEq :
          (fun N : ℕ =>
            (((Finset.range N).filter (fun k => P (t + k))).card : ℝ) /
              (N : ℝ)) =
          (fun N : ℕ =>
            (((Finset.range N).filter
              (fun k =>
                windowContractionSupport M F xs k = F ∧
                  ∀ j : Fin w.length,
                    xs (k + j.val) = w.get j)).card : ℝ) / (N : ℝ)) := by
        funext N
        rw [hFilter N]
      rw [hEq] at hTailFreq
      exact hTailFreq
    have hEvent :=
      caseTwo_uniformPackedHilbert M hM F hF w hw
        τ hτpos hτlt hcontract ρ₀ hρ₀
        u y hu hy xs hSurviveShift rho hLower hShiftFreq
    let D : ℕ → ℝ := fun n =>
      HilbertDist (windowContractionSupport M F xs n)
        (windowContractionRow M xs u n)
        (windowContractionRow M xs y n)
    have hA : 0 ≤ HilbertDist F u y :=
      hilbert_nonneg F hF u y
    have hUniform : ∀ n : ℕ, D n ≤ HilbertDist F u y := by
      intro n
      change HilbertDist
        ((supportSelector M).run F (prefixList xs n))
        (Matrix.vecMul u (wordMatrixList M (prefixList xs n)))
        (Matrix.vecMul y (wordMatrixList M (prefixList xs n))) ≤
          HilbertDist F u y
      exact window_word_nonexpansive M hM F
        ((supportSelector M).run F (prefixList xs n))
        hF (hSurviveShift n) (prefixList xs n) rfl
        u y hu hy
    have hEventD :
        ∀ᶠ n : ℕ in atTop,
          D n ≤ Real.exp (-κ * (n : ℝ)) * HilbertDist F u y :=
      hEvent
    obtain ⟨Czero, hCzero, hAll⟩ :=
      caseTwo_rate_eventualExp_global D (HilbertDist F u y) κ
        hκ hA hUniform hEventD
    refine ⟨t, Czero * Real.exp (κ * (t : ℝ)),
      htF, mul_pos hCzero (Real.exp_pos _),
      hSurviveOriginal, ?_⟩
    intro n htn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htn
    change HilbertDist (windowContractionSupport M {i} x (t + k))
      (windowContractionRow M x e (t + k))
      (windowContractionRow M xs y ((t + k) - t)) ≤
        (Czero * Real.exp (κ * (t : ℝ))) *
          Real.exp (-κ * ((t + k : ℕ) : ℝ))
    rw [caseTwo_firstHit_support_shift M {i} F x t htF k,
      caseTwo_firstHit_row_shift M x e t k, Nat.add_sub_cancel_left]
    change D k ≤
      (Czero * Real.exp (κ * (t : ℝ))) *
        Real.exp (-κ * ((t + k : ℕ) : ℝ))
    calc
      D k ≤ Czero * Real.exp (-κ * (k : ℝ)) := hAll k
      _ = (Czero * Real.exp (κ * (t : ℝ))) *
            Real.exp (-κ * ((t + k : ℕ) : ℝ)) := by
        rw [Nat.cast_add]
        calc
          Czero * Real.exp (-κ * (k : ℝ)) =
              Czero * Real.exp
                (κ * (t : ℝ) +
                  -κ * ((t : ℝ) + (k : ℝ))) := by
                    congr 1
                    ring
          _ = (Czero * Real.exp (κ * (t : ℝ))) *
                Real.exp
                  (-κ * ((t : ℝ) + (k : ℝ))) := by
                    rw [Real.exp_add]
                    ring


/-- A row with positive coordinates on a nonempty support has
positive total mass. Bienvenu–Cifuentes–Gimbert (2026),
Proposition 30, Claim 5. -/
private theorem caseTwo_rate_posSupport_mass_pos {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    0 < RowMass u := by
  classical
  change 0 < ∑ j : Fin m, u j
  rw [Finset.sum_pos_iff_of_nonneg]
  · obtain ⟨j, hj⟩ := hE
    exact ⟨j, Finset.mem_univ j, hu.1 j hj⟩
  · intro j _
    by_cases hj : j ∈ E
    · exact (hu.1 j hj).le
    · rw [hu.2 j hj]

/-- Under the Case 2 risk-zero and pseudo-mixing hypotheses, one
positive exponential Live-decay rate works for almost every input
and for every basis row; the first-hit time and prefactor may vary
with the row and the input.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Case 2,
Claim 5. -/
theorem caseTwo_claimFive_exponential_uniform_ae {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (y : Fin m → ℝ) (hy : HasPosSupport F y)
    (hyUnit : RowMass y = 1)
    (hRisk : ∀ z : List (Fin q),
      0 < RowMass (Matrix.vecMul y (wordMatrixList M z)) →
        wordRisk M
          ((RowMass (Matrix.vecMul y (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul y (wordMatrixList M z)) = 0)
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ i : Fin m,
          (∃ t : ℕ,
            (supportSelector M).run {i} (prefixList x t) = ∅ ∧
              ∀ n : ℕ, t ≤ n →
                (supportSelector M).run {i} (prefixList x n) = ∅) ∨
          ∃ t : ℕ, ∃ C : ℝ,
            (supportSelector M).run {i} (prefixList x t) = F ∧
              0 < C ∧
              ∀ n : ℕ, t ≤ n →
                C * Real.exp (-κ * (n : ℝ)) ≤ 1 →
                rowLive M (windowContractionRow M x
                  (fun j => if j = i then (1 : ℝ) else 0) n) ≤
                  (C * Real.exp (-κ * (n : ℝ))) *
                    RowMass (windowContractionRow M x
                      (fun j => if j = i then (1 : ℝ) else 0) n) := by
  classical
  have hImmortal :=
    caseTwo_riskZero_immortal hq M hM hsf F y hy hyUnit hRisk
  have hRefMass (z : List (Fin q)) :
      RowMass (Matrix.vecMul y (wordMatrixList M z)) = 1 :=
    hImmortal.2.1 z
  have hRefStable (z : List (Fin q)) :
      StableRow M (Matrix.vecMul y (wordMatrixList M z)) :=
    (hImmortal.2.2 z).1
  obtain ⟨κ, hκ, hHilbertAE⟩ :=
    caseTwo_firstHit_uniformHilbert_ae hq M hM F hF w hw
      hpseudo y hy hreturn
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hHilbertAE] with x hx
  intro i
  rcases hx i with hDead |
    ⟨t, C, htF, hC, hAlive, hDistance⟩
  · exact Or.inl hDead
  · right
    refine ⟨t, C, htF, hC, ?_⟩
    intro n hn hSmall
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    let xs : ℕ → Fin q := fun j => x (t + j)
    let e : Fin m → ℝ :=
      fun j => if j = i then (1 : ℝ) else 0
    let u : Fin m → ℝ :=
      windowContractionRow M x e (t + k)
    let v : Fin m → ℝ :=
      windowContractionRow M xs y k
    let E : Finset (Fin m) :=
      windowContractionSupport M ({i} : Finset (Fin m)) x (t + k)
    have hE : E.Nonempty := hAlive (t + k)
    have hu : HasPosSupport E u :=
      caseTwo_window_hasPosSupport M hM ({i} : Finset (Fin m))
        x e (caseTwo_rate_basis_hasPosSupport i) (t + k)
    have hShift : E = windowContractionSupport M F xs k :=
      caseTwo_firstHit_support_shift M {i} F x t htF k
    have hv : HasPosSupport E v := by
      rw [hShift]
      exact caseTwo_window_hasPosSupport M hM F xs y hy k
    have hMassU : 0 < RowMass u :=
      caseTwo_rate_posSupport_mass_pos E hE u hu
    have hMassV : RowMass v = 1 := by
      change RowMass (Matrix.vecMul y
        (wordMatrixList M (prefixList xs k))) = 1
      exact hRefMass (prefixList xs k)
    have hStableV : StableRow M v := by
      change StableRow M (Matrix.vecMul y
        (wordMatrixList M (prefixList xs k)))
      exact hRefStable (prefixList xs k)
    have hHilbert :
        HilbertDist E u v ≤
          C * Real.exp (-κ * ((t + k : ℕ) : ℝ)) := by
      change HilbertDist
        (windowContractionSupport M {i} x (t + k))
        (windowContractionRow M x
          (fun j => if j = i then (1 : ℝ) else 0) (t + k))
        (windowContractionRow M
          (fun j => x (t + j)) y k) ≤
            C * Real.exp (-κ * ((t + k : ℕ) : ℝ))
      simpa only [Nat.add_sub_cancel_left] using
        (hDistance (t + k) (Nat.le_add_right t k))
    change rowLive M u ≤
      (C * Real.exp (-κ * ((t + k : ℕ) : ℝ))) * RowMass u
    exact caseTwo_claimFive_rawHilbert M E hE u v hu hv
      hMassU hMassV hStableV
      (C * Real.exp (-κ * ((t + k : ℕ) : ℝ)))
      hSmall hHilbert


private theorem caseTwo_rate_prefix_measurable {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) :
    MeasurableSet
      {x : ℕ → Fin q | P (fun k : Fin N => x k)} := by
  have hprefix :
      Measurable
        (fun x : ℕ → Fin q => fun k : Fin N => x k) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (k : ℕ))
  have hP : MeasurableSet {z : Fin N → Fin q | P z} :=
    (Set.toFinite _).measurableSet
  exact hprefix hP

private theorem caseTwo_rate_extinctRow_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : ℕ → Fin q) (i : Fin m) (n : ℕ)
    (hdead :
      (supportSelector M).run {i} (prefixList x n) = ∅) :
    windowContractionRow M x
        (fun j => if j = i then (1 : ℝ) else 0) n = 0 := by
  have hpos :=
    caseTwo_window_hasPosSupport M hM
      ({i} : Finset (Fin m)) x
      (fun j => if j = i then (1 : ℝ) else 0)
      (caseTwo_rate_basis_hasPosSupport i) n
  have hs :
      windowContractionSupport M
        ({i} : Finset (Fin m)) x n = ∅ := hdead
  rw [hs] at hpos
  funext j
  exact hpos.2 j (Finset.notMem_empty j)

private theorem caseTwo_rate_basisMass_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : ℕ → Fin q) (i : Fin m) (n : ℕ) :
    0 ≤ RowMass
      (windowContractionRow M x
        (fun j => if j = i then (1 : ℝ) else 0) n) := by
  have hpos :=
    caseTwo_window_hasPosSupport M hM
      ({i} : Finset (Fin m)) x
      (fun j => if j = i then (1 : ℝ) else 0)
      (caseTwo_rate_basis_hasPosSupport i) n
  change 0 ≤
    ∑ j : Fin m,
      windowContractionRow M x
        (fun k => if k = i then (1 : ℝ) else 0) n j
  apply Finset.sum_nonneg
  intro j _
  by_cases hj :
      j ∈ windowContractionSupport M ({i} : Finset (Fin m)) x n
  · exact (hpos.1 j hj).le
  · exact le_of_eq (hpos.2 j hj).symm

private theorem caseTwo_rate_rowLive_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    rowLive M (0 : Fin m → ℝ) = 0 :=
  (rowLive_eq_zero_iff M _ (fun _ => le_rfl)).mpr
    (stableRow_zero M)

private theorem caseTwo_rate_exp_eventually
    (C κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      C * Real.exp (-κ * (n : ℝ)) ≤ ε := by
  have hscale :
      Tendsto (fun n : ℕ => κ * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hκ).mpr
      tendsto_natCast_atTop_atTop
  have hexp :
      Tendsto
        (fun n : ℕ => Real.exp (-(κ * (n : ℝ))))
        atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hmul :
      Tendsto
        (fun n : ℕ => C * Real.exp (-(κ * (n : ℝ))))
        atTop (𝓝 (C * (0 : ℝ))) :=
    tendsto_const_nhds.mul hexp
  have hzero :
      Tendsto (fun n : ℕ => C * Real.exp (-κ * (n : ℝ)))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_mul, mul_zero] using hmul
  exact hzero.eventually (eventually_le_nhds hε)

private theorem caseTwo_rate_wordProb_nonneg {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) : 0 ≤ wordProb N P := by
  classical
  unfold wordProb
  exact div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg q) N)

/-- A path-dependent positive multiplier can be absorbed into half
of a fixed exponential rate at all sufficiently large indices.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claim 5. -/
private theorem caseTwo_rate_absorb_prefactor
    (C κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      C * Real.exp (-κ * (n : ℝ)) ≤
        Real.exp (-(κ / 2) * (n : ℝ)) := by
  have hhalf : 0 < κ / 2 := by positivity
  have hevent :=
    caseTwo_rate_exp_eventually C (κ / 2) 1 hhalf (by norm_num)
  filter_upwards [hevent] with n hn
  have hfactor :
      Real.exp (-κ * (n : ℝ)) =
        Real.exp (-(κ / 2) * (n : ℝ)) *
          Real.exp (-(κ / 2) * (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfactor]
  calc
    C * (Real.exp (-(κ / 2) * (n : ℝ)) *
        Real.exp (-(κ / 2) * (n : ℝ))) =
      (C * Real.exp (-(κ / 2) * (n : ℝ))) *
        Real.exp (-(κ / 2) * (n : ℝ)) := by ring
    _ ≤ 1 * Real.exp (-(κ / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = Real.exp (-(κ / 2) * (n : ℝ)) := one_mul _


/-- Claim 5 with one fixed exponential rate for every sufficiently
long finite word: almost all paths have a faster rate κ, so their
individual positive prefactors are absorbed into α = κ/2.
The bound here uses coefficient 1, hence implies the printed
coefficient 4. Bienvenu–Cifuentes–Gimbert (2026), Proposition 30,
Case 2, Claim 5 (26:18–27:13). -/
theorem caseTwo_claimFive_rate {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (y : Fin m → ℝ) (hy : HasPosSupport F y)
    (hyUnit : RowMass y = 1)
    (hRisk : ∀ z : List (Fin q),
      0 < RowMass (Matrix.vecMul y (wordMatrixList M z)) →
        wordRisk M
          ((RowMass (Matrix.vecMul y (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul y (wordMatrixList M z)) = 0)
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ α : ℝ, 0 < α ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ i : Fin m,
                rowLive M ((wordMatrix M z) i) ≤
                  Real.exp (-α * (N : ℝ)) *
                    RowMass ((wordMatrix M z) i)) := by
  classical
  obtain ⟨κ, hκ, hpath⟩ :=
    caseTwo_claimFive_exponential_uniform_ae
      hq M hM hsf F hF w hw hpseudo y hy hyUnit hRisk hreturn
  let α : ℝ := κ / 2
  have hα : 0 < α := by dsimp [α]; positivity
  refine ⟨α, hα, ?_⟩
  intro η hη
  have hEventually :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop,
          ∀ i : Fin m,
            rowLive M
                (windowContractionRow M x
                  (fun j => if j = i then (1 : ℝ) else 0) N) ≤
              Real.exp (-α * (N : ℝ)) *
                RowMass
                  (windowContractionRow M x
                    (fun j => if j = i then (1 : ℝ) else 0) N) := by
    filter_upwards [hpath] with x hx
    apply (Filter.eventually_all).mpr
    intro i
    rcases hx i with hdead | ⟨t, C, _htF, _hC, hLive⟩
    · obtain ⟨t, _ht, hstay⟩ := hdead
      refine Filter.eventually_atTop.mpr ⟨t, ?_⟩
      intro N htn
      have hzero :=
        caseTwo_rate_extinctRow_zero M hM x i N (hstay N htn)
      rw [hzero]
      simp [RowMass, caseTwo_rate_rowLive_zero]
    · filter_upwards
        [caseTwo_rate_absorb_prefactor C κ hκ,
          caseTwo_rate_exp_eventually C κ 1 hκ (by norm_num),
          eventually_ge_atTop t]
        with N hCexp hCone hNt
      have hmass : 0 ≤ RowMass
          (windowContractionRow M x
            (fun j => if j = i then (1 : ℝ) else 0) N) :=
        caseTwo_rate_basisMass_nonneg M hM x i N
      calc
        rowLive M
            (windowContractionRow M x
              (fun j => if j = i then (1 : ℝ) else 0) N) ≤
            (C * Real.exp (-κ * (N : ℝ))) *
              RowMass (windowContractionRow M x
                (fun j => if j = i then (1 : ℝ) else 0) N) :=
          hLive N hNt hCone
        _ ≤ Real.exp (-α * (N : ℝ)) *
              RowMass (windowContractionRow M x
                (fun j => if j = i then (1 : ℝ) else 0) N) :=
          mul_le_mul_of_nonneg_right hCexp hmass
  let P : (N : ℕ) → (Fin N → Fin q) → Prop := fun N z =>
    ∀ i : Fin m,
      rowLive M ((wordMatrix M z) i) ≤
        Real.exp (-α * (N : ℝ)) *
          RowMass ((wordMatrix M z) i)
  let s : ℕ → Set (ℕ → Fin q) := fun N =>
    {x | P N (fun k : Fin N => x k)}
  have hs (N : ℕ) : MeasurableSet (s N) := by
    change MeasurableSet {x : ℕ → Fin q |
      P N (fun k : Fin N => x k)}
    exact caseTwo_rate_prefix_measurable (P N)
  have hAE :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop, x ∈ s N := by
    filter_upwards [hEventually] with x hx
    filter_upwards [hx] with N hN
    change ∀ i : Fin m,
      rowLive M ((wordMatrix M (fun k : Fin N => x k)) i) ≤
        Real.exp (-α * (N : ℝ)) *
          RowMass ((wordMatrix M (fun k : Fin N => x k)) i)
    intro i
    simpa only [caseTwo_windowBasisRow_eq_wordMatrix M x i N]
      using hN i
  obtain ⟨N₀, hN₀⟩ :=
    caseTwo_aeEventually_highProbability
      (LetterDistribution.uniform q hq).bernoulli
      s hs hAE η hη
  refine ⟨N₀, ?_⟩
  intro N hN
  have hprefix :
      (LetterDistribution.uniform q hq).bernoulli (s N) =
        ENNReal.ofReal (wordProb N (P N)) := by
    change (LetterDistribution.uniform q hq).bernoulli
      {x : ℕ → Fin q | P N (fun k : Fin N => x k)} = _
    exact caseTwo_uniformPrefix_measure hq N (P N)
  change 1 - η ≤ wordProb N (P N)
  calc
    1 - η ≤
        ((LetterDistribution.uniform q hq).bernoulli (s N)).toReal :=
      hN₀ N hN
    _ = (ENNReal.ofReal (wordProb N (P N))).toReal := by
      rw [hprefix]
    _ = wordProb N (P N) :=
      ENNReal.toReal_ofReal (caseTwo_rate_wordProb_nonneg (P N))


end Agafonov

#print axioms Agafonov.bottomVisitDensity_uniform_ae
#print axioms Agafonov.caseTwo_claimFive_exponential_uniform_ae
#print axioms Agafonov.caseTwo_claimFive_rate
