module
public import Agafonov.Closing.Umbrella.FirstHitSupportAlignment
@[expose] public section

/-!
# Case 2, Claim 5: first-hit alignment and the exponential Live estimate

Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, Claim 5.
After the support run from a basis row first hits the bottom support `F`,
the evolved basis row and the immortal reference row share their support at
every later time. The packed pseudo-mixing windows then contract their
Hilbert distance exponentially, almost surely
(`caseTwo_firstHit_exponential_ae`). The reference is stable with risk zero,
so the projective estimate becomes the relative Live bound of Claim 5
(`caseTwo_claimFive_exponential_ae`): almost surely, every basis row either
dies out or satisfies `rowLive ≤ C exp(-κ n) · RowMass` once the error is at
most one.
-/

open Filter Topology MeasureTheory
open scoped BigOperators Classical
namespace Agafonov

/-- A strictly positive limiting frequency forces at least one
occurrence of the event. Bienvenu–Cifuentes–Gimbert, Proposition 22. -/
private theorem caseTwo_positiveDensity_hasHit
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

/-- A singleton support that is not eventually extinct cannot be
empty at any finite time. Bienvenu–Cifuentes–Gimbert, Proposition 29. -/
private theorem caseTwo_notExtinct_survives {q m : ℕ}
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

/-- Discarding a fixed prefix preserves limiting Cesaro density,
including when the summands are indicators of support visits.
Bienvenu–Cifuentes–Gimbert, Proposition 22, restart argument. -/
private theorem caseTwo_prefixAverage_tail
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

/-- An eventual exponential estimate and a uniform bound can be
combined into a positive-constant estimate valid at every time.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
private theorem caseTwo_eventualExp_global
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
                ring_nf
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


/-- The ith basis row is strictly positive on its singleton
support. Bienvenu–Cifuentes–Gimbert, Section 3.3. -/
private theorem caseTwo_basis_hasPosSupport {m : ℕ} (i : Fin m) :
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

/-- Almost every uniform input either extinguishes a basis support
or, after its first visit to F, aligns that basis row with a
reference supported on F and contracts their Hilbert distance
exponentially at every subsequent time. The exponential rate is
selected by the positive visit frequency and the strict contraction
of the pseudo-mixing word; no comparison is made before the hit.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, Claim 5. -/
theorem caseTwo_firstHit_exponential_ae {q m : ℕ}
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
    ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
      ∀ i : Fin m,
        (∃ t : ℕ,
          (supportSelector M).run {i} (prefixList x t) = ∅ ∧
            ∀ n : ℕ, t ≤ n →
              (supportSelector M).run {i} (prefixList x n) = ∅) ∨
        ∃ t : ℕ, ∃ C κ : ℝ,
          (supportSelector M).run {i} (prefixList x t) = F ∧
            0 < C ∧ 0 < κ ∧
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
  filter_upwards [bottomVisitDensity_ae hq M F hreturn w] with x hx
  intro i
  by_cases hExtinct : ∃ t : ℕ,
      (supportSelector M).run {i} (prefixList x t) = ∅ ∧
        ∀ n : ℕ, t ≤ n →
          (supportSelector M).run {i} (prefixList x n) = ∅
  · exact Or.inl hExtinct
  · right
    obtain ⟨rho, hrho, hfreq⟩ := (hx i).resolve_left hExtinct
    let P : ℕ → Prop := caseTwoEligibleStart M F w x i
    have hFreqP :
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
          atTop (𝓝 rho) := by
      simpa only [P, caseTwoEligibleStart, Finset.sum_boole] using hfreq
    obtain ⟨t, hEligible⟩ :=
      caseTwo_positiveDensity_hasHit P rho hrho hFreqP
    have htF :
        (supportSelector M).run {i} (prefixList x t) = F :=
      (show caseTwoEligibleStart M F w x i t from hEligible).1
    let e : Fin m → ℝ :=
      fun j => if j = i then (1 : ℝ) else 0
    let u : Fin m → ℝ := windowContractionRow M x e t
    let xs : ℕ → Fin q := fun k => x (t + k)
    have he : HasPosSupport ({i} : Finset (Fin m)) e :=
      caseTwo_basis_hasPosSupport i
    have hu : HasPosSupport F u :=
      (caseTwo_firstHit_alignment M hM F x i e y he hy t htF).1
    have hSurviveOriginal :=
      caseTwo_notExtinct_survives M x i hExtinct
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
      caseTwo_prefixAverage_tail t rho (fun k => rfl) hFreqSum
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
    obtain ⟨alpha, halpha, hEvent⟩ :=
      caseTwo_packedProjective_exponential M hM F hF w hw hpseudo
        u y hu hy xs hSurviveShift rho hrho hShiftFreq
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
          D n ≤ Real.exp (-alpha * (n : ℝ)) * HilbertDist F u y :=
      hEvent
    obtain ⟨Czero, hCzero, hAll⟩ :=
      caseTwo_eventualExp_global D (HilbertDist F u y) alpha
        halpha hA hUniform hEventD
    refine ⟨t, Czero * Real.exp (alpha * (t : ℝ)), alpha,
      htF, mul_pos hCzero (Real.exp_pos _), halpha,
      hSurviveOriginal, ?_⟩
    intro n htn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htn
    change HilbertDist (windowContractionSupport M {i} x (t + k))
      (windowContractionRow M x e (t + k))
      (windowContractionRow M xs y ((t + k) - t)) ≤
        (Czero * Real.exp (alpha * (t : ℝ))) *
          Real.exp (-alpha * ((t + k : ℕ) : ℝ))
    rw [caseTwo_firstHit_support_shift M {i} F x t htF k,
      caseTwo_firstHit_row_shift M x e t k, Nat.add_sub_cancel_left]
    change D k ≤
      (Czero * Real.exp (alpha * (t : ℝ))) *
        Real.exp (-alpha * ((t + k : ℕ) : ℝ))
    calc
      D k ≤ Czero * Real.exp (-alpha * (k : ℝ)) := hAll k
      _ = (Czero * Real.exp (alpha * (t : ℝ))) *
            Real.exp (-alpha * ((t + k : ℕ) : ℝ)) := by
        rw [Nat.cast_add]
        calc
          Czero * Real.exp (-alpha * (k : ℝ)) =
              Czero * Real.exp
                (alpha * (t : ℝ) +
                  -alpha * ((t : ℝ) + (k : ℝ))) := by
                    congr 1
                    ring_nf
          _ = (Czero * Real.exp (alpha * (t : ℝ))) *
                Real.exp
                  (-alpha * ((t : ℝ) + (k : ℝ))) := by
                    rw [Real.exp_add]
                    ring


/-- A strictly positive row on a nonempty support has positive
total mass. Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
private theorem caseTwo_posSupport_mass_pos {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    0 < RowMass u := by
  classical
  change 0 < ∑ j : Fin m, u j
  rw [Finset.sum_pos_iff_of_nonneg]
  · obtain ⟨j, hj⟩ := hE
    exact ⟨j, Finset.mem_univ j, hu.1 j hj⟩
  · intro j _
    exact caseTwo_posSupport_nonneg hu j

/-- The projective-to-Live transfer works before normalization:
an observed row of arbitrary positive mass and a stable reference
unit row with the same positive support satisfy the relative
Live estimate. Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_claimFive_rawHilbert {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u y : Fin m → ℝ)
    (hu : HasPosSupport E u) (hy : HasPosSupport E y)
    (hMassU : 0 < RowMass u) (hMassY : RowMass y = 1)
    (hStable : StableRow M y)
    (ε : ℝ) (hε : ε ≤ 1)
    (hHilbert : HilbertDist E u y ≤ ε) :
    rowLive M u ≤ ε * RowMass u := by
  let T : ℝ := RowMass u
  let v : Fin m → ℝ := fun j => T⁻¹ * u j
  have hv : HasPosSupport E v := by
    constructor
    · intro j hj
      change 0 < T⁻¹ * u j
      exact mul_pos (inv_pos.mpr hMassU) (hu.1 j hj)
    · intro j hj
      change T⁻¹ * u j = 0
      rw [hu.2 j hj, mul_zero]
  have hMassV : RowMass v = 1 := by
    change (∑ j : Fin m, T⁻¹ * u j) = 1
    rw [← Finset.mul_sum]
    change T⁻¹ * T = 1
    exact inv_mul_cancel₀ hMassU.ne'
  have hScale : HilbertDist E v y = HilbertDist E u y := by
    have hh := hilbert_scale E u y hu hy T⁻¹ 1
      (inv_pos.mpr hMassU) (by norm_num)
    simpa only [v, one_mul] using hh
  have hUnit :
      rowLive M v ≤ ε :=
    caseTwo_claimFive_of_hilbert M E hE v y hv hy hMassV
      hMassY hStable ε hε (by rw [hScale]; exact hHilbert)
  have hRecon : (fun j => T * v j) = u := by
    funext j
    change T * (T⁻¹ * u j) = u j
    calc
      T * (T⁻¹ * u j) = (T⁻¹ * T) * u j := by ring
      _ = u j := by rw [inv_mul_cancel₀ hMassU.ne', one_mul]
  have hHom : rowLive M u = T * rowLive M v := by
    calc
      rowLive M u = rowLive M (fun j => T * v j) :=
        congrArg (rowLive M) hRecon.symm
      _ = T * rowLive M v :=
        rowLive_homogeneous M v
          (caseTwo_posSupport_nonneg hv) T hMassU.le
  calc
    rowLive M u = T * rowLive M v := hHom
    _ ≤ T * ε := mul_le_mul_of_nonneg_left hUnit hMassU.le
    _ = ε * RowMass u := by
      dsimp [T]
      ring

/-- From the first-hit exponential comparison, the immortal
reference supplies the Claim 5 relative Live estimate at every
time when the exponential error is at most one. The reference
mass and stability follow from the risk-zero immortal-cone
hypothesis and hold after every finite word.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, Claim 5. -/
theorem caseTwo_claimFive_exponential_ae {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (y : Fin m → ℝ) (hy : HasPosSupport F y)
    (hyUnit : RowMass y = 1)
    (hRisk : ∀ w : List (Fin q),
      0 < RowMass (Matrix.vecMul y (wordMatrixList M w)) →
        wordRisk M
          ((RowMass (Matrix.vecMul y (wordMatrixList M w)))⁻¹ •
            Matrix.vecMul y (wordMatrixList M w)) = 0)
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
      ∀ i : Fin m,
        (∃ t : ℕ,
          (supportSelector M).run {i} (prefixList x t) = ∅ ∧
            ∀ n : ℕ, t ≤ n →
              (supportSelector M).run {i} (prefixList x n) = ∅) ∨
        ∃ t : ℕ, ∃ C κ : ℝ,
          (supportSelector M).run {i} (prefixList x t) = F ∧
            0 < C ∧ 0 < κ ∧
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
  filter_upwards
    [caseTwo_firstHit_exponential_ae hq M hM F hF w hw
      hpseudo y hy hreturn] with x hx
  intro i
  rcases hx i with hDead |
    ⟨t, C, κ, htF, hC, hκ, hAlive, hDistance⟩
  · exact Or.inl hDead
  · right
    refine ⟨t, C, κ, htF, hC, hκ, ?_⟩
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
        x e (caseTwo_basis_hasPosSupport i) (t + k)
    have hShift : E = windowContractionSupport M F xs k :=
      caseTwo_firstHit_support_shift M {i} F x t htF k
    have hv : HasPosSupport E v := by
      rw [hShift]
      exact caseTwo_window_hasPosSupport M hM F xs y hy k
    have hMassU : 0 < RowMass u :=
      caseTwo_posSupport_mass_pos E hE u hu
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

end Agafonov
