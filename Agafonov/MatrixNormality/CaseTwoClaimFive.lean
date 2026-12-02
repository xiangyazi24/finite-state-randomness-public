import Agafonov.MatrixNormality.WindowContraction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- A nonempty common positive support contains a coordinate where
the first unit row is at least the second.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2,
the projective comparison preceding Claim 5. -/
private theorem caseTwo_unitRows_exists_ge {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (hMassU : RowMass u = 1) (hMassV : RowMass v = 1) :
    ∃ i ∈ E, v i ≤ u i := by
  classical
  by_contra hn
  have hlt : ∀ i ∈ E, u i < v i := by
    intro i hi
    have hnot : ¬ v i ≤ u i := by
      intro hle
      exact hn ⟨i, hi, hle⟩
    exact lt_of_not_ge hnot
  have hsum : (∑ i : Fin m, u i) < ∑ i : Fin m, v i := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i ∈ E
      · exact (hlt i hi).le
      · rw [hu.2 i hi, hv.2 i hi]
    · obtain ⟨i, hi⟩ := hE
      exact ⟨i, Finset.mem_univ i, hlt i hi⟩
  change RowMass u < RowMass v at hsum
  rw [hMassU, hMassV] at hsum
  exact (lt_irrefl (1 : ℝ)) hsum

/-- Small Hilbert distance between unit rows on the same nonempty
positive support supplies a componentwise stable-reference minorant.
This is the projective-to-Live interface in
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_hilbert_minorant {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (hMassU : RowMass u = 1) (hMassV : RowMass v = 1)
    (ε : ℝ)
    (hHilbert : HilbertDist E u v ≤ ε) :
    ∀ i : Fin m, (1 - ε) * v i ≤ u i := by
  classical
  let f : Fin m → ℝ := fun i => Real.log (u i / v i)
  let A : ℝ := E.sup' hE f
  let B : ℝ := E.inf' hE f
  have hOsc : A - B ≤ ε := by
    change (if h : E.Nonempty then
      E.sup' h (fun i => Real.log (u i / v i)) -
        E.inf' h (fun i => Real.log (u i / v i)) else 0) ≤ ε at hHilbert
    simpa only [dif_pos hE] using hHilbert
  obtain ⟨j, hj, hju⟩ :=
    caseTwo_unitRows_exists_ge E hE u v hu hv hMassU hMassV
  have hratio : 1 ≤ u j / v j :=
    (one_le_div (hv.1 j hj)).mpr hju
  have hfpos : 0 ≤ f j := Real.log_nonneg hratio
  have hApos : 0 ≤ A := hfpos.trans (Finset.le_sup' f hj)
  have hBbound : -ε ≤ B := by linarith
  have hExpLower : 1 - ε ≤ Real.exp (-ε) := by
    have hh := Real.add_one_le_exp (-ε)
    linarith
  intro i
  by_cases hi : i ∈ E
  · have hlogLower : -ε ≤ f i := by
      exact hBbound.trans (Finset.inf'_le f hi)
    have hExp : Real.exp (-ε) ≤ u i / v i := by
      have he := Real.exp_le_exp.mpr hlogLower
      have hlogExp : Real.exp (f i) = u i / v i := by
        dsimp [f]
        exact Real.exp_log (div_pos (hu.1 i hi) (hv.1 i hi))
      rw [hlogExp] at he
      exact he
    calc
      (1 - ε) * v i ≤ Real.exp (-ε) * v i :=
        mul_le_mul_of_nonneg_right hExpLower (hv.1 i hi).le
      _ ≤ u i := (le_div_iff₀ (hv.1 i hi)).mp hExp
  · rw [hv.2 i hi, hu.2 i hi]
    simp

/-- The Hilbert estimate and the compiled stable-cone Live transfer
give a relative Live bound for unit rows.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_claimFive_of_hilbert {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (hMassU : RowMass u = 1) (hMassV : RowMass v = 1)
    (hStable : StableRow M v)
    (ε : ℝ) (hε : ε ≤ 1)
    (hHilbert : HilbertDist E u v ≤ ε) :
    rowLive M u ≤ ε := by
  have hNonneg : NonnegRow u := by
    intro i
    by_cases hi : i ∈ E
    · exact (hu.1 i hi).le
    · rw [hu.2 i hi]
  have hdom :=
    caseTwo_hilbert_minorant E hE u v hu hv hMassU hMassV ε hHilbert
  have hsame : RowMass v = RowMass u := hMassV.trans hMassU.symm
  have hbound :=
    caseTwo_claimFive_liveTransfer M u v hNonneg hStable
      hsame ε hε hdom
  simpa only [hMassU, mul_one] using hbound

/-- The compiled bottom-visit dichotomy and the completed-window
packing together hold almost surely, simultaneously for all singleton
starts. On the surviving branch the windows have positive lower
density and are pairwise disjoint.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_packedWindows_ae {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F)
    (hw : 0 < w.length) :
    ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
      ∀ i : Fin m, BottomVisitOrExtinct M F w x i ∧
        (¬ ∃ t : ℕ,
          (supportSelector M).run {i} (prefixList x t) = ∅ ∧
            ∀ n : ℕ, t ≤ n →
              (supportSelector M).run {i} (prefixList x n) = ∅) →
        ∃ rho : ℝ, 0 < rho ∧
          ∀ epsilon : ℝ, 0 < epsilon →
            ∀ᶠ N : ℕ in atTop,
              ∃ S : Finset ℕ,
                (∀ n ∈ S,
                  caseTwoEligibleStart M F w x i n ∧
                    n + w.length ≤ N) ∧
                (∀ a ∈ S, ∀ b ∈ S,
                  a < b → a + w.length ≤ b) ∧
                rho / (w.length : ℝ) - epsilon ≤
                  (S.card : ℝ) / (N : ℝ) := by
  filter_upwards [bottomVisitDensity_ae hq M F hreturn w] with x hx
  intro i hpair
  exact caseTwo_packedSupportWindows M F w x i hw hpair.1 hpair.2

/-- A length-N projective certificate has either an extinct row or
a normalized common-support comparison to a stable unit row.
It is the finite-word event whose asymptotic probability must be
obtained from packed pseudo-mixing contractions in Claim 5. -/
private def caseTwoProjectiveGood {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (z : Fin N → Fin q) : Prop :=
  ∀ i : Fin m,
    ((wordMatrix M z) i = (0 : Fin m → ℝ)) ∨
      ∃ (E : Finset (Fin m)) (u v : Fin m → ℝ),
        E.Nonempty ∧
          HasPosSupport E u ∧ HasPosSupport E v ∧
          RowMass u = 1 ∧ RowMass v = 1 ∧
          StableRow M v ∧
          0 < RowMass ((wordMatrix M z) i) ∧
          (wordMatrix M z) i =
            (RowMass ((wordMatrix M z) i)) • u ∧
          HilbertDist E u v ≤ ε

/-- The normalized projective certificate entails Claim 5's
relative Live estimate for every basis row of that word, including
the extinct branch.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_projectiveGood_implies_claimFive {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (hε : ε ≤ 1) (z : Fin N → Fin q)
    (hz : caseTwoProjectiveGood M ε z) :
    ∀ i : Fin m,
      rowLive M ((wordMatrix M z) i) ≤
        ε * RowMass ((wordMatrix M z) i) := by
  classical
  intro i
  rcases hz i with hzero |
      ⟨E, u, v, hE, hu, hv, hMassU, hMassV,
        hStable, hPos, hScale, hHilbert⟩
  · have hzeroLive : rowLive M (0 : Fin m → ℝ) = 0 :=
      (rowLive_eq_zero_iff M _ (fun _ => le_rfl)).mpr
        (stableRow_zero M)
    rw [hzero]
    simp [hzeroLive, RowMass]
  · let T : ℝ := RowMass ((wordMatrix M z) i)
    have hNonneg : NonnegRow u := by
      intro j
      by_cases hj : j ∈ E
      · exact (hu.1 j hj).le
      · rw [hu.2 j hj]
    have hProj :=
      caseTwo_claimFive_of_hilbert M E hE u v hu hv
        hMassU hMassV hStable ε hε hHilbert
    have hHom :
        rowLive M ((wordMatrix M z) i) =
          T * rowLive M u := by
      calc
        rowLive M ((wordMatrix M z) i) =
            rowLive M (T • u) :=
          congrArg (rowLive M) hScale
        _ = T * rowLive M u := by
          change rowLive M (fun j => T * u j) = T * rowLive M u
          exact rowLive_homogeneous M u hNonneg T hPos.le
    calc
      rowLive M ((wordMatrix M z) i) =
          T * rowLive M u := hHom
      _ ≤ T * ε := mul_le_mul_of_nonneg_left hProj hPos.le
      _ = ε * RowMass ((wordMatrix M z) i) := by
        dsimp [T]
        ring

/-- Uniform finite-word probability is monotone under implication
of events. This keeps the normalizing denominator q^N explicit. -/
private theorem caseTwo_wordProb_mono {q N : ℕ}
    (hq : 0 < q)
    {P Q : (Fin N → Fin q) → Prop}
    (hPQ : ∀ z, P z → Q z) :
    wordProb N P ≤ wordProb N Q := by
  classical
  have hsubset :
      (Finset.univ.filter P) ⊆ (Finset.univ.filter Q) := by
    intro z hz
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1,
        hPQ z (Finset.mem_filter.mp hz).2⟩
  have hcard :
      ((Finset.univ.filter P).card : ℝ) ≤
        ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  unfold wordProb
  exact div_le_div_of_nonneg_right hcard (pow_pos hqReal N).le

/-- A high-probability family of projective certificates implies
the finite-word probability estimate of Claim 5, with no extra
failure event for the Live transfer.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_claimFive_of_projectiveProbability {q m N : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (ε δ : ℝ) (hε : ε ≤ 1)
    (hcert : 1 - δ ≤
      wordProb N (caseTwoProjectiveGood M ε)) :
    1 - δ ≤ wordProb N
      (fun z : Fin N → Fin q =>
        ∀ i : Fin m,
          rowLive M ((wordMatrix M z) i) ≤
            ε * RowMass ((wordMatrix M z) i)) := by
  exact hcert.trans
    (caseTwo_wordProb_mono hq
      (fun z hz =>
        caseTwo_projectiveGood_implies_claimFive M ε hε z hz))

/-- If each basis row meets an event with probability at least
1-δ, all finitely many basis rows meet it simultaneously with
probability at least 1-mδ; independence is not assumed.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 7. -/
private theorem caseTwo_wordProb_forall_basis {q m N : ℕ}
    (hq : 0 < q)
    (P : Fin m → (Fin N → Fin q) → Prop)
    (δ : ℝ)
    (hP : ∀ i : Fin m, 1 - δ ≤ wordProb N (P i)) :
    1 - (m : ℝ) * δ ≤
      wordProb N (fun z => ∀ i : Fin m, P i z) := by
  classical
  let U : Finset (Fin N → Fin q) := Finset.univ
  let G : Finset (Fin N → Fin q) :=
    U.filter (fun z => ∀ i : Fin m, P i z)
  let D : Finset (Fin N → Fin q) :=
    U.filter (fun z => ¬ ∀ i : Fin m, P i z)
  let Bad : Fin m → Finset (Fin N → Fin q) :=
    fun i => U.filter (fun z => ¬ P i z)
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) ^ N := pow_pos hqReal N
  have hU : U.card = q ^ N := by simp [U]
  have hsplit (i : Fin m) :
      ((U.filter (P i)).card + (Bad i).card) = q ^ N := by
    simpa only [Bad, hU] using
      (Finset.card_filter_add_card_filter_not (s := U) (P i))
  have hBadBound (i : Fin m) :
      ((Bad i).card : ℝ) ≤ δ * (q : ℝ) ^ N := by
    have hi := hP i
    change 1 - δ ≤
      (((U.filter (P i)).card : ℝ) / (q : ℝ) ^ N) at hi
    have hgood :
        (1 - δ) * (q : ℝ) ^ N ≤
          ((U.filter (P i)).card : ℝ) :=
      (le_div_iff₀ hden).mp hi
    have hcast :
        ((U.filter (P i)).card : ℝ) +
          ((Bad i).card : ℝ) = (q : ℝ) ^ N := by
      exact_mod_cast hsplit i
    nlinarith
  have hcover :
      D ⊆ Finset.univ.biUnion (fun i : Fin m => Bad i) := by
    intro z hz
    have hnot : ¬ ∀ i : Fin m, P i z :=
      (Finset.mem_filter.mp hz).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, hi⟩⟩
  have hD :
      (D.card : ℝ) ≤
        (m : ℝ) * δ * (q : ℝ) ^ N := by
    have hNat :
        D.card ≤ ∑ i : Fin m, (Bad i).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hReal :
        (D.card : ℝ) ≤
          ∑ i : Fin m, ((Bad i).card : ℝ) := by
      exact_mod_cast hNat
    calc
      (D.card : ℝ) ≤
          ∑ i : Fin m, ((Bad i).card : ℝ) := hReal
      _ ≤ ∑ _i : Fin m, δ * (q : ℝ) ^ N :=
        Finset.sum_le_sum (fun i _ => hBadBound i)
      _ = (m : ℝ) * δ * (q : ℝ) ^ N := by
        simp [nsmul_eq_mul]
        ring
  have hcount : G.card + D.card = q ^ N := by
    simpa only [G, D, hU] using
      (Finset.card_filter_add_card_filter_not
        (s := U) (fun z => ∀ i : Fin m, P i z))
  have hG :
      (1 - (m : ℝ) * δ) * (q : ℝ) ^ N ≤
        (G.card : ℝ) := by
    have hcast :
        (G.card : ℝ) + (D.card : ℝ) =
          (q : ℝ) ^ N := by exact_mod_cast hcount
    nlinarith [hD]
  have hfinal := (le_div_iff₀ hden).mpr hG
  unfold wordProb
  refine hfinal.trans_eq ?_
  congr
  simp only [G, U]
  congr

/-- Once absolute Live estimates hold for the basis rows with high
probability, Claims 7–9 turn them into a simultaneous Live-to-Live
bound for every nonnegative row, with failure probability at most
mδ. This is the exact finite-word consequence of the compiled
basis-to-all-row theorem.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claims 7–9. -/
theorem caseTwo_claimNine_probability_of_basis {q m N : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C δ : ℝ) (hC : 0 ≤ C)
    (hbasis : ∀ i : Fin m,
      1 - δ ≤ wordProb N
        (fun z : Fin N → Fin q =>
          rowLive M ((wordMatrix M z) i) ≤ C)) :
    1 - (m : ℝ) * δ ≤
      wordProb N (fun z : Fin N → Fin q =>
        ∀ v : Fin m → ℝ, NonnegRow v →
          rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
            C * rowLive M v) := by
  have hall :
      1 - (m : ℝ) * δ ≤
        wordProb N (fun z : Fin N → Fin q =>
          ∀ i : Fin m, rowLive M ((wordMatrix M z) i) ≤ C) :=
    caseTwo_wordProb_forall_basis hq
      (fun i z => rowLive M ((wordMatrix M z) i) ≤ C)
      δ hbasis
  exact hall.trans
    (caseTwo_wordProb_mono hq (fun z hz =>
      caseTwo_claimNine_of_basis M hM C hC z hz))

/-- For two rows already aligned on a surviving bottom support, positive
density of completed pseudo-mixing windows gives an exponential Hilbert
bound with rate determined by the common contraction coefficient.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5 (26:18–27:07). -/
theorem caseTwo_packedProjective_exponential {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport F u) (hv : HasPosSupport F v)
    (x : ℕ → Fin q)
    (hSurvive : ∀ n : ℕ,
      (windowContractionSupport M F x n).Nonempty)
    (rho : ℝ) (hrho : 0 < rho)
    (hFreq : Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n =>
            windowContractionSupport M F x n = F ∧
              ∀ j : Fin w.length, x (n + j.val) = w.get j)).card : ℝ) /
          (N : ℝ))
      atTop (𝓝 rho)) :
    ∃ alpha : ℝ, 0 < alpha ∧
      ∀ᶠ N : ℕ in atTop,
        HilbertDist (windowContractionSupport M F x N)
          (windowContractionRow M x u N)
          (windowContractionRow M x v N) ≤
          Real.exp (-alpha * (N : ℝ)) * HilbertDist F u v := by
  classical
  obtain ⟨tau, htauPos, htauLt, hcontract⟩ :=
    window_pseudoMixes_contraction M hM F hF w hpseudo
  have hLength : (0 : ℝ) < (w.length : ℝ) := by
    exact_mod_cast hw
  let eps : ℝ := rho / (2 * (w.length : ℝ))
  have heps : 0 < eps := by
    dsimp [eps]
    exact div_pos hrho (mul_pos (by norm_num) hLength)
  have htauLog : Real.log tau < 0 := Real.log_neg htauPos htauLt
  let alpha : ℝ := eps * (-Real.log tau)
  have halpha : 0 < alpha := mul_pos heps (neg_pos.mpr htauLog)
  let P : ℕ → Prop := fun n =>
    windowContractionSupport M F x n = F ∧
      ∀ j : Fin w.length, x (n + j.val) = w.get j
  have hFreqP :
      Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
        atTop (𝓝 rho) := by
    have hfilter (N : ℕ) :
        (Finset.range N).filter P =
          (Finset.range N).filter
            (fun n =>
              windowContractionSupport M F x n = F ∧
                ∀ j : Fin w.length, x (n + j.val) = w.get j) := by
      ext n
      simp only [Finset.mem_filter]
      rfl
    have hEq :
        (fun N : ℕ =>
          (((Finset.range N).filter P).card : ℝ) / (N : ℝ)) =
        (fun N : ℕ =>
          (((Finset.range N).filter
            (fun n =>
              windowContractionSupport M F x n = F ∧
                ∀ j : Fin w.length,
                  x (n + j.val) = w.get j)).card : ℝ) / (N : ℝ)) := by
      funext N
      rw [hfilter N]
    rw [hEq]
    exact hFreq
  have hPacking :=
    caseTwo_pack_density w.length hw P rho (by convert hFreqP) eps heps
  have hSubtract : rho / (w.length : ℝ) - eps = eps := by
    dsimp [eps]
    ring
  refine ⟨alpha, halpha, ?_⟩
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
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hCardBound : eps * (N : ℝ) ≤ (S.card : ℝ) := by
    apply (le_div_iff₀ hNreal).mp
    rw [← hSubtract]
    exact hCompleted
  have hExponent :
      (S.card : ℝ) * Real.log tau ≤
        -alpha * (N : ℝ) := by
    calc
      (S.card : ℝ) * Real.log tau ≤
          (eps * (N : ℝ)) * Real.log tau :=
        mul_le_mul_of_nonpos_right hCardBound htauLog.le
      _ = -alpha * (N : ℝ) := by
        dsimp [alpha]
        ring
  have hPower :
      tau ^ S.card =
        Real.exp ((S.card : ℝ) * Real.log tau) := by
    rw [Real.exp_nat_mul, Real.exp_log htauPos]
  have hExpBound :
      tau ^ S.card ≤ Real.exp (-alpha * (N : ℝ)) := by
    rw [hPower]
    exact Real.exp_le_exp.mpr hExponent
  have hHilbert : 0 ≤ HilbertDist F u v :=
    hilbert_nonneg F hF u v
  have hPath :=
    window_packed_pathwise M hM F hF u v hu hv x
      hSurvive F w tau htauPos.le hcontract N S
      hStarts hSeparated hFit
  exact hPath.trans (mul_le_mul_of_nonneg_right hExpBound hHilbert)


/-- Exact positive support implies nonnegativity of the row.
Bienvenu–Cifuentes–Gimbert, Section 3.3. -/
private theorem caseTwo_posSupport_nonneg {m : ℕ}
    {E : Finset (Fin m)} {u : Fin m → ℝ}
    (hu : HasPosSupport E u) : NonnegRow u := by
  intro j
  by_cases hj : j ∈ E
  · exact (hu.1 j hj).le
  · rw [hu.2 j hj]

/-- The positive-coordinate finset of a supported row is its
declared support. Bienvenu–Cifuentes–Gimbert, Section 3.3. -/
private theorem caseTwo_posSupport_rowSupport {m : ℕ}
    {E : Finset (Fin m)} {u : Fin m → ℝ}
    (hu : HasPosSupport E u) : rowSupport u = E := by
  classical
  ext j
  simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    by_contra hn
    rw [hu.2 j hn] at hj
    exact (lt_irrefl (0 : ℝ)) hj
  · intro hj
    exact hu.1 j hj

/-- A nonnegative row is positive precisely on its computed
positive-coordinate support. Bienvenu–Cifuentes–Gimbert, Section 3.3. -/
private theorem caseTwo_rowSupport_posSupport {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u)
    (E : Finset (Fin m)) (hrow : rowSupport u = E) :
    HasPosSupport E u := by
  classical
  constructor
  · intro j hj
    have hjrow : j ∈ rowSupport u := by
      rw [hrow]
      exact hj
    simpa only [rowSupport, Finset.mem_filter, Finset.mem_univ,
      true_and] using hjrow
  · intro j hj
    have hn : ¬ 0 < u j := by
      intro hp
      have hjrow : j ∈ rowSupport u := by
        simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      rw [hrow] at hjrow
      exact hj hjrow
    exact le_antisymm (le_of_not_gt hn) (hu j)

/-- Nonnegative word matrices preserve nonnegativity of rows.
Bienvenu–Cifuentes–Gimbert, Section 3.3. -/
private theorem caseTwo_wordRow_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (u : Fin m → ℝ) (hu : NonnegRow u)
    (w : List (Fin q)) :
    NonnegRow (Matrix.vecMul u (wordMatrixList M w)) := by
  intro j
  change 0 ≤ ∑ k : Fin m, u k * wordMatrixList M w k j
  apply Finset.sum_nonneg
  intro k _
  have hW : 0 ≤ wordMatrixList M w k j := by
    have h := wordMatrix_nonneg M hM w.get k j
    rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at h
    exact h
  exact mul_nonneg (hu k) hW

/-- Every nonnegative row follows the support automaton throughout
a word, including the possibility of extinction.
Bienvenu–Cifuentes–Gimbert, Section 3.3, Lemma 12. -/
theorem caseTwo_window_hasPosSupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (x : ℕ → Fin q)
    (u : Fin m → ℝ) (hu : HasPosSupport E u)
    (n : ℕ) :
    HasPosSupport (windowContractionSupport M E x n)
      (windowContractionRow M x u n) := by
  have huNonneg : NonnegRow u := caseTwo_posSupport_nonneg hu
  have hAfterNonneg :
      NonnegRow (windowContractionRow M x u n) :=
    caseTwo_wordRow_nonneg M hM u huNonneg (prefixList x n)
  have hAfterSupport :
      rowSupport (windowContractionRow M x u n) =
        windowContractionSupport M E x n := by
    change rowSupport (Matrix.vecMul u
        (wordMatrixList M (prefixList x n))) =
      (supportSelector M).run E (prefixList x n)
    rw [← supportSelector_run_rowSupport M hM u huNonneg
      (prefixList x n), caseTwo_posSupport_rowSupport hu]
  exact caseTwo_rowSupport_posSupport
    _ hAfterNonneg _ hAfterSupport

/-- Once the original support run reaches F at time t, its future
support run is exactly the run from F on the shifted input.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_firstHit_support_shift {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E F : Finset (Fin m)) (x : ℕ → Fin q) (t : ℕ)
    (ht : (supportSelector M).run E (prefixList x t) = F)
    (n : ℕ) :
    windowContractionSupport M E x (t + n) =
      windowContractionSupport M F (fun k => x (t + k)) n := by
  change (supportSelector M).run E (prefixList x (t + n)) =
    (supportSelector M).run F (prefixList (fun k => x (t + k)) n)
  rw [prefix_add x t n, Selector.run_append, ht]

/-- The row itself obeys the same tail factorization as the support.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_firstHit_row_shift {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin q) (u : Fin m → ℝ)
    (t n : ℕ) :
    windowContractionRow M x u (t + n) =
      windowContractionRow M (fun k => x (t + k))
        (windowContractionRow M x u t) n := by
  simp only [windowContractionRow, prefix_add, wordMatrixList,
    List.map_append, List.prod_append, Matrix.vecMul_vecMul]

/-- Eligible window positions move by subtracting the first-hit
clock time; the future word is read at the same absolute positions.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_firstHit_window_shift {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q))
    (x : ℕ → Fin q) (i : Fin m) (t n : ℕ)
    (ht : (supportSelector M).run {i} (prefixList x t) = F) :
    caseTwoEligibleStart M F w x i (t + n) ↔
      windowContractionSupport M F (fun k => x (t + k)) n = F ∧
        ∀ j : Fin w.length, x (t + (n + j.val)) = w.get j := by
  unfold caseTwoEligibleStart
  change (windowContractionSupport M {i} x (t + n) = F ∧
      ∀ j : Fin w.length, x ((t + n) + j.val) = w.get j) ↔
    (windowContractionSupport M F (fun k => x (t + k)) n = F ∧
      ∀ j : Fin w.length, x (t + (n + j.val)) = w.get j)
  rw [caseTwo_firstHit_support_shift M {i} F x t ht n]
  simp only [Nat.add_assoc]

/-- After a first hit of F, the observed row and the immortal
reference evolve with identical positive supports at every future
time, without any comparison before the hit.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_firstHit_alignment {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (x : ℕ → Fin q) (i : Fin m)
    (u y : Fin m → ℝ)
    (hu : HasPosSupport ({i} : Finset (Fin m)) u)
    (hy : HasPosSupport F y) (t : ℕ)
    (ht : (supportSelector M).run {i} (prefixList x t) = F) :
    HasPosSupport F (windowContractionRow M x u t) ∧
      ∀ n : ℕ,
        rowSupport (windowContractionRow M x u (t + n)) =
          rowSupport (windowContractionRow M
            (fun k => x (t + k)) y n) := by
  have hAt := caseTwo_window_hasPosSupport
    M hM ({i} : Finset (Fin m)) x u hu t
  change HasPosSupport
    ((supportSelector M).run {i} (prefixList x t))
    (windowContractionRow M x u t) at hAt
  rw [ht] at hAt
  refine ⟨hAt, ?_⟩
  intro n
  have hObserved := caseTwo_window_hasPosSupport
    M hM ({i} : Finset (Fin m)) x u hu (t + n)
  have hReference := caseTwo_window_hasPosSupport
    M hM F (fun k => x (t + k)) y hy n
  calc
    rowSupport (windowContractionRow M x u (t + n)) =
        windowContractionSupport M {i} x (t + n) :=
      caseTwo_posSupport_rowSupport hObserved
    _ = windowContractionSupport M F
          (fun k => x (t + k)) n :=
      caseTwo_firstHit_support_shift M {i} F x t ht n
    _ = rowSupport (windowContractionRow M
          (fun k => x (t + k)) y n) :=
      (caseTwo_posSupport_rowSupport hReference).symm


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
                    ring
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

#print axioms Agafonov.caseTwo_hilbert_minorant
#print axioms Agafonov.caseTwo_claimFive_of_hilbert
#print axioms Agafonov.caseTwo_packedWindows_ae
#print axioms Agafonov.caseTwo_projectiveGood_implies_claimFive
#print axioms Agafonov.caseTwo_claimFive_of_projectiveProbability
#print axioms Agafonov.caseTwo_claimNine_probability_of_basis

#print axioms Agafonov.caseTwo_packedProjective_exponential
#print axioms Agafonov.caseTwo_window_hasPosSupport
#print axioms Agafonov.caseTwo_firstHit_support_shift
#print axioms Agafonov.caseTwo_firstHit_row_shift
#print axioms Agafonov.caseTwo_firstHit_window_shift
#print axioms Agafonov.caseTwo_firstHit_alignment
#print axioms Agafonov.caseTwo_firstHit_exponential_ae
#print axioms Agafonov.caseTwo_claimFive_rawHilbert
#print axioms Agafonov.caseTwo_claimFive_exponential_ae

