import Agafonov.MatrixNormality.ComponentTwoBlockEvents
import Agafonov.MatrixNormality.StableCapitalGrowth
import Agafonov.MatrixNormality.WordProbBasics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Component live induction

Bienvenu–Cifuentes–Gimbert (2026), Claim 10 (equation (10)). A dimension induction proving uniform exponential contraction of live capital.
The proof separates a nonleaking source component from a leaking one,
then extends the even-length estimate to all word lengths.
-/

namespace Agafonov

open scoped BigOperators
open Filter

/-- The same live-contraction event restricted to even word lengths.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, two-block argument. -/
def ComponentHasEvenLiveRate {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧
    ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        1 - η ≤ wordProb (N + N)
          (fun z : Fin (N + N) → Fin q =>
            ComponentGoodLive M β z)

/-- The initial even-length segment of a word with one extra final
letter. Bienvenu–Cifuentes–Gimbert (2026), Claim 10, parity step. -/
def coordEvenPrefix {q N : ℕ}
    (z : Fin ((N + N) + 1) → Fin q) :
    Fin (N + N) → Fin q :=
  fun i => z i.castSucc

private theorem component_exp_compare_left
    (βC βD : ℝ) (N : ℕ) :
    Real.exp (-βC * (N : ℝ)) ≤
      Real.exp (-(min βC βD) * (N : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right
    (min_le_left βC βD) (Nat.cast_nonneg N)
  linarith

private theorem component_exp_compare_right
    (βC βD : ℝ) (N : ℕ) :
    Real.exp (-βD * (N : ℝ)) ≤
      Real.exp (-(min βC βD) * (N : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right
    (min_le_right βC βD) (Nat.cast_nonneg N)
  linarith

private theorem component_absorb_prefactor
    (a c : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * Real.exp (-a * (N : ℝ)) ≤
        Real.exp (-(a / 2) * (N : ℝ)) := by
  have hlin : Tendsto
      (fun N : ℕ => (a / 2) * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos ha)
  have hexp : Tendsto
      (fun N : ℕ => Real.exp ((a / 2) * (N : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.1 (hexp.eventually_gt_atTop c)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hc : c ≤ Real.exp ((a / 2) * (N : ℝ)) :=
    le_of_lt (hN₀ N hN)
  calc
    c * Real.exp (-a * (N : ℝ)) ≤
        Real.exp ((a / 2) * (N : ℝ)) *
          Real.exp (-a * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = Real.exp (-(a / 2) * (N : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring

private theorem component_alphabet_absorb
    (q : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (q : ℝ) ≤ Real.exp (β * (k : ℝ) - β / 2) := by
  have hlin₀ : Tendsto
      (fun k : ℕ => β * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hβ
  have hlin : Tendsto
      (fun k : ℕ => β * (k : ℝ) - β / 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (Filter.tendsto_atTop_add_const_right atTop (-(β / 2)) hlin₀)
  have hexp : Tendsto
      (fun k : ℕ => Real.exp (β * (k : ℝ) - β / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.1 (hexp.eventually_gt_atTop (q : ℝ))
  exact ⟨K, fun k hk => le_of_lt (hK k hk)⟩

/-- In the nonleaking case, the two diagonal live estimates combine
to a full live estimate. The global maximal-stable peeling is used
to pass from a full-mass bound to a Live bound.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, nonleaking branch. -/
theorem coordNonLeak_goodWord {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hnoleak : ¬ coordLeaks M C)
    (βC βD : ℝ)
    (z : Fin N → Fin q)
    (hzC : ComponentGoodLive
      (coordRestrictFamily M C) βC z)
    (hzD : ComponentGoodLive
      (coordRestrictFamily M (coordComplement C)) βD z) :
    ComponentGoodLive M (min βC βD) z := by
  apply (rowLive_goodWord_iff M hM
    (Real.exp (-(min βC βD) * (N : ℝ)))
    (Real.exp_nonneg _) z).mp
  intro v hv
  let D := coordComplement C
  let A := coordRestrictFamily M C
  let B := coordRestrictFamily M D
  let vC := coordRestrictRow C v
  let vD := coordRestrictRow D v
  let W := wordMatrix M z
  let w := Matrix.vecMul v W
  have hvC : NonnegRow vC :=
    coordRestrictRow_nonneg C v hv
  have hvD : NonnegRow vD :=
    coordRestrictRow_nonneg D v hv
  have hW : ∀ i j, 0 ≤ W i j := by
    intro i j
    exact wordMatrix_nonneg M hM z i j
  have hw : NonnegRow w := by
    intro j
    change 0 ≤ ∑ i : Fin m, v i * W i j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (hW i j))
  have hact := coordSource_word_row_action M hM C hC v z
  have htrans := coordNonLeak_word_transfer_zero M hM C hnoleak z
  have hCout :
      coordRestrictRow C w =
        Matrix.vecMul vC (wordMatrix A z) := by
    simpa [w, W, vC, A] using hact.1
  have hDout :
      coordRestrictRow D w =
        Matrix.vecMul vD (wordMatrix B z) := by
    have h := hact.2
    rw [htrans] at h
    simpa [w, W, vD, B, D] using h
  have hblock :=
    coordLive_blockDiagonal_le M hM C hC hnoleak w hw
  have hCbound :
      rowLive A (coordRestrictRow C w) ≤
        Real.exp (-βC * (N : ℝ)) * rowLive A vC := by
    rw [hCout]
    exact hzC vC hvC
  have hDbound :
      rowLive B (coordRestrictRow D w) ≤
        Real.exp (-βD * (N : ℝ)) * rowLive B vD := by
    rw [hDout]
    exact hzD vD hvD
  have hEC :=
    component_exp_compare_left βC βD N
  have hED :=
    component_exp_compare_right βC βD N
  have hLA : 0 ≤ rowLive A vC := rowLive_nonneg A vC hvC
  have hLB : 0 ≤ rowLive B vD := rowLive_nonneg B vD hvD
  have hMassC := coordRowLive_le_mass A vC hvC
  have hMassD := coordRowLive_le_mass B vD hvD
  have hweak :
      rowLive M w ≤
        Real.exp (-(min βC βD) * (N : ℝ)) * RowMass v := by
    calc
      rowLive M w ≤
          rowLive A (coordRestrictRow C w) +
            rowLive B (coordRestrictRow D w) := hblock
      _ ≤ Real.exp (-βC * (N : ℝ)) * rowLive A vC +
          Real.exp (-βD * (N : ℝ)) * rowLive B vD :=
        add_le_add hCbound hDbound
      _ ≤ Real.exp (-(min βC βD) * (N : ℝ)) *
            rowLive A vC +
          Real.exp (-(min βC βD) * (N : ℝ)) *
            rowLive B vD := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hEC hLA)
          (mul_le_mul_of_nonneg_right hED hLB)
      _ = Real.exp (-(min βC βD) * (N : ℝ)) *
            (rowLive A vC + rowLive B vD) := by ring
      _ ≤ Real.exp (-(min βC βD) * (N : ℝ)) *
            (RowMass vC + RowMass vD) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add hMassC hMassD) (Real.exp_nonneg _)
      _ = Real.exp (-(min βC βD) * (N : ℝ)) * RowMass v := by
        rw [coordRowMass_split C v]
  exact hweak

/-- Nonleaking source and complement rates combine by intersecting
their two good-word events. No independence is used.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, nonleaking branch. -/
theorem coordNonLeak_hasLiveRate {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hnoleak : ¬ coordLeaks M C)
    (hRateC : ComponentHasLiveRate
      (coordRestrictFamily M C))
    (hRateD : ComponentHasLiveRate
      (coordRestrictFamily M (coordComplement C))) :
    ComponentHasLiveRate M := by
  obtain ⟨βC, hβC, hPC⟩ := hRateC
  obtain ⟨βD, hβD, hPD⟩ := hRateD
  refine ⟨min βC βD, lt_min hβC hβD, ?_⟩
  intro η hη
  have hηhalf : 0 < η / 2 := by linarith
  obtain ⟨NC, hNC⟩ := hPC (η / 2) hηhalf
  obtain ⟨ND, hND⟩ := hPD (η / 2) hηhalf
  refine ⟨max NC ND, ?_⟩
  intro N hN
  have hNCN : NC ≤ N := le_trans (le_max_left NC ND) hN
  have hNDN : ND ≤ N := le_trans (le_max_right NC ND) hN
  have hboth := wordProb_and_ge hq
    (fun z => ComponentGoodLive (coordRestrictFamily M C) βC z)
    (fun z => ComponentGoodLive
      (coordRestrictFamily M (coordComplement C)) βD z)
    (η / 2) (η / 2) (hNC N hNCN) (hND N hNDN)
  have hbudget : 1 - (η / 2 + η / 2) = 1 - η := by ring
  rw [hbudget] at hboth
  apply hboth.trans
  apply wordProb_mono hq
  intro z hz
  exact coordNonLeak_goodWord M hM C hC hnoleak
    βC βD z hz.1 hz.2

/-- On the four-event intersection, the two-block Live estimate
has a fixed exponential rate after absorbing its prefactor.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, leaking branch. -/
theorem coordLeak_hasEvenLiveRate {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hRateC : ComponentHasMassRate
      (coordRestrictFamily M C))
    (hRateD : ComponentHasLiveRate
      (coordRestrictFamily M (coordComplement C))) :
    ComponentHasEvenLiveRate M := by
  obtain ⟨βC, hβC, hPC⟩ := hRateC
  obtain ⟨βD, hβD, hPD⟩ := hRateD
  let a := min βC βD
  have ha : 0 < a := lt_min hβC hβD
  refine ⟨a / 4, by dsimp [a]; linarith, ?_⟩
  intro η hη
  let δ : ℝ := η / (2 * (m : ℝ) + 2)
  have hden : 0 < 2 * (m : ℝ) + 2 := by positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hη hden
  obtain ⟨NC, hNC⟩ := hPC δ hδ
  obtain ⟨ND, hND⟩ := hPD δ hδ
  obtain ⟨NA, hNA⟩ := component_absorb_prefactor a (2 / δ) ha
  let N₀ := max NC (max ND NA)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hNCN : NC ≤ N :=
    le_trans (le_max_left NC (max ND NA)) hN
  have hNDN : ND ≤ N :=
    le_trans (le_trans (le_max_left ND NA)
      (le_max_right NC (max ND NA))) hN
  have hNAN : NA ≤ N :=
    le_trans (le_trans (le_max_right ND NA)
      (le_max_right NC (max ND NA))) hN
  have hFour := coordFourEvents_probability hq M hM hsf C
    δ βC βD hδ (hNC N hNCN) (hND N hNDN)
  have hgood :
      ∀ z : Fin (N + N) → Fin q,
        ComponentFourGood M C δ βC βD z →
          ComponentGoodLive M (a / 4) z := by
    intro z hz v hv
    have htwo :=
      coordLeak_twoBlock_live_bound M hM C hC
        δ βC βD hδ z hz v hv
    have hpref := hNA N hNAN
    have hLive : 0 ≤ rowLive M v := rowLive_nonneg M v hv
    calc
      rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
          (2 / δ) *
            Real.exp (-a * (N : ℝ)) * rowLive M v := by
              exact htwo
      _ ≤ Real.exp (-(a / 2) * (N : ℝ)) * rowLive M v :=
        mul_le_mul_of_nonneg_right hpref hLive
      _ = Real.exp (-(a / 4) * ((N + N : ℕ) : ℝ)) *
          rowLive M v := by
        congr 1
        push_cast
        ring
  have hbudget :
      1 - (2 * (m : ℝ) + 2) * δ = 1 - η := by
    dsimp [δ]
    field_simp [hden.ne']
  calc
    1 - η = 1 - (2 * (m : ℝ) + 2) * δ := hbudget.symm
    _ ≤ wordProb (N + N)
        (fun z => ComponentFourGood M C δ βC βD z) := hFour
    _ ≤ wordProb (N + N) (fun z => ComponentGoodLive M (a / 4) z) :=
      wordProb_mono hq hgood

/-- The product of a word and its final letter is the word product
followed by that letter's matrix.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, parity step. -/
theorem coordWordMatrix_snoc {q m K : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (z : Fin (K + 1) → Fin q) :
    wordMatrix M z =
      wordMatrix M
        (fun i : Fin K => z i.castSucc) *
          M (z (Fin.last K)) := by
  change (List.ofFn
      (fun i : Fin (Nat.succ K) => M (z i))).prod =
    (List.ofFn
      (fun i : Fin K => M (z i.castSucc))).prod *
        M (z (Fin.last K))
  rw [List.ofFn_succ', List.prod_concat]

/-- A uniformly sampled word of length N+1 has a uniformly sampled
length-N prefix. The last letter contributes a constant fibre of q.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, parity step. -/
theorem coordWordProb_evenPrefix {q N : ℕ}
    (hq : 0 < q)
    (P : (Fin (N + N) → Fin q) → Prop) :
    wordProb ((N + N) + 1)
      (fun z => P (coordEvenPrefix z)) =
        wordProb (N + N) P := by
  classical
  have hprefix (z : Fin ((N + N) + 1) → Fin q) :
      coordEvenPrefix z = Fin.init z := by
    funext i
    rfl
  let e :
      {z : Fin ((N + N) + 1) → Fin q //
        P (coordEvenPrefix z)} ≃
      ({u : Fin (N + N) → Fin q // P u} × Fin q) :=
    { toFun := fun z =>
        ⟨⟨Fin.init z.1, by
            rw [← hprefix z.1]
            exact z.2⟩,
          z.1 (Fin.last (N + N))⟩
      invFun := fun p =>
        ⟨Fin.snoc p.1.1 p.2, by
          rw [hprefix]
          simpa using p.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        exact Fin.snoc_init_self z.1
      right_inv := by
        intro p
        apply Prod.ext
        · apply Subtype.ext
          simp only [Fin.init_snoc]
        · simp only [Fin.snoc_last] }
  have hcard :
      (Finset.univ.filter
        (fun z : Fin ((N + N) + 1) → Fin q =>
          P (coordEvenPrefix z))).card =
        q * (Finset.univ.filter P).card := by
    calc
      _ = Fintype.card
          {z : Fin ((N + N) + 1) → Fin q //
            P (coordEvenPrefix z)} := by
              exact (Fintype.card_subtype
                (fun z : Fin ((N + N) + 1) → Fin q =>
                  P (coordEvenPrefix z))).symm
      _ = Fintype.card
          ({u : Fin (N + N) → Fin q // P u} × Fin q) :=
        Fintype.card_congr e
      _ = Fintype.card {u : Fin (N + N) → Fin q // P u} * q := by simp
      _ = q * (Finset.univ.filter P).card := by
        rw [Fintype.card_subtype]
        exact Nat.mul_comm _ _
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow : (q : ℝ) ^ (N + N) ≠ 0 :=
    pow_ne_zero _ hqR
  change
    ((Finset.univ.filter
      (fun z : Fin ((N + N) + 1) → Fin q =>
        P (coordEvenPrefix z))).card : ℝ) /
        (q : ℝ) ^ ((N + N) + 1) =
    ((Finset.univ.filter P).card : ℝ) /
      (q : ℝ) ^ (N + N)
  rw [hcard, Nat.cast_mul, pow_succ]
  field_simp [hqR, hpow]

/-- The fixed even-length rate extends to every length. A final
letter costs at most the alphabet factor q by the one-letter
Live-growth estimate.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, odd-length step. -/
theorem coordEvenRate_toFull {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (hEven : ComponentHasEvenLiveRate M) :
    ComponentHasLiveRate M := by
  obtain ⟨βE, hβE, hProb⟩ := hEven
  let β : ℝ := βE / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβle : β ≤ βE := by dsimp [β]; linarith
  obtain ⟨Kodd, hKodd⟩ :=
    component_alphabet_absorb q βE hβE
  refine ⟨β, hβ, ?_⟩
  intro η hη
  obtain ⟨Keven, hKeven⟩ := hProb η hη
  let K := max Keven Kodd
  refine ⟨K + K, ?_⟩
  intro n hn
  let k := n / 2
  have hk : K ≤ k := by omega
  have hKevenBound : Keven ≤ k :=
    le_trans (le_max_left Keven Kodd) hk
  have hKoddBound : Kodd ≤ k :=
    le_trans (le_max_right Keven Kodd) hk
  have hparity : n = k + k ∨ n = (k + k) + 1 := by omega
  have hmono {L : ℕ} (z : Fin L → Fin q)
      (hz : ComponentGoodLive M βE z) :
      ComponentGoodLive M β z := by
    intro v hv
    have hexp :
        Real.exp (-βE * (L : ℝ)) ≤
          Real.exp (-β * (L : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hβle (Nat.cast_nonneg L)
      linarith
    exact (hz v hv).trans
      (mul_le_mul_of_nonneg_right hexp (rowLive_nonneg M v hv))
  rcases hparity with heven | hodd
  · rw [heven]
    exact (hKeven k hKevenBound).trans
      (wordProb_mono hq (fun z hz => hmono z hz))
  · rw [hodd]
    have hprefixProb :
        1 - η ≤ wordProb (k + k)
          (fun u => ComponentGoodLive M βE u) :=
      hKeven k hKevenBound
    have hprojected :
        1 - η ≤ wordProb ((k + k) + 1)
          (fun z => ComponentGoodLive M βE (coordEvenPrefix z)) := by
      rw [coordWordProb_evenPrefix hq
        (fun u => ComponentGoodLive M βE u)]
      exact hprefixProb
    have hoddGood :
        ∀ z : Fin ((k + k) + 1) → Fin q,
          ComponentGoodLive M βE (coordEvenPrefix z) →
            ComponentGoodLive M β z := by
      intro z hz v hv
      let p := coordEvenPrefix z
      let a := z (Fin.last (k + k))
      have hWp : ∀ i j, 0 ≤ wordMatrix M p i j :=
        wordMatrix_nonneg M hM p
      have hvp : NonnegRow (Matrix.vecMul v (wordMatrix M p)) := by
        intro j
        change 0 ≤ ∑ i : Fin m, v i * wordMatrix M p i j
        exact Finset.sum_nonneg
          (fun i _ => mul_nonneg (hv i) (hWp i j))
      have hprefix := hz v hv
      have hrow :
          Matrix.vecMul v (wordMatrix M z) =
            Matrix.vecMul
              (Matrix.vecMul v (wordMatrix M p)) (M a) := by
        calc
          Matrix.vecMul v (wordMatrix M z) =
              Matrix.vecMul v (wordMatrix M p * M a) := by
                rw [coordWordMatrix_snoc M z]
                rfl
          _ = Matrix.vecMul
              (Matrix.vecMul v (wordMatrix M p)) (M a) := by
                rw [← Matrix.vecMul_vecMul]
      have hgrowth := rowLive_word_growth M hM hsf
        (Matrix.vecMul v (wordMatrix M p)) hvp
        (fun _ : Fin 1 => a)
      have hgrowth' :
          rowLive M
            (Matrix.vecMul
              (Matrix.vecMul v (wordMatrix M p)) (M a)) ≤
            (q : ℝ) *
              rowLive M (Matrix.vecMul v (wordMatrix M p)) := by
        simpa [wordMatrix] using hgrowth
      have hqExp : (q : ℝ) ≤
          Real.exp (βE * (k : ℝ) - βE / 2) :=
        hKodd k hKoddBound
      have hfactor :
          (q : ℝ) * Real.exp (-βE * ((k + k : ℕ) : ℝ)) ≤
            Real.exp (-β * (((k + k) + 1 : ℕ) : ℝ)) := by
        calc
          (q : ℝ) * Real.exp (-βE * ((k + k : ℕ) : ℝ)) ≤
              Real.exp (βE * (k : ℝ) - βE / 2) *
                Real.exp (-βE * ((k + k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hqExp (Real.exp_nonneg _)
          _ = Real.exp (-β * (((k + k) + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            dsimp [β]
            push_cast
            ring
      have hLive : 0 ≤ rowLive M v := rowLive_nonneg M v hv
      rw [hrow]
      calc
        rowLive M
            (Matrix.vecMul
              (Matrix.vecMul v (wordMatrix M p)) (M a)) ≤
            (q : ℝ) *
              rowLive M (Matrix.vecMul v (wordMatrix M p)) :=
          hgrowth'
        _ ≤ (q : ℝ) *
            (Real.exp (-βE * ((k + k : ℕ) : ℝ)) *
              rowLive M v) :=
          mul_le_mul_of_nonneg_left hprefix (Nat.cast_nonneg q)
        _ = ((q : ℝ) *
              Real.exp (-βE * ((k + k : ℕ) : ℝ))) *
              rowLive M v := by ring
        _ ≤ Real.exp (-β * (((k + k) + 1 : ℕ) : ℝ)) *
              rowLive M v :=
          mul_le_mul_of_nonneg_right hfactor hLive
    exact hprojected.trans (wordProb_mono hq hoddGood)

/-- Strong induction on the number of coordinates proves Claim 10.
If the full family is not strongly connected, choose a proper source
class. Its complement has smaller dimension; in the leaking case the
source block has zero stable cone and uses the two-block estimate.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, equation (10). -/
theorem coordHasLiveRate_by_dimension :
    ∀ (m q : ℕ) (_hq : 0 < q)
      (M : Fin q → Matrix (Fin m) (Fin m) ℝ),
      (∀ a i j, 0 ≤ M a i j) →
      SuperfairRows M →
      ComponentHasLiveRate M := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro q _hq M hM hsf
      by_cases hstar : StarCondition M
      · exact coordStar_hasLiveRate _hq M hM hsf hstar
      · obtain ⟨C, hC, hproper⟩ :=
          coordSource_exists_of_not_star M hM hstar
        obtain ⟨_hCsmall, hDsmall⟩ :=
          coordSource_card_decrease M C hC hproper
        let D := coordComplement C
        have hDsmall' : D.card < m := by
          simpa [D] using hDsmall
        have hDM : ∀ a i j,
            0 ≤ coordRestrictFamily M D a i j :=
          coordRestrictFamily_nonneg M hM D
        have hDsf : SuperfairRows (coordRestrictFamily M D) :=
          coordRestrictFamily_superfair M hM hsf D
        have hRateD : ComponentHasLiveRate
            (coordRestrictFamily M D) :=
          ih D.card hDsmall' q _hq
            (coordRestrictFamily M D) hDM hDsf
        by_cases hleak : coordLeaks M C
        · have hRateC : ComponentHasMassRate
              (coordRestrictFamily M C) :=
            coordLeak_source_hasMassRate _hq M hM hsf C hC hleak
          have hEven :=
            coordLeak_hasEvenLiveRate _hq M hM hsf C hC
              hRateC hRateD
          exact coordEvenRate_toFull _hq M hM hsf hEven
        · have hCM : ∀ a i j,
              0 ≤ coordRestrictFamily M C a i j :=
            coordRestrictFamily_nonneg M hM C
          have hCsf : SuperfairRows (coordRestrictFamily M C) :=
            coordRestrictFamily_superfair M hM hsf C
          have hCstar : StarCondition (coordRestrictFamily M C) :=
            coordSource_restricted_star M hM C hC
          have hRateC : ComponentHasLiveRate
              (coordRestrictFamily M C) :=
            coordStar_hasLiveRate _hq
              (coordRestrictFamily M C) hCM hCsf hCstar
          exact coordNonLeak_hasLiveRate _hq M hM
            C hC hleak hRateC hRateD

/-- Claim 10, equation (10): every superfair nonnegative matrix
family has a fixed positive exponential Live contraction rate,
without a strong-connectivity hypothesis.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10. -/
theorem claimTen_liveContraction {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M) :
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M
                    (Matrix.vecMul v (wordMatrix M z)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) := by
  exact coordHasLiveRate_by_dimension m q hq M hM hsf

/-- Alias with the contraction theorem's paper-facing name.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, equation (10). -/
theorem componentLive_contraction {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M) :
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M
                    (Matrix.vecMul v (wordMatrix M z)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) :=
  claimTen_liveContraction hq M hM hsf

end Agafonov

#print axioms Agafonov.coordNonLeak_goodWord
#print axioms Agafonov.coordNonLeak_hasLiveRate
#print axioms Agafonov.coordLeak_hasEvenLiveRate
#print axioms Agafonov.coordWordMatrix_snoc
#print axioms Agafonov.coordWordProb_evenPrefix
#print axioms Agafonov.coordEvenRate_toFull
#print axioms Agafonov.coordHasLiveRate_by_dimension
#print axioms Agafonov.claimTen_liveContraction
#print axioms Agafonov.componentLive_contraction
