import Agafonov.Becher.A2Statements
import Agafonov.Becher.Bch54AcceptedRecords
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grouped normality and finite record counting

Becher and Heiber, Normal numbers and finite automata, TCS 477
(2013), D1, U3 and Lemma 1. Grouped normality uses the actual
enumeration of aligned blocks and the weighted Niven equivalence.
The cheap-block estimate counts a reachable start, end state and
bounded output, including empty outputs. The two compiler contracts
for Lemma 1 imply the infimal equality without assuming attainment.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- Reachability is exactly what is needed to cancel a common
access word and use finite losslessness on local records (D3). -/
theorem a2_reachable_run_injective {a b d q : ℕ} (C : SequentialTable a b d q)
    (hC : C.FiniteLossless) (p : Fin q) (hp : C.Reachable p) :
    Function.Injective (C.runFrom p) := by
  obtain ⟨w, hw⟩ := hp
  have hp' : (C.runFrom C.start w).1 = p := hw
  intro u v he
  have hrecord : C.record (w ++ u) = C.record (w ++ v) := by
    unfold SequentialTable.record
    simp only [SequentialTable.runFrom_append, hp', he]
  exact List.append_cancel_left (hC hrecord)

/-- The strict version of the shared geometric short-word bound.
The strict inequality is needed even when the cost threshold is
an integer. -/
theorem a2_shortWords_card_lt (b N : ℕ) (hb : 2 ≤ b) :
    Fintype.card (ShortWords b N) < b ^ N := by
  change Fintype.card (Σ k : Fin N, Fin k → Fin b) < b ^ N
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      calc
        _ < b ^ N + b ^ N := Nat.add_lt_add_right ih _
        _ = 2 * b ^ N := (two_mul _).symm
        _ ≤ b * b ^ N := Nat.mul_le_mul_right (b ^ N) hb
        _ = b ^ N * b := Nat.mul_comm _ _
        _ = b ^ (N + 1) := (pow_succ _ _).symm

/-- A finite family of cheap blocks injects into the bounded-output
record type by choosing one reachable start for each block. -/
private theorem a2_cheap_card_nat {a b q r : ℕ} (hb : 2 ≤ b)
    (C : SequentialTable a b 1 q) (hC : C.FiniteLossless)
    (ε : ℝ) (hR : 0 ≤ (1 - ε) * (r : ℝ) * informationUnit a b) :
    (cheapBlocks C r ε).card <
      q * q * b ^ (⌊(1 - ε) * (r : ℝ) * informationUnit a b⌋₊ + 1) := by
  classical
  let A := cheapBlocks C r ε
  let R : ℝ := (1 - ε) * (r : ℝ) * informationUnit a b
  let N := ⌊R⌋₊ + 1
  have hWitness (u : {v // v ∈ A}) : ∃ p : Fin q, C.Reachable p ∧
      (((C.runFrom p (List.ofFn u.val)).2 0).length : ℝ) ≤ R :=
    (mem_cheapBlocks C ε u.val).1 u.property
  let p (u : {v // v ∈ A}) : Fin q := Classical.choose (hWitness u)
  have hp (u : {v // v ∈ A}) : C.Reachable (p u) ∧
      (((C.runFrom (p u) (List.ofFn u.val)).2 0).length : ℝ) ≤ R :=
    Classical.choose_spec (hWitness u)
  have hlen (u : {v // v ∈ A}) :
      ((C.runFrom (p u) (List.ofFn u.val)).2 0).length < N := by
    have hle : ((C.runFrom (p u) (List.ofFn u.val)).2 0).length ≤ ⌊R⌋₊ :=
      (Nat.le_floor_iff hR).2 (hp u).2
    exact Nat.lt_succ_of_le hle
  let data (u : {v // v ∈ A}) : Fin q × (Fin q × ShortOutput b N) :=
    (p u, ((C.runFrom (p u) (List.ofFn u.val)).1,
      ⟨(C.runFrom (p u) (List.ofFn u.val)).2 0, hlen u⟩))
  have hinj : Function.Injective data := by
    intro u v he
    have hstart : p u = p v := congrArg Prod.fst he
    have hstate : (C.runFrom (p u) (List.ofFn u.val)).1 =
        (C.runFrom (p v) (List.ofFn v.val)).1 :=
      congrArg (fun z : Fin q × (Fin q × ShortOutput b N) => z.2.1) he
    have hout : (C.runFrom (p u) (List.ofFn u.val)).2 0 =
        (C.runFrom (p v) (List.ofFn v.val)).2 0 :=
      congrArg (fun z : Fin q × (Fin q × ShortOutput b N) => z.2.2.val) he
    have hrec : C.runFrom (p u) (List.ofFn u.val) =
        C.runFrom (p v) (List.ofFn v.val) := by
      apply Prod.ext hstate
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hout
    rw [← hstart] at hrec
    apply Subtype.ext
    exact List.ofFn_injective (a2_reachable_run_injective C hC (p u) (hp u).1 hrec)
  let record : {v // v ∈ A} → PrefixRecord b q q N := recordOfComponents ∘ data
  have hinjRecord : Function.Injective record :=
    recordOfComponents_injective.comp hinj
  have hq : 0 < q := Nat.zero_lt_of_lt C.start.isLt
  change A.card < q * q * b ^ N
  calc
    A.card = Fintype.card {v // v ∈ A} := (Fintype.card_coe A).symm
    _ ≤ Fintype.card (PrefixRecord b q q N) :=
      Fintype.card_le_of_injective record hinjRecord
    _ = q * (q * Fintype.card (ShortWords b N)) := by
      simp only [PrefixRecord, Fintype.card_prod, Fintype.card_fin]
    _ < q * (q * b ^ N) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left (a2_shortWords_card_lt b N hb) hq) hq
    _ = q * q * b ^ N := (Nat.mul_assoc _ _ _).symm

/-- U3, E4: the finite record count remains strict after passing
from the integer output cutoff to the real information threshold. -/
theorem cheapBlockCountingStatement_holds : cheapBlockCountingStatement := by
  intro a b q r ha hb _hr C hC ε _hε hεone
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hbpos : 0 < (b : ℝ) := zero_lt_one.trans hbR
  have hapos : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  let T : ℝ := (1 - ε) * (r : ℝ)
  let R : ℝ := T * informationUnit a b
  let N := ⌊R⌋₊ + 1
  have hT : 0 ≤ T := mul_nonneg (sub_nonneg.mpr hεone.le) (Nat.cast_nonneg _)
  have hR : 0 ≤ R := mul_nonneg hT (informationUnit_pos ha hb).le
  have hnat : (cheapBlocks C r ε).card < q * q * b ^ N :=
    a2_cheap_card_nat hb C hC ε hR
  have hreal : ((cheapBlocks C r ε).card : ℝ) <
      (q : ℝ) * (q : ℝ) * (b : ℝ)^N := by exact_mod_cast hnat
  have hN : (N : ℝ) ≤ R + 1 := by
    change ((⌊R⌋₊ + 1 : ℕ) : ℝ) ≤ R + 1
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le hR) le_rfl
  have hpow : (b : ℝ)^N ≤ (b : ℝ)^(R + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbR.le hN
  have hbase : (b : ℝ)^R = (a : ℝ)^T := by
    change (b : ℝ)^(T * Real.logb (b : ℝ) (a : ℝ)) = _
    rw [mul_comm T, Real.rpow_mul hbpos.le,
      Real.rpow_logb hbpos (ne_of_gt hbR) hapos]
  calc
    ((cheapBlocks C r ε).card : ℝ) <
        (q : ℝ) * (q : ℝ) * (b : ℝ)^N := hreal
    _ ≤ (q : ℝ) * (q : ℝ) * (b : ℝ)^(R + 1) :=
      mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = (q : ℝ)^2 * (b : ℝ) * Real.rpow (a : ℝ) T := by
      have e : Real.rpow (a : ℝ) T = (a : ℝ)^T := rfl
      rw [Real.rpow_add hbpos, Real.rpow_one, hbase, pow_two, e]
      ring

/-! ## Normality of the grouped stream -/

/-- The grouped alphabet has the cardinality of all complete blocks. -/
theorem a2_groupedCard_pow (a r : ℕ) : groupedCard a r = a ^ r := by
  simp only [groupedCard, Fintype.card_fun, Fintype.card_fin]

/-- Flatten a vector of macro symbols into one vector of physical
letters using the finite product index equivalence. -/
def a2FlatBlock (a r k : ℕ) (u : Fin k → Fin (groupedCard a r)) :
    Fin (k*r) → Fin a :=
  fun i =>
    let j := (finProdFinEquiv : Fin k × Fin r ≃ Fin (k*r)).symm i
    blockWordEquiv a r (u j.1) j.2

theorem a2_flatBlock_injective (a r k : ℕ) :
    Function.Injective (a2FlatBlock a r k) := by
  intro u v he
  funext j
  apply (blockWordEquiv a r).injective
  funext i
  let e : Fin k × Fin r ≃ Fin (k*r) := finProdFinEquiv
  have H := congrFun he (e (j,i))
  change blockWordEquiv a r (u (e.symm (e (j,i))).1) (e.symm (e (j,i))).2 =
    blockWordEquiv a r (v (e.symm (e (j,i))).1) (e.symm (e (j,i))).2 at H
  rw [e.symm_apply_apply] at H
  exact H

theorem a2_flatBlock_surjective (a r k : ℕ) :
    Function.Surjective (a2FlatBlock a r k) := by
  intro v
  let e : Fin k × Fin r ≃ Fin (k*r) := finProdFinEquiv
  refine ⟨fun j => (blockWordEquiv a r).symm (fun i => v (e (j,i))), ?_⟩
  funext i
  let z := e.symm i
  change blockWordEquiv a r ((blockWordEquiv a r).symm
    (fun j => v (e (z.1,j)))) z.2 = v i
  calc
    _ = v (e (z.1,z.2)) :=
      congrFun ((blockWordEquiv a r).apply_symm_apply _) z.2
    _ = v (e z) := rfl
    _ = _ := congrArg v (e.apply_symm_apply i)

/-- The macro window starting at j*k decodes to the physical
window starting at j*(k*r). -/
theorem a2_flatBlock_window {a : ℕ} (r k : ℕ) (x : ℕ → Fin a) (j : ℕ) :
    a2FlatBlock a r k (fun i => groupedStream r x (j*k+i.val)) =
      fun i => x (j*(k*r)+i.val) := by
  funext i
  let e : Fin k × Fin r ≃ Fin (k*r) := finProdFinEquiv
  let z := e.symm i
  have hi := congrArg Fin.val (e.apply_symm_apply i)
  change z.2.val + r * z.1.val = i.val at hi
  change blockWordEquiv a r (groupedStream r x (j*k+z.1.val)) z.2 =
    x (j*(k*r)+i.val)
  rw [groupedStream_decode]
  change x ((j*k+z.1.val)*r+z.2.val) = x (j*(k*r)+i.val)
  apply congrArg x
  rw [← hi]
  ring

/-- The aligned occurrence counts agree exactly after decoding the
entire macro word. No equality of unaligned counts is asserted. -/
theorem a2_grouped_stepCount {a : ℕ} (r k : ℕ) (x : ℕ → Fin a)
    (u : Fin k → Fin (groupedCard a r)) (N : ℕ) :
    stepBlockCount (groupedStream r x) (List.ofFn u) k 0 N =
      stepBlockCount x (List.ofFn (a2FlatBlock a r k u)) (k*r) 0 N := by
  unfold stepBlockCount
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have he : prefixList (fun l => groupedStream r x (j*k+l)) k = List.ofFn u ↔
      prefixList (fun l => x (j*(k*r)+l)) (k*r) = List.ofFn (a2FlatBlock a r k u) := by
    simp only [prefixList, List.ofFn_inj]
    constructor
    · intro h
      rw [← a2_flatBlock_window r k x j, h]
    · intro h
      apply a2_flatBlock_injective a r k
      rw [a2_flatBlock_window]
      exact h
  simp only [blockIndicator, List.length_ofFn, beq_iff_eq, he]

private theorem a2_grouped_mass (a r k : ℕ) :
    ((groupedCard a r : ℝ)^k)⁻¹ = ((a : ℝ)^(k*r))⁻¹ := by
  rw [a2_groupedCard_pow, Nat.cast_pow, ← pow_mul, Nat.mul_comm r k]

/-- The uniform aligned criterion is the existing weighted Niven
equivalence, expressed on finite word functions. -/
theorem a2_normal_iff_aligned {a : ℕ} (ha : 0 < a) (x : ℕ → Fin a) :
    IsNormal x ↔ ∀ k : ℕ, 0 < k → ∀ u : Fin k → Fin a,
      Tendsto (fun N : ℕ => (stepBlockCount x (List.ofFn u) k 0 N : ℝ) / N)
        atTop (𝓝 (((a : ℝ)^k)⁻¹)) := by
  constructor
  · intro hx k hk u
    have H := hx.stepBlockFrequency_tendsto ha (List.ofFn u)
      (by simpa only [List.length_ofFn] using hk) 0
    simpa only [List.length_ofFn] using H
  · intro hx
    apply (isWeightedNormal_uniform_iff ha x).1
    apply IsWeightedBlockingNormal.isWeightedNormal
    intro w hw
    have H := hx w.length hw w.get
    simpa only [List.ofFn_get, LetterDistribution.uniform_wordMass] using H

/-- The observable-average calculation uses only the aligned law
at the specified length, rather than normality at all lengths. -/
private theorem a2_windowAverage_at {a : ℕ} (α : LetterDistribution a)
    (x : ℕ → Fin a) (t : ℕ)
    (hf : ∀ u : Fin t → Fin a,
      Tendsto (fun n : ℕ => (stepBlockCount x (List.ofFn u) t 0 n : ℝ)/n)
        atTop (𝓝 (α.wordMass (List.ofFn u))))
    (F : List (Fin a) → ℝ) :
    Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, F (prefixList (fun j => x (i*t+j)) t))/n)
      atTop (𝓝 (∑ u : Fin t → Fin a, α.wordMass (List.ofFn u) * F (List.ofFn u))) := by
  have H := tendsto_finsetSum (Finset.univ : Finset (Fin t → Fin a))
    (fun u _ => (hf u).mul_const (F (List.ofFn u)))
  convert H using 1
  funext n
  have he := sampledWindowSum_eq_counts x t 0 t n F
  simp only [Nat.zero_add] at he
  rw [he]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The within-block lower bound from NivenBlocking needs only the
law at its particular positive block length. -/
private theorem a2_sliding_lower_at {a : ℕ} (α : LetterDistribution a)
    (x : ℕ → Fin a) (w : List (Fin a)) (hw : 0 < w.length)
    (t : ℕ) (ht : 0 < t)
    (hf : ∀ u : Fin t → Fin a,
      Tendsto (fun n : ℕ => (stepBlockCount x (List.ofFn u) t 0 n : ℝ)/n)
        atTop (𝓝 (α.wordMass (List.ofFn u))))
    (c : ℝ) (hc : c < ((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w / t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c < (blockCount x w n : ℝ) / n := by
  let S : ℕ → ℝ := fun m =>
    ∑ i ∈ Finset.range m, (finiteSlidingCount w (prefixList (fun j => x (i*t+j)) t) : ℝ)
  have hlim : Tendsto (fun m : ℕ => S m / m) atTop
      (𝓝 (((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w)) := by
    simpa only [S, α.expect_finiteSlidingCount w hw t] using
      a2_windowAverage_at α x t hf (fun u => (finiteSlidingCount w u : ℝ))
  have hprod := (hlim.comp (Nat.tendsto_div_const_atTop (Nat.ne_of_gt ht))).mul
    (nat_div_frequency_tendsto ht)
  have hsub : Tendsto (fun n : ℕ => S (n / t) / n) atTop
      (𝓝 ((((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w) / t)) := by
    have hprod' : Tendsto
        (fun n : ℕ => S (n / t) / (n / t : ℕ) * ((n / t : ℕ) : ℝ) / n) atTop
        (𝓝 ((((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w) / t)) := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_assoc] using hprod
    apply hprod'.congr'
    filter_upwards [eventually_ge_atTop t] with n hn
    have hqR : ((n / t : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.div_pos hn ht)
    simp [hqR]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsub.eventually (lt_mem_nhds hc))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hcount := sum_aligned_finiteSlidingCount_le x w hw t (n / t)
  have hfull := (blockCount_gap x w (Nat.div_mul_le_self n t)).1
  have hle : S (n / t) ≤ (blockCount x w n : ℝ) := by
    dsimp [S]
    rw [← Nat.cast_sum]
    exact_mod_cast le_trans hcount hfull
  exact lt_of_lt_of_le (hN n (le_trans (le_max_left _ _) hn))
    (div_le_div_of_nonneg_right hle hnR)

/-- Aligned laws at all positive multiples of one positive length
suffice for sliding normality. The boundary loss vanishes because
those lengths are unbounded, not because arbitrary strides have
identical frequencies. -/
theorem a2_weightedNormal_of_multiples {a : ℕ} (α : LetterDistribution a)
    (x : ℕ → Fin a) (r : ℕ) (hr : 0 < r)
    (hf : ∀ k : ℕ, 0 < k → ∀ u : Fin (k*r) → Fin a,
      Tendsto (fun n : ℕ => (stepBlockCount x (List.ofFn u) (k*r) 0 n : ℝ)/n)
        atTop (𝓝 (α.wordMass (List.ofFn u)))) :
    IsWeightedNormal α x := by
  have hlower (w : List (Fin a)) (hw : 0 < w.length)
      (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → α.wordMass w - ε < (blockCount x w n : ℝ)/n := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max (w.length : ℝ) ((w.length : ℝ)/ε))
    have hkw : w.length < k := by
      exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk)
    have hkpos : 0 < k := by omega
    have hkq : (w.length : ℝ)/ε < (k : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hk
    have hkr : k ≤ k*r := by
      calc
        k = k*1 := (Nat.mul_one k).symm
        _ ≤ k*r := Nat.mul_le_mul_left k (by omega)
    have ht : 0 < k*r := Nat.mul_pos hkpos hr
    have htR : (0 : ℝ) < ((k*r : ℕ) : ℝ) := by exact_mod_cast ht
    have hL : w.length - 1 ≤ k*r := by omega
    have hgap : (w.length : ℝ) < ε * ((k*r : ℕ) : ℝ) := by
      calc
        _ < (k : ℝ)*ε := (div_lt_iff₀ hε).1 hkq
        _ ≤ ((k*r : ℕ) : ℝ)*ε :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkr) hε.le
        _ = _ := mul_comm _ _
    have hmass : ((w.length - 1 : ℕ) : ℝ)*α.wordMass w ≤ (w.length : ℝ) := by
      calc
        _ ≤ ((w.length - 1 : ℕ) : ℝ)*1 :=
          mul_le_mul_of_nonneg_left (α.wordMass_le_one w) (Nat.cast_nonneg _)
        _ = ((w.length - 1 : ℕ) : ℝ) := mul_one _
        _ ≤ _ := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hcut : α.wordMass w - ε <
        ((k*r - (w.length - 1) : ℕ) : ℝ)*α.wordMass w / ((k*r : ℕ) : ℝ) := by
      apply (lt_div_iff₀ htR).2
      rw [Nat.cast_sub hL]
      nlinarith only [hgap, hmass]
    exact a2_sliding_lower_at α x w hw (k*r) ht (hf k hkpos) _ hcut
  intro w
  by_cases hw : 0 < w.length
  · have htotal (n : ℕ) (hn : 1 ≤ n) :
        (∑ u : Fin w.length → Fin a, (blockCount x (List.ofFn u) n : ℝ)/n) =
          ∑ u : Fin w.length → Fin a, α.wordMass (List.ofFn u) := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_blockCount, α.sum_wordMass]
      simp [hnR]
    have H := finite_frequency_tendsto_of_weighted_lower
      (fun n (u : Fin w.length → Fin a) => (blockCount x (List.ofFn u) n : ℝ)/n)
      (fun u => α.wordMass (List.ofFn u)) htotal
      (fun u ε hε => hlower (List.ofFn u) (by simpa only [List.length_ofFn] using hw) ε hε)
    simpa only [List.ofFn_get] using H w.get
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact weighted_empty_frequency α x

/-- D1: grouping at a positive length preserves ordinary normality
in both directions for the exact macro alphabet of A2Statements. -/
theorem groupedNormalityStatement_holds : groupedNormalityStatement := by
  intro a r ha hr x
  have ha0 : 0 < a := by omega
  have hg : 2 ≤ groupedCard a r := groupedCard_ge_two a r ha hr
  have hg0 : 0 < groupedCard a r := by omega
  constructor
  · intro hx
    apply (a2_normal_iff_aligned hg0 (groupedStream r x)).2
    intro k hk u
    have H := (a2_normal_iff_aligned ha0 x).1 hx
      (k*r) (Nat.mul_pos hk hr) (a2FlatBlock a r k u)
    simp_rw [a2_grouped_stepCount, a2_grouped_mass]
    exact H
  · intro hx
    apply (isWeightedNormal_uniform_iff ha0 x).1
    apply a2_weightedNormal_of_multiples (LetterDistribution.uniform a ha0) x r hr
    intro k hk u
    obtain ⟨v, hv⟩ := a2_flatBlock_surjective a r k u
    have H := (a2_normal_iff_aligned hg0 (groupedStream r x)).1 hx k hk v
    simp_rw [a2_grouped_stepCount, a2_grouped_mass] at H
    rw [hv] at H
    simpa only [LetterDistribution.uniform_wordMass, List.length_ofFn] using H

/-! ## Lemma 1: reduction to the exact compiler obligations -/

/-- The logarithmic unit scales by the positive macro length. -/
theorem a2_grouped_informationUnit (a b r : ℕ) :
    informationUnit (groupedCard a r) b = (r : ℝ) * informationUnit a b := by
  unfold informationUnit
  rw [a2_groupedCard_pow, Nat.cast_pow, Real.logb_pow]

/-- The rate infimum is below the rate of every lossless table. -/
private theorem a2_ilRatio_le {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (C : SequentialTable a b 1 q) (hC : C.FiniteLossless) :
    ilRatio b 1 ha hb Nat.one_pos x ≤ C.streamRate ha hb x := by
  unfold ilRatio
  exact iInf_le_of_le q (iInf_le_of_le C (iInf_le _ hC))

/-- Lemma 1 follows from the two exact rate-preserving finite IL
compiler statements, by both infimum inequalities. This reduction
does not assert the unproved compiler premise. -/
theorem alphabetPower_of_compilers (hc : alphabetPowerCompilersStatement) :
    alphabetPowerStatement := by
  intro a b r ha hb hr x
  obtain ⟨hcompress, hexpand⟩ := hc a b r ha hb hr
  let hg := groupedCard_ge_two a r ha hr
  apply le_antisymm
  · change ilRatio b 1 ha hb Nat.one_pos x ≤
      ⨅ (q : ℕ) (D : SequentialTable (groupedCard a r) b 1 q)
        (_ : D.FiniteLossless), D.streamRate hg hb (groupedStream r x)
    refine le_iInf fun q => le_iInf fun D => le_iInf fun hD => ?_
    obtain ⟨_, C, hC, _, hrate⟩ := hexpand q D hD
    exact (a2_ilRatio_le ha hb x C hC).trans_eq (hrate x)
  · change ilRatio b 1 hg hb Nat.one_pos (groupedStream r x) ≤
      ⨅ (q : ℕ) (C : SequentialTable a b 1 q)
        (_ : C.FiniteLossless), C.streamRate ha hb x
    refine le_iInf fun q => le_iInf fun C => le_iInf fun hC => ?_
    obtain ⟨_, D, hD, _, hrate⟩ := hcompress q C hC
    exact (a2_ilRatio_le hg hb (groupedStream r x) D hD).trans_eq (hrate x)

end
end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.a2_reachable_run_injective
#print axioms Agafonov.Becher.A2.a2_shortWords_card_lt
#print axioms Agafonov.Becher.A2.cheapBlockCountingStatement_holds
#print axioms Agafonov.Becher.A2.a2_groupedCard_pow
#print axioms Agafonov.Becher.A2.a2_flatBlock_injective
#print axioms Agafonov.Becher.A2.a2_flatBlock_surjective
#print axioms Agafonov.Becher.A2.a2_flatBlock_window
#print axioms Agafonov.Becher.A2.a2_grouped_stepCount
#print axioms Agafonov.Becher.A2.a2_normal_iff_aligned
#print axioms Agafonov.Becher.A2.a2_weightedNormal_of_multiples
#print axioms Agafonov.Becher.A2.groupedNormalityStatement_holds
#print axioms Agafonov.Becher.A2.a2_grouped_informationUnit
#print axioms Agafonov.Becher.A2.alphabetPower_of_compilers
