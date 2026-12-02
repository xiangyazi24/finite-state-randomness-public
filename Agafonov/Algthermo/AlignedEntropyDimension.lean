import Agafonov.Algthermo.PushdownEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# Aligned block entropy bounds for finite-state dimension

The finite rational Laplace predictor from the half-barrier construction
bounds the cost of every complete block and every shorter following word.
The liminf of the aligned Shannon entropies gives ordinary finite-state
success, while their limsup gives strong success.

This proves the finite-state block-entropy estimates of Corollary 2.2,
using Lemma 2.1 for one predictor shared across all finite input lengths.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private def entropySample (x : Tape) (k n : ℕ) : ℝ :=
  (empiricalBlockLaw x k n).entropyBits

/-- Shannon entropy is nonnegative and bounded on each finite probability
simplex. A coarse cardinality bound suffices for real liminf and limsup. -/
private theorem entropyBits_bounded {b : ℕ} (P : LetterDistribution b) :
    0 ≤ P.entropyBits ∧
      P.entropyBits ≤ (b : ℝ) / Real.log 2 := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcoord (a : Fin b) :
      -(P.prob a * Real.log (P.prob a)) ≤ 1 := by
    have h := Real.self_sub_one_le_mul_log (P.nonneg a)
    have hn := P.nonneg a
    nlinarith
  have hsum :
      -(∑ a : Fin b, P.prob a * Real.log (P.prob a)) ≤
        (b : ℝ) := by
    have hs :
        (∑ a : Fin b, -(P.prob a * Real.log (P.prob a))) ≤
          ∑ _a : Fin b, (1 : ℝ) :=
      Finset.sum_le_sum (fun a _ => hcoord a)
    simpa only [← Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hs
  constructor
  · exact P.entropyBits_nonneg
  · unfold LetterDistribution.entropyBits
    exact div_le_div_of_nonneg_right hsum hlog.le

/-- Uniform lower and upper bounds make the real-valued
liminf and limsup order lemmas applicable without extended limits. -/
private theorem entropySample_filter_bounds (x : Tape) (k : ℕ) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (entropySample x k) ∧
      (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (entropySample x k) := by
  constructor
  · apply Filter.isBoundedUnder_of
    refine ⟨(0 : ℝ), ?_⟩
    intro n
    exact (entropyBits_bounded (empiricalBlockLaw x k n)).1
  · apply Filter.isBoundedUnder_of
    refine ⟨(Fintype.card (Fin k → Bit) : ℝ) / Real.log 2, ?_⟩
    intro n
    exact (entropyBits_bounded (empiricalBlockLaw x k n)).2

private theorem entropySample_liminf_nonneg (x : Tape) (k : ℕ) :
    0 ≤ liminf (entropySample x k) atTop := by
  have hb := entropySample_filter_bounds x k
  exact le_liminf_of_le hb.2.isCobounded_flip
    (Filter.Eventually.of_forall (fun n : ℕ =>
      (entropyBits_bounded (empiricalBlockLaw x k n)).1))

private theorem entropySample_limsup_nonneg (x : Tape) (k : ℕ) :
    0 ≤ limsup (entropySample x k) atTop := by
  have hb := entropySample_filter_bounds x k
  exact (entropySample_liminf_nonneg x k).trans
    (liminf_le_limsup hb.2 hb.1)

/-- The finite prefix of length n has precisely the original n letters. -/
private theorem truncated_word (x : Tape) (n : ℕ) :
    prefixList (fun i => ((prefixList x n)[i]?).getD 0) n =
      prefixList x n := by
  apply List.ext_getElem
  · simp
  · intro i _hi _hj
    simp [prefixList]

/-- An exact-length finite word has the same first N aligned empirical
blocks as its original infinite tape. The source's law index N-1
represents exactly N positive complete blocks. -/
private theorem alignedEntropy_of_tape (x : Tape) (k N : ℕ) (hN : 1 ≤ N) :
    alignedEntropy (prefixList x (N * k)) k N =
      entropySample x k (N - 1) := by
  let y : Tape := fun i => ((prefixList x (N * k))[i]?).getD 0
  have hword : prefixList y (N * k) = prefixList x (N * k) :=
    truncated_word x (N * k)
  have hcount (v : Word) (hv : v.length = k) :
      stepBlockCount y v k 0 N = stepBlockCount x v k 0 N := by
    unfold stepBlockCount
    apply Finset.sum_congr rfl
    intro j hj
    have hbound : j * k + v.length ≤ N * k := by
      have h := Nat.mul_le_mul_right k
        (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      rw [hv]
      simp only [Nat.succ_mul] at h
      omega
    simp only [Nat.zero_add]
    rw [← finiteBlockIndicator_prefix y v (N * k) (j * k) hbound,
      ← finiteBlockIndicator_prefix x v (N * k) (j * k) hbound,
      hword]
  have hprob (i : Fin (Fintype.card (Fin k → Bit))) :
      (empiricalBlockLaw y k (N - 1)).prob i =
        (empiricalBlockLaw x k (N - 1)).prob i := by
    have hc := hcount (List.ofFn (blockWordEquiv 2 k i)) (by simp)
    dsimp only [empiricalBlockLaw]
    rw [Nat.sub_add_cancel hN, hc]
  change
    (empiricalBlockLaw y k (N - 1)).entropyBits =
      (empiricalBlockLaw x k (N - 1)).entropyBits
  unfold LetterDistribution.entropyBits
  congr 1
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [hprob i]

/-- The finite aligned entropy of a prefix is the empirical entropy of its
tape at the same positive complete-block cutoff. -/
theorem alignedEntropy_prefix (x : Tape) (k n : ℕ) :
    alignedEntropy (prefixList x ((n + 1) * k)) k (n + 1) =
      (empiricalBlockLaw x k n).entropyBits := by
  rw [alignedEntropy_of_tape x k (n + 1) (Nat.succ_pos n)]
  simp only [entropySample, Nat.add_sub_cancel]

#print axioms alignedEntropy_prefix

/-- The superblock overhead per complete block tends to zero when its
capacity grows, by the pinned logarithm-over-linear limit. -/
private theorem exists_small_superblock (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧
      (2 : ℝ) ^ k * logBits ((M : ℝ) + (2 : ℝ) ^ k) / M < ε := by
  let B : ℝ := (2 : ℝ) ^ k
  have hshift :
      Tendsto (fun n : ℕ => (n : ℝ) + B) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := B))
  have hreal :
      Tendsto (fun t : ℝ => Real.log t ^ 1 / ((1 : ℝ) * t + (-B)))
        atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-B) 1 one_ne_zero
  have hdiv :
      Tendsto (fun n : ℕ => B * logBits ((n : ℝ) + B) / n)
        atTop (𝓝 0) := by
    have ht : Tendsto
        (fun n : ℕ => (B / Real.log 2) *
          (Real.log ((n : ℝ) + B) ^ 1 /
            ((1 : ℝ) * ((n : ℝ) + B) + (-B))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (hreal.comp hshift).const_mul (B / Real.log 2)
    convert ht using 1
    funext n
    simp only [pow_one, one_mul]
    dsimp [logBits]
    ring
  have hev :
      ∀ᶠ M : ℕ in atTop,
        B * logBits ((M : ℝ) + B) / M < ε :=
    hdiv.eventually (eventually_lt_nhds hε)
  obtain ⟨M, hm, hM⟩ := (hev.and (eventually_ge_atTop 1)).exists
  exact ⟨M, hM, hm⟩

/-- The integer ceiling in the superblock bound contributes only
one fixed block overhead, and less than ε per complete block. -/
private theorem laplace_complete_cost
    (x : Tape) (k M : ℕ) (_hk : 1 ≤ k) (hM : 1 ≤ M)
    (ε : ℝ)
    (hsmall : (2 : ℝ) ^ k *
      logBits ((M : ℝ) + (2 : ℝ) ^ k) / M < ε)
    (μ : Mass)
    (hlap : ∀ (N : ℕ) (w : Word), 1 ≤ N → w.length = N * k →
      0 < μ w ∧
      logBits (1 / μ w) ≤
        N * alignedEntropy w k N +
          (((N + M - 1) / M : ℕ) : ℝ) * (2 : ℝ) ^ k *
            logBits (M + (2 : ℝ) ^ k) ∧
      ∀ v : Word, v.length < k →
        μ w / (M + (2 : ℝ) ^ k) ≤ μ (w ++ v))
    (N : ℕ) (hN : 1 ≤ N) :
    0 < μ (prefixList x (N * k)) ∧
      logBits (1 / μ (prefixList x (N * k))) ≤
        (N : ℝ) * (entropySample x k (N - 1) + ε) +
          (2 : ℝ) ^ k * logBits ((M : ℝ) + (2 : ℝ) ^ k) ∧
      ∀ v : Word, v.length < k →
        μ (prefixList x (N * k)) / (M + (2 : ℝ) ^ k) ≤
          μ (prefixList x (N * k) ++ v) := by
  obtain ⟨hpos, hcost, hshort⟩ :=
    hlap N (prefixList x (N * k)) hN (prefix_length x (N * k))
  let B : ℝ := (2 : ℝ) ^ k
  let D : ℝ := B * logBits ((M : ℝ) + B)
  have hMR : (0 : ℝ) < M := by
    exact_mod_cast (by omega : 0 < M)
  have hBR : 0 ≤ B := by dsimp [B]; positivity
  have hlarge : (1 : ℝ) ≤ (M : ℝ) + B := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hD : 0 ≤ D := by
    dsimp [D, logBits]
    exact mul_nonneg hBR
      (div_nonneg (Real.log_nonneg hlarge)
        (Real.log_pos (by norm_num)).le)
  have hceil : (N + M - 1) / M ≤ N / M + 1 := by
    calc
      (N + M - 1) / M ≤ (N + M) / M :=
        Nat.div_le_div_right (Nat.sub_le _ _)
      _ = N / M + 1 := Nat.add_div_right N (by omega : 0 < M)
  have hquot :
      ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
    apply (le_div_iff₀ hMR).2
    exact_mod_cast Nat.div_mul_le_self N M
  have hceilR :
      (((N + M - 1) / M : ℕ) : ℝ) ≤ (N : ℝ) / M + 1 := by
    calc
      _ ≤ ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast hceil
      _ = ((N / M : ℕ) : ℝ) + 1 := by simp
      _ ≤ (N : ℝ) / M + 1 := add_le_add_left hquot 1
  refine ⟨hpos, ?_, hshort⟩
  calc
    logBits (1 / μ (prefixList x (N * k))) ≤
        (N : ℝ) * alignedEntropy (prefixList x (N * k)) k N +
          (((N + M - 1) / M : ℕ) : ℝ) * D := by
            simpa only [D, B, mul_assoc] using hcost
    _ = (N : ℝ) * entropySample x k (N - 1) +
          (((N + M - 1) / M : ℕ) : ℝ) * D := by
            rw [alignedEntropy_of_tape x k N hN]
    _ ≤ (N : ℝ) * entropySample x k (N - 1) +
          ((N : ℝ) / M + 1) * D :=
            add_le_add_right (mul_le_mul_of_nonneg_right hceilR hD) _
    _ = (N : ℝ) * (entropySample x k (N - 1) + D / M) + D := by
            ring
    _ ≤ (N : ℝ) * (entropySample x k (N - 1) + ε) + D := by
            have hDsmall : D / (M : ℝ) ≤ ε := hsmall.le
            exact add_le_add_left
              (mul_le_mul_of_nonneg_left
                (add_le_add_right hDsmall _)
                (Nat.cast_nonneg N)) D

/-- For uniform binary input, the source finite-state gale equals
the storage-style finite mass multiplied by the base-two gale factor. -/
private theorem finiteMass_gale_eq {Q : Type}
    (F : WeightedGambler fairLaw Q) (s : ℝ) (w : Word) :
    F.galeValue s F.start w =
      (2 : ℝ) ^ (s * (w.length : ℝ)) * finiteMass F w := by
  have hmass :
      fairLaw.wordMass w = (2 : ℝ) ^ (-(w.length : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [fairLaw, LetterDistribution.uniform_wordMass,
      Real.rpow_natCast, Nat.cast_ofNat]
  unfold WeightedGambler.galeValue finiteMass
  rw [hmass, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp :
      -(w.length : ℝ) * (1 - s) =
        s * (w.length : ℝ) + -(w.length : ℝ) := by ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

/-- A positive mass and a bounded surprisal yield an exact exponential
lower bound on the corresponding rational finite-state gale. -/
private theorem finiteMass_gale_lower {Q : Type}
    (F : WeightedGambler fairLaw Q) (s c : ℝ) (w : Word)
    (hpos : 0 < finiteMass F w)
    (hcost : logBits (1 / finiteMass F w) ≤ c) :
    Real.exp ((s * (w.length : ℝ) - c) * Real.log 2) ≤
      F.galeValue s F.start w := by
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogmass :
      -c * Real.log 2 ≤ Real.log (finiteMass F w) := by
    unfold logBits at hcost
    have h := (div_le_iff₀ hlogtwo).mp hcost
    rw [one_div, Real.log_inv] at h
    nlinarith
  have hpow : 0 < (2 : ℝ) ^ (s * (w.length : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hgpos : 0 < F.galeValue s F.start w := by
    rw [finiteMass_gale_eq]
    exact mul_pos hpow hpos
  have hlog :
      (s * (w.length : ℝ) - c) * Real.log 2 ≤
        Real.log (F.galeValue s F.start w) := by
    rw [finiteMass_gale_eq,
      Real.log_mul (ne_of_gt hpow) (ne_of_gt hpos),
      Real.log_rpow (by norm_num)]
    nlinarith
  calc
    Real.exp ((s * (w.length : ℝ) - c) * Real.log 2) ≤
        Real.exp (Real.log (F.galeValue s F.start w)) :=
          (Real.exp_le_exp).mpr hlog
    _ = F.galeValue s F.start w := Real.exp_log hgpos

/-- At a complete block endpoint, an entropy threshold gives an
exponential gale lower bound for the same finite-state machine. -/
private theorem gale_lower_at_complete
    {Q : Type} (F : WeightedGambler fairLaw Q)
    (x : Tape) (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (s H ε : ℝ)
    (hsmall : (2 : ℝ) ^ k *
      logBits ((M : ℝ) + (2 : ℝ) ^ k) / M < ε)
    (hlap : ∀ (N : ℕ) (w : Word), 1 ≤ N → w.length = N * k →
      0 < finiteMass F w ∧
      logBits (1 / finiteMass F w) ≤
        N * alignedEntropy w k N +
          (((N + M - 1) / M : ℕ) : ℝ) * (2 : ℝ) ^ k *
            logBits (M + (2 : ℝ) ^ k) ∧
      ∀ v : Word, v.length < k →
        finiteMass F w / (M + (2 : ℝ) ^ k) ≤
          finiteMass F (w ++ v))
    (m : ℕ) (hgood : entropySample x k m ≤ H + ε) :
    Real.exp
      (((s * (k : ℝ) - H - 2 * ε) * ((m + 1 : ℕ) : ℝ) -
        (2 : ℝ) ^ k * logBits ((M : ℝ) + (2 : ℝ) ^ k)) *
        Real.log 2) ≤
      F.galeValue s F.start (prefixList x ((m + 1) * k)) := by
  obtain ⟨hpos, hcost, _hshort⟩ :=
    laplace_complete_cost x k M hk hM ε hsmall (finiteMass F)
      hlap (m + 1) (by omega)
  have hcost' :
      logBits (1 / finiteMass F (prefixList x ((m + 1) * k))) ≤
      ((m + 1 : ℕ) : ℝ) * (H + 2 * ε) +
        (2 : ℝ) ^ k * logBits ((M : ℝ) + (2 : ℝ) ^ k) := by
    have hmono : entropySample x k m + ε ≤ H + 2 * ε := by
      nlinarith
    have hm : m + 1 - 1 = m := by omega
    rw [hm] at hcost
    exact hcost.trans
      (add_le_add_left
        (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (m + 1))) _)
  have hlower := finiteMass_gale_lower F s
    (((m + 1 : ℕ) : ℝ) * (H + 2 * ε) +
      (2 : ℝ) ^ k * logBits ((M : ℝ) + (2 : ℝ) ^ k))
    (prefixList x ((m + 1) * k)) hpos hcost'
  convert hlower using 1
  congr 1
  simp only [prefix_length, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- A positive linear exponent makes its exponential envelope diverge,
even after subtracting a fixed additive overhead. -/
private theorem exponential_envelope
    (δ D : ℝ) (hδ : 0 < δ) :
    Tendsto
      (fun m : ℕ =>
        Real.exp ((δ * ((m + 1 : ℕ) : ℝ) - D) * Real.log 2))
      atTop atTop := by
  have hlin :
      Tendsto (fun m : ℕ => δ * (m : ℝ) + (δ - D))
        atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).atTop_add
      (tendsto_const_nhds (x := δ - D))
  have hscaled :=
    hlin.atTop_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hexp := Real.tendsto_exp_atTop.comp hscaled
  convert hexp using 1
  funext m
  congr 1
  push_cast
  ring

/-- An incomplete block cannot lose more than its supplied
conditional probability factor; this prevents inter-block collapse. -/
private theorem gale_suffix_lower {Q : Type}
    (F : WeightedGambler fairLaw Q)
    (s B : ℝ) (hs : 0 ≤ s) (hB : 0 < B)
    (u v : Word) (hu : 0 < finiteMass F u)
    (hshort : finiteMass F u / B ≤ finiteMass F (u ++ v)) :
    F.galeValue s F.start u / B ≤
      F.galeValue s F.start (u ++ v) := by
  have hpow :
      (2 : ℝ) ^ (s * (u.length : ℝ)) ≤
        (2 : ℝ) ^ (s * ((u ++ v).length : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simp only [List.length_append, Nat.cast_add]
    have hv : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
    nlinarith
  have hnonneg : 0 ≤ finiteMass F (u ++ v) :=
    (div_nonneg hu.le hB.le).trans hshort
  calc
    F.galeValue s F.start u / B =
        (2 : ℝ) ^ (s * (u.length : ℝ)) * (finiteMass F u / B) := by
          rw [finiteMass_gale_eq]
          ring
    _ ≤ (2 : ℝ) ^ (s * (u.length : ℝ)) *
          finiteMass F (u ++ v) :=
            mul_le_mul_of_nonneg_left hshort
              (Real.rpow_pos_of_pos (by norm_num) _).le
    _ ≤ (2 : ℝ) ^ (s * ((u ++ v).length : ℝ)) *
          finiteMass F (u ++ v) :=
            mul_le_mul_of_nonneg_right hpow hnonneg
    _ = F.galeValue s F.start (u ++ v) :=
          (finiteMass_gale_eq F s (u ++ v)).symm

/-- The last complete-block index tends to infinity when the word
length does, for every fixed positive block width. -/
private theorem completedBlockIndex_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => n / k - 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro A
  filter_upwards [eventually_ge_atTop ((A + 1) * k)] with n hn
  have hdiv : A + 1 ≤ n / k :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hn
  omega

/-- Infinitely many low-entropy block counts give unbounded gale
capital at every strictly larger exponent. -/
private theorem laplace_ordinary_success
    {Q : Type} [Fintype Q] (F : WeightedGambler fairLaw Q)
    (x : Tape) (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (s H ε : ℝ)
    (hmargin : 0 < s * (k : ℝ) - H - 2 * ε)
    (hsmall : (2 : ℝ) ^ k *
      logBits ((M : ℝ) + (2 : ℝ) ^ k) / M < ε)
    (hlap : ∀ (N : ℕ) (w : Word), 1 ≤ N → w.length = N * k →
      0 < finiteMass F w ∧
      logBits (1 / finiteMass F w) ≤
        N * alignedEntropy w k N +
          (((N + M - 1) / M : ℕ) : ℝ) * (2 : ℝ) ^ k *
            logBits (M + (2 : ℝ) ^ k) ∧
      ∀ v : Word, v.length < k →
        finiteMass F w / (M + (2 : ℝ) ^ k) ≤
          finiteMass F (w ++ v))
    (hfreq : ∃ᶠ m : ℕ in atTop, entropySample x k m ≤ H + ε) :
    F.GaleSucceeds s x := by
  let δ := s * (k : ℝ) - H - 2 * ε
  let D := (2 : ℝ) ^ k * logBits ((M : ℝ) + (2 : ℝ) ^ k)
  have henvelope := exponential_envelope δ D hmargin
  intro C N
  have hlarge : ∀ᶠ m : ℕ in atTop,
      C < Real.exp ((δ * ((m + 1 : ℕ) : ℝ) - D) *
        Real.log 2) :=
    henvelope.eventually (eventually_gt_atTop C)
  obtain ⟨m, hm, hbig, hstart⟩ :=
    (hfreq.and_eventually (hlarge.and (eventually_ge_atTop N))).exists
  have hg := gale_lower_at_complete F x k M hk hM s H ε
    hsmall hlap m hm
  refine ⟨(m + 1) * k, ?_, ?_⟩
  · calc
      N ≤ m := hstart
      _ ≤ m + 1 := Nat.le_succ m
      _ = (m + 1) * 1 := by simp
      _ ≤ (m + 1) * k := Nat.mul_le_mul_left _ hk
  · exact hbig.trans_le hg

/-- The limsup entropy bound and the incomplete-block estimate give
strong success at every sufficiently large physical input length. -/
private theorem laplace_strong_success
    {Q : Type} [Fintype Q] (F : WeightedGambler fairLaw Q)
    (x : Tape) (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (s H ε : ℝ) (hs : 0 ≤ s)
    (hmargin : 0 < s * (k : ℝ) - H - 2 * ε)
    (hsmall : (2 : ℝ) ^ k *
      logBits ((M : ℝ) + (2 : ℝ) ^ k) / M < ε)
    (hlap : ∀ (N : ℕ) (w : Word), 1 ≤ N → w.length = N * k →
      0 < finiteMass F w ∧
      logBits (1 / finiteMass F w) ≤
        N * alignedEntropy w k N +
          (((N + M - 1) / M : ℕ) : ℝ) * (2 : ℝ) ^ k *
            logBits (M + (2 : ℝ) ^ k) ∧
      ∀ v : Word, v.length < k →
        finiteMass F w / (M + (2 : ℝ) ^ k) ≤
          finiteMass F (w ++ v))
    (hevent : ∀ᶠ m : ℕ in atTop, entropySample x k m ≤ H + ε) :
    F.GaleSucceedsStrongly s x := by
  let δ := s * (k : ℝ) - H - 2 * ε
  let D := (2 : ℝ) ^ k * logBits ((M : ℝ) + (2 : ℝ) ^ k)
  let B := (M : ℝ) + (2 : ℝ) ^ k
  have hB : 0 < B := by dsimp [B]; positivity
  have hidx : Tendsto (fun n : ℕ => n / k - 1) atTop atTop :=
    completedBlockIndex_tendsto k hk
  have hgood : ∀ᶠ n : ℕ in atTop,
      entropySample x k (n / k - 1) ≤ H + ε :=
    hidx.eventually hevent
  have henv :
      Tendsto (fun n : ℕ =>
        Real.exp ((δ * (((n / k - 1) + 1 : ℕ) : ℝ) - D) *
          Real.log 2) / B) atTop atTop :=
    (Tendsto.atTop_div_const hB
      (exponential_envelope δ D hmargin)).comp hidx
  apply tendsto_atTop_mono' atTop ?_ henv
  filter_upwards [hgood, eventually_ge_atTop k] with n hnGood hn
  let m : ℕ := n / k - 1
  let j : ℕ := n % k
  have hdiv : 1 ≤ n / k :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by simpa using hn)
  have hquot : m + 1 = n / k := Nat.sub_add_cancel hdiv
  have hmod : j < k := Nat.mod_lt n (by omega)
  have hlen : n = (m + 1) * k + j := by
    rw [hquot]
    simpa [j, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n k).symm
  have hgoodM : entropySample x k m ≤ H + ε := by
    simpa only [m] using hnGood
  obtain ⟨hpos, _, hshort⟩ :=
    laplace_complete_cost x k M hk hM ε hsmall (finiteMass F)
      hlap (m + 1) (by omega)
  let v : Word := prefixList (fun i => x ((m + 1) * k + i)) j
  have hv : v.length < k := by simpa [v] using hmod
  have hlocal :
      prefixList x n = prefixList x ((m + 1) * k) ++ v := by
    rw [hlen, prefix_add]
  have hlower := gale_lower_at_complete F x k M hk hM
    s H ε hsmall hlap m hgoodM
  have hcontinuation := gale_suffix_lower F s B hs hB
    (prefixList x ((m + 1) * k)) v hpos (hshort v hv)
  rw [← hlocal] at hcontinuation
  exact (div_le_div_of_nonneg_right hlower hB.le).trans hcontinuation

/-- A fixed rational Laplace gambler works on every tape at the selected
block length and overhead, in both success senses. -/
theorem exists_uniform_aligned_gambler (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler fairLaw Q),
      G.RationalWagers ∧ ∀ (x : Tape) (s : ℝ),
        (lowerBlockEntropy x k + ε < s → G.GaleSucceeds s x) ∧
        (upperBlockEntropy x k + ε < s → G.GaleSucceedsStrongly s x) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let δ := ε * (k : ℝ) / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨M, hM, hsmall⟩ := exists_small_superblock k hδ
  obtain ⟨μ, hμ, hlap⟩ := laplaceSuperblock k M hk hM
  obtain ⟨Q, hQ, F, hRat, rfl⟩ := hμ
  letI : Fintype Q := hQ
  refine ⟨Q, hQ, F, hRat, fun x s => ⟨?_, ?_⟩⟩
  · intro hs
    let H := liminf (entropySample x k) atTop
    change H / (k : ℝ) + ε < s at hs
    have hmargin : 0 < s * (k : ℝ) - H - 2 * δ := by
      have h := (div_lt_iff₀ hkR).mp (show H / (k : ℝ) < s - ε by linarith)
      dsimp only [δ]
      nlinarith only [h, mul_pos hε hkR]
    have hb := (entropySample_filter_bounds x k).2
    have hf : ∃ᶠ m : ℕ in atTop, entropySample x k m ≤ H + δ :=
      (frequently_lt_of_liminf_lt hb.isCobounded_flip
        (show liminf (entropySample x k) atTop < H + δ from lt_add_of_pos_right H hδ)).mono
          (fun _ h => h.le)
    exact laplace_ordinary_success F x k M hk hM s H δ hmargin hsmall hlap hf
  · intro hs
    let H := limsup (entropySample x k) atTop
    change H / (k : ℝ) + ε < s at hs
    have hmargin : 0 < s * (k : ℝ) - H - 2 * δ := by
      have h := (div_lt_iff₀ hkR).mp (show H / (k : ℝ) < s - ε by linarith)
      dsimp only [δ]
      nlinarith only [h, mul_pos hε hkR]
    have hs0 : 0 ≤ s := by
      have hH : 0 ≤ H := entropySample_limsup_nonneg x k
      linarith [div_nonneg hH hkR.le]
    have he : ∀ᶠ m : ℕ in atTop, entropySample x k m ≤ H + δ :=
      (eventually_lt_of_limsup_lt
        (show limsup (entropySample x k) atTop < H + δ from lt_add_of_pos_right H hδ)
        (entropySample_filter_bounds x k).2).mono (fun _ h => h.le)
    exact laplace_strong_success F x k M hk hM s H δ hs0 hmargin hsmall hlap he

#print axioms exists_uniform_aligned_gambler

/-- Corollary 2.2: ordinary and strong finite-state dimensions are
bounded by the lower and upper aligned-block Shannon entropy rates,
respectively, for every positive block width. -/
theorem alignedEntropyDimension : alignedEntropyDimensionStatement := by
  intro x k hk
  have hkR : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k by omega)
  have hb := entropySample_filter_bounds x k
  have hL := entropySample_liminf_nonneg x k
  have hU := entropySample_limsup_nonneg x k
  constructor
  · change finiteStateDimension fairLaw x ≤
      (liminf (entropySample x k) atTop) / k
    apply le_of_forall_gt
    intro s hs
    let H := liminf (entropySample x k) atTop
    let r : ℝ := (s + H / (k : ℝ)) / 2
    have hmid : H / (k : ℝ) < r ∧ r < s := by
      dsimp [r]
      constructor <;> nlinarith [hs]
    let gap := r * (k : ℝ) - H
    have hgap : 0 < gap := by
      dsimp [gap]
      have hm := (div_lt_iff₀ hkR).mp hmid.1
      nlinarith
    let ε : ℝ := gap / 4
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hmargin : 0 < r * (k : ℝ) - H - 2 * ε := by
      dsimp [ε, gap]
      nlinarith
    have hrnonneg : 0 ≤ r :=
      (div_nonneg hL hkR.le).trans hmid.1.le
    obtain ⟨M, hM, hsmall⟩ := exists_small_superblock k hε
    obtain ⟨μ, hμ, hlap⟩ := laplaceSuperblock k M hk hM
    rcases hμ with ⟨Q, hQ, F, hRat, heq⟩
    letI : Fintype Q := hQ
    subst μ
    have hfreq :
        ∃ᶠ m : ℕ in atTop, entropySample x k m ≤ H + ε :=
      (frequently_lt_of_liminf_lt hb.2.isCobounded_flip
        (lt_add_of_pos_right H hε)).mono (fun _ h => h.le)
    have hsucc := laplace_ordinary_success F x k M hk hM r H ε
      hmargin hsmall hlap hfreq
    have hle : finiteStateDimension fairLaw x ≤ r := by
      apply finiteStateDimension_le_of_mem
      exact ⟨hrnonneg, Q, inferInstance, F, hRat, hsucc⟩
    exact hle.trans_lt hmid.2
  · change finiteStateStrongDimension fairLaw x ≤
      (limsup (entropySample x k) atTop) / k
    apply le_of_forall_gt
    intro s hs
    let H := limsup (entropySample x k) atTop
    let r : ℝ := (s + H / (k : ℝ)) / 2
    have hmid : H / (k : ℝ) < r ∧ r < s := by
      dsimp [r]
      constructor <;> nlinarith [hs]
    let gap := r * (k : ℝ) - H
    have hgap : 0 < gap := by
      dsimp [gap]
      have hm := (div_lt_iff₀ hkR).mp hmid.1
      nlinarith
    let ε : ℝ := gap / 4
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hmargin : 0 < r * (k : ℝ) - H - 2 * ε := by
      dsimp [ε, gap]
      nlinarith
    have hrnonneg : 0 ≤ r :=
      (div_nonneg hU hkR.le).trans hmid.1.le
    obtain ⟨M, hM, hsmall⟩ := exists_small_superblock k hε
    obtain ⟨μ, hμ, hlap⟩ := laplaceSuperblock k M hk hM
    rcases hμ with ⟨Q, hQ, F, hRat, heq⟩
    letI : Fintype Q := hQ
    subst μ
    have hevent :
        ∀ᶠ m : ℕ in atTop, entropySample x k m ≤ H + ε :=
      (eventually_lt_of_limsup_lt
        (lt_add_of_pos_right H hε) hb.2).mono (fun _ h => h.le)
    have hsucc := laplace_strong_success F x k M hk hM
      r H ε hrnonneg hmargin hsmall hlap hevent
    have hle : finiteStateStrongDimension fairLaw x ≤ r := by
      apply finiteStateStrongDimension_le_of_mem
      exact ⟨hrnonneg, Q, inferInstance, F, hRat, hsucc⟩
    exact hle.trans_lt hmid.2

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.alignedEntropyDimension
