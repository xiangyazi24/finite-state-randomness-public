import Agafonov.Algthermo.FiniteTurnSnapshots
import Agafonov.Algthermo.PushdownEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Probability comparison for storage gamblers

Restricting a word to an earlier input cutoff cannot decrease its
mass. The rational Laplace predictor admits a uniform cost estimate
at arbitrary word lengths, including lengths shorter than a block.
Positive probability costs can be converted to multiplicative
estimates without using logarithms at zero.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Storage mass decreases along nested windows of the same tape.
This applies also to an undefined longer word. -/
theorem storageMass_window_le {C : Type} (M : Control C)
    (τ : Timing) (bet : C → Wager) (x : Tape)
    (a n : ℕ) (han : a ≤ n) :
    mass M τ bet (prefixList x n) ≤
      mass M τ bet (prefixList x a) := by
  by_cases hd : M.Defined τ (prefixList x n)
  · have definedAt (m : ℕ) (hm : m ≤ n) :
        M.Defined τ (prefixList x m) := by
      intro r hr
      have hrm : r ≤ m := by simpa only [prefix_length] using hr
      rw [Control.snapshot_window_eq M τ x m n r hrm (hrm.trans hm)]
      exact hd r (by simpa only [prefix_length] using hrm.trans hm)
    let f : ℕ → ℝ := fun r =>
      ((M.snapshot τ (prefixList x n) r).map
        (fun c => ((bet c).weight (x r) : ℝ))).getD 0
    have factors (m : ℕ) (hm : m ≤ n) :
        mass M τ bet (prefixList x m) = ∏ r : Fin m, f r.val := by
      unfold mass
      rw [if_pos (definedAt m hm)]
      calc
        _ = ∏ r : Fin (prefixList x m).length, f r.val := by
          apply Finset.prod_congr rfl
          intro r _
          have hr : r.val ≤ m :=
            r.isLt.le.trans (prefix_length x m).le
          have hs := Control.snapshot_window_eq M τ x m n r.val
            hr (hr.trans hm)
          have hb : (prefixList x m).get r = x r.val := by
            simp [prefixList]
          simp only [f, hs, hb]
        _ = _ := congrArg (fun d : ℕ => ∏ r : Fin d, f r.val)
          (prefix_length x m)
    rw [factors n le_rfl, factors a han,
      Fin.prod_univ_eq_prod_range f n, Fin.prod_univ_eq_prod_range f a]
    apply Finset.prod_le_prod_of_subset_of_le_one (Finset.range_mono han)
    · intro r _
      dsimp [f]
      cases hs : M.snapshot τ (prefixList x n) r with
      | none => simp
      | some c =>
        simp only [Option.map_some, Option.getD_some]
        exact_mod_cast (bet c).nonneg (x r)
    · intro r _ _
      dsimp [f]
      cases hs : M.snapshot τ (prefixList x n) r with
      | none => simp
      | some c =>
        simp only [Option.map_some, Option.getD_some]
        exact_mod_cast wager_weight_le_one (bet c) (x r)
  · have hz : mass M τ bet (prefixList x n) = 0 := by
      simp only [mass, if_neg hd]
    rw [hz]
    exact (storage_mass_bounds M τ bet (prefixList x a)).1

private theorem tapeWindow_take (w : Word) (n : ℕ)
    (hn : n ≤ w.length) :
    prefixList (fun i => (w[i]?).getD 0) n = w.take n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hn]
  · intro i hi hj
    have hiw : i < w.length := by
      have hin : i < n := by simpa only [prefix_length] using hi
      exact hin.trans_le hn
    simp [prefixList, List.getElem?_eq_getElem hiw]

/-- Taking an initial segment cannot decrease pushdown probability,
for either snapshot convention. -/
theorem pushdownMass_take_le (G : PushdownGambler) (w : Word)
    (n : ℕ) (hn : n ≤ w.length) :
    G.wordMass w ≤ G.wordMass (w.take n) := by
  let x : Tape := fun i => (w[i]?).getD 0
  have hfull : prefixList x w.length = w := by
    simpa [x] using tapeWindow_take w w.length le_rfl
  have htake : prefixList x n = w.take n := tapeWindow_take w n hn
  calc
    G.wordMass w = G.wordMass (prefixList x w.length) :=
      congrArg G.wordMass hfull.symm
    _ ≤ G.wordMass (prefixList x n) :=
      storageMass_window_le G.toPushdown.control G.timing
        (fun c => G.bet c.state c.top) x n w.length hn
    _ = G.wordMass (w.take n) := congrArg G.wordMass htake

private theorem finiteWager_bounds {Q : Type}
    (F : WeightedGambler fairLaw Q) (q : Q) (b : Bit) :
    0 ≤ F.wager q b ∧ F.wager q b ≤ 1 := by
  have hn (a : Bit) : 0 ≤ F.wager q a :=
    mul_nonneg (fairLaw.nonneg a) (F.factor_nonneg q a)
  refine ⟨hn b, ?_⟩
  calc
    F.wager q b ≤ ∑ a : Bit, F.wager q a :=
      Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ b)
    _ = 1 := F.fair q

private theorem finiteCylinder_cons {Q : Type}
    (F : WeightedGambler fairLaw Q) (q : Q) (b : Bit) (w : Word) :
    fairLaw.wordMass (b :: w) * F.capital q (b :: w) =
      F.wager q b * (fairLaw.wordMass w * F.capital (F.step q b) w) := by
  rw [LetterDistribution.wordMass_cons, WeightedGambler.capital,
    WeightedGambler.wager]
  ring

private theorem finiteCylinder_bounds {Q : Type}
    (F : WeightedGambler fairLaw Q) (q : Q) (w : Word) :
    0 ≤ fairLaw.wordMass w * F.capital q w ∧
      fairLaw.wordMass w * F.capital q w ≤ 1 := by
  induction w generalizing q with
  | nil => simp [LetterDistribution.wordMass, WeightedGambler.capital]
  | cons b w ih =>
    rw [finiteCylinder_cons]
    have hw := ih (F.step q b)
    have hb := finiteWager_bounds F q b
    exact ⟨mul_nonneg hb.1 hw.1,
      (mul_le_mul_of_nonneg_left hw.2 hb.1).trans
        (by simpa only [mul_one] using hb.2)⟩

private theorem finiteCylinder_append_le {Q : Type}
    (F : WeightedGambler fairLaw Q) (q : Q) (u v : Word) :
    fairLaw.wordMass (u ++ v) * F.capital q (u ++ v) ≤
      fairLaw.wordMass u * F.capital q u := by
  induction u generalizing q with
  | nil =>
    simpa [LetterDistribution.wordMass, WeightedGambler.capital] using
      (finiteCylinder_bounds F q v).2
  | cons b u ih =>
    simp only [List.cons_append, finiteCylinder_cons]
    exact mul_le_mul_of_nonneg_left (ih (F.step q b))
      (finiteWager_bounds F q b).1

/-- Every rational finite-state mass takes values in the unit interval. -/
theorem fsMass_bounds {μ : Mass} (hμ : μ ∈ fsMasses) (w : Word) :
    0 ≤ μ w ∧ μ w ≤ 1 := by
  obtain ⟨Q, _, F, _, rfl⟩ := hμ
  exact finiteCylinder_bounds F F.start w

/-- Extending a finite-state word cannot increase its probability. -/
theorem fsMass_append_le {μ : Mass} (hμ : μ ∈ fsMasses)
    (u v : Word) : μ (u ++ v) ≤ μ u := by
  obtain ⟨Q, _, F, _, rfl⟩ := hμ
  exact finiteCylinder_append_le F F.start u v

/-- Surprisal is antitone on positive probabilities. -/
theorem massCost_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logBits (1 / b) ≤ logBits (1 / a) := by
  unfold logBits
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (one_div_pos.mpr (ha.trans_le hab))
      (one_div_le_one_div_of_le ha hab))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- A logarithmic square comparison implies the corresponding
multiplicative comparison, for positive masses. -/
theorem square_mass_le_of_cost (a b d : ℝ) (ha : 0 < a)
    (hb : 0 < b)
    (hc : logBits (1 / b) ≤ 2 * logBits (1 / a) + d) :
    (2 : ℝ) ^ (-d) * a ^ 2 ≤ b := by
  have ht : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have heq (z : ℝ) : logBits (1 / z) * Real.log 2 = -Real.log z := by
    rw [logBits, one_div, Real.log_inv, div_mul_cancel₀ _ ht.ne']
  have H := mul_le_mul_of_nonneg_right hc ht.le
  rw [add_mul, mul_assoc, heq b, heq a] at H
  have hp : 0 < (2 : ℝ) ^ (-d) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hs : 0 < a ^ 2 := pow_pos ha _
  apply (Real.log_le_log_iff (mul_pos hp hs) hb).mp
  calc
    Real.log ((2 : ℝ) ^ (-d) * a ^ 2) =
        -(2 * (-Real.log a) + d * Real.log 2) := by
      rw [Real.log_mul hp.ne' hs.ne', Real.log_rpow (by norm_num),
        Real.log_pow]
      ring
    _ ≤ -(-Real.log b) := neg_le_neg H
    _ = Real.log b := neg_neg _

/-- Any fixed multiple of a shifted logarithm is sublinear on the
natural numbers; an arbitrary lower bound on the chosen size is
permitted. -/
theorem exists_small_logarithmic_overhead (A B ε : ℝ)
    (hε : 0 < ε) (L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ A * logBits ((n : ℝ) + B) / n < ε := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + B) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := B))
  have hreal :
      Tendsto (fun t : ℝ => Real.log t ^ 1 / ((1 : ℝ) * t + (-B)))
        atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-B) 1 one_ne_zero
  have hdiv :
      Tendsto (fun n : ℕ => A * logBits ((n : ℝ) + B) / n)
        atTop (𝓝 0) := by
    have ht : Tendsto
        (fun n : ℕ => (A / Real.log 2) *
          (Real.log ((n : ℝ) + B) ^ 1 /
            ((1 : ℝ) * ((n : ℝ) + B) + (-B))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (hreal.comp hshift).const_mul (A / Real.log 2)
    convert ht using 1
    funext n
    simp only [pow_one, one_mul]
    dsimp [logBits]
    ring
  have hev : ∀ᶠ n : ℕ in atTop,
      A * logBits ((n : ℝ) + B) / n < ε :=
    hdiv.eventually (eventually_lt_nhds hε)
  obtain ⟨n, hn, hL⟩ := (hev.and (eventually_ge_atTop L)).exists
  exact ⟨n, hL, hn⟩

private theorem ceiling_superblock_le (N M : ℕ) (hM : 1 ≤ M) :
    (((N + M - 1) / M : ℕ) : ℝ) ≤ (N : ℝ) / M + 1 := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hceil : (N + M - 1) / M ≤ N / M + 1 := by
    calc
      (N + M - 1) / M ≤ (N + M) / M :=
        Nat.div_le_div_right (Nat.sub_le _ _)
      _ = N / M + 1 := Nat.add_div_right N (by omega : 0 < M)
  have hquot : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
    apply (le_div_iff₀ hMR).2
    exact_mod_cast Nat.div_mul_le_self N M
  calc
    _ ≤ ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast hceil
    _ = ((N / M : ℕ) : ℝ) + 1 := by simp
    _ ≤ (N : ℝ) / M + 1 := add_le_add hquot le_rfl

/-- One rational finite-state predictor controls every complete
block sequence and its unfinished suffix. Short words have a
uniform finite cost as well, without applying the Laplace theorem
at a zero block count. -/
theorem laplace_word_costs (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ μ ∈ fsMasses, ∃ D : ℝ, 0 ≤ D ∧
      (∀ w : Word, w.length < k →
        0 < μ w ∧ logBits (1 / μ w) ≤ D) ∧
      (∀ (N : ℕ) (u v : Word), 1 ≤ N → u.length = N * k →
        v.length < k → 0 < μ (u ++ v) ∧
          logBits (1 / μ (u ++ v)) ≤
            (N : ℝ) * alignedEntropy u k N + (N : ℝ) * ε + D) := by
  obtain ⟨M, hM, hsmall⟩ := exists_small_logarithmic_overhead
    ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) ε hε 1
  obtain ⟨μ, hμ, hlap⟩ := laplaceSuperblock k M hk hM
  let B : ℝ := (M : ℝ) + (2 : ℝ) ^ k
  let P : ℝ := (2 : ℝ) ^ k * logBits B
  let S : ℝ := ∑ b : Fin k → Bit,
    |logBits (1 / μ (List.ofFn b))|
  let D : ℝ := S + (P + logBits B)
  have hB : 1 ≤ B := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    exact hm.trans (le_add_of_nonneg_right (by positivity))
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hlogB : 0 ≤ logBits B := by
    exact div_nonneg (Real.log_nonneg hB)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hP : 0 ≤ P := mul_nonneg (by positivity) hlogB
  have hS : 0 ≤ S := Finset.sum_nonneg (fun b _ => abs_nonneg _)
  have hs : P / (M : ℝ) ≤ ε := hsmall.le
  refine ⟨μ, hμ, D, add_nonneg hS (add_nonneg hP hlogB), ?_, ?_⟩
  · intro w hw
    let t : Word := List.replicate (k - w.length) (0 : Bit)
    let v : Word := w ++ t
    have hv : v.length = k := by
      simp only [v, t, List.length_append, List.length_replicate]
      omega
    let b : Fin k → Bit := fun i => (v[i.val]?).getD 0
    have hb : List.ofFn b = v := by
      apply List.ext_getElem (by simp [hv])
      intro i _ hj
      simp [b, List.getElem?_eq_getElem hj]
    have hp : 0 < μ v :=
      (hlap 1 v le_rfl (by simpa only [one_mul] using hv)).1
    have hm : μ v ≤ μ w := fsMass_append_le hμ w t
    refine ⟨hp.trans_le hm, ?_⟩
    have hbnd : |logBits (1 / μ (List.ofFn b))| ≤ S :=
      Finset.single_le_sum (fun c _ => abs_nonneg
        (logBits (1 / μ (List.ofFn c)))) (Finset.mem_univ b)
    rw [hb] at hbnd
    calc
      logBits (1 / μ w) ≤ logBits (1 / μ v) :=
        massCost_antitone hp hm
      _ ≤ |logBits (1 / μ v)| := le_abs_self _
      _ ≤ S := hbnd
      _ ≤ D := le_add_of_nonneg_right (add_nonneg hP hlogB)
  · intro N u v hN hu hv
    obtain ⟨hp, hc, hfrag⟩ := hlap N u hN hu
    have hf : μ u / B ≤ μ (u ++ v) := hfrag v hv
    have hquot : 0 < μ u / B := div_pos hp hBp
    refine ⟨hquot.trans_le hf, ?_⟩
    have hrec : logBits (1 / (μ u / B)) =
        logBits (1 / μ u) + logBits B := by
      simp only [logBits, one_div, Real.log_inv,
        Real.log_div hp.ne' hBp.ne']
      ring
    have hc' : logBits (1 / μ u) ≤
        (N : ℝ) * alignedEntropy u k N +
          (((N + M - 1) / M : ℕ) : ℝ) * P := by
      simpa only [P, B, mul_assoc] using hc
    have hceil := ceiling_superblock_le N M hM
    calc
      logBits (1 / μ (u ++ v)) ≤ logBits (1 / (μ u / B)) :=
        massCost_antitone hquot hf
      _ = logBits (1 / μ u) + logBits B := hrec
      _ ≤ (N : ℝ) * alignedEntropy u k N +
          (((N + M - 1) / M : ℕ) : ℝ) * P + logBits B :=
        add_le_add hc' le_rfl
      _ ≤ (N : ℝ) * alignedEntropy u k N +
          ((N : ℝ) / M + 1) * P + logBits B :=
        add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hceil hP)) le_rfl
      _ = (N : ℝ) * alignedEntropy u k N +
          (N : ℝ) * (P / M) + (P + logBits B) := by ring
      _ ≤ (N : ℝ) * alignedEntropy u k N + (N : ℝ) * ε + D :=
        add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)))
          (le_add_of_nonneg_left hS)

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.storageMass_window_le
#print axioms Agafonov.Algthermo.Storage.pushdownMass_take_le
#print axioms Agafonov.Algthermo.Storage.fsMass_bounds
#print axioms Agafonov.Algthermo.Storage.fsMass_append_le
#print axioms Agafonov.Algthermo.Storage.massCost_antitone
#print axioms Agafonov.Algthermo.Storage.square_mass_le_of_cost
#print axioms Agafonov.Algthermo.Storage.exists_small_logarithmic_overhead
#print axioms Agafonov.Algthermo.Storage.laplace_word_costs
