import Agafonov.Wall1949.WallDeBruijnMoment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local cyclic de Bruijn prefix estimates

Wall, *Normal numbers* (1949), Section 5, corrected
concatenation argument. The deterministic finite-prefix
bound is kept separate from the exponential exceptional-word
count. This distinction is important because the already
compiled second-moment theorem does not itself provide an
exponential upper tail.
-/

namespace Agafonov.Wall1949

open scoped BigOperators Classical

private theorem wallLocal_indicator_bounds
    (n k : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (t : ℕ) :
    0 ≤ wallCyclicIndicator n k c w t ∧
      wallCyclicIndicator n k c w t ≤ 1 := by
  unfold wallCyclicIndicator
  split_ifs <;> constructor <;> norm_num

private theorem wallLocal_prefixCount_cast
    (n k L : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) :
    (wallCyclicPrefixCount n k c w L : ℝ) =
      ∑ t ∈ Finset.range L, wallCyclicIndicator n k c w t := by
  classical
  unfold wallCyclicPrefixCount
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ∀ j : Fin k,
      wallPeriodicCycle n c (t + j.val) = w j
  · simp [wallCyclicIndicator, ht]
  · simp [wallCyclicIndicator, ht]

private theorem wallLocal_mean_bounds
    (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1)
    (q : ℕ) (hq : 0 < q) (t : ℕ) :
    0 ≤ wallMovingMean a q t ∧ wallMovingMean a q t ≤ 1 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range q, a (t + j) :=
    Finset.sum_nonneg (fun j _ => (ha (t + j)).1)
  have hle : (∑ j ∈ Finset.range q, a (t + j)) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range q, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => (ha (t + j)).2)
      _ = (q : ℝ) := by simp
  constructor
  · change 0 ≤ (∑ j ∈ Finset.range q, a (t + j)) / (q : ℝ)
    exact div_nonneg hnonneg hqR.le
  · change (∑ j ∈ Finset.range q, a (t + j)) / (q : ℝ) ≤ 1
    exact (div_le_iff₀ hqR).mpr (by simpa using hle)

/-- The precise prefix version of the moving-average bound:
the discrepancy from the target frequency is controlled by
the absolute mean deviations *on that prefix*, rather than
by the mean deviations on the whole cycle.
Wall (1949), Section 5, corrected concatenation argument. -/
theorem wallDeBruijn_prefix_meanAbs
    (n k L : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) :
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        (L : ℝ) / (2 : ℝ) ^ k| ≤
      (∑ t ∈ Finset.range L,
        |wallMovingMean (wallCyclicIndicator n k c w)
          (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹|) +
        ((n - k : ℕ) : ℝ) / 2 := by
  let q : ℕ := n - k + 1
  let a : ℕ → ℝ := wallCyclicIndicator n k c w
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let U : ℕ → ℝ := wallMovingMean a q
  have hq : 0 < q := by dsimp [q]; omega
  have ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1 :=
    wallLocal_indicator_bounds n k c w
  have hboundary :
      |(∑ t ∈ Finset.range L, U t) -
          ∑ t ∈ Finset.range L, a t| ≤
            ((q : ℝ) - 1) / 2 :=
    wallMovingMean_boundary a ha q L hq
  have hdiff :
      (∑ t ∈ Finset.range L, U t) - p * (L : ℝ) =
        ∑ t ∈ Finset.range L, (U t - p) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hphase :
      |(∑ t ∈ Finset.range L, U t) - p * (L : ℝ)| ≤
        ∑ t ∈ Finset.range L, |U t - p| := by
    rw [hdiff]
    exact Finset.abs_sum_le_sum_abs _ _
  have hqreal :
      ((q : ℝ) - 1) / 2 = ((n - k : ℕ) : ℝ) / 2 := by
    dsimp [q]
    push_cast
    ring
  have hsplit :
      (wallCyclicPrefixCount n k c w L : ℝ) -
          (L : ℝ) / (2 : ℝ) ^ k =
        ((∑ t ∈ Finset.range L, a t) -
          (∑ t ∈ Finset.range L, U t)) +
        ((∑ t ∈ Finset.range L, U t) -
          p * (L : ℝ)) := by
    rw [wallLocal_prefixCount_cast]
    dsimp [p]
    rw [div_eq_mul_inv]
    ring
  rw [hsplit]
  calc
    _ ≤
      |(∑ t ∈ Finset.range L, a t) -
        (∑ t ∈ Finset.range L, U t)| +
      |(∑ t ∈ Finset.range L, U t) - p * (L : ℝ)| :=
        abs_add_le _ _
    _ ≤ ((q : ℝ) - 1) / 2 +
        ∑ t ∈ Finset.range L, |U t - p| := by
      apply add_le_add
      · simpa only [abs_sub_comm] using hboundary
      · exact hphase
    _ = (∑ t ∈ Finset.range L, |U t - p|) +
        ((n - k : ℕ) : ℝ) / 2 := by
      rw [hqreal]
      ring

private theorem wallLocal_abs_sub_le_one
    (x y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x - y| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- A bounded absolute deviation costs at most delta for
each good position and at most one for each exceptional
position. Wall (1949), Section 5, local prefix counting. -/
private theorem wallLocal_bad_sum
    (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (L : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ t ∈ Finset.range L, |F t - p|) ≤
      δ * (L : ℝ) +
        (((Finset.range L).filter
          (fun t => δ < |F t - p|)).card : ℝ) := by
  classical
  have hterm (t : ℕ) :
      |F t - p| ≤
        δ + (if δ < |F t - p| then (1 : ℝ) else 0) := by
    by_cases ht : δ < |F t - p|
    · rw [if_pos ht]
      linarith [wallLocal_abs_sub_le_one (F t) p (hF t) hp]
    · rw [if_neg ht]
      simpa only [add_zero] using (le_of_not_gt ht)
  calc
    (∑ t ∈ Finset.range L, |F t - p|) ≤
      ∑ t ∈ Finset.range L,
        (δ + if δ < |F t - p| then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun t _ => hterm t)
    _ = δ * (L : ℝ) +
          (((Finset.range L).filter
            (fun t => δ < |F t - p|)).card : ℝ) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Finset.sum_boole]
        ring



/-- Exponential Markov for a finite family, optimized at
lambda = 4a/r. This requires only the centered MGF bound
with variance proxy r/4.
Wall (1949), Section 5, corrected Chernoff estimate. -/
private theorem wallLocal_chernoff_upper
    {Ω : Type*} [Fintype Ω]
    (X : Ω → ℝ) (M : ℝ)
    (r : ℕ) (hr : 0 < r)
    (a : ℝ) (ha : 0 < a)
    (hmgf : ∀ t : ℝ,
      (∑ ω : Ω, Real.exp (t * X ω)) ≤
        M * Real.exp ((r : ℝ) * t ^ 2 / 8)) :
    (((Finset.univ : Finset Ω).filter (fun ω => a < X ω)).card : ℝ)
      ≤ M * Real.exp (-2 * a ^ 2 / (r : ℝ)) := by
  classical
  let lamProfile : ℝ := 4 * a / (r : ℝ)
  let P : Ω → Prop := fun ω => a < X ω
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrR.ne'
  have hlamProfile : 0 ≤ lamProfile := (div_pos (by positivity : 0 < (4 : ℝ) * a) hrR).le
  have hpoint (ω : Ω) :
      (if P ω then Real.exp (lamProfile * a) else 0) ≤
        Real.exp (lamProfile * X ω) := by
    by_cases hp : P ω
    · simp only [if_pos hp]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hp.le hlamProfile)
    · simp only [if_neg hp]
      exact (Real.exp_pos _).le
  have hcount :
      (((Finset.univ : Finset Ω).filter P).card : ℝ) *
          Real.exp (lamProfile * a) ≤
        M * Real.exp ((r : ℝ) * lamProfile ^ 2 / 8) := by
    calc
      _ = ∑ ω : Ω, if P ω then Real.exp (lamProfile * a) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω : Ω, Real.exp (lamProfile * X ω) :=
        Finset.sum_le_sum (fun ω _ => hpoint ω)
      _ ≤ M * Real.exp ((r : ℝ) * lamProfile ^ 2 / 8) :=
        hmgf lamProfile
  have hopt :
      (r : ℝ) * lamProfile ^ 2 / 8 - lamProfile * a =
        -2 * a ^ 2 / (r : ℝ) := by
    dsimp [lamProfile]
    field_simp [hrne]
    ring
  calc
    (((Finset.univ : Finset Ω).filter P).card : ℝ) ≤
        (M * Real.exp ((r : ℝ) * lamProfile ^ 2 / 8)) /
          Real.exp (lamProfile * a) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr hcount
    _ = M * Real.exp ((r : ℝ) * lamProfile ^ 2 / 8 - lamProfile * a) := by
      rw [Real.exp_sub]
      ring
    _ = M * Real.exp (-2 * a ^ 2 / (r : ℝ)) := by
      rw [hopt]

/-- The two-sided finite Hoeffding count follows from
the centered MGF for both positive and negative parameters.
Wall (1949), Section 5, corrected exponential tail. -/
private theorem wallLocal_chernoff_two_sided
    {Ω : Type*} [Fintype Ω]
    (X : Ω → ℝ) (M : ℝ)
    (r : ℕ) (hr : 0 < r)
    (a : ℝ) (ha : 0 < a)
    (hmgf : ∀ t : ℝ,
      (∑ ω : Ω, Real.exp (t * X ω)) ≤
        M * Real.exp ((r : ℝ) * t ^ 2 / 8)) :
    (((Finset.univ : Finset Ω).filter
      (fun ω => a < |X ω|)).card : ℝ) ≤
        2 * M * Real.exp (-2 * a ^ 2 / (r : ℝ)) := by
  classical
  let B : Finset Ω :=
    (Finset.univ : Finset Ω).filter (fun ω => a < |X ω|)
  let P : Finset Ω :=
    (Finset.univ : Finset Ω).filter (fun ω => a < X ω)
  let Q : Finset Ω :=
    (Finset.univ : Finset Ω).filter (fun ω => a < -X ω)
  have hsub : B ⊆ P ∪ Q := by
    intro ω hω
    have hωabs : a < |X ω| := (Finset.mem_filter.mp hω).2
    have hωuniv : ω ∈ (Finset.univ : Finset Ω) := Finset.mem_univ ω
    by_cases hω0 : 0 ≤ X ω
    · have hh : a < X ω := by
        simpa only [abs_of_nonneg hω0] using hωabs
      exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hωuniv, hh⟩))
    · have hn : X ω ≤ 0 := (lt_of_not_ge hω0).le
      have hh : a < -X ω := by
        simpa only [abs_of_nonpos hn] using hωabs
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hωuniv, hh⟩))
  have hcard :
      (B.card : ℝ) ≤ (P.card : ℝ) + (Q.card : ℝ) := by
    exact_mod_cast
      ((Finset.card_le_card hsub).trans (Finset.card_union_le P Q))
  have hmgfNeg : ∀ t : ℝ,
      (∑ ω : Ω, Real.exp (t * (-X ω))) ≤
        M * Real.exp ((r : ℝ) * t ^ 2 / 8) := by
    intro t
    have heq :
        (∑ ω : Ω, Real.exp (t * (-X ω))) =
        ∑ ω : Ω, Real.exp ((-t) * X ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      congr 1
      ring
    rw [heq]
    have hh := hmgf (-t)
    have hpow : (-t) ^ 2 = t ^ 2 := by ring
    rw [hpow] at hh
    exact hh
  have hp :
      (P.card : ℝ) ≤ M * Real.exp (-2 * a ^ 2 / (r : ℝ)) :=
    wallLocal_chernoff_upper X M r hr a ha hmgf
  have hq :
      (Q.card : ℝ) ≤ M * Real.exp (-2 * a ^ 2 / (r : ℝ)) :=
    wallLocal_chernoff_upper (fun ω => -X ω) M r hr a ha hmgfNeg
  calc
    (B.card : ℝ) ≤ (P.card : ℝ) + (Q.card : ℝ) := hcard
    _ ≤ M * Real.exp (-2 * a ^ 2 / (r : ℝ)) +
          M * Real.exp (-2 * a ^ 2 / (r : ℝ)) :=
      add_le_add hp hq
    _ = 2 * M * Real.exp (-2 * a ^ 2 / (r : ℝ)) := by ring

/-- A finite family of centered uniform-word window indicators
obeys the desired two-sided exponential count as soon as its
joint exponential-moment inequality is available. Disjointness
is the condition that permits proving that MGF separately.
Wall (1949), Section 5, corrected concatenation argument. -/
theorem wallUniform_disjoint_tail_of_mgf
    (n k : ℕ) (hkn : k ≤ n)
    (s : Finset (Fin (n - k + 1))) (hs : s.Nonempty)
    (w : Fin k → Fin 2) (a : ℝ) (ha : 0 < a)
    (hmgf : ∀ t : ℝ,
      (∑ u : Fin n → Fin 2,
        Real.exp (t * (∑ j ∈ s,
          (wallUniformWordIndicator n k hkn w j u -
            ((2 : ℝ) ^ k)⁻¹)))) ≤
        (2 : ℝ) ^ n *
          Real.exp ((s.card : ℝ) * t ^ 2 / 8)) :
    (((Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun u => a <
        |∑ j ∈ s, (wallUniformWordIndicator n k hkn w j u -
          ((2 : ℝ) ^ k)⁻¹)|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ n *
        Real.exp (-2 * a ^ 2 / (s.card : ℝ)) := by
  exact wallLocal_chernoff_two_sided
    (fun u : Fin n → Fin 2 =>
      ∑ j ∈ s, (wallUniformWordIndicator n k hkn w j u -
        ((2 : ℝ) ^ k)⁻¹))
    ((2 : ℝ) ^ n) s.card (Finset.card_pos.mpr hs) a ha hmgf

/-- Starts in the same residue class modulo a positive word
length give pairwise nonoverlapping windows of that length.
Wall (1949), Section 5, corrected residue-class argument. -/
theorem wallUniform_residue_windows_disjoint
    (q k : ℕ) (_hk : 0 < k) (h : Fin k)
    (i j : Fin q)
    (hi : i.val % k = h.val) (hj : j.val % k = h.val)
    (hij : i ≠ j) :
    i.val + k ≤ j.val ∨ j.val + k ≤ i.val := by
  have hneq : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
  have hmod : i.val ≡ j.val [MOD k] := by
    change i.val % k = j.val % k
    exact hi.trans hj.symm
  rcases lt_or_gt_of_ne hneq with hijlt | hjlt
  · exact Or.inl (Nat.ModEq.add_le_of_lt hmod hijlt)
  · exact Or.inr (Nat.ModEq.add_le_of_lt hmod.symm hjlt)

private theorem wallLocal_modsum
    (q k : ℕ) (hk : 0 < k) (f : Fin q → ℝ) :
    (∑ j : Fin q, f j) =
      ∑ h : Fin k, ∑ j : Fin q,
        if j.val % k = h.val then f j else 0 := by
  classical
  have hone (j : Fin q) :
      f j = ∑ h : Fin k,
        if j.val % k = h.val then f j else 0 := by
    let h₀ : Fin k := ⟨j.val % k, Nat.mod_lt _ hk⟩
    have hiff (h : Fin k) :
        (j.val % k = h.val) ↔ h = h₀ := by
      constructor
      · intro hh
        apply Fin.ext
        exact hh.symm
      · intro hh
        exact (congrArg Fin.val hh).symm
    calc
      f j = ∑ h : Fin k, if h = h₀ then f j else 0 := by
        simp
      _ = ∑ h : Fin k,
            if j.val % k = h.val then f j else 0 := by
          apply Finset.sum_congr rfl
          intro h _
          simp only [hiff]
  calc
    (∑ j : Fin q, f j) =
        ∑ j : Fin q, ∑ h : Fin k,
          if j.val % k = h.val then f j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          exact hone j
    _ = ∑ h : Fin k, ∑ j : Fin q,
          if j.val % k = h.val then f j else 0 :=
      Finset.sum_comm

/-- If each residue class of length-k window starts satisfies
the stated relaxed exponential tail, then the whole uniform
word moving average satisfies the k-class union estimate.
This isolates the finite combinatorics from the missing
independent-window Hoeffding bound.
Wall (1949), Section 5, corrected concatenation argument. -/
theorem wallUniform_movingMean_tail_of_residue_tails
    (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (w : Fin k → Fin 2) (δ : ℝ)
    (hclasses : ∀ h : Fin k,
      (((Finset.univ : Finset (Fin n → Fin 2)).filter
        (fun u =>
          δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) <
            |∑ j : Fin (n - k + 1),
              (if j.val % k = h.val then
                wallUniformWordIndicator n k hkn w j u -
                  ((2 : ℝ) ^ k)⁻¹ else 0)|)).card : ℝ) ≤
        (2 : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2)) :
    (((Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun u =>
        δ < |wallUniformWordMean n k hkn w u -
          ((2 : ℝ) ^ k)⁻¹|)).card : ℝ) ≤
        (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
  classical
  let q : ℕ := n - k + 1
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let I : Fin q → (Fin n → Fin 2) → ℝ :=
    fun j u => wallUniformWordIndicator n k hkn w j u
  let S : (Fin n → Fin 2) → ℝ :=
    fun u => (∑ j : Fin q, I j u) - (q : ℝ) * p
  let R : Fin k → (Fin n → Fin 2) → ℝ :=
    fun h u => ∑ j : Fin q,
      if j.val % k = h.val then I j u - p else 0
  let P : (Fin n → Fin 2) → Prop :=
    fun u => δ < |wallUniformWordMean n k hkn w u - p|
  let Q : Fin k → (Fin n → Fin 2) → Prop :=
    fun h u => δ * (q : ℝ) / (k : ℝ) < |R h u|
  let B : ℝ :=
    (2 : ℝ) * ((2 ^ n : ℕ) : ℝ) *
      Real.exp (-2 * δ ^ 2 * (q : ℝ) / (k : ℝ) ^ 2)
  have hq : 0 < q := by dsimp [q]; omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hS (u : Fin n → Fin 2) :
      S u = ∑ h : Fin k, R h u := by
    have hfirst :
        S u = ∑ j : Fin q, (I j u - p) := by
      dsimp [S]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hfirst]
    exact wallLocal_modsum q k hk (fun j => I j u - p)
  have hmean (u : Fin n → Fin 2) :
      wallUniformWordMean n k hkn w u - p = S u / (q : ℝ) := by
    change
      (∑ j : Fin q, I j u) / (q : ℝ) - p =
        ((∑ j : Fin q, I j u) - (q : ℝ) * p) / (q : ℝ)
    field_simp [hqne]
  have hcover :
      (Finset.univ.filter P : Finset (Fin n → Fin 2)) ⊆
        (Finset.univ : Finset (Fin k)).biUnion
          (fun h => (Finset.univ : Finset (Fin n → Fin 2)).filter (Q h)) := by
    intro u hu
    have huP : P u := (Finset.mem_filter.mp hu).2
    have hbig : δ * (q : ℝ) < |S u| := by
      dsimp only [P] at huP
      rw [hmean u, abs_div, abs_of_pos hqR] at huP
      exact (lt_div_iff₀ hqR).mp huP
    have hsome : ∃ h : Fin k, Q h u := by
      by_contra hn
      have hall (h : Fin k) :
          |R h u| ≤ δ * (q : ℝ) / (k : ℝ) := by
        exact le_of_not_gt (fun hh => hn ⟨h, hh⟩)
      have hs :
          |S u| ≤ ∑ h : Fin k, |R h u| := by
        rw [hS u]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsums :
          (∑ h : Fin k, |R h u|) ≤ δ * (q : ℝ) := by
        calc
          _ ≤ ∑ _h : Fin k, δ * (q : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum (fun h _ => hall h)
          _ = δ * (q : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hkne]
      exact (not_lt_of_ge (hs.trans hsums)) hbig
    obtain ⟨h, hh⟩ := hsome
    exact Finset.mem_biUnion.mpr
      ⟨h, Finset.mem_univ h,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hh⟩⟩
  have hcardNat :
      (Finset.univ.filter P : Finset (Fin n → Fin 2)).card ≤
        ∑ h : Fin k,
          ((Finset.univ : Finset (Fin n → Fin 2)).filter (Q h)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcardR :
      (((Finset.univ : Finset (Fin n → Fin 2)).filter P).card : ℝ) ≤
        ∑ h : Fin k,
          (((Finset.univ : Finset (Fin n → Fin 2)).filter (Q h)).card : ℝ) := by
    exact_mod_cast hcardNat
  have hclass (h : Fin k) :
      (((Finset.univ : Finset (Fin n → Fin 2)).filter (Q h)).card : ℝ) ≤ B :=
    hclasses h
  have hclassSum :
      (∑ h : Fin k,
        (((Finset.univ : Finset (Fin n → Fin 2)).filter (Q h)).card : ℝ))
          ≤ (k : ℝ) * B := by
    calc
      _ ≤ ∑ _h : Fin k, B :=
        Finset.sum_le_sum (fun h _ => hclass h)
      _ = (k : ℝ) * B := by
        simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  calc
    (((Finset.univ : Finset (Fin n → Fin 2)).filter P).card : ℝ) ≤
        ∑ h : Fin k,
          (((Finset.univ : Finset (Fin n → Fin 2)).filter (Q h)).card : ℝ) :=
      hcardR
    _ ≤ (k : ℝ) * B := hclassSum
    _ = (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
      dsimp [B, q]
      push_cast
      ring

private theorem wallLocal_uniform_indicator_cyclic
    (n k : ℕ) (hkn : k ≤ n)
    (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2)
    (t : Fin (2 ^ n)) (j : Fin (n - k + 1)) :
    wallUniformWordIndicator n k hkn w j
        (wallCyclicWindow n c t) =
      wallCyclicIndicator n k c w (t.val + j.val) := by
  classical
  change
    (if ∀ i : Fin k,
      wallPeriodicCycle n c (t.val + (j.val + i.val)) = w i
      then (1 : ℝ) else 0) =
    (if ∀ i : Fin k,
      wallPeriodicCycle n c ((t.val + j.val) + i.val) = w i
      then (1 : ℝ) else 0)
  simp only [Nat.add_assoc]

private theorem wallLocal_uniform_mean_cyclic
    (n k : ℕ) (hkn : k ≤ n)
    (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (t : Fin (2 ^ n)) :
    wallMovingMean (wallCyclicIndicator n k c w)
        (n - k + 1) t.val =
      wallUniformWordMean n k hkn w (wallCyclicWindow n c t) := by
  let q : ℕ := n - k + 1
  have hsum :
      (∑ j ∈ Finset.range q,
        wallCyclicIndicator n k c w (t.val + j)) =
        ∑ j : Fin q,
          wallUniformWordIndicator n k hkn w j
            (wallCyclicWindow n c t) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    simp only [dif_pos hjq]
    exact (wallLocal_uniform_indicator_cyclic n k hkn c w t
      ⟨j, hjq⟩).symm
  change
    (∑ j ∈ Finset.range q,
      wallCyclicIndicator n k c w (t.val + j)) / (q : ℝ) =
    (∑ j : Fin q,
      wallUniformWordIndicator n k hkn w j
        (wallCyclicWindow n c t)) / (q : ℝ)
  rw [hsum]

/-- The de Bruijn bijection transports an exponential
exceptional-word estimate to exactly the same bound for
cyclic starts. This is the deterministic passage from the
uniform-word tail to the cyclic tail.
Wall (1949), Section 5, corrected concatenation argument. -/
theorem wallDeBruijn_exceptional_starts_of_uniform_tail
    (n k : ℕ) (hkn : k ≤ n)
    (c : Fin (2 ^ n) → Fin 2)
    (hc : IsCyclicDeBruijn n c)
    (w : Fin k → Fin 2) (δ : ℝ)
    (huniform :
      (((Finset.univ : Finset (Fin n → Fin 2)).filter
        (fun u => δ < |wallUniformWordMean n k hkn w u -
          ((2 : ℝ) ^ k)⁻¹|)).card : ℝ) ≤
        (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) /
            (k : ℝ) ^ 2)) :
    (((Finset.range (2 ^ n)).filter
      (fun t => δ <
        |wallMovingMean (wallCyclicIndicator n k c w)
          (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹|)).card : ℝ) ≤
        (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) /
            (k : ℝ) ^ 2) := by
  classical
  let P : ℕ → Prop := fun t =>
    δ < |wallMovingMean (wallCyclicIndicator n k c w)
      (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹|
  let Q : (Fin n → Fin 2) → Prop := fun u =>
    δ < |wallUniformWordMean n k hkn w u -
      ((2 : ℝ) ^ k)⁻¹|
  have hsum :
      (∑ t : Fin (2 ^ n),
        if P t.val then (1 : ℝ) else 0) =
      ∑ u : Fin n → Fin 2,
        if Q u then (1 : ℝ) else 0 := by
    calc
      _ = ∑ t : Fin (2 ^ n),
          if Q (wallCyclicWindow n c t) then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro t _
            have heq := wallLocal_uniform_mean_cyclic n k hkn c w t
            dsimp only [P, Q]
            rw [heq]
      _ = ∑ u : Fin n → Fin 2,
          if Q u then (1 : ℝ) else 0 :=
        wallDeBruijn_uniform_sum n c hc
          (fun u => if Q u then (1 : ℝ) else 0)
  have hcard :
      (((Finset.range (2 ^ n)).filter P).card : ℝ) =
      (((Finset.univ : Finset (Fin n → Fin 2)).filter Q).card : ℝ) := by
    calc
      _ = ∑ t ∈ Finset.range (2 ^ n),
          if P t then (1 : ℝ) else 0 :=
        (Finset.sum_boole P (Finset.range (2 ^ n))).symm
      _ = ∑ t : Fin (2 ^ n),
          if P t.val then (1 : ℝ) else 0 := by
            rw [Finset.sum_fin_eq_sum_range]
            apply Finset.sum_congr rfl
            intro t ht
            simp only [dif_pos (Finset.mem_range.mp ht)]
      _ = ∑ u : Fin n → Fin 2,
          if Q u then (1 : ℝ) else 0 := hsum
      _ = (((Finset.univ : Finset (Fin n → Fin 2)).filter Q).card : ℝ) :=
        Finset.sum_boole Q _
  rw [hcard]
  exact huniform

/-- The sharp local-prefix discrepancy estimate follows
from the exceptional-start count and the existing
moving-average boundary estimate. No uniform bound over
the *entire* period is substituted for the prefix sum.
Wall (1949), Section 5, corrected concatenation argument. -/
theorem wallDeBruijn_local_prefix_bound_of_exceptional
    (n k L : ℕ) (hL : L ≤ 2 ^ n)
    (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (δ : ℝ) (hδ : 0 ≤ δ)
    (hexceptional :
      (((Finset.range (2 ^ n)).filter
        (fun t => δ <
          |wallMovingMean (wallCyclicIndicator n k c w)
            (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹|)).card : ℝ) ≤
          (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
            Real.exp (-2 * δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) /
              (k : ℝ) ^ 2)) :
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        (L : ℝ) / (2 : ℝ) ^ k| ≤
      δ * (L : ℝ) +
        (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) /
            (k : ℝ) ^ 2) +
        ((n - k : ℕ) : ℝ) / 2 := by
  classical
  let F : ℕ → ℝ := wallMovingMean
    (wallCyclicIndicator n k c w) (n - k + 1)
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let Bad : Finset ℕ :=
    (Finset.range L).filter (fun t => δ < |F t - p|)
  let BadFull : Finset ℕ :=
    (Finset.range (2 ^ n)).filter (fun t => δ < |F t - p|)
  have hq : 0 < n - k + 1 := by omega
  have hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1 :=
    wallLocal_mean_bounds
      (wallCyclicIndicator n k c w)
      (wallLocal_indicator_bounds n k c w)
      (n - k + 1) hq
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) _
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    constructor
    · dsimp [p]
      positivity
    · dsimp [p]
      rw [← one_div]
      apply (div_le_iff₀ hpow).mpr
      have hpOne : (1 : ℝ) ≤ (2 : ℝ) ^ k :=
        one_le_pow₀ (by norm_num)
      simpa using hpOne
  have hbad : Bad.card ≤ BadFull.card := by
    apply Finset.card_le_card
    intro t ht
    have hpMem := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp hpMem.1).trans_le hL), hpMem.2⟩
  have hbadReal : (Bad.card : ℝ) ≤ (BadFull.card : ℝ) := by
    exact_mod_cast hbad
  have hbound :
      (∑ t ∈ Finset.range L, |F t - p|) ≤
        δ * (L : ℝ) + (Bad.card : ℝ) :=
    wallLocal_bad_sum F hF p hp L δ hδ
  have hprefix :=
    wallDeBruijn_prefix_meanAbs n k L c w
  change
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        (L : ℝ) / (2 : ℝ) ^ k| ≤
      (∑ t ∈ Finset.range L, |F t - p|) +
        ((n - k : ℕ) : ℝ) / 2 at hprefix
  have hexp :
      (BadFull.card : ℝ) ≤
        (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) /
            (k : ℝ) ^ 2) := hexceptional
  calc
    _ ≤ (∑ t ∈ Finset.range L, |F t - p|) +
        ((n - k : ℕ) : ℝ) / 2 := hprefix
    _ ≤ (δ * (L : ℝ) + (Bad.card : ℝ)) +
        ((n - k : ℕ) : ℝ) / 2 :=
      add_le_add hbound le_rfl
    _ ≤ δ * (L : ℝ) +
          (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
            Real.exp (-2 * δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) /
              (k : ℝ) ^ 2) +
          ((n - k : ℕ) : ℝ) / 2 := by
      linarith

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallUniform_disjoint_tail_of_mgf
#print axioms Agafonov.Wall1949.wallUniform_residue_windows_disjoint
#print axioms Agafonov.Wall1949.wallUniform_movingMean_tail_of_residue_tails
#print axioms Agafonov.Wall1949.wallDeBruijn_prefix_meanAbs
#print axioms Agafonov.Wall1949.wallDeBruijn_exceptional_starts_of_uniform_tail
#print axioms Agafonov.Wall1949.wallDeBruijn_local_prefix_bound_of_exceptional
