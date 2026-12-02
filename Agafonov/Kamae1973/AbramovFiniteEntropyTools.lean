import Agafonov.Kamae1973.FiniteLawFactorEntropy
import Agafonov.Kamae1973.EntropyIncrements
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conditional entropy of finite joint tables

Finite-table data processing and continuity for the conditional entropy
used in Kamae (1973), formula (4.24). The conditional coarsening
inequality is deduced from finite strong subadditivity; the limit
statement uses continuity of the finite Shannon summand.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- Coarsen the first coordinate of a finite joint table. -/
noncomputable def finiteJointCoarsen
    {X Q B : Type*} [Fintype X] [Fintype Q] [Fintype B]
    (f : X → Q) (p : X × B → ℝ) : Q × B → ℝ := by
  classical
  exact fun qb =>
    ∑ x : X, if f x = qb.1 then p (x, qb.2) else 0

/-- Finite coarsening preserves total mass. -/
theorem finiteJointCoarsen_total
    {X Q B : Type*} [Fintype X] [Fintype Q] [Fintype B]
    (f : X → Q) (p : X × B → ℝ) :
    (∑ qb : Q × B, finiteJointCoarsen f p qb) =
      ∑ xb : X × B, p xb := by
  classical
  unfold finiteJointCoarsen
  rw [Fintype.sum_prod_type]
  calc
    (∑ q : Q, ∑ b : B, ∑ x : X,
        if f x = q then p (x, b) else 0) =
        ∑ b : B, ∑ x : X, ∑ q : Q,
          if f x = q then p (x, b) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_comm]
    _ = ∑ b : B, ∑ x : X, p (x, b) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ xb : X × B, p xb := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem sum_negMulLog_ite_eq
    {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) (a : ℝ) :
    (∑ t : Q, Real.negMulLog (if q = t then a else 0)) =
      Real.negMulLog a := by
  classical
  calc
    (∑ t : Q, Real.negMulLog (if q = t then a else 0)) =
        ∑ t : Q, if q = t then Real.negMulLog a else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases h : q = t <;> simp [h]
    _ = Real.negMulLog a := by simp

private theorem finiteLawEntropy_delta_table
    {X Q B : Type*} [Fintype X] [Fintype Q] [Fintype B]
    [DecidableEq Q]
    (f : X → Q) (p : X × B → ℝ) :
    finiteLawEntropy
        (fun z : X × Q × B =>
          if f z.1 = z.2.1 then p (z.1, z.2.2) else 0) =
      finiteLawEntropy p := by
  classical
  unfold finiteLawEntropy
  simp only [Fintype.sum_prod_type]
  calc
    (∑ x : X, ∑ q : Q, ∑ b : B,
        Real.negMulLog (if f x = q then p (x, b) else 0)) =
        ∑ x : X, ∑ b : B, ∑ q : Q,
          Real.negMulLog (if f x = q then p (x, b) else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            exact Finset.sum_comm
    _ = ∑ x : X, ∑ b : B, Real.negMulLog (p (x, b)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro b _
      exact sum_negMulLog_ite_eq (f x) (p (x, b))

private theorem finiteLawEntropy_delta_fst
    {X Q B : Type*} [Fintype X] [Fintype Q] [Fintype B]
    [DecidableEq Q]
    (f : X → Q) (p : X × B → ℝ) :
    finiteLawEntropy
        (fun xq : X × Q =>
          ∑ b : B, if f xq.1 = xq.2 then p (xq.1, b) else 0) =
      finiteLawEntropy (finiteFstMarginal p) := by
  classical
  unfold finiteLawEntropy
  simp only [Fintype.sum_prod_type]
  calc
    (∑ x : X, ∑ q : Q,
        Real.negMulLog
          (∑ b : B, if f x = q then p (x, b) else 0)) =
        ∑ x : X, ∑ q : Q,
          Real.negMulLog
            (if f x = q then finiteFstMarginal p x else 0) := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro q _
              have hs :
                  (∑ b : B, if f x = q then p (x, b) else 0) =
                    if f x = q then finiteFstMarginal p x else 0 := by
                by_cases h : f x = q
                · simp [h, finiteFstMarginal]
                · simp [h]
              rw [hs]
    _ = ∑ x : X, Real.negMulLog (finiteFstMarginal p x) := by
      apply Finset.sum_congr rfl
      intro x _
      exact sum_negMulLog_ite_eq (f x) (finiteFstMarginal p x)

/-- Conditional entropy cannot decrease when the conditioning coordinate
is replaced by a deterministic coarsening. This is the finite-table
data-processing step of Kamae (1973), formula (4.24). -/
theorem finiteConditionalEntropy_le_coarsen
    {X Q B : Type*} [Fintype X] [Fintype Q] [Fintype B]
    (f : X → Q) (p : X × B → ℝ)
    (hp0 : ∀ xb, 0 ≤ p xb)
    (hp1 : ∑ xb : X × B, p xb = 1) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (finiteJointCoarsen f p) := by
  classical
  let r : X × Q × B → ℝ :=
    fun z => if f z.1 = z.2.1 then p (z.1, z.2.2) else 0
  have hr0 : ∀ z : X × Q × B, 0 ≤ r z := by
    rintro ⟨x, qb⟩
    rcases qb with ⟨q, b⟩
    by_cases h : f x = q
    · simp [r, h, hp0 (x, b)]
    · simp [r, h]
  have hr1 : (∑ z : X × Q × B, r z) = 1 := by
    calc
      (∑ z : X × Q × B, r z) =
          ∑ x : X, ∑ b : B, p (x, b) := by
            simp only [Fintype.sum_prod_type]
            calc
              (∑ x : X, ∑ q : Q, ∑ b : B, r (x, q, b)) =
                  ∑ x : X, ∑ b : B, ∑ q : Q, r (x, q, b) := by
                    apply Finset.sum_congr rfl
                    intro x _
                    exact Finset.sum_comm
              _ = ∑ x : X, ∑ b : B, p (x, b) := by
                apply Finset.sum_congr rfl
                intro x _
                apply Finset.sum_congr rfl
                intro b _
                simp [r]
      _ = ∑ xb : X × B, p xb := by rw [Fintype.sum_prod_type]
      _ = 1 := hp1
  have hxyz : finiteLawEntropy r = finiteLawEntropy p :=
    finiteLawEntropy_delta_table f p
  have hxq :
      finiteLawEntropy
          (fun xq : X × Q => ∑ b : B, r (xq.1, xq.2, b)) =
        finiteLawEntropy (finiteFstMarginal p) :=
    finiteLawEntropy_delta_fst f p
  have hcoarsen (qb : Q × B) :
      (∑ x : X, r (x, qb.1, qb.2)) =
        finiteJointCoarsen f p qb := by
    unfold finiteJointCoarsen
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : f x = qb.1
    · simp [r, h]
    · simp [r, h]
  have hqb :
      finiteLawEntropy
          (fun qb : Q × B => ∑ x : X, r (x, qb.1, qb.2)) =
        finiteLawEntropy (finiteJointCoarsen f p) := by
    have heq :
        (fun qb : Q × B => ∑ x : X, r (x, qb.1, qb.2)) =
          finiteJointCoarsen f p := by
      funext qb
      exact hcoarsen qb
    rw [heq]
  have hq :
      finiteLawEntropy
          (fun q : Q => ∑ x : X, ∑ b : B, r (x, q, b)) =
        finiteLawEntropy (finiteFstMarginal (finiteJointCoarsen f p)) := by
    have heq :
        (fun q : Q => ∑ x : X, ∑ b : B, r (x, q, b)) =
          finiteFstMarginal (finiteJointCoarsen f p) := by
      funext q
      calc
        (∑ x : X, ∑ b : B, r (x, q, b)) =
            ∑ b : B, ∑ x : X, r (x, q, b) :=
          Finset.sum_comm
        _ = ∑ b : B, finiteJointCoarsen f p (q, b) := by
          apply Finset.sum_congr rfl
          intro b _
          exact hcoarsen (q, b)
        _ = finiteFstMarginal (finiteJointCoarsen f p) q := rfl
    rw [heq]
  have hssa := finiteLawEntropy_strong_subadditive r hr0 hr1
  rw [hxyz, hq, hxq, hqb] at hssa
  unfold finiteConditionalEntropy
  linarith

private theorem finitePushforward_fst_eq
    {X B : Type*} [Fintype X] [Fintype B] [DecidableEq X]
    (p : X × B → ℝ) :
    finitePushforward (fun xb : X × B => xb.1) p =
      finiteFstMarginal p := by
  classical
  funext x
  unfold finitePushforward finiteFstMarginal
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- The conditional Shannon entropy of a normalized nonnegative finite
joint law is nonnegative; Kamae (1973), formula (4.24). -/
theorem finiteConditionalEntropy_nonneg_of_probability
    {X B : Type*} [Fintype X] [Fintype B]
    (p : X × B → ℝ)
    (hp0 : ∀ xb, 0 ≤ p xb)
    (hp1 : ∑ xb : X × B, p xb = 1) :
    0 ≤ finiteConditionalEntropy p := by
  classical
  have hfactor :=
    finiteLawEntropy_pushforward_le
      (fun xb : X × B => xb.1) p hp0 hp1
  rw [finitePushforward_fst_eq] at hfactor
  unfold finiteConditionalEntropy
  exact sub_nonneg.mpr hfactor

private theorem finiteLawEntropy_entrywise_tendsto
    {D : Type*} [Fintype D]
    (p : ℕ → D → ℝ) (plim : D → ℝ)
    (hp : ∀ d, Tendsto (fun T => p T d) atTop (𝓝 (plim d))) :
    Tendsto (fun T => finiteLawEntropy (p T)) atTop
      (𝓝 (finiteLawEntropy plim)) := by
  classical
  change Tendsto
    (fun T => ∑ d : D, Real.negMulLog (p T d)) atTop
    (𝓝 (∑ d : D, Real.negMulLog (plim d)))
  exact tendsto_finsetSum (Finset.univ : Finset D)
    (fun d _ => (Real.continuous_negMulLog.tendsto (plim d)).comp (hp d))

/-- Entrywise convergence of finite joint tables implies convergence of
their conditional entropies, without a separate positivity hypothesis.
This is the finite-continuity step of Kamae (1973), formula (4.24). -/
theorem finiteConditionalEntropy_entrywise_tendsto
    {Q B : Type*} [Fintype Q] [Fintype B]
    (J : ℕ → Q × B → ℝ) (Jlim : Q × B → ℝ)
    (hJ : ∀ z, Tendsto (fun T => J T z) atTop (𝓝 (Jlim z))) :
    Tendsto (fun T => finiteConditionalEntropy (J T))
      atTop (𝓝 (finiteConditionalEntropy Jlim)) := by
  have hjoint := finiteLawEntropy_entrywise_tendsto J Jlim hJ
  have hmarg (q : Q) :
      Tendsto (fun T => finiteFstMarginal (J T) q)
        atTop (𝓝 (finiteFstMarginal Jlim q)) := by
    change Tendsto (fun T => ∑ b : B, J T (q, b))
      atTop (𝓝 (∑ b : B, Jlim (q, b)))
    exact tendsto_finsetSum (Finset.univ : Finset B)
      (fun b _ => hJ (q, b))
  have hmargEntropy :=
    finiteLawEntropy_entrywise_tendsto
      (fun T => finiteFstMarginal (J T))
      (finiteFstMarginal Jlim) hmarg
  change Tendsto
    (fun T => finiteLawEntropy (J T) -
      finiteLawEntropy (finiteFstMarginal (J T))) atTop
    (𝓝 (finiteLawEntropy Jlim -
      finiteLawEntropy (finiteFstMarginal Jlim)))
  exact hjoint.sub hmargEntropy

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.finiteJointCoarsen_total
#print axioms Agafonov.Kamae1973.finiteConditionalEntropy_le_coarsen
#print axioms Agafonov.Kamae1973.finiteConditionalEntropy_nonneg_of_probability
#print axioms Agafonov.Kamae1973.finiteConditionalEntropy_entrywise_tendsto
