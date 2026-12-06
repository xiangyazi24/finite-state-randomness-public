module
public import Agafonov.Closing.Umbrella.CappedReturnDecoder
@[expose] public section

/-!
# Decoding the finite binary past from capped returns

A finite scanner records the last return age and the preceding capped gaps,
oldest first. Reading the gaps in reverse reconstructs the last binary
symbols. This is the finite decoder in Kamae (1973), formula (4.24),
and the cylinder-level argument of the cold review, section 6.
-/

namespace Agafonov.Kamae1973
open Filter Topology
open scoped BigOperators

/-- Prefixing one additional oldest bit does not alter the observed
last-n suffix of a chronological finite past. -/
private theorem returnBinaryPastSuffix_cons
    (T n : ℕ) (h : n ≤ T) (c : Bool)
    (u : Fin T → Bool) :
    returnBinaryPastSuffix (T + 1) n (by omega)
      (Fin.cons c u) = returnBinaryPastSuffix T n h u := by
  funext i
  have hi : i.val < n := i.isLt
  have hnew : T + 1 - n + i.val < T + 1 := by omega
  have hold : T - n + i.val < T := by omega
  have heq :
      (⟨T + 1 - n + i.val, hnew⟩ : Fin (T + 1)) =
        (⟨T - n + i.val, hold⟩ : Fin T).succ := by
    apply Fin.ext
    change T + 1 - n + i.val = T - n + i.val + 1
    omega
  dsimp only [returnBinaryPastSuffix]
  rw [heq, Fin.cons_succ]

/-- Marginalizing an arbitrary number of leading binary coordinates
preserves the law of the final n bits and the next bit, by stationarity.
This is the finite-cylinder suffix identity in Kamae (1973), (4.24). -/
private theorem returnBinaryPastSuffix_law
    (μ : BlockFamily Bool) (n T : ℕ) (h : n ≤ T)
    (v : Fin n → Bool) (b : Bool) :
    (∑ u : Fin T → Bool,
      if returnBinaryPastSuffix T n h u = v then
        μ.law (T + 1) (Fin.snoc u b)
      else 0) =
      μ.law (n + 1) (Fin.snoc v b) := by
  classical
  induction T, h using Nat.le_induction with
  | base =>
      have hsame :
          ∀ u : Fin n → Bool,
            returnBinaryPastSuffix n n (Nat.le_refl n) u = u := by
        intro u
        funext i
        simp [returnBinaryPastSuffix]
      simp only [hsame]
      simp
  | succ T h ih =>
      let e : Bool × (Fin T → Bool) ≃ (Fin (T + 1) → Bool) :=
        Fin.consEquiv (fun _ : Fin (T + 1) => Bool)
      have hrewrite :
          (∑ u : Fin (T + 1) → Bool,
            if returnBinaryPastSuffix (T + 1) n (by omega) u = v then
              μ.law (T + 2) (Fin.snoc u b) else 0) =
          ∑ u : Fin T → Bool,
            if returnBinaryPastSuffix T n h u = v then
              μ.law (T + 1) (Fin.snoc u b) else 0 := by
        calc
          _ = ∑ z : Bool × (Fin T → Bool),
              if returnBinaryPastSuffix (T + 1) n (by omega)
                  (e z) = v then
                μ.law (T + 2) (Fin.snoc (e z) b)
              else 0 := by
                exact (e.sum_comp (fun u : Fin (T + 1) → Bool =>
                  if returnBinaryPastSuffix (T + 1) n (by omega) u = v then
                    μ.law (T + 2) (Fin.snoc u b) else 0)).symm
          _ = ∑ u : Fin T → Bool, ∑ a : Bool,
              if returnBinaryPastSuffix T n h u = v then
                μ.law (T + 2) (Fin.cons a (Fin.snoc u b))
              else 0 := by
                rw [Fintype.sum_prod_type, Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro a _
                change (if returnBinaryPastSuffix (T + 1) n (by omega)
                  (Fin.cons a u) = v then
                  μ.law (T + 2) (Fin.snoc (Fin.cons a u) b) else 0) =
                    (if returnBinaryPastSuffix T n h u = v then
                      μ.law (T + 2) (Fin.cons a (Fin.snoc u b)) else 0)
                rw [returnBinaryPastSuffix_cons T n h]
                rw [Fin.cons_snoc_eq_snoc_cons]
          _ = ∑ u : Fin T → Bool,
              if returnBinaryPastSuffix T n h u = v then
                μ.law (T + 1) (Fin.snoc u b) else 0 := by
              apply Finset.sum_congr rfl
              intro u _
              by_cases hu : returnBinaryPastSuffix T n h u = v
              · simp only [ite_eq_left hu]
                exact μ.shift_invariant (T + 1) (Fin.snoc u b)
              · simp [hu]
      exact hrewrite.trans ih

/-- Coarsening a finite joint law successively by two deterministic
functions agrees with coarsening by their composition. -/
private theorem returnFiniteJointCoarsen_comp
    {X Y Z B : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype B] (f : X → Y) (g : Y → Z)
    (J : X × B → ℝ) :
    finiteJointCoarsen g (finiteJointCoarsen f J) =
      finiteJointCoarsen (g ∘ f) J := by
  classical
  funext zb
  rcases zb with ⟨z, b⟩
  unfold finiteJointCoarsen
  calc
    (∑ y : Y,
      if g y = z then
        (∑ x : X, if f x = y then J (x, b) else 0)
      else 0) =
        ∑ y : Y, ∑ x : X,
          if g y = z ∧ f x = y then J (x, b) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : g y = z
        · simp [hy]
        · simp [hy]
    _ = ∑ x : X, ∑ y : Y,
          if g y = z ∧ f x = y then J (x, b) else 0 :=
      Finset.sum_comm
    _ = ∑ x : X, if g (f x) = z then J (x, b) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        have hterm (y : Y) :
            (if g y = z ∧ f x = y then J (x, b) else 0) =
              (if f x = y then
                (if g (f x) = z then J (x, b) else 0)
              else 0) := by
          by_cases hxy : f x = y
          · subst y
            simp
          · simp [hxy]
        calc
          (∑ y : Y,
            if g y = z ∧ f x = y then J (x, b) else 0) =
              ∑ y : Y,
                if f x = y then
                  (if g (f x) = z then J (x, b) else 0)
                else 0 := by
                  apply Finset.sum_congr rfl
                  intro y _
                  exact hterm y
          _ = if g (f x) = z then J (x, b) else 0 := by
            simp

/-- The finite scanner joint law, recapped by the explicit decoder,
is exactly the n-bit past/present cylinder table. -/
private theorem returnFiniteHistory_decoder_joint
    (μ : BlockFamily Bool) (T n : ℕ) (h : n ≤ T) :
    finiteJointCoarsen (returnDecodedBinaryPast n)
        (returnFiniteHistoryJoint μ T n (n + 1) n) =
      returnBinaryPastJoint μ n := by
  classical
  rw [returnFiniteHistoryJoint_is_coarsening]
  rw [returnFiniteJointCoarsen_comp]
  have hfun :
      (returnDecodedBinaryPast n ∘
        returnFiniteHistoryPartition T n (n + 1) n) =
        returnBinaryPastSuffix T n h := by
    funext u
    exact returnFiniteHistory_decodes_suffix T n h u
  rw [hfun]
  funext xb
  rcases xb with ⟨v, b⟩
  calc
    finiteJointCoarsen (returnBinaryPastSuffix T n h)
        (returnBinaryPastJoint μ T) (v, b) =
        (∑ u : Fin T → Bool,
          if returnBinaryPastSuffix T n h u = v then
            μ.law (T + 1) (Fin.snoc u b) else 0) := by
      unfold finiteJointCoarsen
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : returnBinaryPastSuffix T n h u = v
      · simp [hu, returnBinaryPastJoint]
      · simp [hu]
    _ = returnBinaryPastJoint μ n (v, b) :=
      returnBinaryPastSuffix_law μ n T h v b


/-- The limiting stationary age/history joint table is supported on
the exact graph of the deterministic n-bit past decoder. This replaces
an informal null-set assertion by finite-table convergence, as in
Kamae (1973), (4.24), and the cold review, section 6. -/
theorem returnAgeHistoryJoint_decodes_past
    (μ : BlockFamily Bool) (n : ℕ)
    (x : Fin n → Bool) (b : Bool) :
    (∑ q : ReturnAgeAtom n (n + 1) n,
      if returnDecodedBinaryPast n q = x then
        returnAgeHistoryJoint μ n (n + 1) n (q, b)
      else 0) =
      returnBinaryPastJoint μ n (x, b) := by
  classical
  have hlim :
      Filter.Tendsto (fun T : ℕ =>
        ∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
          else 0)
        Filter.atTop
        (nhds (∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnAgeHistoryJoint μ n (n + 1) n (q, b)
          else 0)) := by
    apply tendsto_finsetSum (Finset.univ : Finset
      (ReturnAgeAtom n (n + 1) n))
    intro q _
    by_cases hq : returnDecodedBinaryPast n q = x
    · simp only [ite_eq_left hq]
      exact returnFiniteHistoryJoint_tendsto μ n (n + 1) n (q, b)
    · simp only [ite_eq_right hq]
      exact tendsto_const_nhds
  have hconst : ∀ᶠ T : ℕ in Filter.atTop,
      (∑ q : ReturnAgeAtom n (n + 1) n,
        if returnDecodedBinaryPast n q = x then
          returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
        else 0) =
      returnBinaryPastJoint μ n (x, b) := by
    filter_upwards [Filter.eventually_ge_atTop n] with T hT
    have h := congrFun (returnFiniteHistory_decoder_joint μ T n hT) (x, b)
    calc
      (∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
          else 0) =
          finiteJointCoarsen (returnDecodedBinaryPast n)
            (returnFiniteHistoryJoint μ T n (n + 1) n) (x, b) := by
        unfold finiteJointCoarsen
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : returnDecodedBinaryPast n q = x
        · simp [hq]
        · simp [hq]
      _ = returnBinaryPastJoint μ n (x, b) := h
  have hlimConst :
      Filter.Tendsto (fun T : ℕ =>
        ∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
          else 0)
        Filter.atTop (nhds (returnBinaryPastJoint μ n (x, b))) :=
    tendsto_const_nhds.congr'
      (hconst.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hlim hlimConst

/-- The finite past decoder makes Q_n a refinement of the n-bit
past; finite conditional-entropy data processing therefore bounds its
conditional entropy by the n-th entropy increment.
Kamae (1973), formula (4.24), cold review section 6. -/
theorem returnAgeEntropy_le_binaryIncrement
    (μ : BlockFamily Bool) (n : ℕ) :
    returnAgeConditionalEntropy μ n (n + 1) n ≤
      μ.blockEntropy (n + 1) - μ.blockEntropy n := by
  classical
  let J : ReturnAgeAtom n (n + 1) n × Bool → ℝ :=
    returnAgeHistoryJoint μ n (n + 1) n
  have hnonneg : ∀ z, 0 ≤ J z :=
    returnAgeHistoryJoint_nonneg μ n (n + 1) n
  have htotal : (∑ z : ReturnAgeAtom n (n + 1) n × Bool, J z) = 1 :=
    returnAgeHistoryJoint_normalized μ n (n + 1) n
  have hcoarsen :
      finiteJointCoarsen (returnDecodedBinaryPast n) J =
        returnBinaryPastJoint μ n := by
    funext z
    rcases z with ⟨x, b⟩
    calc
      finiteJointCoarsen (returnDecodedBinaryPast n) J (x, b) =
          (∑ q : ReturnAgeAtom n (n + 1) n,
            if returnDecodedBinaryPast n q = x then J (q, b) else 0) := by
        unfold finiteJointCoarsen
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : returnDecodedBinaryPast n q = x
        · simp [hq]
        · simp [hq]
      _ = returnBinaryPastJoint μ n (x, b) :=
        returnAgeHistoryJoint_decodes_past μ n x b
  have hineq :=
    finiteConditionalEntropy_le_coarsen (returnDecodedBinaryPast n)
      J hnonneg htotal
  rw [hcoarsen] at hineq
  change returnAgeConditionalEntropy μ n (n + 1) n ≤
    returnBinaryPastConditionalEntropy μ n at hineq
  rw [returnBinaryPastConditionalEntropy_eq_increment μ n] at hineq
  exact hineq

end Agafonov.Kamae1973
