module
public import Agafonov.Closing.Umbrella.PalmAgeHistoryLaw
@[expose] public section

/-!
# The finite age/history entropy identity

The finite Palm history and next-gap table is a deterministic coarsening
of the induced capped return law. Its conditional entropy is related to
the stationary binary age/history table by a telescoping calculation.
This is the finite calculation in Kamae (1973), equation (4.24), and
the cold-review proof, section 3.
-/

namespace Agafonov.Kamae1973
open scoped BigOperators

/-- The entropy of a two-cell split is its conditional binary entropy.
This local identity also handles a zero marginal mass correctly. -/
private theorem returnBinaryEntropy_split
    (s z : ℝ) (_hs : 0 ≤ s) (hz : 0 ≤ z) (hzs : z ≤ s) :
    s * returnBinaryEntropy (z / s) =
      Real.negMulLog z + Real.negMulLog (s - z) -
        Real.negMulLog s := by
  by_cases hzero : s = 0
  · have hz0 : z = 0 := by linarith
    simp [returnBinaryEntropy, hzero, hz0]
  · have hrepr : s * (z / s) = z := by
      field_simp
    have hrest : s * (1 - z / s) = s - z := by
      rw [mul_sub, mul_one, hrepr]
    calc
      s * returnBinaryEntropy (z / s) =
          s * Real.negMulLog (z / s) +
            s * Real.negMulLog (1 - z / s) := by
          unfold returnBinaryEntropy
          ring
      _ = Real.negMulLog (s * (z / s)) +
            Real.negMulLog (s * (1 - z / s)) -
              Real.negMulLog s := by
          rw [Real.negMulLog_mul, Real.negMulLog_mul]
          ring
      _ = Real.negMulLog z + Real.negMulLog (s - z) -
            Real.negMulLog s := by
          rw [hrepr, hrest]

/-- The special star atom of the age-history table contributes exactly
the finite zero-tail binary entropy. This is the isolated T_A term in
the telescoping identity of Kamae (1973), (4.24). -/
private theorem returnTailEntropy_eq_star_row
    (μ : BlockFamily Bool) (p K A : ℕ) :
    returnTailEntropy μ A =
      Real.negMulLog (returnAgeHistoryJoint μ p K A (none, true)) +
        Real.negMulLog (returnAgeHistoryJoint μ p K A (none, false)) -
        Real.negMulLog (returnAgeHistoryMarginal μ p K A none) := by
  have hstar := returnAgeHistoryJoint_star μ p K A
  rw [hstar.1, hstar.2.1, hstar.2.2]
  have hfalse : 0 ≤ returnAllZeroMass μ (A + 1) :=
    μ.nonneg (A + 1) (fun _ => false)
  have htrue : 0 ≤ returnZerosThenOneMass μ A :=
    μ.nonneg (A + 1) (fun i => decide (i.val = A))
  have hdiff := returnZerosThenOne_eq_sub μ A
  have htotal :
      returnAllZeroMass μ A =
        returnZerosThenOneMass μ A + returnAllZeroMass μ (A + 1) := by
    linarith
  have hs : 0 ≤ returnAllZeroMass μ A := by linarith
  have hzle :
      returnZerosThenOneMass μ A ≤ returnAllZeroMass μ A := by
    linarith
  by_cases hzero : returnAllZeroMass μ A = 0
  · have hz0 : returnZerosThenOneMass μ A = 0 := by linarith
    have hf0 : returnAllZeroMass μ (A + 1) = 0 := by linarith
    simp [returnTailEntropy, hzero, hz0, hf0]
  · unfold returnTailEntropy
    rw [ite_eq_right hzero]
    have hsplit := returnBinaryEntropy_split
      (returnAllZeroMass μ A) (returnZerosThenOneMass μ A)
      hs htrue hzle
    have hrem :
        returnAllZeroMass μ A - returnZerosThenOneMass μ A =
          returnAllZeroMass μ (A + 1) := by
      linarith
    rw [hrem] at hsplit
    exact hsplit


/-- A conditional entropy is the sum of its finite conditional rows;
this is the elementary table form used in Kamae (1973), (4.24). -/
private theorem finiteConditionalEntropy_as_rows
    {X B : Type*} [Fintype X] [Fintype B]
    (J : X × B → ℝ) :
    finiteConditionalEntropy J =
      ∑ x : X, ((∑ b : B, Real.negMulLog (J (x, b))) -
        Real.negMulLog (finiteFstMarginal J x)) := by
  classical
  unfold finiteConditionalEntropy finiteLawEntropy
  rw [Fintype.sum_prod_type, Finset.sum_sub_distrib]

/-- Scaling every cell of a conditional row scales its conditional
entropy; the common mass term cancels in Kamae (1973), (4.24). -/
private theorem returnPalm_entropyRow_scale
    {B : Type*} [Fintype B] (r : ℝ) (f : B → ℝ) :
    (∑ b : B, Real.negMulLog (r * f b)) -
        Real.negMulLog (∑ b : B, r * f b) =
      r * ((∑ b : B, Real.negMulLog (f b)) -
        Real.negMulLog (∑ b : B, f b)) := by
  classical
  rw [← Finset.mul_sum]
  simp_rw [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Multiplying a finite joint table by a constant multiplies its
conditional entropy by that constant; C12 §3. -/
private theorem finiteConditionalEntropy_scaled
    {X B : Type*} [Fintype X] [Fintype B]
    (r : ℝ) (J : X × B → ℝ) :
    finiteConditionalEntropy (fun z => r * J z) =
      r * finiteConditionalEntropy J := by
  classical
  rw [finiteConditionalEntropy_as_rows, finiteConditionalEntropy_as_rows,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ b : B, Real.negMulLog (r * J (x, b))) -
      Real.negMulLog (∑ b : B, r * J (x, b)) =
    r * ((∑ b : B, Real.negMulLog (J (x, b))) -
      Real.negMulLog (∑ b : B, J (x, b)))
  exact returnPalm_entropyRow_scale r (fun b => J (x, b))

/-- Selecting one letter from the mixed finite table describes a
single cap-compatible exact-return event (Kamae 1973, (4.24)). -/
private theorem returnPalmMixedJoint_atom
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) (v : Fin p → Fin (K + 1))
    (b : Fin (L + 1)) :
    returnPalmMixedJoint μ hρ p K L (v, b) =
      ∑' d : ReturnGapTuple (p + 1),
        if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
            (returnGapCapTuple L d) (Fin.last p) = b then
          returnGapProbability μ d else 0 := by
  classical
  have h := returnPalmMixedJoint_event μ hρ p K L v
    (fun c : Fin (L + 1) => c = b)
  simpa using h

/-- At any positive cap the zero letter is impossible for a genuine
return gap; Kamae (1973), (4.20), and C12 §2. -/
private theorem returnPalmMixedJoint_zero_symbol
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmMixedJoint μ hρ p K (A + 1) (v, (0 : Fin (A + 2))) = 0 := by
  classical
  rw [returnPalmMixedJoint_atom μ hρ p K (A + 1) v (0 : Fin (A + 2))]
  refine (tsum_congr (fun d => ?_)).trans tsum_zero
  have hne : (returnGapCapTuple (A + 1) d) (Fin.last p) ≠
      (0 : Fin (A + 2)) := by
    intro h
    have hv := congrArg Fin.val h
    change min (d (Fin.last p) + 1) (A + 1) = 0 at hv
    omega
  simp [hne]

/-- An interior symbol of a cap-(A+1) gap block describes precisely
the return excess a, as in the telescoping proof C12 §3. -/
private theorem returnPalmMixedJoint_middle_symbol
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) (a : Fin A) (v : Fin p → Fin (K + 1)) :
    returnPalmMixedJoint μ hρ p K (A + 1)
        (v, a.castSucc.succ) =
      returnPalmHistoryHit μ p K a.val v := by
  classical
  calc
    returnPalmMixedJoint μ hρ p K (A + 1) (v, a.castSucc.succ) =
        ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              (returnGapCapTuple (A + 1) d) (Fin.last p) =
                a.castSucc.succ then
            returnGapProbability μ d else 0 :=
      returnPalmMixedJoint_atom μ hρ p K (A + 1) v a.castSucc.succ
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              d (Fin.last p) = a.val then
            returnGapProbability μ d else 0 := by
      apply tsum_congr
      intro d
      have ht :
          (returnGapCapTuple (A + 1) d) (Fin.last p) =
              a.castSucc.succ ↔
            d (Fin.last p) = a.val := by
        constructor
        · intro h
          have hv := congrArg Fin.val h
          change min (d (Fin.last p) + 1) (A + 1) = a.val + 1 at hv
          have _ha := a.isLt
          omega
        · intro h
          apply Fin.ext
          change min (d (Fin.last p) + 1) (A + 1) = a.val + 1
          have _ha := a.isLt
          omega
      simp only [ht]
    _ = returnPalmHistoryHit μ p K a.val v :=
      (returnPalmHistoryHit_exact μ hρ p K a.val v).symm

/-- The final symbol of a cap-(A+1) gap block is exactly the event
that the next return excess is at least A; C12 §3. -/
private theorem returnPalmMixedJoint_last_symbol
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmMixedJoint μ hρ p K (A + 1)
        (v, Fin.last (A + 1)) =
      returnPalmHistorySurvival μ p K A v := by
  classical
  calc
    returnPalmMixedJoint μ hρ p K (A + 1) (v, Fin.last (A + 1)) =
        ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              (returnGapCapTuple (A + 1) d) (Fin.last p) =
                Fin.last (A + 1) then
            returnGapProbability μ d else 0 :=
      returnPalmMixedJoint_atom μ hρ p K (A + 1) v (Fin.last (A + 1))
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              A ≤ d (Fin.last p) then
            returnGapProbability μ d else 0 := by
      apply tsum_congr
      intro d
      have ht :
          (returnGapCapTuple (A + 1) d) (Fin.last p) =
              Fin.last (A + 1) ↔
            A ≤ d (Fin.last p) := by
        constructor
        · intro h
          have hv := congrArg Fin.val h
          change min (d (Fin.last p) + 1) (A + 1) = A + 1 at hv
          omega
        · intro h
          apply Fin.ext
          change min (d (Fin.last p) + 1) (A + 1) = A + 1
          omega
      simp only [ht]
    _ = returnPalmHistorySurvival μ p K A v :=
      (returnPalmHistorySurvival_exact μ hρ p K A v).symm

/-- Split a capped gap alphabet into the unused zero letter, its
exact interior gaps, and its terminal survival letter, C12 §3. -/
private theorem returnPalm_fin_middle_sum
    (A : ℕ) (f : Fin (A + 2) → ℝ) :
    (∑ b : Fin (A + 2), f b) =
      f 0 + (∑ a : Fin A, f a.castSucc.succ) +
        f (Fin.last (A + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : (Fin.last A).succ = Fin.last (A + 1) := by rfl
  rw [hlast]
  ring

/-- Finite age summation telescopes the consecutive survival terms;
this is the finite identity in Kamae (1973), (4.24), C12 §3. -/
private theorem returnPalm_fin_telescope (A : ℕ) (f : ℕ → ℝ) :
    (∑ a : Fin A, (f (a.val + 1) - f a.val)) =
      f A - f 0 := by
  induction A with
  | zero =>
      simp
  | succ A ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring

/-- At a fixed capped history v, the stationary age rows telescope
to the conditional row of the capped Palm next-gap table.
This is the central finite calculation of C12 §3. -/
private theorem returnAge_some_row
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) (v : Fin p → Fin (K + 1)) :
    (∑ a : Fin A,
      ((∑ b : Bool,
          Real.negMulLog (returnAgeHistoryJoint μ p K A
            (some (a, v), b))) -
        Real.negMulLog (returnAgeHistoryMarginal μ p K A
          (some (a, v))))) =
      (∑ b : Fin (A + 2),
        Real.negMulLog (returnGapOneMass μ *
          returnPalmMixedJoint μ hρ p K (A + 1) (v, b))) -
        Real.negMulLog (returnGapOneMass μ *
          (inducedCappedLaw μ K hρ).law p v) := by
  classical
  let ρ : ℝ := returnGapOneMass μ
  let S : ℕ → ℝ := fun a =>
    Real.negMulLog (ρ * returnPalmHistorySurvival μ p K a v)
  let Z : ℕ → ℝ := fun a =>
    Real.negMulLog (ρ * returnPalmHistoryHit μ p K a v)
  have hrow (a : Fin A) :
      ((∑ b : Bool,
        Real.negMulLog (returnAgeHistoryJoint μ p K A
          (some (a, v), b))) -
        Real.negMulLog (returnAgeHistoryMarginal μ p K A
          (some (a, v)))) =
        Z a.val + (S (a.val + 1) - S a.val) := by
    rw [Fintype.sum_bool]
    rw [returnAgeHistoryJoint_some_true μ hρ p K A a v,
      returnAgeHistoryJoint_some_false μ hρ p K A a v,
      returnAgeHistoryMarginal_some μ hρ p K A a v]
    have hs := returnPalmHistorySurvival_step μ hρ p K a.val v
    rw [← hs]
    dsimp [S, Z, ρ]
    ring
  have hsum :
      (∑ a : Fin A,
        ((∑ b : Bool,
          Real.negMulLog (returnAgeHistoryJoint μ p K A
            (some (a, v), b))) -
          Real.negMulLog (returnAgeHistoryMarginal μ p K A
            (some (a, v))))) =
        (∑ a : Fin A, Z a.val) + S A - S 0 := by
    calc
      _ = ∑ a : Fin A, (Z a.val + (S (a.val + 1) - S a.val)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact hrow a
      _ = (∑ a : Fin A, Z a.val) +
            (∑ a : Fin A, (S (a.val + 1) - S a.val)) := by
        rw [Finset.sum_add_distrib]
      _ = (∑ a : Fin A, Z a.val) + S A - S 0 := by
        rw [returnPalm_fin_telescope A S]
        ring
  have hzero :
      S 0 =
        Real.negMulLog (ρ * (inducedCappedLaw μ K hρ).law p v) := by
    dsimp [S]
    rw [returnPalmHistorySurvival_zero μ hρ p K v]
  let f : Fin (A + 2) → ℝ := fun b =>
    Real.negMulLog (ρ *
      returnPalmMixedJoint μ hρ p K (A + 1) (v, b))
  have hfirst : f 0 = 0 := by
    dsimp [f]
    rw [returnPalmMixedJoint_zero_symbol μ hρ p K A v]
    simp
  have hmiddle (a : Fin A) :
      f a.castSucc.succ = Z a.val := by
    dsimp [f, Z]
    rw [returnPalmMixedJoint_middle_symbol μ hρ p K A a v]
  have hlast : f (Fin.last (A + 1)) = S A := by
    dsimp [f, S]
    rw [returnPalmMixedJoint_last_symbol μ hρ p K A v]
  have hblock :
      (∑ b : Fin (A + 2),
        Real.negMulLog (ρ *
          returnPalmMixedJoint μ hρ p K (A + 1) (v, b))) =
        (∑ a : Fin A, Z a.val) + S A := by
    calc
      _ = ∑ b : Fin (A + 2), f b := rfl
      _ = f 0 + (∑ a : Fin A, f a.castSucc.succ) +
            f (Fin.last (A + 1)) :=
        returnPalm_fin_middle_sum A f
      _ = (∑ a : Fin A, Z a.val) + S A := by
        rw [hfirst, hlast]
        have hmid :
            (∑ a : Fin A, f a.castSucc.succ) =
              ∑ a : Fin A, Z a.val := by
          apply Finset.sum_congr rfl
          intro a _
          exact hmiddle a
        rw [hmid]
        ring
  calc
    (∑ a : Fin A,
      ((∑ b : Bool,
          Real.negMulLog (returnAgeHistoryJoint μ p K A
            (some (a, v), b))) -
        Real.negMulLog (returnAgeHistoryMarginal μ p K A
          (some (a, v))))) =
        (∑ a : Fin A, Z a.val) + S A - S 0 := hsum
    _ = (∑ b : Fin (A + 2),
          Real.negMulLog (ρ *
            returnPalmMixedJoint μ hρ p K (A + 1) (v, b))) -
          Real.negMulLog (ρ *
            (inducedCappedLaw μ K hρ).law p v) := by
      rw [hblock, hzero]

/-- The joint-table star row is the only stationary-time term
left after telescoping the finite age rows, C12 §3. -/
theorem returnAgeConditionalEntropy_identity
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) :
    returnAgeConditionalEntropy μ p K A =
      returnGapOneMass μ *
        returnPalmConditionalIncrement μ hρ p K (A + 1) +
      returnTailEntropy μ A := by
  classical
  let ρ : ℝ := returnGapOneMass μ
  let J : ReturnAgeAtom p K A × Bool → ℝ :=
    returnAgeHistoryJoint μ p K A
  have hsome :
      (∑ av : Fin A × (Fin p → Fin (K + 1)),
        ((∑ b : Bool, Real.negMulLog (J (some av, b))) -
          Real.negMulLog (returnAgeHistoryMarginal μ p K A (some av)))) =
        ρ * returnPalmConditionalIncrement μ hρ p K (A + 1) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ = ∑ v : Fin p → Fin (K + 1),
          ((∑ b : Fin (A + 2),
              Real.negMulLog (ρ *
                returnPalmMixedJoint μ hρ p K (A + 1) (v, b))) -
            Real.negMulLog (ρ * (inducedCappedLaw μ K hρ).law p v)) := by
        apply Finset.sum_congr rfl
        intro v _
        exact returnAge_some_row μ hρ p K A v
      _ = finiteConditionalEntropy
          (fun z : (Fin p → Fin (K + 1)) × Fin (A + 2) =>
            ρ * returnPalmMixedJoint μ hρ p K (A + 1) z) := by
        rw [finiteConditionalEntropy_as_rows]
        apply Finset.sum_congr rfl
        intro v _
        have hmarg :
            finiteFstMarginal
              (fun z : (Fin p → Fin (K + 1)) × Fin (A + 2) =>
                ρ * returnPalmMixedJoint μ hρ p K (A + 1) z) v =
              ρ * (inducedCappedLaw μ K hρ).law p v := by
          unfold finiteFstMarginal
          rw [← Finset.mul_sum,
            returnPalmMixedJoint_first μ hρ p K (A + 1) v]
        rw [hmarg]
      _ = ρ * returnPalmConditionalIncrement μ hρ p K (A + 1) := by
        exact finiteConditionalEntropy_scaled ρ
          (returnPalmMixedJoint μ hρ p K (A + 1))
  have hstar :
      ((∑ b : Bool, Real.negMulLog (J (none, b))) -
        Real.negMulLog (returnAgeHistoryMarginal μ p K A none)) =
          returnTailEntropy μ A := by
    change (∑ b : Bool,
        Real.negMulLog (returnAgeHistoryJoint μ p K A (none, b))) -
      Real.negMulLog (returnAgeHistoryMarginal μ p K A none) =
        returnTailEntropy μ A
    rw [Fintype.sum_bool]
    have h := returnTailEntropy_eq_star_row μ p K A
    linarith
  calc
    returnAgeConditionalEntropy μ p K A =
        ∑ q : ReturnAgeAtom p K A,
          ((∑ b : Bool, Real.negMulLog (J (q, b))) -
            Real.negMulLog (returnAgeHistoryMarginal μ p K A q)) := by
      change finiteConditionalEntropy J = _
      exact finiteConditionalEntropy_as_rows J
    _ = (∑ av : Fin A × (Fin p → Fin (K + 1)),
          ((∑ b : Bool, Real.negMulLog (J (some av, b))) -
            Real.negMulLog (returnAgeHistoryMarginal μ p K A (some av)))) +
        ((∑ b : Bool, Real.negMulLog (J (none, b))) -
          Real.negMulLog (returnAgeHistoryMarginal μ p K A none)) := by
      rw [Fintype.sum_option]
      ring
    _ = returnGapOneMass μ *
          returnPalmConditionalIncrement μ hρ p K (A + 1) +
        returnTailEntropy μ A := by
      rw [hsome, hstar]

end Agafonov.Kamae1973
