import Agafonov.Kamae1973.AbramovAgeHistoryTable
import Agafonov.Kamae1973.AbramovFiniteEntropyTools
import Agafonov.Kamae1973.InducedCapRefinement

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

/-- The mixed-cap finite Palm joint law of (past p gaps, next gap). -/
noncomputable def returnPalmMixedJoint
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) :
    ((Fin p → Fin (K + 1)) × Fin (L + 1)) → ℝ := by
  classical
  exact fun vw =>
    ∑ d : Fin (p + 1) → Fin (max K L + 1),
      if (∀ i : Fin p,
            returnRecapLetter K (d i.castSucc) = vw.1 i) ∧
          returnRecapLetter L (d (Fin.last p)) = vw.2 then
        (inducedCappedLaw μ (max K L) hρ).law (p + 1) d
      else 0

/-- Finite conditional entropy G(p,K,L). -/
noncomputable def returnPalmConditionalIncrement
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) : ℝ :=
  finiteConditionalEntropy (returnPalmMixedJoint μ hρ p K L)

/-- The finite conditional entropy of the present bit given Q. -/
noncomputable def returnAgeConditionalEntropy
    (μ : BlockFamily Bool) (p K A : ℕ) : ℝ :=
  finiteConditionalEntropy (returnAgeHistoryJoint μ p K A)

/-- Binary entropy, totalized at zero and one. -/
noncomputable def returnBinaryEntropy (t : ℝ) : ℝ :=
  Real.negMulLog t + Real.negMulLog (1 - t)

/-- Star contribution T_A. -/
noncomputable def returnTailEntropy (μ : BlockFamily Bool)
    (A : ℕ) : ℝ :=
  if returnAllZeroMass μ A = 0 then 0
  else
    returnAllZeroMass μ A *
      returnBinaryEntropy
        (returnZerosThenOneMass μ A / returnAllZeroMass μ A)

/-- The deterministic map taking a full finite capped gap word to its
two recapped output coordinates. This is the finite-map form of the
mixed Palm joint law in Kamae (1973), (4.24). -/
private def returnPalmMixedProjection (p K L : ℕ)
    (d : Fin (p + 1) → Fin (max K L + 1)) :
    (Fin p → Fin (K + 1)) × Fin (L + 1) :=
  (fun i => returnRecapLetter K (d i.castSucc),
    returnRecapLetter L (d (Fin.last p)))

/-- The mixed table is exactly a finite deterministic pushforward
of the length-(p+1) induced capped law. -/
private theorem returnPalmMixedJoint_eq_pushforward
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) :
    returnPalmMixedJoint μ hρ p K L =
      finitePushforward (returnPalmMixedProjection p K L)
        ((inducedCappedLaw μ (max K L) hρ).law (p + 1)) := by
  classical
  funext z
  unfold returnPalmMixedJoint finitePushforward
  apply Finset.sum_congr rfl
  intro d _
  have hiff :
      ((∀ i : Fin p,
          returnRecapLetter K (d i.castSucc) = z.1 i) ∧
        returnRecapLetter L (d (Fin.last p)) = z.2) ↔
        returnPalmMixedProjection p K L d = z := by
    constructor
    · rintro ⟨hfirst, hlast⟩
      apply Prod.ext
      · funext i
        exact hfirst i
      · exact hlast
    · intro h
      exact ⟨fun i => congrFun (congrArg Prod.fst h) i,
        congrArg Prod.snd h⟩
  by_cases h :
      (∀ i : Fin p,
          returnRecapLetter K (d i.castSucc) = z.1 i) ∧
        returnRecapLetter L (d (Fin.last p)) = z.2
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hp => h (hiff.mpr hp))]

/-- The mixed Palm joint table is nonnegative because it is a finite
pushforward of the nonnegative capped block law. -/
theorem returnPalmMixedJoint_nonneg
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) (z : (Fin p → Fin (K + 1)) × Fin (L + 1)) :
    0 ≤ returnPalmMixedJoint μ hρ p K L z := by
  rw [returnPalmMixedJoint_eq_pushforward]
  exact finitePushforward_nonneg
    (returnPalmMixedProjection p K L)
    ((inducedCappedLaw μ (max K L) hρ).law (p + 1))
    (fun d => (inducedCappedLaw μ (max K L) hρ).nonneg (p + 1) d) z

/-- The mixed Palm joint table is normalized: finite deterministic
pushforward preserves the total mass one of the induced block law. -/
theorem returnPalmMixedJoint_normalized
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) :
    (∑ z : (Fin p → Fin (K + 1)) × Fin (L + 1),
      returnPalmMixedJoint μ hρ p K L z) = 1 := by
  classical
  let lamProfile := inducedCappedLaw μ (max K L) hρ
  calc
    (∑ z : (Fin p → Fin (K + 1)) × Fin (L + 1),
        returnPalmMixedJoint μ hρ p K L z) =
        ∑ z : (Fin p → Fin (K + 1)) × Fin (L + 1),
          finitePushforward (returnPalmMixedProjection p K L)
            (lamProfile.law (p + 1)) z := by
          apply Finset.sum_congr rfl
          intro z _
          exact congrFun (returnPalmMixedJoint_eq_pushforward μ hρ p K L) z
    _ = ∑ d : Fin (p + 1) → Fin (max K L + 1),
          lamProfile.law (p + 1) d :=
      finitePushforward_sum
        (returnPalmMixedProjection p K L) (lamProfile.law (p + 1))
    _ = 1 := lamProfile.normalized (p + 1)


/-- Recapping a symbol at its own cap leaves the symbol unchanged. -/
private theorem returnRecapLetter_self
    (K : ℕ) (x : Fin (K + 1)) :
    returnRecapLetter K x = x := by
  apply Fin.ext
  change min x.val K = x.val
  exact min_eq_left (Nat.lt_succ_iff.mp x.isLt)

/-- At equal caps the joint table is the original induced
(p+1)-block law, written in snoc coordinates. -/
private theorem returnPalmMixedJoint_sameCap
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K : ℕ) (v : Fin p → Fin (K + 1))
    (b : Fin (K + 1)) :
    returnPalmMixedJoint μ hρ p K K (v, b) =
      (inducedCappedLaw μ K hρ).law (p + 1) (Fin.snoc v b) := by
  classical
  have hcond (d : Fin (p + 1) → Fin (K + 1)) :
      ((∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) ∧
        returnRecapLetter K (d (Fin.last p)) = b) ↔
        d = Fin.snoc v b := by
    simp_rw [returnRecapLetter_self]
    constructor
    · rintro ⟨hfirst, hlast⟩
      have hinit : Fin.init d = v := funext hfirst
      calc
        d = Fin.snoc (Fin.init d) (d (Fin.last p)) :=
          (Fin.snoc_init_self d).symm
        _ = Fin.snoc v b := by rw [hinit, hlast]
    · intro h
      rw [h]
      constructor
      · intro i
        simp
      · simp
  unfold returnPalmMixedJoint
  generalize hD : max K K = D
  have hDK : K = D := by rw [← hD]; exact (max_self K).symm
  subst hDK
  change
    (∑ d : Fin (p + 1) → Fin (K + 1),
      if (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) ∧
          returnRecapLetter K (d (Fin.last p)) = b then
        (inducedCappedLaw μ K hρ).law (p + 1) d else 0) =
      (inducedCappedLaw μ K hρ).law (p + 1) (Fin.snoc v b)
  calc
    _ = ∑ d : Fin (p + 1) → Fin (K + 1),
        if d = Fin.snoc v b then
          (inducedCappedLaw μ K hρ).law (p + 1) d else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d = Fin.snoc v b
      · rw [if_pos ((hcond d).2 hd), if_pos hd]
      · rw [if_neg (fun h => hd ((hcond d).1 h)), if_neg hd]
    _ = (inducedCappedLaw μ K hρ).law (p + 1) (Fin.snoc v b) := by
      simp

/-- The snoc equivalence reindexes a history and a final gap as a
single consecutive word, exactly as in the stationary block law. -/
private def returnPalmSameCapEquiv (p K : ℕ) :
    ((Fin p → Fin (K + 1)) × Fin (K + 1)) ≃
      (Fin (p + 1) → Fin (K + 1)) :=
  (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun _ : Fin (p + 1) => Fin (K + 1)))

/-- The snoc equivalence maps a history and its final gap to the
corresponding full block. -/
private theorem returnPalmSameCapEquiv_apply
    (p K : ℕ) (v : Fin p → Fin (K + 1)) (b : Fin (K + 1)) :
    returnPalmSameCapEquiv p K (v, b) = Fin.snoc v b := by
  rfl

/-- At a common cap the mixed conditional entropy is the successive
Shannon block-entropy increment, by the snoc equivalence and prefix
consistency (Kamae 1973, (4.24)). -/
theorem returnPalmConditionalIncrement_sameCap
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K : ℕ) :
    returnPalmConditionalIncrement μ hρ p K K =
      (inducedCappedLaw μ K hρ).blockEntropy (p + 1) -
        (inducedCappedLaw μ K hρ).blockEntropy p := by
  classical
  let lamProfile := inducedCappedLaw μ K hρ
  have hjoint :
      finiteLawEntropy (returnPalmMixedJoint μ hρ p K K) =
        lamProfile.blockEntropy (p + 1) := by
    unfold finiteLawEntropy BlockFamily.blockEntropy
    calc
      (∑ z : (Fin p → Fin (K + 1)) × Fin (K + 1),
          Real.negMulLog (returnPalmMixedJoint μ hρ p K K z)) =
          ∑ z : (Fin p → Fin (K + 1)) × Fin (K + 1),
            Real.negMulLog
              (lamProfile.law (p + 1) (returnPalmSameCapEquiv p K z)) := by
          apply Finset.sum_congr rfl
          rintro ⟨v, b⟩ _
          rw [returnPalmMixedJoint_sameCap]
          rw [returnPalmSameCapEquiv_apply]
      _ = ∑ d : Fin (p + 1) → Fin (K + 1),
            Real.negMulLog (lamProfile.law (p + 1) d) :=
        (returnPalmSameCapEquiv p K).sum_comp
          (fun d => Real.negMulLog (lamProfile.law (p + 1) d))
  have hmarginal :
      finiteFstMarginal (returnPalmMixedJoint μ hρ p K K) =
        lamProfile.law p := by
    funext v
    unfold finiteFstMarginal
    simp_rw [returnPalmMixedJoint_sameCap]
    exact lamProfile.prefix_consistent p v
  unfold returnPalmConditionalIncrement finiteConditionalEntropy
  rw [hjoint, hmarginal]
  rfl


/-- Summing the next-gap coordinate leaves the capped past law.
The finite projection and cap-factor identities are those of
Kamae (1973), (4.24), and C12 §3. -/
theorem returnPalmMixedJoint_first
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) (v : Fin p → Fin (K + 1)) :
    (∑ b : Fin (L + 1), returnPalmMixedJoint μ hρ p K L (v, b)) =
      (inducedCappedLaw μ K hρ).law p v := by
  classical
  let D := max K L
  let lamProfile := inducedCappedLaw μ D hρ
  have hsum :
      (∑ b : Fin (L + 1), returnPalmMixedJoint μ hρ p K L (v, b)) =
        ∑ d : Fin (p + 1) → Fin (D + 1),
          if (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) then
            lamProfile.law (p + 1) d else 0 := by
    change
      (∑ b : Fin (L + 1), ∑ d : Fin (p + 1) → Fin (D + 1),
        if (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) ∧
            returnRecapLetter L (d (Fin.last p)) = b then
          lamProfile.law (p + 1) d else 0) =
      ∑ d : Fin (p + 1) → Fin (D + 1),
        if (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) then
          lamProfile.law (p + 1) d else 0
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hfirst : ∀ i : Fin p,
        returnRecapLetter K (d i.castSucc) = v i
    · simp [hfirst]
    · simp [hfirst]
  have hprefix (d : Fin (p + 1) → Fin (D + 1)) :
      (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) ↔
        returnRecapBlock K (Fin.init d) = v := by
    change (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) ↔
      (fun i : Fin p => returnRecapLetter K (d i.castSucc)) = v
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hreindex :
      (∑ d : Fin (p + 1) → Fin (D + 1),
        if (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) then
          lamProfile.law (p + 1) d else 0) =
        ∑ w : Fin p → Fin (D + 1),
          if returnRecapBlock K w = v then lamProfile.law p w else 0 := by
    calc
      _ = ∑ d : Fin (p + 1) → Fin (D + 1),
          if returnRecapBlock K (Fin.init d) = v then
            lamProfile.law (p + 1) d else 0 := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hfirst : ∀ i : Fin p,
            returnRecapLetter K (d i.castSucc) = v i
        · rw [if_pos hfirst, if_pos ((hprefix d).mp hfirst)]
        · rw [if_neg hfirst,
            if_neg (fun h => hfirst ((hprefix d).mpr h))]
      _ = ∑ z : (Fin p → Fin (D + 1)) × Fin (D + 1),
          if returnRecapBlock K (Fin.init (returnPalmSameCapEquiv p D z)) = v
          then lamProfile.law (p + 1) (returnPalmSameCapEquiv p D z) else 0 :=
        ((returnPalmSameCapEquiv p D).sum_comp
          (fun d : Fin (p + 1) → Fin (D + 1) =>
            if returnRecapBlock K (Fin.init d) = v then
              lamProfile.law (p + 1) d else 0)).symm
      _ = ∑ z : (Fin p → Fin (D + 1)) × Fin (D + 1),
          if returnRecapBlock K z.1 = v then
            lamProfile.law (p + 1) (Fin.snoc z.1 z.2) else 0 := by
        apply Finset.sum_congr rfl
        rintro ⟨w, c⟩ _
        simp [returnPalmSameCapEquiv_apply]
      _ = ∑ w : Fin p → Fin (D + 1), ∑ c : Fin (D + 1),
          if returnRecapBlock K w = v then
            lamProfile.law (p + 1) (Fin.snoc w c) else 0 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ w : Fin p → Fin (D + 1),
          if returnRecapBlock K w = v then lamProfile.law p w else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : returnRecapBlock K w = v
        · simp only [if_pos hw]
          exact lamProfile.prefix_consistent p w
        · simp [hw]
  calc
    (∑ b : Fin (L + 1), returnPalmMixedJoint μ hρ p K L (v, b)) =
        ∑ d : Fin (p + 1) → Fin (D + 1),
          if (∀ i : Fin p, returnRecapLetter K (d i.castSucc) = v i) then
            lamProfile.law (p + 1) d else 0 := hsum
    _ = ∑ w : Fin p → Fin (D + 1),
          if returnRecapBlock K w = v then lamProfile.law p w else 0 := hreindex
    _ = (inducedCappedLaw μ K hρ).law p v :=
      (inducedCappedLaw_cap_factor μ hρ K D (le_max_left K L) p v).symm

/-- Selecting one finite target value inside a finite sum is a single
atom, independently of whether the selector has other values. -/
private theorem returnPalm_sum_indicator
    {B : Type*} [Fintype B] [DecidableEq B]
    (P : B → Prop) [DecidablePred P] (c : B) (x : ℝ) :
    (∑ b : B, if P b then (if c = b then x else 0) else 0) =
      if P c then x else 0 := by
  classical
  calc
    _ = ∑ b : B, if b = c then (if P c then x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : b = c
      · subst b
        simp
      · simp [h, Ne.symm h]
    _ = if P c then x else 0 := by simp

/-- Integrating an indicator on a capped alphabet is exactly summing
the corresponding exact-return probabilities; C12 §2. -/
private theorem returnPalm_cap_event
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (D m : ℕ) (P : (Fin m → Fin (D + 1)) → Prop)
    [DecidablePred P] :
    (∑ w : Fin m → Fin (D + 1),
      if P w then (inducedCappedLaw μ D hρ).law m w else 0) =
      ∑' d : ReturnGapTuple m,
        if P (returnGapCapTuple D d) then returnGapProbability μ d else 0 := by
  classical
  have h := inducedCappedLaw_tsum_comp μ hρ D m
    (fun w : Fin m → Fin (D + 1) => if P w then (1 : ℝ) else 0)
  simpa only [ite_mul, one_mul, zero_mul] using h.symm

/-- An observable of the mixed Palm table is an exact-return event.
The common large cap can be removed by the cap-composition identity;
Kamae (1973), (4.24), and C12 §2. -/
private theorem returnPalmMixedJoint_event
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K L : ℕ) (v : Fin p → Fin (K + 1))
    (P : Fin (L + 1) → Prop) [DecidablePred P] :
    (∑ b : Fin (L + 1),
      if P b then returnPalmMixedJoint μ hρ p K L (v, b) else 0) =
      ∑' d : ReturnGapTuple (p + 1),
        if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
            P ((returnGapCapTuple L d) (Fin.last p)) then
          returnGapProbability μ d else 0 := by
  classical
  let D := max K L
  let E : (Fin (p + 1) → Fin (D + 1)) → Prop := fun w =>
    (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
      P (returnRecapLetter L (w (Fin.last p)))
  have hsum :
      (∑ b : Fin (L + 1),
        if P b then returnPalmMixedJoint μ hρ p K L (v, b) else 0) =
        ∑ w : Fin (p + 1) → Fin (D + 1),
          if E w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0 := by
    calc
      _ = ∑ b : Fin (L + 1), ∑ w : Fin (p + 1) → Fin (D + 1),
          if P b then
            (if (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
                  returnRecapLetter L (w (Fin.last p)) = b then
              (inducedCappedLaw μ D hρ).law (p + 1) w else 0)
          else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : P b
        · simp [returnPalmMixedJoint, h, D]
        · simp [h]
      _ = ∑ w : Fin (p + 1) → Fin (D + 1), ∑ b : Fin (L + 1),
          if P b then
            (if (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
                  returnRecapLetter L (w (Fin.last p)) = b then
              (inducedCappedLaw μ D hρ).law (p + 1) w else 0)
          else 0 := Finset.sum_comm
      _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          if E w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        dsimp [E]
        by_cases hv : ∀ i : Fin p,
            returnRecapLetter K (w i.castSucc) = v i
        · simp only [hv, implies_true, true_and]
          exact returnPalm_sum_indicator P
            (returnRecapLetter L (w (Fin.last p)))
            ((inducedCappedLaw μ D hρ).law (p + 1) w)
        · simp [hv]
  calc
    (∑ b : Fin (L + 1),
      if P b then returnPalmMixedJoint μ hρ p K L (v, b) else 0) =
        ∑ w : Fin (p + 1) → Fin (D + 1),
          if E w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0 := hsum
    _ = ∑' d : ReturnGapTuple (p + 1),
          if E (returnGapCapTuple D d) then returnGapProbability μ d else 0 :=
      returnPalm_cap_event μ hρ D (p + 1) E
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              P ((returnGapCapTuple L d) (Fin.last p)) then
            returnGapProbability μ d else 0 := by
      apply tsum_congr
      intro d
      have hK : returnRecapBlock K (returnGapCapTuple D d) =
          returnGapCapTuple K d :=
        returnGapCapTuple_recap K D (le_max_left K L) d
      have hL : returnRecapBlock L (returnGapCapTuple D d) =
          returnGapCapTuple L d :=
        returnGapCapTuple_recap L D (le_max_right K L) d
      have hp :
          (∀ i : Fin p, returnRecapLetter K
              ((returnGapCapTuple D d) i.castSucc) = v i) ↔
          (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) := by
        change (∀ i : Fin p,
          (returnRecapBlock K (returnGapCapTuple D d)) i.castSucc = v i) ↔ _
        rw [hK]
      have hl :
          returnRecapLetter L ((returnGapCapTuple D d) (Fin.last p)) =
            (returnGapCapTuple L d) (Fin.last p) :=
        congrFun hL (Fin.last p)
      have hcond :
          E (returnGapCapTuple D d) ↔
            (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              P ((returnGapCapTuple L d) (Fin.last p)) := by
        dsimp [E]
        rw [hp, hl]
      simp only [hcond]

/-- At time zero the survivor event is the ordinary capped past
block law; Kamae (1973), (4.20) and C12 §3. -/
private theorem returnPalmHistorySurvival_zero
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistorySurvival μ p K 0 v =
      (inducedCappedLaw μ K hρ).law p v := by
  classical
  unfold returnPalmHistorySurvival
  rw [inducedCappedLaw_law]
  unfold inducedCappedRaw
  congr 1

/-- The Palm survival table is a sum over exact gap lengths at least
a+1, by the already established finite-cap cylinder formula;
Kamae (1973), (4.20), and C12 §2. -/
private theorem returnPalmHistorySurvival_exact
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistorySurvival μ p K a v =
      ∑' d : ReturnGapTuple (p + 1),
        if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
            a ≤ d (Fin.last p) then
          returnGapProbability μ d else 0 := by
  classical
  let D := max K (a + 2)
  calc
    returnPalmHistorySurvival μ p K a v =
        ∑ w : Fin (p + 1) → Fin (D + 1),
          if (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
                a + 1 ≤ (w (Fin.last p)).val then
            (inducedCappedLaw μ D hρ).law (p + 1) w else 0 :=
      returnPalmHistorySurvival_finiteCap μ hρ p K a v
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, returnRecapLetter K
                ((returnGapCapTuple D d) i.castSucc) = v i) ∧
              a + 1 ≤ ((returnGapCapTuple D d) (Fin.last p)).val then
            returnGapProbability μ d else 0 :=
      returnPalm_cap_event μ hρ D (p + 1) _
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              a ≤ d (Fin.last p) then
            returnGapProbability μ d else 0 := by
      apply tsum_congr
      intro d
      have hK : returnRecapBlock K (returnGapCapTuple D d) =
          returnGapCapTuple K d :=
        returnGapCapTuple_recap K D (le_max_left K (a + 2)) d
      have hp :
          (∀ i : Fin p, returnRecapLetter K
              ((returnGapCapTuple D d) i.castSucc) = v i) ↔
          (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) := by
        change (∀ i : Fin p,
          (returnRecapBlock K (returnGapCapTuple D d)) i.castSucc = v i) ↔ _
        rw [hK]
      have ht :
          a + 1 ≤ ((returnGapCapTuple D d) (Fin.last p)).val ↔
            a ≤ d (Fin.last p) := by
        change a + 1 ≤ min (d (Fin.last p) + 1) D ↔
          a ≤ d (Fin.last p)
        have hd : a + 2 ≤ D := le_max_right K (a + 2)
        omega
      simp only [hp, ht]

/-- The Palm exact-hit table resolves precisely the terminal excess a;
the larger cap distinguishes a+1 from the tail, C12 §2. -/
private theorem returnPalmHistoryHit_exact
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistoryHit μ p K a v =
      ∑' d : ReturnGapTuple (p + 1),
        if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
            d (Fin.last p) = a then
          returnGapProbability μ d else 0 := by
  classical
  let D := max K (a + 2)
  calc
    returnPalmHistoryHit μ p K a v =
        ∑ w : Fin (p + 1) → Fin (D + 1),
          if (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
                (w (Fin.last p)).val = a + 1 then
            (inducedCappedLaw μ D hρ).law (p + 1) w else 0 :=
      returnPalmHistoryHit_finiteCap μ hρ p K a v
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, returnRecapLetter K
                ((returnGapCapTuple D d) i.castSucc) = v i) ∧
              ((returnGapCapTuple D d) (Fin.last p)).val = a + 1 then
            returnGapProbability μ d else 0 :=
      returnPalm_cap_event μ hρ D (p + 1) _
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              d (Fin.last p) = a then
            returnGapProbability μ d else 0 := by
      apply tsum_congr
      intro d
      have hK : returnRecapBlock K (returnGapCapTuple D d) =
          returnGapCapTuple K d :=
        returnGapCapTuple_recap K D (le_max_left K (a + 2)) d
      have hp :
          (∀ i : Fin p, returnRecapLetter K
              ((returnGapCapTuple D d) i.castSucc) = v i) ↔
          (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) := by
        change (∀ i : Fin p,
          (returnRecapBlock K (returnGapCapTuple D d)) i.castSucc = v i) ↔ _
        rw [hK]
      have ht :
          ((returnGapCapTuple D d) (Fin.last p)).val = a + 1 ↔
            d (Fin.last p) = a := by
        change min (d (Fin.last p) + 1) D = a + 1 ↔
          d (Fin.last p) = a
        have hd : a + 2 ≤ D := le_max_right K (a + 2)
        omega
      simp only [hp, ht]

/-- Survival is the upper terminal-cap event of the mixed table,
by exact-return cap compatibility; C12 §2. -/
theorem returnPalmMixedJoint_survival
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistorySurvival μ p K a v =
      ∑ b : Fin (a + 2),
        if a + 1 ≤ b.val then
          returnPalmMixedJoint μ hρ p K (a + 1) (v, b)
        else 0 := by
  classical
  calc
    returnPalmHistorySurvival μ p K a v =
        ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              a ≤ d (Fin.last p) then
            returnGapProbability μ d else 0 :=
      returnPalmHistorySurvival_exact μ hρ p K a v
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              a + 1 ≤ ((returnGapCapTuple (a + 1) d) (Fin.last p)).val then
            returnGapProbability μ d else 0 := by
      apply tsum_congr
      intro d
      have ht :
          a + 1 ≤ ((returnGapCapTuple (a + 1) d) (Fin.last p)).val ↔
            a ≤ d (Fin.last p) := by
        change a + 1 ≤ min (d (Fin.last p) + 1) (a + 1) ↔
          a ≤ d (Fin.last p)
        omega
      simp only [ht]
    _ = ∑ b : Fin (a + 2),
          if a + 1 ≤ b.val then
            returnPalmMixedJoint μ hρ p K (a + 1) (v, b)
          else 0 :=
      (returnPalmMixedJoint_event μ hρ p K (a + 1) v
        (fun b => a + 1 ≤ b.val)).symm

/-- Exact gaps remain identifiable when the final cap is at least
two larger than their excess; C12 §2. -/
theorem returnPalmMixedJoint_hit
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistoryHit μ p K a v =
      ∑ b : Fin (a + 3),
        if b.val = a + 1 then
          returnPalmMixedJoint μ hρ p K (a + 2) (v, b)
        else 0 := by
  classical
  calc
    returnPalmHistoryHit μ p K a v =
        ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              d (Fin.last p) = a then
            returnGapProbability μ d else 0 :=
      returnPalmHistoryHit_exact μ hρ p K a v
    _ = ∑' d : ReturnGapTuple (p + 1),
          if (∀ i : Fin p, (returnGapCapTuple K d) i.castSucc = v i) ∧
              ((returnGapCapTuple (a + 2) d) (Fin.last p)).val = a + 1 then
            returnGapProbability μ d else 0 := by
      apply tsum_congr
      intro d
      have ht :
          ((returnGapCapTuple (a + 2) d) (Fin.last p)).val = a + 1 ↔
            d (Fin.last p) = a := by
        change min (d (Fin.last p) + 1) (a + 2) = a + 1 ↔
          d (Fin.last p) = a
        omega
      simp only [ht]
    _ = ∑ b : Fin (a + 3),
          if b.val = a + 1 then
            returnPalmMixedJoint μ hρ p K (a + 2) (v, b)
          else 0 :=
      (returnPalmMixedJoint_event μ hρ p K (a + 2) v
        (fun b => b.val = a + 1)).symm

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
    rw [if_neg hzero]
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

#print axioms Agafonov.Kamae1973.returnPalmMixedJoint_nonneg
#print axioms Agafonov.Kamae1973.returnPalmMixedJoint_normalized
#print axioms Agafonov.Kamae1973.returnPalmMixedJoint_first
#print axioms Agafonov.Kamae1973.returnPalmConditionalIncrement_sameCap
#print axioms Agafonov.Kamae1973.returnPalmMixedJoint_survival
#print axioms Agafonov.Kamae1973.returnPalmMixedJoint_hit
#print axioms Agafonov.Kamae1973.returnAgeConditionalEntropy_identity
