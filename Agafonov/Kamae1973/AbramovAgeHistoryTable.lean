module
public import Agafonov.Closing.Umbrella.StationaryAgeHistoryLaw
@[expose] public section

/-!
# Finite age and return-history probability tables

A stationary binary block law determines the joint law of the current bit
and the age of the previous one, together with a finite capped history of
preceding returns. These are the finite-cylinder tables used in Kamae
(1973), Lemma 4.2, (4.20)–(4.26).
-/

namespace Agafonov.Kamae1973
open scoped BigOperators

/-- Reindex a summable completed-return family by its initial history
and final exact gap; Kamae (1973), Lemma 4.2. -/
private theorem returnAgeHistory_snoc_tsum
    {p : ℕ} (f : ReturnGapTuple (p + 1) → ℝ)
    (hf : Summable f) :
    (∑' t : ReturnGapTuple (p + 1), f t) =
      ∑' d : ReturnGapTuple p, ∑' r : ℕ, f (Fin.snoc d r) := by
  let e : (ReturnGapTuple p × ℕ) ≃ ReturnGapTuple (p + 1) :=
    (Equiv.prodComm _ _).trans
      (Fin.snocEquiv (fun _ : Fin (p + 1) => ℕ))
  have he : Summable (fun z : ReturnGapTuple p × ℕ => f (e z)) :=
    hf.comp_injective e.injective
  calc
    (∑' t : ReturnGapTuple (p + 1), f t) =
        ∑' z : ReturnGapTuple p × ℕ, f (e z) :=
      (e.tsum_eq f).symm
    _ = ∑' d : ReturnGapTuple p, ∑' r : ℕ, f (Fin.snoc d r) := by
      rw [he.tsum_prod]
      apply tsum_congr
      intro d
      apply tsum_congr
      intro r
      have h : e (d, r) = Fin.snoc d r := rfl
      rw [h]

/-- The unbounded final-gap suffix from excess a onward has precisely
the mass of a right-zero-tail cylinder (Kamae (1973), (4.20)). -/
private theorem returnAgeHistory_tail_filter
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) :
    (∑' r : ℕ,
      if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0) =
        returnGapRightTailMass μ d a := by
  have hs :
      Summable (fun r : ℕ =>
        if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (returnGap_forward_summable μ d)
    · intro r
      by_cases hr : a ≤ r
      · simp only [ite_eq_left hr]
        exact returnGapMass_nonneg μ (Fin.snoc d r)
      · simp only [ite_eq_right hr]
        exact le_rfl
    · intro r
      by_cases hr : a ≤ r
      · simp only [ite_eq_left hr]
        exact le_rfl
      · simp only [ite_eq_right hr]
        exact returnGapMass_nonneg μ (Fin.snoc d r)
  have hshift :
      (∑' r : ℕ, returnGapMass μ (Fin.snoc d (r + a))) =
        returnGapRightTailMass μ d a := by
    have hpart := (returnGap_forward_summable μ d).sum_add_tsum_nat_add a
    have htotal := returnGap_forward_tsum μ d
    have hfinite := returnGap_forward_finite μ d a
    linarith
  have hhead :
      (∑ r ∈ Finset.range a,
        if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hn : ¬ a ≤ r := by
      have hlt := Finset.mem_range.mp hr
      omega
    simp only [ite_eq_right hn]
  have htail :
      (∑' r : ℕ,
        if a ≤ r + a then returnGapMass μ (Fin.snoc d (r + a)) else 0) =
      ∑' r : ℕ, returnGapMass μ (Fin.snoc d (r + a)) := by
    apply tsum_congr
    intro r
    have hr : a ≤ r + a := by omega
    simp only [ite_eq_left hr]
  have hpart := hs.sum_add_tsum_nat_add a
  rw [hhead, htail, zero_add] at hpart
  exact hpart.symm.trans hshift

private theorem returnAgeHistory_cap_prefix
    {p K D : ℕ} (hKD : K ≤ D)
    (d : ReturnGapTuple p) (r : ℕ) (i : Fin p) :
    returnRecapLetter K
        ((returnGapCapTuple D (Fin.snoc d r)) i.castSucc) =
      (returnGapCapTuple K d) i := by
  simpa only [returnRecapBlock, returnGapCapTuple, Fin.snoc_castSucc] using
    congrFun (returnGapCapTuple_recap K D hKD d) i

private theorem returnAgeHistory_cap_survival_iff
    (p K a D : ℕ) (hKD : K ≤ D) (haD : a + 2 ≤ D)
    (d : ReturnGapTuple p) (r : ℕ)
    (v : Fin p → Fin (K + 1)) :
    ((∀ i : Fin p,
        returnRecapLetter K
          ((returnGapCapTuple D (Fin.snoc d r)) i.castSucc) = v i) ∧
      a + 1 ≤ ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val) ↔
      returnGapCapTuple K d = v ∧ a ≤ r := by
  have hlast :
      (a + 1 ≤
        ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val) ↔
        a ≤ r := by
    have hc : ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val =
        min (r + 1) D := by
      simp [returnGapCapTuple]
    rw [hc]
    omega
  constructor
  · rintro ⟨hv, hr⟩
    refine ⟨?_, hlast.mp hr⟩
    funext i
    exact (returnAgeHistory_cap_prefix hKD d r i).symm.trans (hv i)
  · rintro ⟨hv, hr⟩
    constructor
    · intro i
      exact (returnAgeHistory_cap_prefix hKD d r i).trans (congrFun hv i)
    · exact hlast.mpr hr

private theorem returnAgeHistory_cap_hit_iff
    (p K a D : ℕ) (hKD : K ≤ D) (haD : a + 2 ≤ D)
    (d : ReturnGapTuple p) (r : ℕ)
    (v : Fin p → Fin (K + 1)) :
    ((∀ i : Fin p,
        returnRecapLetter K
          ((returnGapCapTuple D (Fin.snoc d r)) i.castSucc) = v i) ∧
      ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val = a + 1) ↔
      returnGapCapTuple K d = v ∧ r = a := by
  have hlast :
      (((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val =
        a + 1) ↔ r = a := by
    have hc : ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val =
        min (r + 1) D := by
      simp [returnGapCapTuple]
    rw [hc]
    omega
  constructor
  · rintro ⟨hv, hr⟩
    refine ⟨?_, hlast.mp hr⟩
    funext i
    exact (returnAgeHistory_cap_prefix hKD d r i).symm.trans (hv i)
  · rintro ⟨hv, hr⟩
    constructor
    · intro i
      exact (returnAgeHistory_cap_prefix hKD d r i).trans (congrFun hv i)
    · exact hlast.mpr hr

/-- An event on the finite capped tuple can be evaluated by resolving
its final exact gap and summing the predecessor histories.
Kamae (1973), Lemma 4.2, (4.20)–(4.24). -/
private theorem returnAgeHistory_cap_event_tsum
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K D : ℕ) (v : Fin p → Fin (K + 1))
    (P : (Fin (p + 1) → Fin (D + 1)) → Prop)
    (R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ (d : ReturnGapTuple p) (r : ℕ),
      P (returnGapCapTuple D (Fin.snoc d r)) ↔
        returnGapCapTuple K d = v ∧ R r) :
    (∑' t : ReturnGapTuple (p + 1),
      (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
        returnGapProbability μ t) =
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          (∑' r : ℕ,
            if R r then returnGapMass μ (Fin.snoc d r) else 0)
        else 0) / returnGapOneMass μ := by
  classical
  have hs :
      Summable (fun t : ReturnGapTuple (p + 1) =>
        (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
          returnGapProbability μ t) :=
    inducedCappedLaw_comp_summable μ hρ D (p + 1)
      (fun w => if P w then (1 : ℝ) else 0)
  calc
    (∑' t : ReturnGapTuple (p + 1),
        (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
          returnGapProbability μ t) =
        ∑' d : ReturnGapTuple p, ∑' r : ℕ,
          (if P (returnGapCapTuple D (Fin.snoc d r)) then (1 : ℝ) else 0) *
            returnGapProbability μ (Fin.snoc d r) :=
      returnAgeHistory_snoc_tsum _ hs
    _ = ∑' d : ReturnGapTuple p, ∑' r : ℕ,
          if returnGapCapTuple K d = v ∧ R r then
            returnGapProbability μ (Fin.snoc d r) else 0 := by
      apply tsum_congr
      intro d
      apply tsum_congr
      intro r
      by_cases h : returnGapCapTuple K d = v ∧ R r
      · have ht : P (returnGapCapTuple D (Fin.snoc d r)) :=
          (hP d r).mpr h
        simp only [ite_eq_left ht, one_mul, ite_eq_left h]
      · have ht : ¬ P (returnGapCapTuple D (Fin.snoc d r)) := by
          intro hp
          exact h ((hP d r).mp hp)
        simp only [ite_eq_right ht, zero_mul, ite_eq_right h]
    _ = ∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if R r then returnGapProbability μ (Fin.snoc d r) else 0)
          else 0 := by
      apply tsum_congr
      intro d
      by_cases hd : returnGapCapTuple K d = v <;> simp [hd]
    _ = ∑' d : ReturnGapTuple p,
          (if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if R r then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ := by
      apply tsum_congr
      intro d
      by_cases hd : returnGapCapTuple K d = v
      · simp only [ite_eq_left hd]
        calc
          (∑' r : ℕ,
              if R r then returnGapProbability μ (Fin.snoc d r) else 0) =
              ∑' r : ℕ,
                (if R r then returnGapMass μ (Fin.snoc d r) else 0) /
                  returnGapOneMass μ := by
            apply tsum_congr
            intro r
            by_cases hr : R r
            · simp only [ite_eq_left hr, returnGapProbability]
            · simp only [ite_eq_right hr, zero_div]
          _ = (∑' r : ℕ,
                if R r then returnGapMass μ (Fin.snoc d r) else 0) /
                  returnGapOneMass μ :=
            tsum_div_const
      · simp only [ite_eq_right hd, zero_div]
    _ = (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if R r then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ :=
      tsum_div_const

/-- Palm survival is a finite sum over the cap-D induced law when
D exceeds the queried gap threshold.
Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnPalmHistorySurvival_finiteCap
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistorySurvival μ p K a v =
      ∑ w : Fin (p + 1) → Fin (max K (a + 2) + 1),
        if (∀ i : Fin p,
              returnRecapLetter K (w i.castSucc) = v i) ∧
            a + 1 ≤ (w (Fin.last p)).val then
          (inducedCappedLaw μ (max K (a + 2)) hρ).law (p + 1) w
        else 0 := by
  classical
  let D := max K (a + 2)
  have hKD : K ≤ D := le_max_left _ _
  have haD : a + 2 ≤ D := le_max_right _ _
  let P : (Fin (p + 1) → Fin (D + 1)) → Prop :=
    fun w => (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
      a + 1 ≤ (w (Fin.last p)).val
  have hP : ∀ (d : ReturnGapTuple p) (r : ℕ),
      P (returnGapCapTuple D (Fin.snoc d r)) ↔
        returnGapCapTuple K d = v ∧ a ≤ r := by
    intro d r
    exact returnAgeHistory_cap_survival_iff p K a D hKD haD d r v
  have htail :
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          (∑' r : ℕ,
            if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0)
        else 0) =
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d a else 0) := by
    apply tsum_congr
    intro d
    by_cases hd : returnGapCapTuple K d = v
    · simp only [ite_eq_left hd]
      exact returnAgeHistory_tail_filter μ d a
    · simp only [ite_eq_right hd]
  change returnPalmHistorySurvival μ p K a v =
    ∑ w : Fin (p + 1) → Fin (D + 1),
      if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0
  calc
    returnPalmHistorySurvival μ p K a v =
        (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ := by
      unfold returnPalmHistorySurvival
      rw [htail]
    _ = ∑' t : ReturnGapTuple (p + 1),
          (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
            returnGapProbability μ t :=
      (returnAgeHistory_cap_event_tsum μ hρ p K D v P
        (fun r => a ≤ r) hP).symm
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          (if P w then (1 : ℝ) else 0) *
            (inducedCappedLaw μ D hρ).law (p + 1) w :=
      inducedCappedLaw_tsum_comp μ hρ D (p + 1)
        (fun w => if P w then (1 : ℝ) else 0)
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : P w
      · simp only [ite_eq_left hw, one_mul]
      · simp only [ite_eq_right hw, zero_mul]

/-- Palm hits are a finite sum over the cap-D induced law because
D > a+1 makes the exact return distinguishable from its capped tail.
Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnPalmHistoryHit_finiteCap
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistoryHit μ p K a v =
      ∑ w : Fin (p + 1) → Fin (max K (a + 2) + 1),
        if (∀ i : Fin p,
              returnRecapLetter K (w i.castSucc) = v i) ∧
            (w (Fin.last p)).val = a + 1 then
          (inducedCappedLaw μ (max K (a + 2)) hρ).law (p + 1) w
        else 0 := by
  classical
  let D := max K (a + 2)
  have hKD : K ≤ D := le_max_left _ _
  have haD : a + 2 ≤ D := le_max_right _ _
  let P : (Fin (p + 1) → Fin (D + 1)) → Prop :=
    fun w => (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
      (w (Fin.last p)).val = a + 1
  have hP : ∀ (d : ReturnGapTuple p) (r : ℕ),
      P (returnGapCapTuple D (Fin.snoc d r)) ↔
        returnGapCapTuple K d = v ∧ r = a := by
    intro d r
    exact returnAgeHistory_cap_hit_iff p K a D hKD haD d r v
  have hsingle (d : ReturnGapTuple p) :
      (∑' r : ℕ,
        if r = a then returnGapMass μ (Fin.snoc d r) else 0) =
      returnGapMass μ (Fin.snoc d a) := by
    rw [tsum_eq_single a (fun r hr => by simp [hr])]
    simp
  have hhit :
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          (∑' r : ℕ,
            if r = a then returnGapMass μ (Fin.snoc d r) else 0)
        else 0) =
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapMass μ (Fin.snoc d a) else 0) := by
    apply tsum_congr
    intro d
    by_cases hd : returnGapCapTuple K d = v
    · simp only [ite_eq_left hd]
      exact hsingle d
    · simp only [ite_eq_right hd]
  change returnPalmHistoryHit μ p K a v =
    ∑ w : Fin (p + 1) → Fin (D + 1),
      if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0
  calc
    returnPalmHistoryHit μ p K a v =
        (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if r = a then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ := by
      unfold returnPalmHistoryHit
      rw [hhit]
    _ = ∑' t : ReturnGapTuple (p + 1),
          (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
            returnGapProbability μ t :=
      (returnAgeHistory_cap_event_tsum μ hρ p K D v P
        (fun r => r = a) hP).symm
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          (if P w then (1 : ℝ) else 0) *
            (inducedCappedLaw μ D hρ).law (p + 1) w :=
      inducedCappedLaw_tsum_comp μ hρ D (p + 1)
        (fun w => if P w then (1 : ℝ) else 0)
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : P w
      · simp only [ite_eq_left hw, one_mul]
      · simp only [ite_eq_right hw, zero_mul]

end Agafonov.Kamae1973
