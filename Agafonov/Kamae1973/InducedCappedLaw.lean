import Agafonov.Kamae1973.ReturnGapMass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The induced capped-return block law

Finite capped-gap cylinders are countable sums of completed binary
return-word masses. Forward and backward return telescoping establish
the two consistency laws, as in Kamae (1973), Lemma 4.2, (4.20)–(4.26).
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The exact return tuples whose coordinatewise cap is the given word. -/
def returnGapCapFiber {m : ℕ} (L : ℕ)
    (w : Fin m → Fin (L + 1)) : Set (ReturnGapTuple m) :=
  {d | returnGapCapTuple L d = w}

/-- Cap-fiber membership is decidable by equality of the finite cap word. -/
instance instDecidableMemReturnGapCapFiber {m : ℕ} (L : ℕ)
    (w : Fin m → Fin (L + 1)) (d : ReturnGapTuple m) :
    Decidable (d ∈ returnGapCapFiber L w) :=
  inferInstanceAs (Decidable (returnGapCapTuple L d = w))

/-- Conditional capped-return cylinder mass, defined by a countable
nonnegative sum and the frequency of the one-cylinder. -/
noncomputable def inducedCappedRaw (μ : BlockFamily Bool)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) : ℝ := by
  classical
  exact
    (∑' d : ReturnGapTuple m,
      if d ∈ returnGapCapFiber L w then returnGapMass μ d else 0) /
      returnGapOneMass μ

/-- The public cap-fiber membership predicate agrees with its equality test. -/
private theorem inducedCappedRaw_eq_cap_sum (μ : BlockFamily Bool)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    inducedCappedRaw μ L m w =
      (∑' d : ReturnGapTuple m,
        if returnGapCapTuple L d = w then returnGapMass μ d else 0) /
          returnGapOneMass μ := by
  unfold inducedCappedRaw
  apply congrArg (fun x : ℝ => x / returnGapOneMass μ)
  apply tsum_congr
  intro d
  by_cases h : returnGapCapTuple L d = w
  · have hd : d ∈ returnGapCapFiber L w := h
    simp only [if_pos h, if_pos hd]
  · have hd : d ∉ returnGapCapFiber L w := h
    simp only [if_neg h, if_neg hd]

private theorem summable_restrict_nonneg
    {α : Type*} (f : α → ℝ)
    (hf : Summable f) (h0 : ∀ a, 0 ≤ f a)
    (P : α → Prop) [DecidablePred P] :
    Summable (fun a => if P a then f a else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ hf
  · intro a
    by_cases ha : P a
    · simp only [if_pos ha]
      exact h0 a
    · simp only [if_neg ha]
      exact le_rfl
  · intro a
    by_cases ha : P a
    · simp only [if_pos ha]
      exact le_rfl
    · simp only [if_neg ha]
      exact h0 a

private theorem returnGapMass_restrict_summable
    (μ : BlockFamily Bool) (m : ℕ)
    (P : ReturnGapTuple m → Prop) [DecidablePred P] :
    Summable (fun d : ReturnGapTuple m =>
      if P d then returnGapMass μ d else 0) :=
  summable_restrict_nonneg
    (fun d : ReturnGapTuple m => returnGapMass μ d)
    (returnGapMass_summable μ m)
    (fun d => returnGapMass_nonneg μ d) P

/-- Comparison with the total return mass makes every capped fiber
summable; Kamae (1973), (4.23). -/
theorem inducedCappedFiber_summable (μ : BlockFamily Bool)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    Summable (fun d : ReturnGapTuple m =>
      if d ∈ returnGapCapFiber L w then returnGapMass μ d else 0) := by
  exact returnGapMass_restrict_summable μ m
    (fun d => d ∈ returnGapCapFiber L w)

/-- The normalizing denominator can be moved inside the capped
fiber sum; Kamae (1973), (4.23). -/
theorem inducedCappedRaw_eq_probability_tsum
    (μ : BlockFamily Bool)
    (hρ : 0 < returnGapOneMass μ)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    inducedCappedRaw μ L m w =
      ∑' d : ReturnGapTuple m,
        if d ∈ returnGapCapFiber L w then
          returnGapProbability μ d else 0 := by
  classical
  have _hprob_summable := returnGapProbability_summable μ hρ m
  have hsum :
      (∑' d : ReturnGapTuple m,
        if d ∈ returnGapCapFiber L w then
          returnGapProbability μ d else 0) =
      (∑' d : ReturnGapTuple m,
        if d ∈ returnGapCapFiber L w then
          returnGapMass μ d else 0) / returnGapOneMass μ := by
    calc
      _ = ∑' d : ReturnGapTuple m,
            (if d ∈ returnGapCapFiber L w then
              returnGapMass μ d else 0) / returnGapOneMass μ := by
        apply tsum_congr
        intro d
        by_cases hd : d ∈ returnGapCapFiber L w
        · simp only [if_pos hd, returnGapProbability]
        · simp only [if_neg hd, zero_div]
      _ = _ := tsum_div_const
  unfold inducedCappedRaw
  exact hsum.symm

/-- The induced raw law is nonnegative if the one-cylinder has
positive mass. -/
theorem inducedCappedRaw_nonneg (μ : BlockFamily Bool)
    (L : ℕ) (hρ : 0 < returnGapOneMass μ) :
    ∀ (m : ℕ) (w : Fin m → Fin (L + 1)),
      0 ≤ inducedCappedRaw μ L m w := by
  classical
  intro m w
  unfold inducedCappedRaw
  apply div_nonneg
  · apply tsum_nonneg
    intro d
    by_cases hd : d ∈ returnGapCapFiber L w
    · simp only [if_pos hd]
      exact returnGapMass_nonneg μ d
    · simp only [if_neg hd]
      exact le_rfl
  · exact hρ.le

/-- Partitioning a summable nonnegative real series by a finite-valued
map preserves its total mass. -/
private theorem tsum_finite_partition
    {α β : Type*} [Fintype β] [DecidableEq β]
    (f : α → ℝ) (hf : Summable f)
    (h0 : ∀ a, 0 ≤ f a) (g : α → β) :
    (∑ b : β, ∑' a : α, if g a = b then f a else 0) =
      ∑' a : α, f a := by
  have hs (b : β) :
      Summable (fun a : α => if g a = b then f a else 0) :=
    summable_restrict_nonneg f hf h0 (fun a => g a = b)
  calc
    (∑ b : β, ∑' a : α, if g a = b then f a else 0) =
        ∑' a : α, (∑ b : β, if g a = b then f a else 0) :=
      (Summable.tsum_finsetSum (fun b _ => hs b)).symm
    _ = ∑' a : α, f a := by
      apply tsum_congr
      intro a
      simp

/-- Summing over all cap words partitions the exact-return tuples;
normalization then follows from returnGapMass_total. -/
theorem inducedCappedRaw_normalized (μ : BlockFamily Bool)
    (L : ℕ) (hρ : 0 < returnGapOneMass μ) :
    ∀ (m : ℕ),
      (∑ w : Fin m → Fin (L + 1),
        inducedCappedRaw μ L m w) = 1 := by
  classical
  intro m
  calc
    (∑ w : Fin m → Fin (L + 1), inducedCappedRaw μ L m w) =
        ∑ w : Fin m → Fin (L + 1),
          (∑' d : ReturnGapTuple m,
            if returnGapCapTuple L d = w then returnGapMass μ d else 0) /
              returnGapOneMass μ := by
      apply Finset.sum_congr rfl
      intro w _
      exact inducedCappedRaw_eq_cap_sum μ L m w
    _ = (∑ w : Fin m → Fin (L + 1),
          ∑' d : ReturnGapTuple m,
            if returnGapCapTuple L d = w then returnGapMass μ d else 0) /
              returnGapOneMass μ := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    _ = (∑' d : ReturnGapTuple m, returnGapMass μ d) /
          returnGapOneMass μ := by
      exact congrArg (fun x : ℝ => x / returnGapOneMass μ)
        (tsum_finite_partition
          (fun d : ReturnGapTuple m => returnGapMass μ d)
          (returnGapMass_summable μ m)
          (fun d => returnGapMass_nonneg μ d)
          (returnGapCapTuple L))
    _ = 1 := by
      rw [returnGapMass_total]
      exact div_self (ne_of_gt hρ)

private def gapSnocEquiv (m : ℕ) :
    (ReturnGapTuple m × ℕ) ≃ ReturnGapTuple (m + 1) :=
  (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun _ : Fin (m + 1) => ℕ))

private def gapConsEquiv (m : ℕ) :
    (ReturnGapTuple m × ℕ) ≃ ReturnGapTuple (m + 1) :=
  (Equiv.prodComm _ _).trans
    (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ))

private theorem gapSnocEquiv_apply
    {m : ℕ} (d : ReturnGapTuple m) (r : ℕ) :
    gapSnocEquiv m (d, r) = Fin.snoc d r := by
  rfl

private theorem gapConsEquiv_apply
    {m : ℕ} (d : ReturnGapTuple m) (r : ℕ) :
    gapConsEquiv m (d, r) = Fin.cons r d := by
  rfl

private theorem cap_init_snoc {m : ℕ} (L : ℕ)
    (d : ReturnGapTuple m) (r : ℕ) :
    Fin.init (returnGapCapTuple L (Fin.snoc d r)) =
      returnGapCapTuple L d := by
  funext i
  change returnGapCapTuple L (Fin.snoc d r) i.castSucc =
    returnGapCapTuple L d i
  simp only [returnGapCapTuple, Fin.snoc_castSucc]

private theorem cap_tail_cons {m : ℕ} (L : ℕ)
    (d : ReturnGapTuple m) (r : ℕ) :
    Fin.tail (returnGapCapTuple L (Fin.cons r d)) =
      returnGapCapTuple L d := by
  funext i
  change returnGapCapTuple L (Fin.cons r d) i.succ =
    returnGapCapTuple L d i
  simp only [returnGapCapTuple, Fin.cons_succ]

private theorem cap_snoc_iff {m : ℕ} (L : ℕ)
    (t : ReturnGapTuple (m + 1))
    (w : Fin m → Fin (L + 1)) (c : Fin (L + 1)) :
    returnGapCapTuple L t = Fin.snoc w c ↔
      Fin.init (returnGapCapTuple L t) = w ∧
        returnGapCapTuple L t (Fin.last m) = c := by
  constructor
  · intro h
    constructor
    · simp only [h, Fin.init_snoc]
    · simp only [h, Fin.snoc_last]
  · rintro ⟨hinit, hlast⟩
    calc
      returnGapCapTuple L t =
          Fin.snoc (Fin.init (returnGapCapTuple L t))
            (returnGapCapTuple L t (Fin.last m)) :=
        (Fin.snoc_init_self (returnGapCapTuple L t)).symm
      _ = Fin.snoc w c := by rw [hinit, hlast]

private theorem cap_cons_iff {m : ℕ} (L : ℕ)
    (t : ReturnGapTuple (m + 1))
    (w : Fin m → Fin (L + 1)) (c : Fin (L + 1)) :
    returnGapCapTuple L t = Fin.cons c w ↔
      Fin.tail (returnGapCapTuple L t) = w ∧
        returnGapCapTuple L t 0 = c := by
  constructor
  · intro h
    constructor
    · simp only [h, Fin.tail_cons]
    · simp only [h, Fin.cons_zero]
  · rintro ⟨htail, hhead⟩
    calc
      returnGapCapTuple L t =
          Fin.cons (returnGapCapTuple L t 0)
            (Fin.tail (returnGapCapTuple L t)) :=
        (Fin.cons_self_tail (returnGapCapTuple L t)).symm
      _ = Fin.cons c w := by rw [hhead, htail]

/-- The finite cap-letter sum extracts the initial capped history. -/
private theorem cap_snoc_sum (μ : BlockFamily Bool)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    (∑ c : Fin (L + 1),
      ∑' t : ReturnGapTuple (m + 1),
        if returnGapCapTuple L t = Fin.snoc w c then
          returnGapMass μ t else 0) =
      ∑' t : ReturnGapTuple (m + 1),
        if Fin.init (returnGapCapTuple L t) = w then
          returnGapMass μ t else 0 := by
  classical
  let f : ReturnGapTuple (m + 1) → ℝ :=
    fun t => if Fin.init (returnGapCapTuple L t) = w then returnGapMass μ t else 0
  let g : ReturnGapTuple (m + 1) → Fin (L + 1) :=
    fun t => returnGapCapTuple L t (Fin.last m)
  have hf : Summable f :=
    returnGapMass_restrict_summable μ (m + 1)
      (fun t => Fin.init (returnGapCapTuple L t) = w)
  have h0 : ∀ t, 0 ≤ f t := by
    intro t
    dsimp [f]
    split_ifs
    · exact returnGapMass_nonneg μ t
    · exact le_rfl
  have hterm (c : Fin (L + 1)) (t : ReturnGapTuple (m + 1)) :
      (if returnGapCapTuple L t = Fin.snoc w c then returnGapMass μ t else 0) =
        if g t = c then f t else 0 := by
    by_cases hp : Fin.init (returnGapCapTuple L t) = w
    · by_cases hc : returnGapCapTuple L t (Fin.last m) = c
      · have heq : returnGapCapTuple L t = Fin.snoc w c :=
          (cap_snoc_iff L t w c).mpr ⟨hp, hc⟩
        simp only [if_pos heq]
        simp only [g, if_pos hc, f, if_pos hp]
      · have hne : returnGapCapTuple L t ≠ Fin.snoc w c :=
          fun h => hc ((cap_snoc_iff L t w c).mp h).2
        simp only [if_neg hne, g, if_neg hc]
    · have hne : returnGapCapTuple L t ≠ Fin.snoc w c :=
        fun h => hp ((cap_snoc_iff L t w c).mp h).1
      by_cases hc : returnGapCapTuple L t (Fin.last m) = c
      · simp only [if_neg hne, g, if_pos hc, f, if_neg hp]
      · simp only [if_neg hne, g, if_neg hc]
  calc
    (∑ c : Fin (L + 1),
      ∑' t : ReturnGapTuple (m + 1),
        if returnGapCapTuple L t = Fin.snoc w c then
          returnGapMass μ t else 0) =
        ∑ c : Fin (L + 1),
          ∑' t : ReturnGapTuple (m + 1),
            if g t = c then f t else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      apply tsum_congr
      exact hterm c
    _ = ∑' t : ReturnGapTuple (m + 1), f t :=
      tsum_finite_partition f hf h0 g
    _ = _ := rfl

/-- The finite cap-letter sum extracts the final capped history. -/
private theorem cap_cons_sum (μ : BlockFamily Bool)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    (∑ c : Fin (L + 1),
      ∑' t : ReturnGapTuple (m + 1),
        if returnGapCapTuple L t = Fin.cons c w then
          returnGapMass μ t else 0) =
      ∑' t : ReturnGapTuple (m + 1),
        if Fin.tail (returnGapCapTuple L t) = w then
          returnGapMass μ t else 0 := by
  classical
  let f : ReturnGapTuple (m + 1) → ℝ :=
    fun t => if Fin.tail (returnGapCapTuple L t) = w then returnGapMass μ t else 0
  let g : ReturnGapTuple (m + 1) → Fin (L + 1) :=
    fun t => returnGapCapTuple L t 0
  have hf : Summable f :=
    returnGapMass_restrict_summable μ (m + 1)
      (fun t => Fin.tail (returnGapCapTuple L t) = w)
  have h0 : ∀ t, 0 ≤ f t := by
    intro t
    dsimp [f]
    split_ifs
    · exact returnGapMass_nonneg μ t
    · exact le_rfl
  have hterm (c : Fin (L + 1)) (t : ReturnGapTuple (m + 1)) :
      (if returnGapCapTuple L t = Fin.cons c w then returnGapMass μ t else 0) =
        if g t = c then f t else 0 := by
    by_cases hp : Fin.tail (returnGapCapTuple L t) = w
    · by_cases hc : returnGapCapTuple L t 0 = c
      · have heq : returnGapCapTuple L t = Fin.cons c w :=
          (cap_cons_iff L t w c).mpr ⟨hp, hc⟩
        simp only [if_pos heq]
        simp only [g, if_pos hc, f, if_pos hp]
      · have hne : returnGapCapTuple L t ≠ Fin.cons c w :=
          fun h => hc ((cap_cons_iff L t w c).mp h).2
        simp only [if_neg hne, g, if_neg hc]
    · have hne : returnGapCapTuple L t ≠ Fin.cons c w :=
        fun h => hp ((cap_cons_iff L t w c).mp h).1
      by_cases hc : returnGapCapTuple L t 0 = c
      · simp only [if_neg hne, g, if_pos hc, f, if_neg hp]
      · simp only [if_neg hne, g, if_neg hc]
  calc
    (∑ c : Fin (L + 1),
      ∑' t : ReturnGapTuple (m + 1),
        if returnGapCapTuple L t = Fin.cons c w then
          returnGapMass μ t else 0) =
        ∑ c : Fin (L + 1),
          ∑' t : ReturnGapTuple (m + 1),
            if g t = c then f t else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      apply tsum_congr
      exact hterm c
    _ = ∑' t : ReturnGapTuple (m + 1), f t :=
      tsum_finite_partition f hf h0 g
    _ = _ := rfl

private theorem capped_snoc_tsum (μ : BlockFamily Bool)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    (∑' t : ReturnGapTuple (m + 1),
      if Fin.init (returnGapCapTuple L t) = w then
        returnGapMass μ t else 0) =
      ∑' d : ReturnGapTuple m,
        if returnGapCapTuple L d = w then returnGapMass μ d else 0 := by
  classical
  let f : ReturnGapTuple (m + 1) → ℝ :=
    fun t => if Fin.init (returnGapCapTuple L t) = w then returnGapMass μ t else 0
  let e := gapSnocEquiv m
  have hf : Summable f :=
    returnGapMass_restrict_summable μ (m + 1)
      (fun t => Fin.init (returnGapCapTuple L t) = w)
  have he : Summable (fun z : ReturnGapTuple m × ℕ => f (e z)) :=
    hf.comp_injective e.injective
  calc
    (∑' t : ReturnGapTuple (m + 1),
      if Fin.init (returnGapCapTuple L t) = w then
        returnGapMass μ t else 0) =
        ∑' z : ReturnGapTuple m × ℕ, f (e z) :=
      (e.tsum_eq f).symm
    _ = ∑' (d : ReturnGapTuple m) (r : ℕ),
          if returnGapCapTuple L d = w then
            returnGapMass μ (Fin.snoc d r) else 0 := by
      rw [he.tsum_prod]
      apply tsum_congr
      intro d
      apply tsum_congr
      intro r
      change (if Fin.init (returnGapCapTuple L (e (d, r))) = w
        then returnGapMass μ (e (d, r)) else 0) =
        (if returnGapCapTuple L d = w then
          returnGapMass μ (Fin.snoc d r) else 0)
      have hcap : Fin.init (returnGapCapTuple L (e (d, r))) =
          returnGapCapTuple L d := by
        change Fin.init (returnGapCapTuple L (gapSnocEquiv m (d, r))) =
          returnGapCapTuple L d
        rw [gapSnocEquiv_apply, cap_init_snoc]
      have hmass : returnGapMass μ (e (d, r)) =
          returnGapMass μ (Fin.snoc d r) := by
        change returnGapMass μ (gapSnocEquiv m (d, r)) =
          returnGapMass μ (Fin.snoc d r)
        rw [gapSnocEquiv_apply]
      by_cases hd : returnGapCapTuple L d = w
      · have hd' : Fin.init (returnGapCapTuple L (e (d, r))) = w :=
          hcap.trans hd
        simp only [if_pos hd, if_pos hd', hmass]
      · have hd' : Fin.init (returnGapCapTuple L (e (d, r))) ≠ w :=
          fun h => hd (hcap.symm.trans h)
        simp only [if_neg hd, if_neg hd']
    _ = ∑' d : ReturnGapTuple m,
          if returnGapCapTuple L d = w then returnGapMass μ d else 0 := by
      apply tsum_congr
      intro d
      by_cases hd : returnGapCapTuple L d = w
      · simp only [if_pos hd]
        exact returnGap_forward_tsum μ d
      · simp only [if_neg hd, tsum_zero]

private theorem capped_cons_tsum (μ : BlockFamily Bool)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    (∑' t : ReturnGapTuple (m + 1),
      if Fin.tail (returnGapCapTuple L t) = w then
        returnGapMass μ t else 0) =
      ∑' d : ReturnGapTuple m,
        if returnGapCapTuple L d = w then returnGapMass μ d else 0 := by
  classical
  let f : ReturnGapTuple (m + 1) → ℝ :=
    fun t => if Fin.tail (returnGapCapTuple L t) = w then returnGapMass μ t else 0
  let e := gapConsEquiv m
  have hf : Summable f :=
    returnGapMass_restrict_summable μ (m + 1)
      (fun t => Fin.tail (returnGapCapTuple L t) = w)
  have he : Summable (fun z : ReturnGapTuple m × ℕ => f (e z)) :=
    hf.comp_injective e.injective
  calc
    (∑' t : ReturnGapTuple (m + 1),
      if Fin.tail (returnGapCapTuple L t) = w then
        returnGapMass μ t else 0) =
        ∑' z : ReturnGapTuple m × ℕ, f (e z) :=
      (e.tsum_eq f).symm
    _ = ∑' (d : ReturnGapTuple m) (r : ℕ),
          if returnGapCapTuple L d = w then
            returnGapMass μ (Fin.cons r d) else 0 := by
      rw [he.tsum_prod]
      apply tsum_congr
      intro d
      apply tsum_congr
      intro r
      change (if Fin.tail (returnGapCapTuple L (e (d, r))) = w
        then returnGapMass μ (e (d, r)) else 0) =
        (if returnGapCapTuple L d = w then
          returnGapMass μ (Fin.cons r d) else 0)
      have hcap : Fin.tail (returnGapCapTuple L (e (d, r))) =
          returnGapCapTuple L d := by
        change Fin.tail (returnGapCapTuple L (gapConsEquiv m (d, r))) =
          returnGapCapTuple L d
        rw [gapConsEquiv_apply, cap_tail_cons]
      have hmass : returnGapMass μ (e (d, r)) =
          returnGapMass μ (Fin.cons r d) := by
        change returnGapMass μ (gapConsEquiv m (d, r)) =
          returnGapMass μ (Fin.cons r d)
        rw [gapConsEquiv_apply]
      by_cases hd : returnGapCapTuple L d = w
      · have hd' : Fin.tail (returnGapCapTuple L (e (d, r))) = w :=
          hcap.trans hd
        simp only [if_pos hd, if_pos hd', hmass]
      · have hd' : Fin.tail (returnGapCapTuple L (e (d, r))) ≠ w :=
          fun h => hd (hcap.symm.trans h)
        simp only [if_neg hd, if_neg hd']
    _ = ∑' d : ReturnGapTuple m,
          if returnGapCapTuple L d = w then returnGapMass μ d else 0 := by
      apply tsum_congr
      intro d
      by_cases hd : returnGapCapTuple L d = w
      · simp only [if_pos hd]
        exact returnGap_backward_tsum μ d
      · simp only [if_neg hd, tsum_zero]

/-- The forward telescoping identity gives right consistency for
capped gaps, Kamae (1973), (4.25). -/
theorem inducedCappedRaw_prefix (μ : BlockFamily Bool)
    (L : ℕ) (_hρ : 0 < returnGapOneMass μ) :
    ∀ (m : ℕ) (w : Fin m → Fin (L + 1)),
      (∑ c : Fin (L + 1),
        inducedCappedRaw μ L (m + 1) (Fin.snoc w c)) =
          inducedCappedRaw μ L m w := by
  classical
  intro m w
  have hnum :
      (∑ c : Fin (L + 1),
        ∑' t : ReturnGapTuple (m + 1),
          if returnGapCapTuple L t = Fin.snoc w c then
            returnGapMass μ t else 0) =
        (∑' d : ReturnGapTuple m,
          if returnGapCapTuple L d = w then returnGapMass μ d else 0) := by
    calc
      _ = ∑' t : ReturnGapTuple (m + 1),
            if Fin.init (returnGapCapTuple L t) = w then
              returnGapMass μ t else 0 := cap_snoc_sum μ L m w
      _ = _ := capped_snoc_tsum μ L m w
  calc
    (∑ c : Fin (L + 1),
        inducedCappedRaw μ L (m + 1) (Fin.snoc w c)) =
        ∑ c : Fin (L + 1),
          (∑' t : ReturnGapTuple (m + 1),
            if returnGapCapTuple L t = Fin.snoc w c then
              returnGapMass μ t else 0) / returnGapOneMass μ := by
      apply Finset.sum_congr rfl
      intro c _
      exact inducedCappedRaw_eq_cap_sum μ L (m + 1) (Fin.snoc w c)
    _ = (∑ c : Fin (L + 1),
          ∑' t : ReturnGapTuple (m + 1),
            if returnGapCapTuple L t = Fin.snoc w c then
              returnGapMass μ t else 0) / returnGapOneMass μ := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    _ = (∑' d : ReturnGapTuple m,
          if returnGapCapTuple L d = w then
            returnGapMass μ d else 0) / returnGapOneMass μ :=
      by rw [hnum]
    _ = inducedCappedRaw μ L m w :=
      (inducedCappedRaw_eq_cap_sum μ L m w).symm

/-- The backward telescoping identity gives shift invariance of
capped gaps, Kamae (1973), (4.26). -/
theorem inducedCappedRaw_shift (μ : BlockFamily Bool)
    (L : ℕ) (_hρ : 0 < returnGapOneMass μ) :
    ∀ (m : ℕ) (w : Fin m → Fin (L + 1)),
      (∑ c : Fin (L + 1),
        inducedCappedRaw μ L (m + 1) (Fin.cons c w)) =
          inducedCappedRaw μ L m w := by
  classical
  intro m w
  have hnum :
      (∑ c : Fin (L + 1),
        ∑' t : ReturnGapTuple (m + 1),
          if returnGapCapTuple L t = Fin.cons c w then
            returnGapMass μ t else 0) =
        (∑' d : ReturnGapTuple m,
          if returnGapCapTuple L d = w then returnGapMass μ d else 0) := by
    calc
      _ = ∑' t : ReturnGapTuple (m + 1),
            if Fin.tail (returnGapCapTuple L t) = w then
              returnGapMass μ t else 0 := cap_cons_sum μ L m w
      _ = _ := capped_cons_tsum μ L m w
  calc
    (∑ c : Fin (L + 1),
        inducedCappedRaw μ L (m + 1) (Fin.cons c w)) =
        ∑ c : Fin (L + 1),
          (∑' t : ReturnGapTuple (m + 1),
            if returnGapCapTuple L t = Fin.cons c w then
              returnGapMass μ t else 0) / returnGapOneMass μ := by
      apply Finset.sum_congr rfl
      intro c _
      exact inducedCappedRaw_eq_cap_sum μ L (m + 1) (Fin.cons c w)
    _ = (∑ c : Fin (L + 1),
          ∑' t : ReturnGapTuple (m + 1),
            if returnGapCapTuple L t = Fin.cons c w then
              returnGapMass μ t else 0) / returnGapOneMass μ := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    _ = (∑' d : ReturnGapTuple m,
          if returnGapCapTuple L d = w then
            returnGapMass μ d else 0) / returnGapOneMass μ :=
      by rw [hnum]
    _ = inducedCappedRaw μ L m w :=
      (inducedCappedRaw_eq_cap_sum μ L m w).symm

/-- The capped return probabilities, including their unused zero
symbol, form a stationary finite-alphabet BlockFamily. -/
noncomputable def inducedCappedLaw (μ : BlockFamily Bool)
    (L : ℕ) (hρ : 0 < returnGapOneMass μ) :
    BlockFamily (Fin (L + 1)) :=
  { law := inducedCappedRaw μ L
    nonneg := inducedCappedRaw_nonneg μ L hρ
    normalized := inducedCappedRaw_normalized μ L hρ
    prefix_consistent := inducedCappedRaw_prefix μ L hρ
    shift_invariant := inducedCappedRaw_shift μ L hρ }

/-- The bundled law agrees with its defining countable capped-fiber
formula, Kamae (1973), Lemma 4.2. -/
theorem inducedCappedLaw_law (μ : BlockFamily Bool)
    (L : ℕ) (hρ : 0 < returnGapOneMass μ)
    (m : ℕ) (w : Fin m → Fin (L + 1)) :
    (inducedCappedLaw μ L hρ).law m w =
      inducedCappedRaw μ L m w := by
  rfl

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.inducedCappedFiber_summable
#print axioms Agafonov.Kamae1973.inducedCappedRaw_eq_probability_tsum
#print axioms Agafonov.Kamae1973.inducedCappedRaw_nonneg
#print axioms Agafonov.Kamae1973.inducedCappedRaw_normalized
#print axioms Agafonov.Kamae1973.inducedCappedRaw_prefix
#print axioms Agafonov.Kamae1973.inducedCappedRaw_shift
#print axioms Agafonov.Kamae1973.inducedCappedLaw_law
