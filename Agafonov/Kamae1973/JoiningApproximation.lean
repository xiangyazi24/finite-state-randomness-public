module
public import Agafonov.Kamae1973.JoiningKernel
public import Agafonov.Kamae1973.FiniteVectorBalance
public import Agafonov.Kamae1973.MarginalProfiles
@[expose] public section

/-!
# Expected pair counts and fixed-accuracy joining lifts

The expected internal count of a pair word under the conditional block kernel
is determined by the corresponding stationary joint block law. This is the
finite expectation identity used in Kamae (1973), Theorem 2, §§4.1–4.2.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open Classical
open scoped BigOperators

/-- The number of occurrences of a pair word wholly inside a pair of finite
blocks. This is the internal pair-count used in Kamae (1973), Theorem 2,
§4.1, p. 129. -/
noncomputable def pairWordInternalCount
    {A C : Type*} [Fintype A] [Fintype C]
    (L : ℕ) (b : Fin L → A) (c : Fin L → C)
    {k : ℕ} (w : Fin k → A × C) : ℕ := by
  classical
  exact
    ((Finset.univ : Finset (Fin (L + 1 - k))).filter fun i =>
      ∀ j : Fin k,
        (b ⟨i.val + j.val, by omega⟩,
         c ⟨i.val + j.val, by omega⟩) = w j).card

/-- The conditional expectation of the internal pair count given the observed
second-coordinate block. This is the expected-count quantity in Kamae (1973),
Theorem 2, §4.1, p. 129. -/
noncomputable def expectedPairWordCount
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ)
    (c : Fin L → C) {k : ℕ} (w : Fin k → A × C) : ℝ :=
  ∑ b : Fin L → A,
    conditionalBlockKernel ν L c b *
      (pairWordInternalCount L b c w : ℝ)

/-- A sequence in the first alphabet whose pair frequencies approximate the
joining at every resolution at most r along the original set of cutoffs.
This is the fixed-accuracy object in Kamae (1973), Theorem 2, §4.2,
p. 129. -/
structure FixedAccuracyJoiningLift
    {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (ν : BlockFamily (A × C)) (β : ℕ → C)
    (S : Set ℕ) (r : ℕ) (ε : ℝ) where
  α : ℕ → A
  pair_accuracy_eventually :
    ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal S),
      ∀ k ≤ r, ∀ w : Fin k → A × C,
        |empiricalLaw (fun i => (α i, β i)) N k w -
          ν.law k w| < ε

private def joiningWindowFrom {D : Type*} {L r : ℕ}
    (a : ℕ) (har : a + r ≤ L) (u : Fin L → D) : Fin r → D :=
  fun k => u ⟨a + k.val, by omega⟩

private theorem joiningWindowFrom_snoc {D : Type*} {L r : ℕ}
    (a : ℕ) (har : a + r ≤ L) (u : Fin L → D) (c : D) :
    joiningWindowFrom a (by omega : a + r ≤ L + 1) (Fin.snoc u c) =
      joiningWindowFrom a har u := by
  funext k
  have hk : a + k.val < L := by omega
  let i : Fin L := ⟨a + k.val, hk⟩
  have hi : (⟨a + k.val, by omega⟩ : Fin (L + 1)) = i.castSucc := by
    ext
    rfl
  simp only [joiningWindowFrom]
  rw [hi, Fin.snoc_castSucc]

private theorem joiningWindowFrom_cons_succ {D : Type*} {L r : ℕ}
    (a : ℕ) (har : a + r ≤ L) (u : Fin L → D) (c : D) :
    joiningWindowFrom (a + 1) (by omega : (a + 1) + r ≤ L + 1)
        (Fin.cons c u) =
      joiningWindowFrom a har u := by
  funext k
  have hk : a + k.val < L := by omega
  let i : Fin L := ⟨a + k.val, hk⟩
  have hi :
      (⟨(a + 1) + k.val, by omega⟩ : Fin (L + 1)) = i.succ := by
    ext
    simp [i]
    omega
  simp only [joiningWindowFrom]
  rw [hi, Fin.cons_succ]

private theorem joiningWindowFrom_zero {D : Type*} {r : ℕ}
    (u : Fin r → D) :
    joiningWindowFrom 0 (by omega : 0 + r ≤ r) u = u := by
  funext k
  simp [joiningWindowFrom]

@[simp] private theorem joiningSnocEquiv_apply {D : Type*} (n : ℕ)
    (c : D) (v : Fin n → D) :
    (Fin.snocEquiv (fun _ : Fin (n + 1) => D)) (c, v) =
      Fin.snoc v c := by
  rfl

@[simp] private theorem joiningConsEquiv_apply {D : Type*} (n : ℕ)
    (c : D) (v : Fin n → D) :
    (Fin.consEquiv (fun _ : Fin (n + 1) => D)) (c, v) =
      Fin.cons c v := by
  rfl

private theorem joiningPrefixMassSuccStep {D : Type*}
    [Fintype D] (μ : BlockFamily D) {n r : ℕ}
    (hrn : r ≤ n) (w : Fin r → D)
    (ih :
      Finset.univ.sum (fun u : Fin n → D =>
        if joiningWindowFrom 0 (by omega : 0 + r ≤ n) u = w
        then μ.law n u else 0) = μ.law r w) :
    Finset.univ.sum (fun u : Fin (n + 1) → D =>
      if joiningWindowFrom 0 (by omega : 0 + r ≤ n + 1) u = w
      then μ.law (n + 1) u else 0) = μ.law r w := by
  classical
  let hzero : 0 + r ≤ n := by omega
  calc
    Finset.univ.sum (fun u : Fin (n + 1) → D =>
        if joiningWindowFrom 0 (by omega : 0 + r ≤ n + 1) u = w
        then μ.law (n + 1) u else 0) =
      Finset.univ.sum (fun cv : D × (Fin n → D) =>
        if joiningWindowFrom 0 (by omega : 0 + r ≤ n + 1)
            ((Fin.snocEquiv (fun _ : Fin (n + 1) => D)) cv) = w
        then μ.law (n + 1)
          ((Fin.snocEquiv (fun _ : Fin (n + 1) => D)) cv)
        else 0) := by
      exact ((Fin.snocEquiv (fun _ : Fin (n + 1) => D)).sum_comp
        (fun u =>
          if joiningWindowFrom 0 (by omega : 0 + r ≤ n + 1) u = w
          then μ.law (n + 1) u else 0)).symm
    _ = Finset.univ.sum (fun v : Fin n → D =>
        Finset.univ.sum (fun c : D =>
          if joiningWindowFrom 0 hzero v = w
          then μ.law (n + 1) (Fin.snoc v c) else 0)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro c _
      simp only [joiningSnocEquiv_apply]
      rw [joiningWindowFrom_snoc 0 hzero v c]
    _ = Finset.univ.sum (fun v : Fin n → D =>
        if joiningWindowFrom 0 hzero v = w then μ.law n v else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : joiningWindowFrom 0 hzero v = w
      · simp only [h, ite_eq_left]
        exact μ.prefix_consistent n v
      · simp [h]
    _ = μ.law r w := by
      exact ih

private theorem joiningPrefixWindowMass {D : Type*}
    [Fintype D] (μ : BlockFamily D) {n r : ℕ}
    (hrn : r ≤ n) (w : Fin r → D) :
    Finset.univ.sum (fun u : Fin n → D =>
      if joiningWindowFrom 0 (by omega : 0 + r ≤ n) u = w
      then μ.law n u else 0) = μ.law r w := by
  classical
  induction n generalizing r with
  | zero =>
      have hrzero : r = 0 := by omega
      subst r
      have hw : w = default := Subsingleton.elim _ _
      subst w
      rw [Fintype.sum_unique, ite_eq_left (Subsingleton.elim _ _)]
  | succ n ih =>
      by_cases hre : r = n + 1
      · subst r
        simp_rw [joiningWindowFrom_zero]
        simp
      · have hrn' : r ≤ n := by omega
        exact joiningPrefixMassSuccStep μ hrn' w (ih hrn' w)

private theorem joiningWindowMass {D : Type*}
    [Fintype D] (μ : BlockFamily D) {n r : ℕ}
    (a : ℕ) (har : a + r ≤ n) (w : Fin r → D) :
    Finset.univ.sum (fun u : Fin n → D =>
      if joiningWindowFrom a har u = w then μ.law n u else 0) =
        μ.law r w := by
  classical
  induction a generalizing n with
  | zero =>
      exact joiningPrefixWindowMass μ (by omega) w
  | succ a ih =>
      cases n with
      | zero =>
          omega
      | succ n =>
          have har' : a + r ≤ n := by omega
          calc
            Finset.univ.sum (fun u : Fin (n + 1) → D =>
                if joiningWindowFrom (a + 1) har u = w
                then μ.law (n + 1) u else 0) =
              Finset.univ.sum (fun cv : D × (Fin n → D) =>
                if joiningWindowFrom (a + 1) har
                    ((Fin.consEquiv (fun _ : Fin (n + 1) => D)) cv) = w
                then μ.law (n + 1)
                  ((Fin.consEquiv (fun _ : Fin (n + 1) => D)) cv)
                else 0) := by
              exact ((Fin.consEquiv (fun _ : Fin (n + 1) => D)).sum_comp
                (fun u =>
                  if joiningWindowFrom (a + 1) har u = w
                  then μ.law (n + 1) u else 0)).symm
            _ = Finset.univ.sum (fun v : Fin n → D =>
                Finset.univ.sum (fun c : D =>
                  if joiningWindowFrom a har' v = w
                  then μ.law (n + 1) (Fin.cons c v) else 0)) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro v _
              apply Finset.sum_congr rfl
              intro c _
              rw [joiningConsEquiv_apply]
              rw [joiningWindowFrom_cons_succ a har' v c]
            _ = Finset.univ.sum (fun v : Fin n → D =>
                if joiningWindowFrom a har' v = w then μ.law n v else 0) := by
              apply Finset.sum_congr rfl
              intro v _
              by_cases h : joiningWindowFrom a har' v = w
              · simp only [h, ite_eq_left]
                exact μ.shift_invariant n v
              · simp [h]
            _ = μ.law r w := ih har'

private def joiningPairWordsEquiv {A C : Type*} (L : ℕ) :
    ((Fin L → A) × (Fin L → C)) ≃ (Fin L → A × C) where
  toFun uv i := (uv.1 i, uv.2 i)
  invFun u := (fun i => (u i).1, fun i => (u i).2)
  left_inv uv := by
    rcases uv with ⟨b, c⟩
    rfl
  right_inv u := by
    funext i
    rfl

private theorem joiningPairWindowMass
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) {L k : ℕ}
    (hkL : k ≤ L) (i : Fin (L + 1 - k))
    (w : Fin k → A × C) :
    (∑ c : Fin L → C, ∑ b : Fin L → A,
      if (∀ j : Fin k,
        (b ⟨i.val + j.val, by omega⟩,
         c ⟨i.val + j.val, by omega⟩) = w j)
      then ν.law L (fun t => (b t, c t)) else 0) =
        ν.law k w := by
  classical
  have hpos : i.val + k ≤ L := by omega
  calc
    (∑ c : Fin L → C, ∑ b : Fin L → A,
        if (∀ j : Fin k,
          (b ⟨i.val + j.val, by omega⟩,
           c ⟨i.val + j.val, by omega⟩) = w j)
        then ν.law L (fun t => (b t, c t)) else 0) =
      ∑ bc : (Fin L → A) × (Fin L → C),
        if joiningWindowFrom i.val hpos (joiningPairWordsEquiv L bc) = w
        then ν.law L (joiningPairWordsEquiv L bc) else 0 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      apply Finset.sum_congr rfl
      rintro ⟨b, c⟩ _
      have hpred :
          (∀ j : Fin k,
            (b ⟨i.val + j.val, by omega⟩,
             c ⟨i.val + j.val, by omega⟩) = w j) ↔
          joiningWindowFrom i.val hpos (fun t => (b t, c t)) = w := by
        constructor
        · intro h
          funext j
          exact h j
        · intro h j
          exact congrFun h j
      exact if_congr hpred rfl rfl
    _ = Finset.univ.sum (fun u : Fin L → A × C =>
        if joiningWindowFrom i.val hpos u = w then ν.law L u else 0) := by
      exact Equiv.sum_comp (joiningPairWordsEquiv L)
        (fun u =>
          if joiningWindowFrom i.val hpos u = w then ν.law L u else 0)
    _ = ν.law k w := by
      convert joiningWindowMass ν i.val hpos w

private theorem cast_card_filter_eq_sum_ite
    {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
      ∑ i : I, if p i then (1 : ℝ) else 0 := by
  classical
  calc
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
        ∑ i ∈ Finset.univ.filter p, (1 : ℝ) := by
          simp
    _ = ∑ i : I, if p i then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

private theorem pairWordInternalCount_cast_sum
    {A C : Type*} [Fintype A] [Fintype C]
    (L : ℕ) (b : Fin L → A) (c : Fin L → C)
    {k : ℕ} (w : Fin k → A × C) :
    (pairWordInternalCount L b c w : ℝ) =
      ∑ i : Fin (L + 1 - k),
        if (∀ j : Fin k,
          (b ⟨i.val + j.val, by omega⟩,
           c ⟨i.val + j.val, by omega⟩) = w j)
        then (1 : ℝ) else 0 := by
  classical
  unfold pairWordInternalCount
  exact cast_card_filter_eq_sum_ite _

/-- The total expected internal pair count, averaged over the observed
second-coordinate block, is the number of internal positions times the
prescribed joint block mass. This is the finite expectation identity in
Kamae (1973), Theorem 2, §4.1, p. 129. -/
theorem expectedPairWordCount_total
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ)
    {k : ℕ} (hkL : k ≤ L) (w : Fin k → A × C) :
    (∑ c : Fin L → C,
      (secondMarginal ν).law L c *
        expectedPairWordCount ν L c w) =
      ((L + 1 - k : ℕ) : ℝ) * ν.law k w := by
  classical
  calc
    (∑ c : Fin L → C,
        (secondMarginal ν).law L c *
          expectedPairWordCount ν L c w) =
      ∑ c : Fin L → C, ∑ b : Fin L → A,
        ((secondMarginal ν).law L c *
          conditionalBlockKernel ν L c b) *
          (pairWordInternalCount L b c w : ℝ) := by
      unfold expectedPairWordCount
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ c : Fin L → C, ∑ b : Fin L → A,
        ν.law L (fun i => (b i, c i)) *
          (pairWordInternalCount L b c w : ℝ) := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      rw [conditionalBlockKernel_disintegrates]
    _ = ∑ c : Fin L → C, ∑ b : Fin L → A,
        ∑ i : Fin (L + 1 - k),
          if (∀ j : Fin k,
            (b ⟨i.val + j.val, by omega⟩,
             c ⟨i.val + j.val, by omega⟩) = w j)
          then ν.law L (fun t => (b t, c t)) else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      rw [pairWordInternalCount_cast_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ∀ j : Fin k,
          (b ⟨i.val + j.val, by omega⟩,
           c ⟨i.val + j.val, by omega⟩) = w j
      · simp [h]
      · simp [h]
    _ = ∑ i : Fin (L + 1 - k),
        ∑ c : Fin L → C, ∑ b : Fin L → A,
          if (∀ j : Fin k,
            (b ⟨i.val + j.val, by omega⟩,
             c ⟨i.val + j.val, by omega⟩) = w j)
          then ν.law L (fun t => (b t, c t)) else 0 := by
      calc
        (∑ c : Fin L → C, ∑ b : Fin L → A,
            ∑ i : Fin (L + 1 - k),
              if (∀ j : Fin k,
                (b ⟨i.val + j.val, by omega⟩,
                 c ⟨i.val + j.val, by omega⟩) = w j)
              then ν.law L (fun t => (b t, c t)) else 0) =
          ∑ c : Fin L → C, ∑ i : Fin (L + 1 - k),
            ∑ b : Fin L → A,
              if (∀ j : Fin k,
                (b ⟨i.val + j.val, by omega⟩,
                 c ⟨i.val + j.val, by omega⟩) = w j)
              then ν.law L (fun t => (b t, c t)) else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          exact Finset.sum_comm
        _ = ∑ i : Fin (L + 1 - k),
            ∑ c : Fin L → C, ∑ b : Fin L → A,
              if (∀ j : Fin k,
                (b ⟨i.val + j.val, by omega⟩,
                 c ⟨i.val + j.val, by omega⟩) = w j)
              then ν.law L (fun t => (b t, c t)) else 0 := by
          exact Finset.sum_comm
    _ = ∑ i : Fin (L + 1 - k), ν.law k w := by
      apply Finset.sum_congr rfl
      intro i _
      exact joiningPairWindowMass ν hkL i w
    _ = ((L + 1 - k : ℕ) : ℝ) * ν.law k w := by
      simp

end Agafonov.Kamae1973
