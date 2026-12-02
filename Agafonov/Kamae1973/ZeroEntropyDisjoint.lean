import Agafonov.Kamae1973.EmpiricalLaw
import Agafonov.Kamae1973.FiniteEntropy
import Agafonov.Kamae1973.Statements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-entropy disjointness (Kamae 1973, Lemma 3.2)

Finite-block proof of Lemma 3.2 of T. Kamae, *Subsequences of normal sequences*,
Israel J. Math. 16 (1973), p. 139: a joining of the i.i.d. law of `P` with a
block family of entropy rate zero is the product joining.

* `blockFamily_split_marginals`, `blockEntropy_subadditive`: splitting an
  `(m+n)`-block gives the two stationary marginals, hence subadditivity of block
  entropy.
* `finiteLaw_replication_inequality`: independent first-coordinate blocks force
  `M` copies of the length-`r` mutual information below the entropy of the
  second-coordinate `M*r`-block.
* `zeroEntropy_disjoint`: dividing by `M*r` and letting `M` grow gives zero mutual
  information at every length, so every finite law of the joining is the product.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

private theorem finiteLawEntropy_equiv {D E : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (p : E → ℝ) :
    finiteLawEntropy (fun d => p (e d)) = finiteLawEntropy p := by
  classical
  unfold finiteLawEntropy
  exact e.sum_comp (fun x => Real.negMulLog (p x))

private def prodCongrEquiv {A A' B B' : Type*}
    (eA : A' ≃ A) (eB : B' ≃ B) : A' × B' ≃ A × B where
  toFun x := (eA x.1, eB x.2)
  invFun x := (eA.symm x.1, eB.symm x.2)
  left_inv x := by
    rcases x with ⟨a, b⟩
    simp
  right_inv x := by
    rcases x with ⟨a, b⟩
    simp

private theorem finiteConditionalEntropy_equiv
    {A A' B B' : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    (eA : A' ≃ A) (eB : B' ≃ B) (p : A × B → ℝ) :
    finiteConditionalEntropy (fun x : A' × B' => p (eA x.1, eB x.2)) =
      finiteConditionalEntropy p := by
  classical
  have hjoint :
      finiteLawEntropy (fun x : A' × B' => p (eA x.1, eB x.2)) =
        finiteLawEntropy p := by
    change finiteLawEntropy (fun x : A' × B' => p ((prodCongrEquiv eA eB) x)) =
      finiteLawEntropy p
    exact finiteLawEntropy_equiv (prodCongrEquiv eA eB) p
  have hmarg :
      finiteFstMarginal (fun x : A' × B' => p (eA x.1, eB x.2)) =
        fun a => finiteFstMarginal p (eA a) := by
    funext a
    unfold finiteFstMarginal
    exact eB.sum_comp (fun b => p (eA a, b))
  unfold finiteConditionalEntropy
  rw [hjoint, hmarg, finiteLawEntropy_equiv eA (finiteFstMarginal p)]

private def pairWordEquiv {A B : Type*} (n : ℕ) :
    ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) where
  toFun uv i := (uv.1 i, uv.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv uv := by
    rcases uv with ⟨u, v⟩
    ext i <;> rfl
  right_inv w := by
    funext i
    exact Prod.eta (w i)

private def reversePairWordEquiv {A B : Type*} (n : ℕ) :
    ((Fin n → B) × (Fin n → A)) ≃ (Fin n → A × B) where
  toFun vu i := (vu.2 i, vu.1 i)
  invFun w := (fun i => (w i).2, fun i => (w i).1)
  left_inv vu := by
    rcases vu with ⟨v, u⟩
    ext i <;> rfl
  right_inv w := by
    funext i
    exact Prod.eta (w i)

private theorem law_cast {C : Type*} [Fintype C]
    (μ : BlockFamily C) {m n : ℕ} (h : m = n) (w : Fin n → C) :
    μ.law m (w ∘ Fin.cast h) = μ.law n w := by
  cases h
  rfl

/-- The law of the first `m` letters and the following `n` letters, encoded as a pair.
This is the block-splitting law used in Kamae 1973, Lemma 3.2 (p. 139). -/
def splitBlockLaw {C : Type*} [Fintype C] (μ : BlockFamily C) (m n : ℕ) :
    ((Fin m → C) × (Fin n → C)) → ℝ :=
  fun uv => μ.law (m + n) (Fin.append uv.1 uv.2)

private theorem sum_suffix_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) (u : Fin m → C) :
    (∑ v : Fin n → C, splitBlockLaw μ m n (u, v)) = μ.law m u := by
  classical
  induction n with
  | zero =>
      rw [Fintype.sum_unique]
      unfold splitBlockLaw
      have happ :
          Fin.append u (default : Fin 0 → C) =
            u ∘ Fin.cast (Nat.add_zero m) := by
        simpa using Fin.append_right_nil u (default : Fin 0 → C) rfl
      calc
        μ.law (m + 0) (Fin.append u (default : Fin 0 → C)) =
            μ.law (m + 0) (u ∘ Fin.cast (Nat.add_zero m)) :=
          congrArg (μ.law (m + 0)) happ
        _ = μ.law m u := law_cast μ (Nat.add_zero m) u
  | succ n ih =>
      calc
        (∑ v : Fin (n + 1) → C, splitBlockLaw μ m (n + 1) (u, v)) =
            ∑ v : Fin (n + 1) → C,
              μ.law (m + (n + 1)) (Fin.append u v) := by
                rfl
        _ = ∑ cv : C × (Fin n → C),
              μ.law (m + (n + 1))
                (Fin.append u ((Fin.snocEquiv (fun _ : Fin (n + 1) => C)) cv)) := by
              exact ((Fin.snocEquiv (fun _ : Fin (n + 1) => C)).sum_comp
                (fun v => μ.law (m + (n + 1)) (Fin.append u v))).symm
        _ = ∑ cv : C × (Fin n → C),
              μ.law (m + (n + 1))
                (Fin.append u (Fin.snoc cv.2 cv.1)) := by
              rfl
        _ = ∑ v : Fin n → C, ∑ c : C,
              μ.law (m + (n + 1)) (Fin.append u (Fin.snoc v c)) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ v : Fin n → C, μ.law (m + n) (Fin.append u v) := by
              apply Finset.sum_congr rfl
              intro v _
              simp only [Fin.append_snoc]
              exact μ.prefix_consistent (m + n) (Fin.append u v)
        _ = μ.law m u := by
              exact ih

private theorem sum_prefix_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) (v : Fin n → C) :
    (∑ u : Fin m → C, splitBlockLaw μ m n (u, v)) = μ.law n v := by
  classical
  induction m with
  | zero =>
      rw [Fintype.sum_unique]
      unfold splitBlockLaw
      have happ :
          Fin.append (default : Fin 0 → C) v =
            v ∘ Fin.cast (Nat.zero_add n) := by
        simpa using Fin.append_left_nil (default : Fin 0 → C) v rfl
      calc
        μ.law (0 + n) (Fin.append (default : Fin 0 → C) v) =
            μ.law (0 + n) (v ∘ Fin.cast (Nat.zero_add n)) :=
          congrArg (μ.law (0 + n)) happ
        _ = μ.law n v := law_cast μ (Nat.zero_add n) v
  | succ m ih =>
      calc
        (∑ u : Fin (m + 1) → C, splitBlockLaw μ (m + 1) n (u, v)) =
            ∑ u : Fin (m + 1) → C,
              μ.law ((m + 1) + n) (Fin.append u v) := by
                rfl
        _ = ∑ cu : C × (Fin m → C),
              μ.law ((m + 1) + n)
                (Fin.append ((Fin.consEquiv (fun _ : Fin (m + 1) => C)) cu) v) := by
              exact ((Fin.consEquiv (fun _ : Fin (m + 1) => C)).sum_comp
                (fun u => μ.law ((m + 1) + n) (Fin.append u v))).symm
        _ = ∑ cu : C × (Fin m → C),
              μ.law ((m + 1) + n)
                (Fin.append (Fin.cons cu.1 cu.2) v) := by
              rfl
        _ = ∑ u : Fin m → C, ∑ c : C,
              μ.law ((m + 1) + n) (Fin.append (Fin.cons c u) v) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ u : Fin m → C, μ.law (m + n) (Fin.append u v) := by
              apply Finset.sum_congr rfl
              intro u _
              calc
                (∑ c : C,
                    μ.law ((m + 1) + n) (Fin.append (Fin.cons c u) v)) =
                    ∑ c : C,
                      μ.law ((m + n) + 1) (Fin.cons c (Fin.append u v)) := by
                    apply Finset.sum_congr rfl
                    intro c _
                    rw [Fin.append_cons]
                    exact law_cast μ (Nat.add_right_comm m 1 n)
                      (Fin.cons c (Fin.append u v))
                _ = μ.law (m + n) (Fin.append u v) :=
                  μ.shift_invariant (m + n) (Fin.append u v)
        _ = μ.law n v := by
              exact ih

private theorem splitBlockLaw_nonneg {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) (uv : (Fin m → C) × (Fin n → C)) :
    0 ≤ splitBlockLaw μ m n uv :=
  μ.nonneg (m + n) (Fin.append uv.1 uv.2)

private theorem splitBlockLaw_sum {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    ∑ uv, splitBlockLaw μ m n uv = 1 := by
  classical
  calc
    (∑ uv, splitBlockLaw μ m n uv) =
        ∑ uv : (Fin m → C) × (Fin n → C),
          μ.law (m + n) ((Fin.appendEquiv (α := C) m n) uv) := by
      rfl
    _ = ∑ w : Fin (m + n) → C, μ.law (m + n) w := by
      exact (Fin.appendEquiv (α := C) m n).sum_comp
        (fun w => μ.law (m + n) w)
    _ = 1 := μ.normalized (m + n)

private theorem splitBlockLaw_entropy {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteLawEntropy (splitBlockLaw μ m n) = μ.blockEntropy (m + n) := by
  classical
  unfold BlockFamily.blockEntropy finiteLawEntropy
  calc
    (∑ uv, Real.negMulLog (splitBlockLaw μ m n uv)) =
        ∑ uv : (Fin m → C) × (Fin n → C),
          Real.negMulLog (μ.law (m + n) ((Fin.appendEquiv (α := C) m n) uv)) := by
      rfl
    _ = ∑ w : Fin (m + n) → C, Real.negMulLog (μ.law (m + n) w) := by
      exact (Fin.appendEquiv (α := C) m n).sum_comp
        (fun w => Real.negMulLog (μ.law (m + n) w))

private theorem finiteFstMarginal_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteFstMarginal (splitBlockLaw μ m n) = μ.law m := by
  funext u
  change (∑ v : Fin n → C, splitBlockLaw μ m n (u, v)) = μ.law m u
  exact sum_suffix_splitBlockLaw μ m n u

private theorem finiteSndMarginal_splitBlockLaw {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteSndMarginal (splitBlockLaw μ m n) = μ.law n := by
  funext v
  change (∑ u : Fin m → C, splitBlockLaw μ m n (u, v)) = μ.law n v
  exact sum_prefix_splitBlockLaw μ m n v

/-- Splitting an `(m+n)`-block into its first and last blocks has precisely the two
stationary marginals. This is the finite reindexing in Kamae 1973, Lemma 3.2 (p. 139). -/
theorem blockFamily_split_marginals {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    finiteFstMarginal (splitBlockLaw μ m n) = μ.law m ∧
      finiteSndMarginal (splitBlockLaw μ m n) = μ.law n :=
  ⟨finiteFstMarginal_splitBlockLaw μ m n,
    finiteSndMarginal_splitBlockLaw μ m n⟩

/-- Block entropy is subadditive. The proof splits a block and applies finite entropy
subadditivity to its two marginals, as in Kamae 1973, Lemma 3.2 (p. 139). -/
theorem blockEntropy_subadditive {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    μ.blockEntropy (m + n) ≤ μ.blockEntropy m + μ.blockEntropy n := by
  have h := finiteLawEntropy_le_add_marginals
    (splitBlockLaw μ m n)
    (splitBlockLaw_nonneg μ m n)
    (splitBlockLaw_sum μ m n)
  rw [splitBlockLaw_entropy,
    finiteFstMarginal_splitBlockLaw, finiteSndMarginal_splitBlockLaw] at h
  exact h

private theorem sum_div_const {D : Type*} [Fintype D]
    (p : D → ℝ) (s : ℝ) :
    (∑ d, p d / s) = (∑ d, p d) / s := by
  classical
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]

private def scaledEntropy {D : Type*} [Fintype D] (p : D → ℝ) : ℝ :=
  finiteLawEntropy p - Real.negMulLog (∑ d, p d)

private theorem pointwise_zero_of_sum_zero {D : Type*} [Fintype D]
    (p : D → ℝ) (h0 : ∀ d, 0 ≤ p d) (hsum : ∑ d, p d = 0) :
    ∀ d, p d = 0 := by
  classical
  intro d
  apply le_antisymm
  · calc
      p d ≤ ∑ e, p e := Finset.single_le_sum
        (f := p) (fun e _ => h0 e) (Finset.mem_univ d)
      _ = 0 := hsum
  · exact h0 d

private theorem scaledEntropy_eq_mass_mul {D : Type*} [Fintype D]
    (p : D → ℝ) (hmass : 0 < ∑ d, p d) :
    scaledEntropy p =
      (∑ d, p d) * finiteLawEntropy (fun d => p d / ∑ e, p e) := by
  classical
  let s : ℝ := ∑ d, p d
  have hs : s ≠ 0 := ne_of_gt (by simpa only [s] using hmass)
  have hp (d : D) : s * (p d / s) = p d := by
    field_simp [hs]
  have hqsum : ∑ d, p d / s = 1 := by
    rw [sum_div_const]
    change s / s = 1
    exact div_self hs
  calc
    scaledEntropy p =
        (∑ d, Real.negMulLog (p d)) - Real.negMulLog s := by
      rfl
    _ = (∑ d, Real.negMulLog (s * (p d / s))) - Real.negMulLog s := by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [hp d]
    _ = s * finiteLawEntropy (fun d => p d / s) := by
      simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hqsum]
      simp [finiteLawEntropy]
    _ = (∑ d, p d) *
        finiteLawEntropy (fun d => p d / ∑ e, p e) := by
      rfl

private theorem scaledEntropy_nonneg {D : Type*} [Fintype D]
    (p : D → ℝ) (h0 : ∀ d, 0 ≤ p d) :
    0 ≤ scaledEntropy p := by
  classical
  let s : ℝ := ∑ d, p d
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun d _ => h0 d
  by_cases hs : s = 0
  · have hpzero : ∀ d, p d = 0 :=
      pointwise_zero_of_sum_zero p h0 (by simpa only [s] using hs)
    simp [scaledEntropy, finiteLawEntropy, hpzero]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    rw [scaledEntropy_eq_mass_mul p (by simpa only [s] using hspos)]
    apply mul_nonneg hspos.le
    apply finiteLawEntropy_nonneg
    · intro d
      exact div_nonneg (h0 d) hspos.le
    · change (∑ d, p d / s) = 1
      rw [sum_div_const]
      change s / s = 1
      exact div_self hs

private theorem sum_finiteFstMarginal {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    (∑ a, finiteFstMarginal p a) = ∑ x, p x := by
  classical
  unfold finiteFstMarginal
  rw [Fintype.sum_prod_type]

private theorem sum_finiteSndMarginal {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    (∑ b, finiteSndMarginal p b) = ∑ x, p x := by
  classical
  unfold finiteSndMarginal
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem scaledEntropy_le_add_marginals
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    scaledEntropy p ≤ scaledEntropy (finiteFstMarginal p) +
      scaledEntropy (finiteSndMarginal p) := by
  classical
  let s : ℝ := ∑ x, p x
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => h0 x
  by_cases hs : s = 0
  · have hpzero : ∀ x, p x = 0 :=
      pointwise_zero_of_sum_zero p h0 (by simpa only [s] using hs)
    have hfst : finiteFstMarginal p = fun _ => 0 := by
      funext a
      simp [finiteFstMarginal, hpzero]
    have hsnd : finiteSndMarginal p = fun _ => 0 := by
      funext b
      simp [finiteSndMarginal, hpzero]
    rw [hfst, hsnd]
    simp [scaledEntropy, finiteLawEntropy, hpzero]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let q : A × B → ℝ := fun x => p x / s
    have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (h0 x) hspos.le
    have hqsum : ∑ x, q x = 1 := by
      change (∑ x, p x / s) = 1
      rw [sum_div_const]
      change s / s = 1
      exact div_self hs
    have hqsub := finiteLawEntropy_le_add_marginals q hq0 hqsum
    have hpScale : scaledEntropy p = s * finiteLawEntropy q := by
      change scaledEntropy p =
        (∑ x, p x) * finiteLawEntropy (fun x => p x / ∑ y, p y)
      exact scaledEntropy_eq_mass_mul p (by simpa only [s] using hspos)
    have hfstsum : (∑ a, finiteFstMarginal p a) = s := by
      rw [sum_finiteFstMarginal]
    have hsndsum : (∑ b, finiteSndMarginal p b) = s := by
      rw [sum_finiteSndMarginal]
    have hfstpos : 0 < ∑ a, finiteFstMarginal p a := by
      rw [hfstsum]
      exact hspos
    have hsndpos : 0 < ∑ b, finiteSndMarginal p b := by
      rw [hsndsum]
      exact hspos
    have hqfst :
        finiteFstMarginal q = fun a => finiteFstMarginal p a / s := by
      funext a
      change (∑ b, p (a, b) / s) = (∑ b, p (a, b)) / s
      exact sum_div_const (fun b => p (a, b)) s
    have hqsnd :
        finiteSndMarginal q = fun b => finiteSndMarginal p b / s := by
      funext b
      change (∑ a, p (a, b) / s) = (∑ a, p (a, b)) / s
      exact sum_div_const (fun a => p (a, b)) s
    have hfstScale :
        scaledEntropy (finiteFstMarginal p) =
          s * finiteLawEntropy (finiteFstMarginal q) := by
      have h := scaledEntropy_eq_mass_mul (finiteFstMarginal p) hfstpos
      rw [hfstsum] at h
      rw [← hqfst] at h
      exact h
    have hsndScale :
        scaledEntropy (finiteSndMarginal p) =
          s * finiteLawEntropy (finiteSndMarginal q) := by
      have h := scaledEntropy_eq_mass_mul (finiteSndMarginal p) hsndpos
      rw [hsndsum] at h
      rw [← hqsnd] at h
      exact h
    rw [hpScale, hfstScale, hsndScale]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hqsub hspos.le

private theorem finiteConditionalEntropy_eq_sum_scaledEntropy
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) :
    finiteConditionalEntropy p =
      ∑ a, scaledEntropy (fun b => p (a, b)) := by
  classical
  unfold finiteConditionalEntropy scaledEntropy finiteLawEntropy finiteFstMarginal
  rw [Fintype.sum_prod_type, Finset.sum_sub_distrib]

private theorem finiteConditionalEntropy_nonneg
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    0 ≤ finiteConditionalEntropy p := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy]
  exact Finset.sum_nonneg fun a _ =>
    scaledEntropy_nonneg (fun b => p (a, b)) (fun b => h0 (a, b))

private theorem sum_scaledEntropy_fibers_le_snd
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    (∑ a, scaledEntropy (fun b => p (a, b))) ≤
      scaledEntropy (finiteSndMarginal p) := by
  have hsub := scaledEntropy_le_add_marginals p h0
  rw [← finiteConditionalEntropy_eq_sum_scaledEntropy p]
  unfold finiteConditionalEntropy scaledEntropy at hsub ⊢
  rw [sum_finiteFstMarginal, sum_finiteSndMarginal] at hsub
  rw [sum_finiteSndMarginal]
  linarith

private def conditionalLeftMarginal
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A × (B × C) → ℝ) : A × B → ℝ :=
  fun x => ∑ c, p (x.1, (x.2, c))

private def conditionalRightMarginal
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A × (B × C) → ℝ) : A × C → ℝ :=
  fun x => ∑ b, p (x.1, (b, x.2))

private theorem finiteConditionalEntropy_subadditive
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A × (B × C) → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (conditionalLeftMarginal p) +
      finiteConditionalEntropy (conditionalRightMarginal p) := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy p]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (conditionalLeftMarginal p)]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (conditionalRightMarginal p)]
  calc
    (∑ a, scaledEntropy (fun bc => p (a, bc))) ≤
        ∑ a, (scaledEntropy
          (finiteFstMarginal (fun bc => p (a, bc))) +
          scaledEntropy
          (finiteSndMarginal (fun bc => p (a, bc)))) := by
      apply Finset.sum_le_sum
      intro a _
      exact scaledEntropy_le_add_marginals
        (fun bc => p (a, bc)) (fun bc => h0 (a, bc))
    _ = (∑ a, scaledEntropy (fun b => conditionalLeftMarginal p (a, b))) +
        ∑ a, scaledEntropy (fun c => conditionalRightMarginal p (a, c)) := by
      rw [Finset.sum_add_distrib]
      rfl

private def forgetSecondBase
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) : A × B → ℝ :=
  fun x => ∑ c, p ((x.1, c), x.2)

private def forgetFirstBase
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) : C × B → ℝ :=
  fun x => ∑ a, p ((a, x.1), x.2)

private theorem finiteConditionalEntropy_forgetSecondBase_le
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (forgetSecondBase p) := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy p]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (forgetSecondBase p)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  let pa : C × B → ℝ := fun cb => p ((a, cb.1), cb.2)
  have h := sum_scaledEntropy_fibers_le_snd pa
    (fun cb => h0 ((a, cb.1), cb.2))
  have hmarg : finiteSndMarginal pa = fun b => ∑ c, p ((a, c), b) := by
    rfl
  rw [hmarg] at h
  exact h

private theorem finiteConditionalEntropy_forgetFirstBase_le
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (forgetFirstBase p) := by
  classical
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy p]
  rw [finiteConditionalEntropy_eq_sum_scaledEntropy (forgetFirstBase p)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro c _
  let pc : A × B → ℝ := fun ab => p ((ab.1, c), ab.2)
  have h := sum_scaledEntropy_fibers_le_snd pc
    (fun ab => h0 ((ab.1, c), ab.2))
  have hmarg : finiteSndMarginal pc = fun b => ∑ a, p ((a, c), b) := by
    rfl
  rw [hmarg] at h
  exact h

private def firstOutputMarginal
    {A C B D : Type*} [Fintype A] [Fintype C] [Fintype B] [Fintype D]
    (p : (A × C) × (B × D) → ℝ) : (A × C) × B → ℝ :=
  fun x => ∑ d, p (x.1, (x.2, d))

private def secondOutputMarginal
    {A C B D : Type*} [Fintype A] [Fintype C] [Fintype B] [Fintype D]
    (p : (A × C) × (B × D) → ℝ) : (A × C) × D → ℝ :=
  fun x => ∑ b, p (x.1, (b, x.2))

private def coupledLeftMarginal
    {A C B D : Type*} [Fintype A] [Fintype C] [Fintype B] [Fintype D]
    (p : (A × C) × (B × D) → ℝ) : A × B → ℝ :=
  fun x => ∑ c, ∑ d, p ((x.1, c), (x.2, d))

private def coupledRightMarginal
    {A C B D : Type*} [Fintype A] [Fintype C] [Fintype B] [Fintype D]
    (p : (A × C) × (B × D) → ℝ) : C × D → ℝ :=
  fun x => ∑ a, ∑ b, p ((a, x.1), (b, x.2))

private theorem finiteConditionalEntropy_pair_le
    {A C B D : Type*} [Fintype A] [Fintype C] [Fintype B] [Fintype D]
    (p : (A × C) × (B × D) → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteConditionalEntropy p ≤
      finiteConditionalEntropy (coupledLeftMarginal p) +
      finiteConditionalEntropy (coupledRightMarginal p) := by
  classical
  have hsplit := finiteConditionalEntropy_subadditive p h0
  have hleft := finiteConditionalEntropy_forgetSecondBase_le
    (firstOutputMarginal p)
    (fun x => Finset.sum_nonneg fun d _ => h0 (x.1, (x.2, d)))
  have hright := finiteConditionalEntropy_forgetFirstBase_le
    (secondOutputMarginal p)
    (fun x => Finset.sum_nonneg fun b _ => h0 (x.1, (b, x.2)))
  change finiteConditionalEntropy p ≤
      finiteConditionalEntropy (firstOutputMarginal p) +
      finiteConditionalEntropy (secondOutputMarginal p) at hsplit
  change finiteConditionalEntropy (firstOutputMarginal p) ≤
      finiteConditionalEntropy (coupledLeftMarginal p) at hleft
  change finiteConditionalEntropy (secondOutputMarginal p) ≤
      finiteConditionalEntropy (coupledRightMarginal p) at hright
  exact hsplit.trans (add_le_add hleft hright)

private def reversePairLaw {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ((Fin n → B) × (Fin n → A)) → ℝ :=
  fun vu => ν.pairLaw n (vu.2, vu.1)

private def blockConditionalEntropy {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) : ℝ :=
  finiteConditionalEntropy (reversePairLaw ν n)

private theorem pairLaw_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ)
    (uv : (Fin n → A) × (Fin n → B)) :
    0 ≤ ν.pairLaw n uv :=
  ν.nonneg n (fun i => (uv.1 i, uv.2 i))

private theorem pairLaw_sum {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ∑ uv, ν.pairLaw n uv = 1 := by
  classical
  calc
    (∑ uv, ν.pairLaw n uv) =
        ∑ uv : (Fin n → A) × (Fin n → B),
          ν.law n ((pairWordEquiv (A := A) (B := B) n) uv) := by
      rfl
    _ = ∑ w : Fin n → A × B, ν.law n w := by
      exact (pairWordEquiv (A := A) (B := B) n).sum_comp
        (fun w => ν.law n w)
    _ = 1 := ν.normalized n

private theorem pairLaw_fst {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteFstMarginal (ν.pairLaw n) = ν.fst n := by
  rfl

private theorem pairLaw_snd {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteSndMarginal (ν.pairLaw n) = ν.snd n := by
  rfl

private theorem reversePairLaw_fst {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteFstMarginal (reversePairLaw ν n) = ν.snd n := by
  rfl

private theorem reversePairLaw_entropy {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    finiteLawEntropy (reversePairLaw ν n) = finiteLawEntropy (ν.pairLaw n) := by
  let e : ((Fin n → B) × (Fin n → A)) ≃
      ((Fin n → A) × (Fin n → B)) :=
    { toFun := fun x => (x.2, x.1)
      invFun := fun x => (x.2, x.1)
      left_inv := fun x => by rcases x with ⟨u, v⟩; rfl
      right_inv := fun x => by rcases x with ⟨u, v⟩; rfl }
  change finiteLawEntropy (fun d => ν.pairLaw n (e d)) =
    finiteLawEntropy (ν.pairLaw n)
  exact finiteLawEntropy_equiv e (ν.pairLaw n)

private theorem blockMutualInformation_eq_entropy_sub_conditional
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ν.blockMutualInformation n =
      finiteLawEntropy (ν.fst n) - blockConditionalEntropy ν n := by
  unfold BlockFamily.blockMutualInformation finiteMutualInformation
    blockConditionalEntropy finiteConditionalEntropy
  rw [pairLaw_fst, pairLaw_snd, reversePairLaw_entropy, reversePairLaw_fst]
  ring

private theorem blockMutualInformation_nonneg
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    0 ≤ ν.blockMutualInformation n := by
  exact finiteMutualInformation_nonneg
    (ν.pairLaw n) (pairLaw_nonneg ν n) (pairLaw_sum ν n)

private theorem blockMutualInformation_le_sndEntropy
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (n : ℕ) :
    ν.blockMutualInformation n ≤ finiteLawEntropy (ν.snd n) := by
  have hcond := finiteConditionalEntropy_nonneg
    (ν.pairLaw n) (pairLaw_nonneg ν n)
  unfold finiteConditionalEntropy at hcond
  rw [pairLaw_fst] at hcond
  unfold BlockFamily.blockMutualInformation finiteMutualInformation
  rw [pairLaw_fst, pairLaw_snd]
  linarith

private theorem append_pairWord
    {A B : Type*} {m n : ℕ}
    (u : Fin m → A) (u' : Fin n → A)
    (v : Fin m → B) (v' : Fin n → B) :
    (fun i => (Fin.append u u' i, Fin.append v v' i)) =
      Fin.append (fun i => (u i, v i)) (fun i => (u' i, v' i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private def conditionalSplitLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    (((Fin m → B) × (Fin n → B)) ×
      ((Fin m → A) × (Fin n → A))) → ℝ :=
  fun z => reversePairLaw ν (m + n)
    (Fin.append z.1.1 z.1.2, Fin.append z.2.1 z.2.2)

private theorem conditionalSplitLaw_nonneg
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ)
    (z : ((Fin m → B) × (Fin n → B)) ×
      ((Fin m → A) × (Fin n → A))) :
    0 ≤ conditionalSplitLaw ν m n z := by
  exact ν.nonneg (m + n)
    (fun i => (Fin.append z.2.1 z.2.2 i, Fin.append z.1.1 z.1.2 i))

private theorem conditionalSplitLaw_entropy
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    finiteConditionalEntropy (conditionalSplitLaw ν m n) =
      blockConditionalEntropy ν (m + n) := by
  unfold conditionalSplitLaw blockConditionalEntropy
  exact finiteConditionalEntropy_equiv
    (Fin.appendEquiv (α := B) m n)
    (Fin.appendEquiv (α := A) m n)
    (reversePairLaw ν (m + n))

private theorem coupledLeftMarginal_conditionalSplitLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    coupledLeftMarginal (conditionalSplitLaw ν m n) = reversePairLaw ν m := by
  classical
  funext yx
  rcases yx with ⟨y, x⟩
  change (∑ y' : Fin n → B, ∑ x' : Fin n → A,
      ν.law (m + n)
        (fun i => (Fin.append x x' i, Fin.append y y' i))) =
    ν.law m (fun i => (x i, y i))
  simp_rw [append_pairWord]
  calc
    (∑ y' : Fin n → B, ∑ x' : Fin n → A,
        ν.law (m + n)
          (Fin.append (fun i => (x i, y i)) (fun i => (x' i, y' i)))) =
        ∑ z : (Fin n → B) × (Fin n → A),
          ν.law (m + n)
            (Fin.append (fun i => (x i, y i)) (fun i => (z.2 i, z.1 i))) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ w : Fin n → A × B,
          ν.law (m + n) (Fin.append (fun i => (x i, y i)) w) := by
      change (∑ z : (Fin n → B) × (Fin n → A),
          ν.law (m + n)
            (Fin.append (fun i => (x i, y i))
              ((reversePairWordEquiv (A := A) (B := B) n) z))) =
        ∑ w : Fin n → A × B,
          ν.law (m + n) (Fin.append (fun i => (x i, y i)) w)
      exact (reversePairWordEquiv (A := A) (B := B) n).sum_comp
        (fun w => ν.law (m + n) (Fin.append (fun i => (x i, y i)) w))
    _ = ν.law m (fun i => (x i, y i)) := by
      change (∑ w : Fin n → A × B,
        splitBlockLaw ν m n ((fun i => (x i, y i)), w)) =
          ν.law m (fun i => (x i, y i))
      exact sum_suffix_splitBlockLaw ν m n (fun i => (x i, y i))

private theorem coupledRightMarginal_conditionalSplitLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    coupledRightMarginal (conditionalSplitLaw ν m n) = reversePairLaw ν n := by
  classical
  funext yx
  rcases yx with ⟨y, x⟩
  change (∑ y' : Fin m → B, ∑ x' : Fin m → A,
      ν.law (m + n)
        (fun i => (Fin.append x' x i, Fin.append y' y i))) =
    ν.law n (fun i => (x i, y i))
  simp_rw [append_pairWord]
  calc
    (∑ y' : Fin m → B, ∑ x' : Fin m → A,
        ν.law (m + n)
          (Fin.append (fun i => (x' i, y' i)) (fun i => (x i, y i)))) =
        ∑ z : (Fin m → B) × (Fin m → A),
          ν.law (m + n)
            (Fin.append (fun i => (z.2 i, z.1 i)) (fun i => (x i, y i))) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ w : Fin m → A × B,
          ν.law (m + n) (Fin.append w (fun i => (x i, y i))) := by
      change (∑ z : (Fin m → B) × (Fin m → A),
          ν.law (m + n)
            (Fin.append ((reversePairWordEquiv (A := A) (B := B) m) z)
              (fun i => (x i, y i)))) =
        ∑ w : Fin m → A × B,
          ν.law (m + n) (Fin.append w (fun i => (x i, y i)))
      exact (reversePairWordEquiv (A := A) (B := B) m).sum_comp
        (fun w => ν.law (m + n) (Fin.append w (fun i => (x i, y i))))
    _ = ν.law n (fun i => (x i, y i)) := by
      change (∑ w : Fin m → A × B,
        splitBlockLaw ν m n (w, (fun i => (x i, y i)))) =
          ν.law n (fun i => (x i, y i))
      exact sum_prefix_splitBlockLaw ν m n (fun i => (x i, y i))

private theorem blockConditionalEntropy_subadditive
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (m n : ℕ) :
    blockConditionalEntropy ν (m + n) ≤
      blockConditionalEntropy ν m + blockConditionalEntropy ν n := by
  have h := finiteConditionalEntropy_pair_le
    (conditionalSplitLaw ν m n)
    (conditionalSplitLaw_nonneg ν m n)
  rw [conditionalSplitLaw_entropy,
    coupledLeftMarginal_conditionalSplitLaw,
    coupledRightMarginal_conditionalSplitLaw] at h
  exact h

private def iidWordLaw {A : Type*} [Fintype A]
    (q : A → ℝ) (n : ℕ) : (Fin n → A) → ℝ :=
  fun w => ∏ i, q (w i)

private theorem iidWordLaw_nonneg {A : Type*} [Fintype A]
    (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (n : ℕ) (w : Fin n → A) :
    0 ≤ iidWordLaw q n w := by
  unfold iidWordLaw
  exact Finset.prod_nonneg fun i _ => hq0 (w i)

private theorem iidWordLaw_sum {A : Type*} [Fintype A]
    (q : A → ℝ) (hq1 : ∑ a, q a = 1) :
    ∀ n : ℕ, ∑ w, iidWordLaw q n w = 1 := by
  classical
  intro n
  induction n with
  | zero =>
      simp [iidWordLaw]
  | succ n ih =>
      calc
        (∑ w : Fin (n + 1) → A, iidWordLaw q (n + 1) w) =
            ∑ aw : A × (Fin n → A),
              iidWordLaw q (n + 1)
                ((Fin.consEquiv (fun _ : Fin (n + 1) => A)) aw) := by
          exact ((Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp
            (iidWordLaw q (n + 1))).symm
        _ = ∑ aw : A × (Fin n → A),
              q aw.1 * iidWordLaw q n aw.2 := by
          apply Finset.sum_congr rfl
          intro aw _
          rcases aw with ⟨a, w⟩
          change (∏ i : Fin (n + 1),
              q ((Fin.cons a w : Fin (n + 1) → A) i)) =
            q a * ∏ i : Fin n, q (w i)
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
        _ = ∑ a : A, ∑ w : Fin n → A,
              q a * iidWordLaw q n w := by
          rw [Fintype.sum_prod_type]
        _ = ∑ a : A, q a * (∑ w : Fin n → A, iidWordLaw q n w) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
        _ = 1 := by
          rw [ih]
          simpa only [mul_one] using hq1

private theorem iidWordLaw_append {A : Type*} [Fintype A]
    (q : A → ℝ) (m n : ℕ) (u : Fin m → A) (v : Fin n → A) :
    iidWordLaw q (m + n) (Fin.append u v) =
      iidWordLaw q m u * iidWordLaw q n v := by
  unfold iidWordLaw
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem iidWordLaw_entropy_add {A : Type*} [Fintype A]
    (q : A → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (m n : ℕ) :
    finiteLawEntropy (iidWordLaw q (m + n)) =
      finiteLawEntropy (iidWordLaw q m) +
      finiteLawEntropy (iidWordLaw q n) := by
  calc
    finiteLawEntropy (iidWordLaw q (m + n)) =
        finiteLawEntropy (fun uv : (Fin m → A) × (Fin n → A) =>
          iidWordLaw q (m + n) ((Fin.appendEquiv (α := A) m n) uv)) := by
      exact (finiteLawEntropy_equiv
        (Fin.appendEquiv (α := A) m n) (iidWordLaw q (m + n))).symm
    _ = finiteLawEntropy (fun uv : (Fin m → A) × (Fin n → A) =>
          iidWordLaw q m uv.1 * iidWordLaw q n uv.2) := by
      apply congrArg finiteLawEntropy
      funext uv
      change iidWordLaw q (m + n) (Fin.append uv.1 uv.2) =
        iidWordLaw q m uv.1 * iidWordLaw q n uv.2
      exact iidWordLaw_append q m n uv.1 uv.2
    _ = finiteLawEntropy (iidWordLaw q m) +
        finiteLawEntropy (iidWordLaw q n) := by
      exact finiteLawEntropy_prod
        (iidWordLaw q m) (iidWordLaw q n)
        (iidWordLaw_nonneg q hq0 m)
        (iidWordLaw_sum q hq1 m)
        (iidWordLaw_nonneg q hq0 n)
        (iidWordLaw_sum q hq1 n)

private theorem blockMutualInformation_superadditive
    {A B : Type*} [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (q : A → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (hfst : ∀ k : ℕ, ν.fst k = iidWordLaw q k)
    (m n : ℕ) :
    ν.blockMutualInformation m + ν.blockMutualInformation n ≤
      ν.blockMutualInformation (m + n) := by
  have hcond := blockConditionalEntropy_subadditive ν m n
  have hent :
      finiteLawEntropy (ν.fst (m + n)) =
        finiteLawEntropy (ν.fst m) + finiteLawEntropy (ν.fst n) := by
    rw [hfst (m + n), hfst m, hfst n]
    exact iidWordLaw_entropy_add q hq0 hq1 m n
  rw [blockMutualInformation_eq_entropy_sub_conditional ν m,
    blockMutualInformation_eq_entropy_sub_conditional ν n,
    blockMutualInformation_eq_entropy_sub_conditional ν (m + n)]
  linarith

/-- Replication inequality for the finite law at length `M*r`: independent `X`-blocks
force `M` copies of the length-`r` mutual information below the entropy of the whole
`Y`-block. This is Kamae 1973, Lemma 3.2 (p. 139). -/
theorem finiteLaw_replication_inequality
    {b : ℕ} {C : Type*} [Fintype C]
    (P : LetterDistribution b) (ν : BlockFamily (Fin b × C))
    (hfst : ∀ n : ℕ, ν.fst n =
      fun w : Fin n → Fin b => ∏ i : Fin n, P.prob (w i))
    (M r : ℕ) :
    (M : ℝ) * ν.blockMutualInformation r ≤
      finiteLawEntropy (ν.snd (M * r)) := by
  have hfst' : ∀ n : ℕ, ν.fst n = iidWordLaw P.prob n := by
    intro n
    unfold iidWordLaw
    exact hfst n
  have hrep : ∀ M : ℕ,
      (M : ℝ) * ν.blockMutualInformation r ≤
        ν.blockMutualInformation (M * r) := by
    intro M
    induction M with
    | zero =>
        simpa only [Nat.cast_zero, zero_mul, Nat.zero_mul] using
          blockMutualInformation_nonneg ν 0
    | succ M ih =>
        have hadd := blockMutualInformation_superadditive
          ν P.prob P.nonneg P.sum_eq_one hfst' (M * r) r
        calc
          ((M + 1 : ℕ) : ℝ) * ν.blockMutualInformation r =
              (M : ℝ) * ν.blockMutualInformation r +
                ν.blockMutualInformation r := by
            rw [Nat.cast_succ]
            ring
          _ ≤ ν.blockMutualInformation (M * r) +
                ν.blockMutualInformation r :=
              add_le_add ih (le_refl _)
          _ ≤ ν.blockMutualInformation ((M + 1) * r) := by
            rw [Nat.add_mul, one_mul]
            exact hadd
  exact (hrep M).trans (blockMutualInformation_le_sndEntropy ν (M * r))

private theorem blockMutualInformation_eq_zero_of_zeroEntropy
    {b : ℕ} {C : Type*} [Fintype C]
    (P : LetterDistribution b) (μ : BlockFamily C)
    (ν : BlockFamily (Fin b × C))
    (hfst : ∀ n : ℕ, ν.fst n =
      fun w : Fin n → Fin b => ∏ i : Fin n, P.prob (w i))
    (hsnd : ∀ n : ℕ, ν.snd n = μ.law n)
    (hzero : μ.entropyRate = 0)
    (r : ℕ) (hr : 1 ≤ r) :
    ν.blockMutualInformation r = 0 := by
  have hlimit := Agafonov.tendsto_div_of_subadditive
    (fun n => μ.blockEntropy n)
    (fun n => finiteLawEntropy_nonneg
      (μ.law n) (μ.nonneg n) (μ.normalized n))
    (blockEntropy_subadditive μ)
  change Tendsto
    (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ))
    atTop (𝓝 μ.entropyRate) at hlimit
  have hlimitZero : Tendsto
      (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    rw [hzero] at hlimit
    exact hlimit
  have hrposNat : 0 < r := Nat.zero_lt_one.trans_le hr
  have hindexSucc (k : ℕ) :
      (k * r + (r - 1)) + 1 = (k + 1) * r := by
    calc
      (k * r + (r - 1)) + 1 = k * r + ((r - 1) + 1) :=
        Nat.add_assoc _ _ _
      _ = k * r + r := by rw [Nat.sub_add_cancel hr]
      _ = (k + 1) * r := by rw [Nat.add_mul, one_mul]
  have hindex : Tendsto (fun k : ℕ => k * r + (r - 1)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkr : k ≤ k * r := by
      have hmul := Nat.mul_le_mul_left k hr
      simpa only [Nat.mul_one] using hmul
    exact hk.trans (hkr.trans (Nat.le_add_right _ _))
  have hsubsequenceRaw := hlimitZero.comp hindex
  have hsubsequence : Tendsto
      (fun k : ℕ =>
        μ.blockEntropy ((k + 1) * r) / (((k + 1) * r : ℕ) : ℝ))
      atTop (𝓝 0) := by
    apply (tendsto_congr' ?_).mp hsubsequenceRaw
    filter_upwards with k
    simp only [Function.comp_apply]
    rw [hindexSucc k]
  have hscaled : Tendsto
      (fun k : ℕ => (r : ℝ) *
        (μ.blockEntropy ((k + 1) * r) / (((k + 1) * r : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hsubsequence)
  let c : ℝ := ν.blockMutualInformation r
  have hbound : ∀ k : ℕ,
      c ≤ (r : ℝ) *
        (μ.blockEntropy ((k + 1) * r) / (((k + 1) * r : ℕ) : ℝ)) := by
    intro k
    have hrep := finiteLaw_replication_inequality P ν hfst (k + 1) r
    rw [hsnd ((k + 1) * r)] at hrep
    change ((k + 1 : ℕ) : ℝ) * c ≤
      μ.blockEntropy ((k + 1) * r) at hrep
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos k)
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrposNat
    have hcdiv : c ≤ μ.blockEntropy ((k + 1) * r) /
        ((k + 1 : ℕ) : ℝ) := by
      apply (le_div_iff₀ hkpos).2
      simpa only [mul_comm] using hrep
    calc
      c ≤ μ.blockEntropy ((k + 1) * r) / ((k + 1 : ℕ) : ℝ) := hcdiv
      _ = (r : ℝ) *
          (μ.blockEntropy ((k + 1) * r) /
            (((k + 1) * r : ℕ) : ℝ)) := by
        rw [Nat.cast_mul]
        field_simp [ne_of_gt hkpos, ne_of_gt hrpos]
  have hcle : c ≤ 0 :=
    ge_of_tendsto hscaled (Eventually.of_forall hbound)
  have hcge : 0 ≤ c := blockMutualInformation_nonneg ν r
  exact le_antisymm hcle hcge

private theorem zero_length_product
    {b : ℕ} {C : Type*} [Fintype C]
    (P : LetterDistribution b) (μ : BlockFamily C)
    (ν : BlockFamily (Fin b × C)) :
    ν.law 0 = BlockFamily.prod P μ 0 := by
  funext w
  have hν := ν.normalized 0
  rw [Fintype.sum_unique] at hν
  have hμ := μ.normalized 0
  rw [Fintype.sum_unique] at hμ
  have hw : w = default := Subsingleton.elim _ _
  subst w
  unfold BlockFamily.prod
  rw [hν, Fin.prod_univ_zero, one_mul]
  have hfun :
      (fun i : Fin 0 => ((default : Fin 0 → Fin b × C) i).2) =
        (default : Fin 0 → C) := Subsingleton.elim _ _
  rw [hfun, hμ]

/-- A Bernoulli block process is disjoint from every zero-entropy stationary block
family. The finite replication argument is Kamae 1973, Lemma 3.2 (p. 139). -/
theorem zeroEntropy_disjoint : ZeroEntropyDisjointStatement := by
  intro b C instC P μ ν hfst hsnd hzero n
  cases n with
  | zero =>
      exact zero_length_product P μ ν
  | succ r =>
      have hn : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      have hmi : ν.blockMutualInformation (r + 1) = 0 :=
        blockMutualInformation_eq_zero_of_zeroEntropy
          P μ ν hfst hsnd hzero (r + 1) hn
      have hprod := (finiteMutualInformation_eq_zero_iff
        (ν.pairLaw (r + 1)) (pairLaw_nonneg ν (r + 1))
          (pairLaw_sum ν (r + 1))).mp hmi
      funext w
      let u : Fin (r + 1) → Fin b := fun i => (w i).1
      let v : Fin (r + 1) → C := fun i => (w i).2
      have huv := hprod u v
      change ν.law (r + 1) (fun i => (u i, v i)) =
        ν.fst (r + 1) u * ν.snd (r + 1) v at huv
      have huw : (fun i => (u i, v i)) = w := by
        funext i
        exact Prod.eta (w i)
      rw [huw, congrFun (hfst (r + 1)) u, congrFun (hsnd (r + 1)) v] at huv
      simpa [BlockFamily.prod, u, v] using huv

#print axioms blockFamily_split_marginals
#print axioms blockEntropy_subadditive
#print axioms finiteLaw_replication_inequality
#print axioms zeroEntropy_disjoint

end
end Agafonov.Kamae1973
