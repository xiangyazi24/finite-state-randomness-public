import Agafonov.Kamae1973.FiniteEntropy
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bundled marginals of a joining

For a consistent shift-invariant block family on pairs, the first and second
coordinate marginals are again consistent shift-invariant block families. They
are the marginals `ν_B` and `ν_C` of a joining in Kamae (1973), Theorem 2,
p. 129.
-/

namespace Agafonov
namespace Kamae1973

open scoped BigOperators

private def pairWordEquiv {A C : Type*} (n : ℕ) :
    ((Fin n → A) × (Fin n → C)) ≃ (Fin n → A × C) where
  toFun uv i := (uv.1 i, uv.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv uv := by
    rcases uv with ⟨u, v⟩
    rfl
  right_inv w := by
    funext i
    rfl

private def snocWordEquiv {C : Type*} (n : ℕ) :
    (Fin n → C) × C ≃ (Fin (n + 1) → C) where
  toFun z := Fin.snoc z.1 z.2
  invFun w := (fun i => w i.castSucc, w (Fin.last n))
  left_inv z := by
    rcases z with ⟨w, c⟩
    apply Prod.ext
    · funext i
      simp
    · simp
  right_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

@[simp] private theorem snocWordEquiv_apply {C : Type*} (n : ℕ)
    (w : Fin n → C) (c : C) :
    snocWordEquiv n (w, c) = Fin.snoc w c := by
  rfl

private def consWordEquiv {C : Type*} (n : ℕ) :
    C × (Fin n → C) ≃ (Fin (n + 1) → C) where
  toFun z := Fin.cons z.1 z.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv z := by
    rcases z with ⟨c, w⟩
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

@[simp] private theorem consWordEquiv_apply {C : Type*} (n : ℕ)
    (c : C) (w : Fin n → C) :
    consWordEquiv n (c, w) = Fin.cons c w := by
  rfl

private def mapWordEquiv {A B : Type*} (e : A ≃ B) (n : ℕ) :
    (Fin n → A) ≃ (Fin n → B) where
  toFun w i := e (w i)
  invFun w i := e.symm (w i)
  left_inv w := by
    funext i
    simp
  right_inv w := by
    funext i
    simp

private theorem mapWord_snoc {A B : Type*} (e : A ≃ B) {n : ℕ}
    (w : Fin n → B) (b : B) :
    (fun i => e.symm (Fin.snoc (α := fun _ => _) w b i)) =
      Fin.snoc (fun i => e.symm (w i)) (e.symm b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem mapWord_cons {A B : Type*} (e : A ≃ B) {n : ℕ}
    (b : B) (w : Fin n → B) :
    (fun i => e.symm (Fin.cons (α := fun _ => _) b w i)) =
      Fin.cons (e.symm b) (fun i => e.symm (w i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

private def mapBlockFamily {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (ν : BlockFamily A) : BlockFamily B where
  law n w := ν.law n (fun i => e.symm (w i))
  nonneg n w := ν.nonneg n (fun i => e.symm (w i))
  normalized n := by
    classical
    calc
      (∑ w : Fin n → B, ν.law n (fun i => e.symm (w i))) =
          ∑ w : Fin n → B, ν.law n ((mapWordEquiv e n).symm w) := by
            rfl
      _ = ∑ w : Fin n → A, ν.law n w :=
        Equiv.sum_comp (mapWordEquiv e n).symm (ν.law n)
      _ = 1 := ν.normalized n
  prefix_consistent n w := by
    classical
    change
      (∑ b : B, ν.law (n + 1)
        (fun i => e.symm (Fin.snoc (α := fun _ => _) w b i))) =
        ν.law n (fun i => e.symm (w i))
    calc
      (∑ b : B, ν.law (n + 1)
          (fun i => e.symm (Fin.snoc (α := fun _ => _) w b i))) =
          ∑ b : B, ν.law (n + 1)
            (Fin.snoc (fun i => e.symm (w i)) (e.symm b)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [mapWord_snoc]
      _ = ∑ a : A, ν.law (n + 1)
            (Fin.snoc (fun i => e.symm (w i)) a) := by
        exact Equiv.sum_comp e.symm
          (fun a : A => ν.law (n + 1) (Fin.snoc (fun i => e.symm (w i)) a))
      _ = ν.law n (fun i => e.symm (w i)) :=
        ν.prefix_consistent n (fun i => e.symm (w i))
  shift_invariant n w := by
    classical
    change
      (∑ b : B, ν.law (n + 1)
        (fun i => e.symm (Fin.cons (α := fun _ => _) b w i))) =
        ν.law n (fun i => e.symm (w i))
    calc
      (∑ b : B, ν.law (n + 1)
          (fun i => e.symm (Fin.cons (α := fun _ => _) b w i))) =
          ∑ b : B, ν.law (n + 1)
            (Fin.cons (e.symm b) (fun i => e.symm (w i))) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [mapWord_cons]
      _ = ∑ a : A, ν.law (n + 1)
            (Fin.cons (α := fun _ => _) a (fun i => e.symm (w i))) := by
        exact Equiv.sum_comp e.symm
          (fun a : A => ν.law (n + 1) (Fin.cons a (fun i => e.symm (w i))))
      _ = ν.law n (fun i => e.symm (w i)) :=
        ν.shift_invariant n (fun i => e.symm (w i))

private def swapBlockFamily {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) : BlockFamily (C × A) :=
  mapBlockFamily (Equiv.prodComm A C) ν

private theorem swapBlockFamily_fst {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (v : Fin n → C) :
    (swapBlockFamily ν).fst n v = ν.snd n v := by
  change
    (∑ u : Fin n → A, ν.law n
      (fun i => (Equiv.prodComm A C).symm (v i, u i))) =
      ∑ u : Fin n → A, ν.law n (fun i => (u i, v i))
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (ν.law n)
  funext i
  rfl

/-- The first marginal of a joining is pointwise nonnegative
(Kamae 1973, Theorem 2, p. 129). -/
theorem firstMarginal_nonneg
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (u : Fin n → A) :
    0 ≤ ν.fst n u := by
  change
    0 ≤ finiteFstMarginal
      (fun uv : (Fin n → A) × (Fin n → C) =>
        ν.law n (fun i => (uv.1 i, uv.2 i))) u
  apply finiteFstMarginal_nonneg
  intro uv
  exact ν.nonneg n (fun i => (uv.1 i, uv.2 i))

/-- The first marginal of a normalized joining is normalized
(Kamae 1973, Theorem 2, p. 129). -/
theorem firstMarginal_normalized
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) :
    (∑ u : Fin n → A, ν.fst n u) = 1 := by
  classical
  let p : ((Fin n → A) × (Fin n → C)) → ℝ :=
    fun uv => ν.law n (pairWordEquiv n uv)
  have hp : (∑ uv, p uv) = 1 := by
    calc
      (∑ uv, p uv) =
          ∑ w : Fin n → A × C, ν.law n w := by
        dsimp [p]
        exact Equiv.sum_comp (pairWordEquiv n) (ν.law n)
      _ = 1 := ν.normalized n
  change
    (∑ u : Fin n → A, finiteFstMarginal p u) = 1
  exact finiteFstMarginal_sum p hp

/-- Summing the first marginal over a final letter gives the shorter first marginal
(Kamae 1973, Theorem 2, p. 129). -/
theorem firstMarginal_prefix_consistent
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (u : Fin n → A) :
    (∑ a : A, ν.fst (n + 1) (Fin.snoc u a)) = ν.fst n u := by
  classical
  change
    (∑ a : A, ∑ v : Fin (n + 1) → C,
      ν.law (n + 1) (fun i => (Fin.snoc (α := fun _ => _) u a i, v i))) =
      ∑ v : Fin n → C, ν.law n (fun i => (u i, v i))
  calc
    (∑ a : A, ∑ v : Fin (n + 1) → C,
        ν.law (n + 1) (fun i => (Fin.snoc (α := fun _ => _) u a i, v i))) =
        ∑ a : A, ∑ z : (Fin n → C) × C,
          ν.law (n + 1)
            (fun i => (Fin.snoc (α := fun _ => _) u a i, snocWordEquiv n z i)) := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      exact Equiv.sum_comp (snocWordEquiv n)
        (fun v : Fin (n + 1) → C =>
          ν.law (n + 1) (fun i => (Fin.snoc (α := fun _ => _) u a i, v i)))
    _ = ∑ a : A, ∑ v : Fin n → C, ∑ c : C,
          ν.law (n + 1)
            (fun i => (Fin.snoc (α := fun _ => _) u a i, Fin.snoc (α := fun _ => _) v c i)) := by
      simp only [Fintype.sum_prod_type, snocWordEquiv_apply]
    _ = ∑ v : Fin n → C, ∑ a : A, ∑ c : C,
          ν.law (n + 1)
            (fun i => (Fin.snoc (α := fun _ => _) u a i, Fin.snoc (α := fun _ => _) v c i)) := by
      exact Finset.sum_comm
    _ = ∑ v : Fin n → C, ν.law n (fun i => (u i, v i)) := by
      apply Finset.sum_congr rfl
      intro v _
      have hw : ∀ (a : A) (c : C),
          (fun i => (Fin.snoc (α := fun _ => _) u a i, Fin.snoc (α := fun _ => _) v c i)) =
            Fin.snoc (α := fun _ => A × C) (fun i => (u i, v i)) (a, c) := by
        intro a c
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      simp only [hw]
      rw [← Fintype.sum_prod_type']
      exact ν.prefix_consistent n (fun i => (u i, v i))
    _ = ν.fst n u := by
      rfl

/-- Summing the first marginal over an initial letter gives the shorter first marginal
by stationarity (Kamae 1973, Theorem 2, p. 129). -/
theorem firstMarginal_shift_invariant
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (u : Fin n → A) :
    (∑ a : A, ν.fst (n + 1) (Fin.cons a u)) = ν.fst n u := by
  classical
  change
    (∑ a : A, ∑ v : Fin (n + 1) → C,
      ν.law (n + 1) (fun i => (Fin.cons (α := fun _ => _) a u i, v i))) =
      ∑ v : Fin n → C, ν.law n (fun i => (u i, v i))
  calc
    (∑ a : A, ∑ v : Fin (n + 1) → C,
        ν.law (n + 1) (fun i => (Fin.cons (α := fun _ => _) a u i, v i))) =
        ∑ a : A, ∑ z : C × (Fin n → C),
          ν.law (n + 1)
            (fun i => (Fin.cons (α := fun _ => _) a u i, consWordEquiv n z i)) := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      exact Equiv.sum_comp (consWordEquiv n)
        (fun v : Fin (n + 1) → C =>
          ν.law (n + 1) (fun i => (Fin.cons (α := fun _ => _) a u i, v i)))
    _ = ∑ a : A, ∑ c : C, ∑ v : Fin n → C,
          ν.law (n + 1)
            (fun i => (Fin.cons (α := fun _ => _) a u i, Fin.cons (α := fun _ => _) c v i)) := by
      simp only [Fintype.sum_prod_type, consWordEquiv_apply]
    _ = ∑ a : A, ∑ v : Fin n → C, ∑ c : C,
          ν.law (n + 1)
            (fun i => (Fin.cons (α := fun _ => _) a u i, Fin.cons (α := fun _ => _) c v i)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ v : Fin n → C, ∑ a : A, ∑ c : C,
          ν.law (n + 1)
            (fun i => (Fin.cons (α := fun _ => _) a u i, Fin.cons (α := fun _ => _) c v i)) := by
      exact Finset.sum_comm
    _ = ∑ v : Fin n → C, ν.law n (fun i => (u i, v i)) := by
      apply Finset.sum_congr rfl
      intro v _
      have hw : ∀ (a : A) (c : C),
          (fun i => (Fin.cons (α := fun _ => _) a u i, Fin.cons (α := fun _ => _) c v i)) =
            Fin.cons (α := fun _ => A × C) (a, c) (fun i => (u i, v i)) := by
        intro a c
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
      simp only [hw]
      rw [← Fintype.sum_prod_type']
      exact ν.shift_invariant n (fun i => (u i, v i))
    _ = ν.fst n u := by
      rfl

/-- The second marginal of a joining is pointwise nonnegative
(Kamae 1973, Theorem 2, p. 129). -/
theorem secondMarginal_nonneg
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (v : Fin n → C) :
    0 ≤ ν.snd n v := by
  rw [← swapBlockFamily_fst ν n v]
  exact firstMarginal_nonneg (swapBlockFamily ν) n v

/-- The second marginal of a normalized joining is normalized
(Kamae 1973, Theorem 2, p. 129). -/
theorem secondMarginal_normalized
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) :
    (∑ v : Fin n → C, ν.snd n v) = 1 := by
  calc
    (∑ v : Fin n → C, ν.snd n v) =
        ∑ v : Fin n → C, (swapBlockFamily ν).fst n v := by
      apply Finset.sum_congr rfl
      intro v _
      exact (swapBlockFamily_fst ν n v).symm
    _ = 1 := firstMarginal_normalized (swapBlockFamily ν) n

/-- Summing the second marginal over a final letter gives the shorter second marginal
(Kamae 1973, Theorem 2, p. 129). -/
theorem secondMarginal_prefix_consistent
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (v : Fin n → C) :
    (∑ c : C, ν.snd (n + 1) (Fin.snoc v c)) = ν.snd n v := by
  calc
    (∑ c : C, ν.snd (n + 1) (Fin.snoc v c)) =
        ∑ c : C, (swapBlockFamily ν).fst (n + 1) (Fin.snoc v c) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (swapBlockFamily_fst ν (n + 1) (Fin.snoc v c)).symm
    _ = (swapBlockFamily ν).fst n v :=
      firstMarginal_prefix_consistent (swapBlockFamily ν) n v
    _ = ν.snd n v := swapBlockFamily_fst ν n v

/-- Summing the second marginal over an initial letter gives the shorter second marginal
by stationarity (Kamae 1973, Theorem 2, p. 129). -/
theorem secondMarginal_shift_invariant
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (v : Fin n → C) :
    (∑ c : C, ν.snd (n + 1) (Fin.cons c v)) = ν.snd n v := by
  calc
    (∑ c : C, ν.snd (n + 1) (Fin.cons c v)) =
        ∑ c : C, (swapBlockFamily ν).fst (n + 1) (Fin.cons c v) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (swapBlockFamily_fst ν (n + 1) (Fin.cons c v)).symm
    _ = (swapBlockFamily ν).fst n v :=
      firstMarginal_shift_invariant (swapBlockFamily ν) n v
    _ = ν.snd n v := swapBlockFamily_fst ν n v

/-- The first bundled marginal has exactly the first raw joining law
(Kamae 1973, Theorem 2, p. 129). -/
noncomputable def firstMarginal
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) : BlockFamily A :=
  { law := ν.fst
    nonneg := firstMarginal_nonneg ν
    normalized := firstMarginal_normalized ν
    prefix_consistent := firstMarginal_prefix_consistent ν
    shift_invariant := firstMarginal_shift_invariant ν }

/-- The second bundled marginal has exactly the second raw joining law
(Kamae 1973, Theorem 2, p. 129). -/
noncomputable def secondMarginal
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) : BlockFamily C :=
  { law := ν.snd
    nonneg := secondMarginal_nonneg ν
    normalized := secondMarginal_normalized ν
    prefix_consistent := secondMarginal_prefix_consistent ν
    shift_invariant := secondMarginal_shift_invariant ν }

/-- The bundled first marginal preserves the raw first-coordinate block law
(Kamae 1973, Theorem 2, p. 129). -/
theorem firstMarginal_law
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (u : Fin n → A) :
    (firstMarginal ν).law n u = ν.fst n u := by
  rfl

/-- The bundled second marginal preserves the raw second-coordinate block law
(Kamae 1973, Theorem 2, p. 129). -/
theorem secondMarginal_law
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (n : ℕ) (v : Fin n → C) :
    (secondMarginal ν).law n v = ν.snd n v := by
  rfl

#print axioms Agafonov.Kamae1973.firstMarginal_nonneg
#print axioms Agafonov.Kamae1973.firstMarginal_normalized
#print axioms Agafonov.Kamae1973.firstMarginal_prefix_consistent
#print axioms Agafonov.Kamae1973.firstMarginal_shift_invariant
#print axioms Agafonov.Kamae1973.secondMarginal_nonneg
#print axioms Agafonov.Kamae1973.secondMarginal_normalized
#print axioms Agafonov.Kamae1973.secondMarginal_prefix_consistent
#print axioms Agafonov.Kamae1973.secondMarginal_shift_invariant
#print axioms Agafonov.Kamae1973.firstMarginal_law
#print axioms Agafonov.Kamae1973.secondMarginal_law

end Kamae1973
end Agafonov
