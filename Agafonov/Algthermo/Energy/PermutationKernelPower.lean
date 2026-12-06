module
public import Agafonov.Algthermo.Energy.PermutationKernel
public import Agafonov.Algthermo.Energy.WeightedTupleExpectation
public import Mathlib.Data.Finset.Max
@[expose] public section

/-!
# Positive powers of a discrete mixture of permutations

The return-orbit chain in §4 of *Partition functions of finite-state
energies and loss of normality* has a positive transition power when
every ordered pair is linked by a supported word and an identity step
has positive mass. Independence identifies the tuple kernel with
ordinary kernel iteration.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators Classical

variable {I Ω : Type*} {ℓ : Ω → ℝ}

/-- Composition of a word of permutations, in reading order. -/
def permutationWordAction (σ : Ω → Equiv.Perm I) : List Ω → Equiv.Perm I
  | [] => Equiv.refl _
  | x :: W => (σ x).trans (permutationWordAction σ W)

/-- Reading an appended word applies the two corresponding actions in order. -/
theorem permutationWordAction_append_apply (σ : Ω → Equiv.Perm I) (U V : List Ω)
    (i : I) :
    permutationWordAction σ (U ++ V) i =
      permutationWordAction σ V (permutationWordAction σ U i) := by
  induction U generalizing i with
  | nil => rfl
  | cons x U ih => exact ih (σ x i)

private theorem permutationWordAction_replicate_apply (σ : Ω → Equiv.Perm I) {x : Ω}
    (hx : σ x = Equiv.refl I) (n : ℕ) (i : I) :
    permutationWordAction σ (List.replicate n x) i = i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change permutationWordAction σ (List.replicate n x) (σ x i) = i
    rw [hx]
    exact ih i

/-- The transition kernel of the action of an iid tuple. -/
noncomputable def permutationIIDKernel (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (σ : Ω → Equiv.Perm I) (n : ℕ) (i j : I) : ℝ :=
  permutationKernel (plantingIIDTupleLaw p hℓ n).mass
    (fun x => permutationWordAction σ (List.ofFn x)) i j

private theorem exists_ofFn_eq_of_length (W : List Ω) (n : ℕ) (h : W.length = n) :
    ∃ x : Fin n → Ω, List.ofFn x = W := by
  subst n
  exact ⟨W.get, List.ofFn_get W⟩

/-- Reachability by supported words and an identity step give a common
positive tuple length, at which every transition is positive. -/
theorem exists_permutationIIDKernel_pos [Fintype I]
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (σ : Ω → Equiv.Perm I)
    (x₀ : Ω) (h₀ : 0 < p.mass x₀) (hσ₀ : σ x₀ = Equiv.refl I)
    (hreach : ∀ i j : I, ∃ W : List Ω,
      (∀ x ∈ W, 0 < p.mass x) ∧ permutationWordAction σ W i = j) :
    ∃ n : ℕ, 0 < n ∧ ∀ i j, 0 < permutationIIDKernel p hℓ σ n i j := by
  classical
  choose W hW hact using hreach
  let n := (∑ ij : I × I, (W ij.1 ij.2).length) + 1
  refine ⟨n, Nat.succ_pos _, ?_⟩
  intro i j
  have hle : (W i j).length ≤ n := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (I × I)))
      (f := fun ij => (W ij.1 ij.2).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (i, j))
    exact h.trans (Nat.le_succ _)
  let V := W i j ++ List.replicate (n - (W i j).length) x₀
  have hV : V.length = n := by
    simp only [V, List.length_append, List.length_replicate, Nat.add_sub_of_le hle]
  have hVpos (x : Ω) (hx : x ∈ V) : 0 < p.mass x := by
    rcases List.mem_append.mp hx with hx | hx
    · exact hW i j x hx
    · exact (List.eq_of_mem_replicate hx).symm ▸ h₀
  have hVact : permutationWordAction σ V i = j := by
    change permutationWordAction σ
      (W i j ++ List.replicate (n - (W i j).length) x₀) i = j
    rw [permutationWordAction_append_apply, hact i j]
    exact permutationWordAction_replicate_apply σ hσ₀ _ _
  obtain ⟨x, hx⟩ := exists_ofFn_eq_of_length V n hV
  let P := plantingIIDTupleLaw p hℓ n
  have hxpos : 0 < P.mass x := by
    change 0 < ∏ k, p.mass (x k)
    apply Finset.prod_pos
    intro k _
    apply hVpos
    rw [← hx]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  exact permutationKernel_pos_of_action P.mass P.nonneg P.total.summable
    (fun x => permutationWordAction σ (List.ofFn x)) x hxpos (hx.symm ▸ hVact)

/-- On a finite nonempty state space, the positive tuple kernel has a
uniform strictly positive lower bound. -/
theorem exists_permutationIIDKernel_uniformFloor [Fintype I] [Nonempty I]
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (σ : Ω → Equiv.Perm I)
    (x₀ : Ω) (h₀ : 0 < p.mass x₀) (hσ₀ : σ x₀ = Equiv.refl I)
    (hreach : ∀ i j : I, ∃ W : List Ω,
      (∀ x ∈ W, 0 < p.mass x) ∧ permutationWordAction σ W i = j) :
    ∃ n : ℕ, 0 < n ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ i j, δ ≤ permutationIIDKernel p hℓ σ n i j := by
  classical
  obtain ⟨n, hn, hpos⟩ := exists_permutationIIDKernel_pos p hℓ σ x₀ h₀ hσ₀ hreach
  let f (ij : I × I) := permutationIIDKernel p hℓ σ n ij.1 ij.2
  obtain ⟨ij, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨n, hn, f ij, hpos ij.1 ij.2, fun i j => hmin (i, j) (Finset.mem_univ _)⟩

/-- The iid tuple kernel has row and column sums one. -/
theorem permutationIIDKernel_stochastic [Fintype I]
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (σ : Ω → Equiv.Perm I) (n : ℕ) :
    (∀ i, ∑ j, permutationIIDKernel p hℓ σ n i j = 1) ∧
      ∀ j, ∑ i, permutationIIDKernel p hℓ σ n i j = 1 := by
  let P := plantingIIDTupleLaw p hℓ n
  exact ⟨permutationKernel_row_sum P.mass P.nonneg P.total _,
    permutationKernel_column_sum P.mass P.nonneg P.total _⟩

/-- Applying the permutation mixture averages the observable evaluated at
the image of the initial state. -/
theorem channelKernelApply_permutationKernel [Fintype I]
    (p : PlantingLaw Ω ℓ) (σ : Ω → Equiv.Perm I) (f : I → ℝ) (i : I) :
    channelKernelApply (permutationKernel p.mass σ) f i =
      ∑' x, p.mass x * f (σ x i) := by
  classical
  have hs (j : I) : Summable (fun x => if σ x i = j then p.mass x else 0) :=
    p.total.summable.of_nonneg_of_le (fun x => by
      split_ifs <;> first | exact p.nonneg x | exact le_rfl) (fun x => by
      split_ifs <;> first | exact p.nonneg x | exact le_rfl)
  unfold channelKernelApply permutationKernel
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun j _ => (hs j).mul_right (f j))]
  apply tsum_congr
  intro x
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem channelKernelIterate_eq_weightedExpect [Fintype I]
    (p : PlantingLaw Ω ℓ) (σ : Ω → Equiv.Perm I) (f : I → ℝ) (n : ℕ) (i : I) :
    channelKernelIterate (permutationKernel p.mass σ) n f i =
      plantingWeightedExpect (List.replicate n p) (fun W => f (permutationWordAction σ W i)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change channelKernelApply (permutationKernel p.mass σ)
      (channelKernelIterate (permutationKernel p.mass σ) n f) i = _
    rw [channelKernelApply_permutationKernel, List.replicate_succ, plantingWeightedExpect]
    apply tsum_congr
    intro x
    rw [ih (σ x i)]; rfl

/-- The iid tuple kernel acts exactly as the corresponding power of the
one-step mixture on every observable. -/
theorem channelKernelIterate_eq_permutationIIDKernel [Fintype I]
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (σ : Ω → Equiv.Perm I)
    (f : I → ℝ) (n : ℕ) (i : I) :
    channelKernelIterate (permutationKernel p.mass σ) n f i =
      channelKernelApply (permutationIIDKernel p hℓ σ n) f i := by
  let F (W : List Ω) := f (permutationWordAction σ W i)
  have hF : PlantingLengthBound ℓ F := by
    refine ⟨∑ j, |f j|, 0, fun W => ?_⟩
    simp only [zero_mul, add_zero]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (f j))
      (Finset.mem_univ (permutationWordAction σ W i))
  change _ = channelKernelApply (permutationKernel (plantingIIDTupleLaw p hℓ n).mass
    (fun x => permutationWordAction σ (List.ofFn x))) f i
  rw [channelKernelApply_permutationKernel, channelKernelIterate_eq_weightedExpect p σ f n i]
  exact (plantingWeightedExpect_iid_hasSum p n F hF).2.tsum_eq.symm

end Agafonov.Algthermo.Energy
