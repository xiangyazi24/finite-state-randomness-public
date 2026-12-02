import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular affine fibers for multi-head finite-state dimension

Theorem 5.1 of Huang, Li, Lutz, and Lutz,
*Multi-Head Finite-State Dimension*, arXiv:2509.22912v2.
The finite conditional-counting step of the replacement proof is
in docs/multihead/D-signed-hierarchy-5.1.md, Sections 3 and 4.

No probability measure, infinite sequence, or complexity theory is used.
Every inequality is a finite sum of nonnegative real weights.
-/

namespace Agafonov.MultiheadAffineFiber

open scoped BigOperators

/-- A triangular Boolean fiber with a designated distinct output row
for each input bit. The correction at row i depends only on earlier bits. -/
structure TriangularBlock (M L : ℕ) where
  output : (Fin M → Bool) → (Fin L → Bool)
  row : Fin M → Fin L
  row_injective : Function.Injective row
  lower : Fin M → (Fin M → Bool) → Bool
  lower_prefix : ∀ (i : Fin M) (x y : Fin M → Bool),
    (∀ k : Fin M, k < i → x k = y k) → lower i x = lower i y
  output_row : ∀ (x : Fin M → Bool) (i : Fin M),
    output x (row i) = Bool.xor (x i) (lower i x)

namespace TriangularBlock

variable {M L : ℕ}

/-- Recover the input bits in increasing order, starting from the
first potential disagreement. Thus a triangular fiber is injective. -/
theorem injective (B : TriangularBlock M L) :
    Function.Injective B.output := by
  intro x y hxy
  have hprefix : ∀ n : ℕ, ∀ i : Fin M, i.val < n → x i = y i := by
    intro n
    induction n with
    | zero =>
        intro i hi
        omega
    | succ n ih =>
        intro i hi
        by_cases hlt : i.val < n
        · exact ih i hlt
        · have hc : B.lower i x = B.lower i y := by
            apply B.lower_prefix i x y
            intro k hk
            exact ih k (by omega)
          have heq := congrArg (fun z : Fin L → Bool => z (B.row i)) hxy
          rw [B.output_row x i, B.output_row y i, hc] at heq
          cases hx : x i <;> cases hy : y i <;>
            cases hb : B.lower i y <;> simp_all [Bool.xor]
  funext i
  exact hprefix M i i.isLt

/-- The finite cube of M Boolean coordinates has 2^M elements. -/
theorem card_domain (M : ℕ) :
    (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by
  simp

/-- Injectivity bounds the sum of any nonnegative terminal-capital
weights over the fiber by the full ambient sum. -/
theorem weighted_sum_le (B : TriangularBlock M L)
    (g : (Fin L → Bool) → ℝ)
    (hg : ∀ w, 0 ≤ g w)
    (hsum : (∑ w : Fin L → Bool, g w) = (2 : ℝ) ^ L) :
    (∑ x : Fin M → Bool, g (B.output x)) ≤ (2 : ℝ) ^ L := by
  classical
  calc
    (∑ x : Fin M → Bool, g (B.output x)) =
        ∑ w ∈ (Finset.univ.image B.output), g w := by
          rw [Finset.sum_image
            (fun x _ y _ h => B.injective h)]
    _ ≤ ∑ w : Fin L → Bool, g w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun w _ _ => hg w)
    _ = (2 : ℝ) ^ L := hsum

/-- Exact power cancellation when the fiber dimension does not exceed
the ambient word length. -/
private theorem pow_div_pow (hML : M ≤ L) :
    (2 : ℝ) ^ L / (2 : ℝ) ^ M = (2 : ℝ) ^ (L - M) := by
  have hp : (2 : ℝ) ^ L =
      (2 : ℝ) ^ (L - M) * (2 : ℝ) ^ M := by
    calc
      (2 : ℝ) ^ L = (2 : ℝ) ^ ((L - M) + M) := by
        rw [Nat.sub_add_cancel hML]
      _ = (2 : ℝ) ^ (L - M) * (2 : ℝ) ^ M := pow_add _ _ _
  have hne : (2 : ℝ) ^ M ≠ 0 := by positivity
  rw [hp]
  field_simp [hne]

/-- Normalized terminal-capital expectation over the 2^M input
assignments is bounded by 2^(L-M). -/
theorem average_le (B : TriangularBlock M L)
    (hML : M ≤ L)
    (g : (Fin L → Bool) → ℝ)
    (hg : ∀ w, 0 ≤ g w)
    (hsum : (∑ w : Fin L → Bool, g w) = (2 : ℝ) ^ L) :
    (∑ x : Fin M → Bool, g (B.output x)) / (2 : ℝ) ^ M ≤
      (2 : ℝ) ^ (L - M) := by
  calc
    _ ≤ (2 : ℝ) ^ L / (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right (B.weighted_sum_le g hg hsum)
        (by positivity)
    _ = (2 : ℝ) ^ (L - M) := pow_div_pow hML

/-- Assignments where the terminal capital exceeds a threshold. -/
noncomputable def tailSet (B : TriangularBlock M L)
    (g : (Fin L → Bool) → ℝ) (T : ℝ) :
    Finset (Fin M → Bool) := by
  classical
  exact Finset.univ.filter (fun x => T < g (B.output x))

private theorem mem_tailSet (B : TriangularBlock M L)
    (g : (Fin L → Bool) → ℝ) (T : ℝ) (x : Fin M → Bool) :
    x ∈ B.tailSet g T ↔ T < g (B.output x) := by
  classical
  simp [tailSet]

/-- The cardinality-weighted Markov inequality, without division. -/
theorem tail_card_mul_le (B : TriangularBlock M L)
    (g : (Fin L → Bool) → ℝ)
    (hg : ∀ w, 0 ≤ g w)
    (hsum : (∑ w : Fin L → Bool, g w) = (2 : ℝ) ^ L)
    (T : ℝ) :
    ((B.tailSet g T).card : ℝ) * T ≤ (2 : ℝ) ^ L := by
  classical
  calc
    ((B.tailSet g T).card : ℝ) * T =
        ∑ x ∈ B.tailSet g T, T := by
          simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ B.tailSet g T, g (B.output x) :=
      Finset.sum_le_sum (fun x hx =>
        le_of_lt ((B.mem_tailSet g T x).mp hx))
    _ ≤ ∑ x : Fin M → Bool, g (B.output x) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun x _ _ => hg (B.output x))
    _ ≤ (2 : ℝ) ^ L := B.weighted_sum_le g hg hsum

/-- At most 2^L/T assignments have terminal capital above T. -/
theorem tail_card_le (B : TriangularBlock M L)
    (g : (Fin L → Bool) → ℝ)
    (hg : ∀ w, 0 ≤ g w)
    (hsum : (∑ w : Fin L → Bool, g w) = (2 : ℝ) ^ L)
    (T : ℝ) (hT : 0 < T) :
    ((B.tailSet g T).card : ℝ) ≤ (2 : ℝ) ^ L / T :=
  (le_div_iff₀ hT).mpr (B.tail_card_mul_le g hg hsum T)

/-- The fraction of hidden assignments with a large terminal
capital is at most 2^(L-M)/T. -/
theorem tail_fraction_le (B : TriangularBlock M L)
    (hML : M ≤ L) (g : (Fin L → Bool) → ℝ)
    (hg : ∀ w, 0 ≤ g w)
    (hsum : (∑ w : Fin L → Bool, g w) = (2 : ℝ) ^ L)
    (T : ℝ) (hT : 0 < T) :
    ((B.tailSet g T).card : ℝ) / (2 : ℝ) ^ M ≤
      (2 : ℝ) ^ (L - M) / T := by
  calc
    _ ≤ ((2 : ℝ) ^ L / T) / (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right (B.tail_card_le g hg hsum T hT)
        (by positivity)
    _ = ((2 : ℝ) ^ L / (2 : ℝ) ^ M) / T := by ring
    _ = (2 : ℝ) ^ (L - M) / T := by rw [pow_div_pow hML]

end TriangularBlock

/-- A family of triangular fibers indexed by arbitrary revealed data:
the conditional expectation bound is uniform in the revealed value. -/
theorem conditional_weighted_sum_le {U : Type*} {M L : ℕ}
    (B : U → TriangularBlock M L)
    (g : U → (Fin L → Bool) → ℝ)
    (hg : ∀ u w, 0 ≤ g u w)
    (hsum : ∀ u, (∑ w : Fin L → Bool, g u w) = (2 : ℝ) ^ L)
    (u : U) :
    (∑ x : Fin M → Bool, g u ((B u).output x)) ≤ (2 : ℝ) ^ L :=
  (B u).weighted_sum_le (g u) (hg u) (hsum u)

/-- Summing the uniform conditional bound over a finite set of
revealed values does not require probabilistic independence. -/
theorem conditional_sum_le {U : Type*} [Fintype U] {M L : ℕ}
    (B : U → TriangularBlock M L)
    (g : U → (Fin L → Bool) → ℝ)
    (hg : ∀ u w, 0 ≤ g u w)
    (hsum : ∀ u, (∑ w : Fin L → Bool, g u w) = (2 : ℝ) ^ L) :
    (∑ u : U, ∑ x : Fin M → Bool, g u ((B u).output x)) ≤
      (Fintype.card U : ℝ) * (2 : ℝ) ^ L := by
  calc
    _ ≤ ∑ _u : U, (2 : ℝ) ^ L :=
      Finset.sum_le_sum (fun u _ =>
        conditional_weighted_sum_le B g hg hsum u)
    _ = (Fintype.card U : ℝ) * (2 : ℝ) ^ L := by
      simp [nsmul_eq_mul]

/-- A union of terminal-capital tail events over a finite set of
candidate entry states or guesses. -/
noncomputable def unionTailSet {G : Type*} [Fintype G] {M L : ℕ}
    (B : TriangularBlock M L)
    (g : G → (Fin L → Bool) → ℝ) (T : ℝ) :
    Finset (Fin M → Bool) := by
  classical
  exact Finset.univ.filter (fun x => ∃ γ : G, T < g γ (B.output x))

private theorem mem_unionTailSet {G : Type*} [Fintype G] {M L : ℕ}
    (B : TriangularBlock M L)
    (g : G → (Fin L → Bool) → ℝ) (T : ℝ) (x : Fin M → Bool) :
    x ∈ unionTailSet B g T ↔
      ∃ γ : G, T < g γ (B.output x) := by
  classical
  simp [unionTailSet]

/-- The union bound for a finite family of nonnegative terminal
martingales, expressed as a count of hidden input assignments. -/
theorem union_tail_card_le {G : Type*} [Fintype G] {M L : ℕ}
    (B : TriangularBlock M L)
    (g : G → (Fin L → Bool) → ℝ)
    (hg : ∀ γ w, 0 ≤ g γ w)
    (hsum : ∀ γ, (∑ w : Fin L → Bool, g γ w) = (2 : ℝ) ^ L)
    (T : ℝ) (hT : 0 < T) :
    ((unionTailSet B g T).card : ℝ) ≤
      (Fintype.card G : ℝ) * ((2 : ℝ) ^ L / T) := by
  classical
  have hsub : unionTailSet B g T ⊆
      (Finset.univ : Finset G).biUnion
        (fun γ => B.tailSet (g γ) T) := by
    intro x hx
    obtain ⟨γ, hγ⟩ := (mem_unionTailSet B g T x).mp hx
    exact Finset.mem_biUnion.mpr
      ⟨γ, Finset.mem_univ γ, (B.mem_tailSet (g γ) T x).mpr hγ⟩
  have hnat : (unionTailSet B g T).card ≤
      ∑ γ : G, (B.tailSet (g γ) T).card := by
    calc
      _ ≤ ((Finset.univ : Finset G).biUnion
            (fun γ => B.tailSet (g γ) T)).card :=
        Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
  have hreal : ((unionTailSet B g T).card : ℝ) ≤
      ∑ γ : G, ((B.tailSet (g γ) T).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  calc
    _ ≤ ∑ γ : G, ((B.tailSet (g γ) T).card : ℝ) := hreal
    _ ≤ ∑ _γ : G, ((2 : ℝ) ^ L / T) :=
      Finset.sum_le_sum (fun γ _ =>
        B.tail_card_le (g γ) (hg γ) (hsum γ) T hT)
    _ = (Fintype.card G : ℝ) * ((2 : ℝ) ^ L / T) := by
      simp [nsmul_eq_mul]

/-- The fraction of bad hidden assignments is bounded by the
number of guesses times the one-guess fraction. -/
theorem union_tail_fraction_le {G : Type*} [Fintype G] {M L : ℕ}
    (B : TriangularBlock M L)
    (g : G → (Fin L → Bool) → ℝ)
    (hg : ∀ γ w, 0 ≤ g γ w)
    (hsum : ∀ γ, (∑ w : Fin L → Bool, g γ w) = (2 : ℝ) ^ L)
    (hML : M ≤ L) (T : ℝ) (hT : 0 < T) :
    ((unionTailSet B g T).card : ℝ) / (2 : ℝ) ^ M ≤
      (Fintype.card G : ℝ) * (2 : ℝ) ^ (L - M) / T := by
  calc
    _ ≤ ((Fintype.card G : ℝ) * ((2 : ℝ) ^ L / T)) /
        (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right
        (union_tail_card_le B g hg hsum T hT) (by positivity)
    _ = (Fintype.card G : ℝ) *
        ((2 : ℝ) ^ L / (2 : ℝ) ^ M) / T := by ring
    _ = (Fintype.card G : ℝ) * (2 : ℝ) ^ (L - M) / T := by
      rw [TriangularBlock.pow_div_pow hML]

/-- The exponent in the paper's slackened geometric tail estimate.
At L = 0 both sides are still well defined. -/
theorem exponent_identity {M L : ℕ} (hML : M ≤ L) (η : ℝ) :
    (1 : ℝ) - (η - ((L - M : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ) =
      1 + ((L - M : ℕ) : ℝ) - η * (L : ℝ) := by
  by_cases hL : L = 0
  · have hM : M = 0 := by omega
    subst M
    subst L
    norm_num
  · have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL
    have hcancel :
        (((L - M : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ) =
          ((L - M : ℕ) : ℝ) := by
      field_simp [hLne]
    calc
      _ = 1 - η * (L : ℝ) +
          (((L - M : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ) := by ring
      _ = 1 + ((L - M : ℕ) : ℝ) - η * (L : ℝ) := by
        rw [hcancel]
        ring

/-- For T = 2^(η L) the exact union Markov bound is at most
card G times 2^(1 - (η - (L-M)/L)L), with one unit of slack. -/
theorem union_exponential_tail_le {G : Type*} [Fintype G] {M L : ℕ}
    (B : TriangularBlock M L)
    (g : G → (Fin L → Bool) → ℝ)
    (hg : ∀ γ w, 0 ≤ g γ w)
    (hsum : ∀ γ, (∑ w : Fin L → Bool, g γ w) = (2 : ℝ) ^ L)
    (hML : M ≤ L) (η : ℝ) :
    ((unionTailSet B g ((2 : ℝ) ^ (η * (L : ℝ)))).card : ℝ) /
        (2 : ℝ) ^ M ≤
      (Fintype.card G : ℝ) *
        (2 : ℝ) ^ (1 -
          (η - ((L - M : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ)) := by
  have hT : 0 < (2 : ℝ) ^ (η * (L : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hquot :
      (2 : ℝ) ^ (L - M) / (2 : ℝ) ^ (η * (L : ℝ)) =
        (2 : ℝ) ^ (((L - M : ℕ) : ℝ) - η * (L : ℝ)) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast]
  calc
    _ ≤ (Fintype.card G : ℝ) *
        (2 : ℝ) ^ (L - M) / (2 : ℝ) ^ (η * (L : ℝ)) :=
      union_tail_fraction_le B g hg hsum hML _ hT
    _ = (Fintype.card G : ℝ) *
        (2 : ℝ) ^ (((L - M : ℕ) : ℝ) - η * (L : ℝ)) := by
      rw [mul_div_assoc, hquot]
    _ ≤ (Fintype.card G : ℝ) *
        (2 : ℝ) ^ (1 + ((L - M : ℕ) : ℝ) - η * (L : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith))
        (Nat.cast_nonneg _)
    _ = (Fintype.card G : ℝ) *
        (2 : ℝ) ^ (1 -
          (η - ((L - M : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ)) := by
      rw [exponent_identity hML η]

/-- The same union-tail estimate is uniform in arbitrary revealed
data, with an independently chosen triangular fiber for each value. -/
theorem conditional_union_exponential_tail_le
    {U G : Type*} [Fintype G] {M L : ℕ}
    (B : U → TriangularBlock M L)
    (g : U → G → (Fin L → Bool) → ℝ)
    (hg : ∀ u γ w, 0 ≤ g u γ w)
    (hsum : ∀ u γ, (∑ w : Fin L → Bool, g u γ w) =
      (2 : ℝ) ^ L)
    (hML : M ≤ L) (η : ℝ) (u : U) :
    ((unionTailSet (B u) (g u)
        ((2 : ℝ) ^ (η * (L : ℝ)))).card : ℝ) / (2 : ℝ) ^ M ≤
      (Fintype.card G : ℝ) *
        (2 : ℝ) ^ (1 -
          (η - ((L - M : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ)) :=
  union_exponential_tail_le (B u) (g u) (hg u) (hsum u) hML η

end Agafonov.MultiheadAffineFiber

#print axioms Agafonov.MultiheadAffineFiber.TriangularBlock.injective
#print axioms Agafonov.MultiheadAffineFiber.TriangularBlock.card_domain
#print axioms Agafonov.MultiheadAffineFiber.TriangularBlock.weighted_sum_le
#print axioms Agafonov.MultiheadAffineFiber.TriangularBlock.average_le
#print axioms Agafonov.MultiheadAffineFiber.TriangularBlock.tail_card_mul_le
#print axioms Agafonov.MultiheadAffineFiber.TriangularBlock.tail_card_le
#print axioms Agafonov.MultiheadAffineFiber.TriangularBlock.tail_fraction_le
#print axioms Agafonov.MultiheadAffineFiber.conditional_weighted_sum_le
#print axioms Agafonov.MultiheadAffineFiber.conditional_sum_le
#print axioms Agafonov.MultiheadAffineFiber.union_tail_card_le
#print axioms Agafonov.MultiheadAffineFiber.union_tail_fraction_le
#print axioms Agafonov.MultiheadAffineFiber.exponent_identity
#print axioms Agafonov.MultiheadAffineFiber.union_exponential_tail_le
#print axioms Agafonov.MultiheadAffineFiber.conditional_union_exponential_tail_le
