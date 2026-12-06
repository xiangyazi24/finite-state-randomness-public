module
public import Agafonov.Algthermo.Energy.ChannelIncrementVariance
public import Agafonov.Algthermo.Energy.ChannelChebyshev
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Concentration from one-block channel means

The cut bound in §4 of *Partition functions of finite-state energies
and loss of normality* compares channel energy with the sum of group
energies at the visited clusters.
-/

namespace Agafonov.Algthermo.Energy

/-- The cut estimates bound a path energy by sums of centered increments
plus the statewise mean bounds, with a lower cut loss at each step. -/
theorem channelEnergy_between_centeredSums {I Ω : Type*} (step : I → Ω → I)
    (A : List Ω → I → ℝ) (m : I → ℝ) (lo hi K : ℝ)
    (hzero : ∀ s, A [] s = 0)
    (hmean : ∀ s, lo ≤ m s ∧ m s ≤ hi)
    (hcut : ∀ x xs s,
      A (x :: xs) s ≤ A [x] s + A xs (step s x) ∧
        A [x] s + A xs (step s x) ≤ A (x :: xs) s + K)
    (xs : List Ω) (s : I) :
    let S := channelIncrementSum step (fun i x => A [x] i - m i) xs s
    S + (xs.length : ℝ) * (lo - K) ≤ A xs s ∧
      A xs s ≤ S + (xs.length : ℝ) * hi := by
  induction xs generalizing s with
  | nil => simp [hzero, channelIncrementSum]
  | cons x xs ih =>
      have ht := ih (step s x)
      have hx := hcut x xs s
      obtain ⟨hl, hh⟩ := hmean s
      dsimp only at ht ⊢
      simp only [List.length_cons, Nat.cast_succ, channelIncrementSum]
      constructor <;> linarith only [ht.1, ht.2, hx.1, hx.2, hl, hh]

/-- Uniform one-block mean bounds give a Chebyshev estimate for the mass
outside the corresponding interval of rates. -/
theorem channelBlockRate_deviation {I Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (step : I → Ω → I)
    (A : List Ω → I → ℝ) (m : I → ℝ) (lo hi K V ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ s, A [] s = 0) (hmean : ∀ s, lo ≤ m s ∧ m s ≤ hi)
    (hm : ∀ s, (∑' x, p.mass x * (A [x] s - m s)) = 0)
    (hsq : ∀ s, Summable (fun x => p.mass x * (A [x] s - m s)^2))
    (hV : ∀ s, (∑' x, p.mass x * (A [x] s - m s)^2) ≤ V)
    (hcut : ∀ x xs s,
      A (x :: xs) s ≤ A [x] s + A xs (step s x) ∧
      A [x] s + A xs (step s x) ≤ A (x :: xs) s + K)
    (n : ℕ) (hn : 0 < n) (s : I) :
    (∑' y : Fin n → Ω,
      if A (List.ofFn y) s ≤ (n : ℝ) * (lo - K - ε) ∨
        (n : ℝ) * (hi + ε) ≤ A (List.ofFn y) s then plantingTupleWeight p y else 0) ≤
      V / (ε^2 * n) := by
  classical
  let X (i : I) (x : Ω) := A [x] i - m i
  let Z (y : Fin n → Ω) := channelIncrementSum step X (List.ofFn y) s
  let q : (Fin n → Ω) → ℝ := plantingTupleWeight p
  obtain ⟨_, hz, hvar⟩ :=
    channelIncrementSum_iid_moments_of_tsum p hℓ step X V hm hsq hV n s
  let g (y : Fin n → Ω) :=
    if A (List.ofFn y) s ≤ (n : ℝ) * (lo - K - ε) ∨
      (n : ℝ) * (hi + ε) ≤ A (List.ofFn y) s then q y else 0
  let h (y : Fin n → Ω) := if ε * (n : ℝ) ≤ |Z y| then q y else 0
  have hq : ∀ y, 0 ≤ q y := plantingTupleWeight_nonneg p
  have h0 (y : Fin n → Ω) : 0 ≤ g y := by
    unfold g
    split_ifs <;> first | exact hq y | exact le_rfl
  have hdom (y : Fin n → Ω) : g y ≤ h y := by
    unfold g
    split_ifs with hy
    · have hs := channelEnergy_between_centeredSums step A m lo hi K
        hzero hmean hcut (List.ofFn y) s
      change Z y + ((List.ofFn y).length : ℝ) * (lo - K) ≤ A (List.ofFn y) s ∧
        A (List.ofFn y) s ≤ Z y + ((List.ofFn y).length : ℝ) * hi at hs
      rw [List.length_ofFn] at hs
      have hlarge : ε * (n : ℝ) ≤ |Z y| := by
        rcases hy with hy | hy
        · exact (show ε * (n : ℝ) ≤ -Z y by linarith only [hs.1, hy]).trans (neg_le_abs _)
        · exact (show ε * (n : ℝ) ≤ Z y by linarith only [hs.2, hy]).trans (le_abs_self _)
      exact le_of_eq (ite_eq_left hlarge).symm
    · unfold h
      split_ifs <;> first | exact hq y | exact le_rfl
  have hsum : Summable h := (plantingIIDTupleLaw p hℓ n).total.summable.of_nonneg_of_le
    (fun y => by unfold h; split_ifs <;> first | exact hq y | exact le_rfl)
    (fun y => by unfold h; split_ifs <;> first | exact hq y | exact le_rfl)
  have hg := hsum.of_nonneg_of_le h0 hdom
  exact (hg.tsum_le_tsum hdom hsum).trans
    (channelDeviation_le_inv_count q Z hq hz n hn V ε hε hvar)

end Agafonov.Algthermo.Energy
