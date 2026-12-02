import Agafonov.FSD.AccountSimulation

/-!
# Binary frequency and rational streams

Dai, Lathrop, Lutz and Mayordomo (2004), Corollary 5.7.
A fixed single account can be defeated by choosing the less-favored
bit at each state. Finite control makes the resulting stream
eventually periodic.
-/

namespace Agafonov.FSD

open scoped BigOperators Classical

private def losingBit (G : Gambler) (j : Fin G.accounts) (q : Fin G.states) : Bool :=
  decide (G.bet q j ≤ (1/2 : ℚ))

private theorem losingBet_le (G : Gambler) (j : Fin G.accounts) (q : Fin G.states) :
    (if losingBit G j q then G.bet q j else 1 - G.bet q j) ≤ 1/2 := by
  by_cases h : G.bet q j ≤ (1/2 : ℚ)
  · simpa only [losingBit, decide_eq_true h, if_true] using h
  · have hlo := le_of_not_ge h
    simp only [losingBit, decide_eq_false h, Bool.false_eq_true, if_false]
    linarith

private def losingOrbit (G : Gambler) (j : Fin G.accounts) : ℕ → Fin G.states
  | 0 => G.start
  | k + 1 =>
    let q := losingOrbit G j k
    G.step q (losingBit G j q)

private theorem losingOrbit_repeats (G : Gambler) (j : Fin G.accounts) :
    ∃ a b : ℕ, a < b ∧ losingOrbit G j a = losingOrbit G j b := by
  by_contra h
  have hi : Function.Injective (fun i : Fin (G.states + 1) => losingOrbit G j i.val) := by
    intro i k he
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact h ⟨i.val, k.val, hl, he⟩
    · exact h ⟨k.val, i.val, hl, he.symm⟩
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin] at hc
  omega

private theorem losingStream_rational (G : Gambler) (j : Fin G.accounts) :
    (fun k => losingBit G j (losingOrbit G j k)) ∈ RationalSequences := by
  obtain ⟨a, b, hab, he⟩ := losingOrbit_repeats G j
  have horbit (k : ℕ) : losingOrbit G j (a+k) = losingOrbit G j (b+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih => rw [Nat.add_succ, Nat.add_succ, losingOrbit, losingOrbit, ih]
  refine ⟨b-a, Nat.sub_pos_of_lt hab, a, fun t ht => ?_⟩
  have hL : t = a + (t-a) := by omega
  have hR : t + (b-a) = b + (t-a) := by omega
  have hstate : losingOrbit G j (t + (b-a)) = losingOrbit G j t :=
    (congrArg (losingOrbit G j) hR).trans
      ((horbit (t-a)).symm.trans (congrArg (losingOrbit G j) hL.symm))
  exact congrArg (losingBit G j) hstate

private theorem losingOrbit_prefix (G : Gambler) (j : Fin G.accounts) (n : ℕ) :
    G.runFrom G.start (pref (fun k => losingBit G j (losingOrbit G j k)) n) =
      losingOrbit G j n := by
  let S := fun k => losingBit G j (losingOrbit G j k)
  change G.runFrom G.start (pref S n) = _
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : pref S (n+1) = pref S n ++ [S n] := List.ofFn_succ_last
    rw [he, Gambler.runFrom_append, ih]
    rfl

private theorem failing_rational_stream (G : Gambler) (hone : G.accounts = 1) :
    ∃ S ∈ RationalSequences, ¬ Succeeds (G.gale 1) S := by
  let j := G.sole hone
  let S := fun k => losingBit G j (losingOrbit G j k)
  refine ⟨S, losingStream_rational G j, ?_⟩
  have hc (n : ℕ) : G.capital (pref S n) ≤ G.seed j := by
    induction n with
    | zero =>
      rw [show pref S 0 = [] from rfl, G.capital_single hone, Gambler.multiplier, mul_one]
    | succ n ih =>
      have hword : pref S (n+1) = pref S n ++ [S n] := List.ofFn_succ_last
      have hrun := losingOrbit_prefix G j n
      have hcapital : G.capital (pref S (n+1)) =
          G.capital (pref S n) * (2 * (if S n then G.bet (losingOrbit G j n) j
            else 1 - G.bet (losingOrbit G j n) j)) := by
        rw [hword, G.capital_single hone, Gambler.multiplier_append]
        rw [show G.runFrom G.start (pref S n) = losingOrbit G j n from hrun,
          Gambler.multiplier, Gambler.multiplier, mul_one, G.capital_single hone, mul_assoc]
      rw [hcapital]
      have hb : (if S n then G.bet (losingOrbit G j n) j
          else 1 - G.bet (losingOrbit G j n) j) ≤ 1/2 :=
        losingBet_le G j (losingOrbit G j n)
      exact (mul_le_of_le_one_right (G.capital_nonneg _) (by linarith)).trans ih
  intro h
  obtain ⟨n, _, hn⟩ := h (G.seed j : ℝ) 0
  simp only [Gambler.gale, sub_self, zero_mul, Real.rpow_zero, one_mul] at hn
  exact hn.not_ge (by exact_mod_cast hc n)

/-- The whole class of rational streams has dimension one (DLLM 5.7). -/
theorem rationalSequencesDimension_holds : rationalSequencesDimensionStatement := by
  refine ⟨by rw [rationalDimension, Set.inter_self], ?_⟩
  apply le_antisymm (paperDim_le_one _)
  apply le_of_not_gt
  intro h
  obtain ⟨_, G, hone, hG⟩ := mem_oneAccountExponents_of_dim_lt h
  obtain ⟨S, hS, hfail⟩ := failing_rational_stream G hone
  exact hfail (hG S hS)

#print axioms rationalSequencesDimension_holds

end Agafonov.FSD
