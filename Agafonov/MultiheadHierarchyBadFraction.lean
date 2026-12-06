module
public import Agafonov.MultiheadHierarchyPrefixEvent
public import Agafonov.MultiheadHierarchyPivots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Agafonov

open MultiheadHierarchyExpansion
open MultiheadHierarchyPrefixEvent
open MultiheadHierarchyBlockBets
open MultiheadRevealAverage
open MultiheadHierarchyPivots
open MultiheadEventualAvoidance

private noncomputable def badPrefixPivotMap {h : ℕ} (C : BlockData h) :
    Fin C.rank → Fin (C.n + 1) :=
  fun i =>
    ⟨C.pivotIndex i,
      Nat.lt_succ_of_le (MultiheadHierarchyPrefixEvent.pivotIndex_le_last C i)⟩

private theorem badPrefixPivotMap_injective {h : ℕ} (C : BlockData h) :
    Function.Injective (badPrefixPivotMap C) := by
  intro i j hij
  apply C.pivotIndex_injective
  exact congrArg Fin.val hij

private theorem badPrefix_splice_fiber_eq {h : ℕ} {T Q : Type*}
    [Fintype T] [Fintype Q] (C : BlockData h)
    (G : MultiheadGambler Bool T Q (h - 1)) (eta : ℝ)
    (u : ℕ → Bool) :
    Finset.univ.filter
        (fun bits : Fin C.rank → Bool =>
          MultiheadEventualAvoidance.pfx
            (MultiheadRevealAverage.spliceStream
              (badPrefixPivotMap C) u bits) (C.n + 1) ∈
            MultiheadHierarchyPrefixEvent.badPrefix C G eta) =
      MultiheadHierarchyBlockBets.highActual C G u
        ((2 : ℝ) ^ (eta * (C.length : ℝ))) := by
  classical
  ext bits
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    MultiheadHierarchyBlockBets.highActual]
  have hs : MultiheadRevealAverage.spliceStream (badPrefixPivotMap C) u bits =
      C.source u bits := MultiheadHierarchyPrefixEvent.source_splice_eq C u bits
  rw [hs]
  exact MultiheadHierarchyPrefixEvent.mem_badPrefix_iff C G eta
    (C.source u bits)

private theorem badPrefix_length_sub_rank {h : ℕ}
    (C : BlockData h) :
    C.length - C.rank =
        (MultiheadHierarchyPivots.ineligibleBlock
          C.primes.schedule.period C.d C.b C.n).card ∧
      ((C.length - C.rank : ℕ) : ℝ) ≤
        (C.length : ℝ) /
          ((C.primes.schedule.period ^ (C.d + 1) : ℕ) : ℝ) + 1 := by
  have hcounts :=
    MultiheadHierarchyPivots.cardEligibleBlock
      C.primes.schedule.period C.d C.b C.n
      C.primes.period_prime.two_le C.b_pos C.b_le_n
  have hpart :
      C.rank +
          (MultiheadHierarchyPivots.ineligibleBlock
            C.primes.schedule.period C.d C.b C.n).card =
        C.length := by
    change
      (MultiheadHierarchyPivots.eligibleBlock
          C.primes.schedule.period C.d C.b C.n).card +
        (MultiheadHierarchyPivots.ineligibleBlock
          C.primes.schedule.period C.d C.b C.n).card =
        C.n + 1 - C.b
    exact hcounts.1
  have hEq :
      C.length - C.rank =
        (MultiheadHierarchyPivots.ineligibleBlock
          C.primes.schedule.period C.d C.b C.n).card := by
    omega
  refine ⟨hEq, ?_⟩
  rw [hEq]
  change
    ((MultiheadHierarchyPivots.ineligibleBlock
      C.primes.schedule.period C.d C.b C.n).card : ℝ) ≤
      ((C.n + 1 - C.b : ℕ) : ℝ) /
        ((C.primes.schedule.period ^ (C.d + 1) : ℕ) : ℝ) + 1
  exact hcounts.2.2

private theorem badPrefix_exponent_le {h : ℕ}
    (C : BlockData h) (eta : ℝ) :
    ((C.length - C.rank : ℕ) : ℝ) - eta * (C.length : ℝ) ≤
      1 - (eta -
        ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹) *
          (C.length : ℝ) := by
  have hbound := (badPrefix_length_sub_rank C).2
  have hpow_cast :
      ((C.primes.schedule.period ^ (C.d + 1) : ℕ) : ℝ) =
        (C.primes.schedule.period : ℝ) ^ (C.d + 1) := by
    norm_cast
  have hbound' :
      ((C.length - C.rank : ℕ) : ℝ) ≤
        (C.length : ℝ) *
          ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹ + 1 := by
    rw [div_eq_mul_inv, hpow_cast] at hbound
    exact hbound
  calc
    _ ≤
        ((C.length : ℝ) *
          ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹ + 1) -
          eta * (C.length : ℝ) :=
      sub_le_sub_right hbound' _
    _ = _ := by ring

private theorem badPrefix_power_ratio_le {h : ℕ}
    (C : BlockData h) (eta : ℝ) :
    (2 : ℝ) ^ (C.length - C.rank) /
        (2 : ℝ) ^ (eta * (C.length : ℝ)) ≤
      (2 : ℝ) ^ (1 - (eta -
        ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹) *
          (C.length : ℝ)) := by
  have hnat :
      (2 : ℝ) ^ (C.length - C.rank) =
        (2 : ℝ) ^ ((C.length - C.rank : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast]
  rw [hnat, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (badPrefix_exponent_le C eta)

/-- The bad-prefix fraction is bounded by the finite guess cost and
the eligible-coordinate estimate in Theorem 5.1, item 3.3. -/
theorem badPrefix_fraction_le {h : ℕ} {T Q : Type*}
    [Fintype T] [Fintype Q] (C : BlockData h)
    (G : MultiheadGambler Bool T Q (h - 1))
    (c : ℕ) (hbc : c ≤ C.b) (eta : ℝ)
    (hext : ∀ u : ℕ → Bool, ∃ ext : ℕ → Fin (h - 1) → Bool,
      ∀ (bits : Fin C.rank → Bool) t i,
        C.b ≤ t → t ≤ C.n →
          G.position t i < C.b - c →
            ext t i =
              MultiheadSequenceMap.F C.primes.schedule C.selected
                (C.source u bits) (G.position t i)) :
    MultiheadEventualAvoidance.fraction (C.n + 1)
      (MultiheadHierarchyPrefixEvent.badPrefix C G eta) ≤
        (Fintype.card Q : ℝ) * (2 : ℝ) ^ c *
          (2 : ℝ) ^ (1 - (eta -
            ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹) *
              (C.length : ℝ)) := by
  classical
  let piv := badPrefixPivotMap C
  have hpiv : Function.Injective piv :=
    badPrefixPivotMap_injective C
  have hguess :
      (Fintype.card (MultiheadHierarchyBlockBets.Guess Q c) : ℝ) =
        (Fintype.card Q : ℝ) * (2 : ℝ) ^ c := by
    exact_mod_cast MultiheadHierarchyBlockBets.guess_card Q c
  have hcoef :
      0 ≤ (Fintype.card Q : ℝ) * (2 : ℝ) ^ c :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hpower := badPrefix_power_ratio_le C eta
  have hcond :
      ∀ u : ℕ → Bool,
        ((Finset.univ.filter
          (fun bits : Fin C.rank → Bool =>
            MultiheadEventualAvoidance.pfx
              (MultiheadRevealAverage.spliceStream piv u bits)
              (C.n + 1) ∈
                MultiheadHierarchyPrefixEvent.badPrefix C G eta)).card : ℝ) /
          (2 : ℝ) ^ C.rank ≤
            (Fintype.card Q : ℝ) * (2 : ℝ) ^ c *
              (2 : ℝ) ^ (1 - (eta -
                ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹) *
                  (C.length : ℝ)) := by
    intro u
    obtain ⟨ext, hext_u⟩ := hext u
    rw [badPrefix_splice_fiber_eq C G eta u]
    have htail :=
      MultiheadHierarchyBlockBets.highActual_fraction_le
        C G c hbc u ext
        (by
          intro bits t i hbt htn hpos
          exact hext_u bits t i hbt htn hpos)
        ((2 : ℝ) ^ (eta * (C.length : ℝ)))
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    calc
      ((MultiheadHierarchyBlockBets.highActual C G u
        ((2 : ℝ) ^ (eta * (C.length : ℝ)))).card : ℝ) /
          (2 : ℝ) ^ C.rank ≤
        (Fintype.card (MultiheadHierarchyBlockBets.Guess Q c) : ℝ) *
          (2 : ℝ) ^ (C.length - C.rank) /
            ((2 : ℝ) ^ (eta * (C.length : ℝ))) := htail
      _ = (Fintype.card Q : ℝ) * (2 : ℝ) ^ c *
          ((2 : ℝ) ^ (C.length - C.rank) /
            (2 : ℝ) ^ (eta * (C.length : ℝ))) := by
        rw [hguess]
        ring
      _ ≤ (Fintype.card Q : ℝ) * (2 : ℝ) ^ c *
          (2 : ℝ) ^ (1 - (eta -
            ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹) *
              (C.length : ℝ)) :=
        mul_le_mul_of_nonneg_left hpower hcoef
  exact MultiheadRevealAverage.fraction_le_of_stream_conditional
    piv hpiv (MultiheadHierarchyPrefixEvent.badPrefix C G eta)
    ((Fintype.card Q : ℝ) * (2 : ℝ) ^ c *
      (2 : ℝ) ^ (1 - (eta -
        ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹) *
          (C.length : ℝ))) hcond

end Agafonov
