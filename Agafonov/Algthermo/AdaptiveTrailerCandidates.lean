import Agafonov.Algthermo.AdaptiveTrailerLookahead
import Agafonov.Algthermo.FiniteRecurrenceSupport

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

private noncomputable def arrivalPredicateCount
    (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter P).card

private noncomputable def arrivalPredicateBit
    (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact if P n then 1 else 0

private theorem arrivalPredicateCount_sum (P : ℕ → Prop) (n : ℕ) :
    arrivalPredicateCount P n =
      ∑ i ∈ Finset.range n, arrivalPredicateBit P i := by
  classical
  unfold arrivalPredicateCount arrivalPredicateBit
  calc
    _ = ∑ i ∈ (Finset.range n).filter P, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

private theorem arrivalPredicateCount_succ (P : ℕ → Prop) (n : ℕ) :
    arrivalPredicateCount P (n + 1) =
      arrivalPredicateCount P n + arrivalPredicateBit P n := by
  simp only [arrivalPredicateCount_sum, Finset.sum_range_succ]

private theorem arrivalPredicateCount_cutoff (P : ℕ → Prop) (K n : ℕ) :
    arrivalPredicateCount P n ≤ K +
      arrivalPredicateCount (fun t => K ≤ t ∧ P t) n := by
  classical
  unfold arrivalPredicateCount
  have hsubset :
      (Finset.range n).filter P ⊆
        Finset.range K ∪ (Finset.range n).filter (fun t => K ≤ t ∧ P t) := by
    intro t ht
    obtain ⟨htn, htp⟩ := Finset.mem_filter.mp ht
    by_cases h : t < K
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr h))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨htn, le_of_not_gt h, htp⟩))
  calc
    _ ≤ (Finset.range K ∪
          (Finset.range n).filter (fun t => K ≤ t ∧ P t)).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.range K).card +
          ((Finset.range n).filter (fun t => K ≤ t ∧ P t)).card :=
      Finset.card_union_le _ _
    _ = _ := by
      rw [Finset.card_range]
      apply congrArg (fun S : Finset ℕ => K + S.card)
      ext t
      simp only [Finset.mem_filter]

private def arrivalWordBit {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (i : ℕ) : ℕ :=
  if prefixList (fun j => x (i + j)) w.length == w then 1 else 0

private theorem arrivalBlockCount_succ {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) :
    blockCount x w (n + 1) = blockCount x w n + arrivalWordBit x w n := by
  simp only [blockCount, List.range_succ, List.countP_append,
    List.countP_singleton, arrivalWordBit]

private theorem arrivalBlockCount_monotone {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) : Monotone (blockCount x w) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [arrivalBlockCount_succ]
  exact Nat.le_add_right _ _

/-- The candidate is tested in the pre-read state at the unique
arrival time, not at the preceding departure time. -/
def trailerWordArrival {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) : Prop :=
  trailerArrival G x n = true ∧
    (prefixList (fun j => x (G.position x n 0 + j)) w.length == w) = true

noncomputable def trailerCandidateCount {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (w : List (Fin b)) (K n : ℕ) : ℕ :=
  arrivalPredicateCount (fun t => K ≤ t ∧ trailerWordArrival G x w t) n

private theorem arrivalCount_through {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (w : List (Fin b)) (N : ℕ) :
    blockCount x w (G.position x N 0 + 1) =
      arrivalWordBit x w 0 +
        arrivalPredicateCount (trailerWordArrival G x w) (N + 1) := by
  induction N with
  | zero =>
      change blockCount x w (0 + 1) = arrivalWordBit x w 0 +
        arrivalPredicateCount (trailerWordArrival G x w) (0 + 1)
      have hzero : arrivalPredicateCount (trailerWordArrival G x w) 0 = 0 := by
        simp [arrivalPredicateCount]
      have hbit : arrivalPredicateBit (trailerWordArrival G x w) 0 = 0 := by
        simp [arrivalPredicateBit, trailerWordArrival, trailerArrival]
      rw [arrivalBlockCount_succ, arrivalPredicateCount_succ, hzero, hbit]
      simp [blockCount]
  | succ N ih =>
      have hp := trailerPosition_succ G x N
      cases hm : trailerAdvance G x N with
      | false =>
          have hp' : G.position x (N + 1) 0 = G.position x N 0 := by
            simpa [hm] using hp
          have hbit :
              arrivalPredicateBit (trailerWordArrival G x w) (N + 1) = 0 := by
            simp [arrivalPredicateBit, trailerWordArrival, trailerArrival, hm]
          calc
            _ = blockCount x w (G.position x N 0 + 1) := by rw [hp']
            _ = _ := ih
            _ = _ := by
              simp only [arrivalPredicateCount_succ (trailerWordArrival G x w) (N + 1),
                hbit, Nat.add_zero]
      | true =>
          have hp' : G.position x (N + 1) 0 = G.position x N 0 + 1 := by
            simpa [hm] using hp
          have hbit : arrivalPredicateBit (trailerWordArrival G x w) (N + 1) =
              arrivalWordBit x w (G.position x (N + 1) 0) := by
            simp [arrivalPredicateBit, trailerWordArrival, trailerArrival,
              hm, arrivalWordBit]
          calc
            _ = blockCount x w (G.position x N 0 + 1) +
                arrivalWordBit x w (G.position x (N + 1) 0) := by
              rw [arrivalBlockCount_succ, hp']
            _ = (arrivalWordBit x w 0 +
                arrivalPredicateCount (trailerWordArrival G x w) (N + 1)) +
                arrivalWordBit x w (G.position x (N + 1) 0) := by rw [ih]
            _ = _ := by
              rw [arrivalPredicateCount_succ (trailerWordArrival G x w) (N + 1),
                hbit, Nat.add_assoc]

/-- At a strict physical horizon, the initial cell costs at most
one occurrence, and excluding the first K physical times costs
at most K further occurrences. -/
theorem trailerCandidateCount_lower {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (w : List (Fin b)) (K N : ℕ) :
    blockCount x w (G.position x N 0) ≤
      1 + K + trailerCandidateCount G x w K N := by
  have hc : blockCount x w (G.position x N 0) ≤
      1 + arrivalPredicateCount (trailerWordArrival G x w) N := by
    cases N with
    | zero =>
        change blockCount x w 0 ≤ _
        simp [blockCount]
    | succ N =>
        have hp : G.position x (N + 1) 0 ≤ G.position x N 0 + 1 := by
          rw [trailerPosition_succ]
          cases trailerAdvance G x N <;> simp
        have hle := arrivalBlockCount_monotone x w hp
        rw [arrivalCount_through] at hle
        have hbit : arrivalWordBit x w 0 ≤ 1 := by
          unfold arrivalWordBit
          split <;> omega
        omega
  have hk := arrivalPredicateCount_cutoff (trailerWordArrival G x w) K N
  unfold trailerCandidateCount
  omega

/-- Normality and positive trailer speed give positive physical
density of arrivals carrying any prescribed side word. -/
theorem trailerWordArrival_positiveDensity {b q : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (hx : IsNormal x)
    (hun : ∀ K, ∃ n, K ≤ G.position x n 0)
    (w : List (Fin b)) (K : ℕ) :
    PositiveDensity (fun t => K ≤ t ∧ trailerWordArrival G x w t) := by
  classical
  obtain ⟨δ, hδ, hspeed⟩ := trailerSpeed hb x hx q G hun
  obtain ⟨Nw, hNw⟩ := hx w 2 (by decide)
  obtain ⟨m, hm⟩ := hun Nw
  let D : ℝ := 2 * (b : ℝ) ^ w.length
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (pow_pos hbpos _)
  let B : ℝ := (K : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * D * B / δ)
  have hJpos : 0 < J := by
    have ht : (0 : ℝ) < (J : ℝ) :=
      (div_pos (mul_pos (mul_pos (by norm_num) hD) hB) hδ).trans hJ
    exact_mod_cast ht
  refine ⟨δ / (2 * D), div_pos hδ (mul_pos (by norm_num) hD), ?_⟩
  filter_upwards [hspeed, eventually_ge_atTop m, eventually_ge_atTop J]
    with n hsn hmn hJn
  have hnormal := hNw (G.position x n 0)
    (hm.trans (trailerPosition_monotone G x hmn))
  have hnat : G.position x n 0 ≤
      2 * (b ^ w.length * blockCount x w (G.position x n 0)) := by
    omega
  have hword : (G.position x n 0 : ℝ) ≤
      D * (blockCount x w (G.position x n 0) : ℝ) := by
    calc
      _ ≤ 2 * ((b : ℝ) ^ w.length *
          (blockCount x w (G.position x n 0) : ℝ)) := by exact_mod_cast hnat
      _ = _ := by dsimp [D]; ring
  let C := trailerCandidateCount G x w K n
  have hcount := trailerCandidateCount_lower G x w K n
  have hcountReal : (blockCount x w (G.position x n 0) : ℝ) ≤
      1 + (K : ℝ) + (C : ℝ) := by
    exact_mod_cast hcount
  have hbound : δ * (n : ℝ) ≤ D * ((C : ℝ) + B) := by
    calc
      _ ≤ (G.position x n 0 : ℝ) := hsn
      _ ≤ D * (blockCount x w (G.position x n 0) : ℝ) := hword
      _ ≤ D * (1 + (K : ℝ) + (C : ℝ)) :=
        mul_le_mul_of_nonneg_left hcountReal hD.le
      _ = _ := by dsimp [B]; ring
  have hlarge : 2 * D * B / δ ≤ (n : ℝ) :=
    hJ.le.trans (by exact_mod_cast hJn)
  have hprod := (div_le_iff₀ hδ).mp hlarge
  have hhalf : D * B ≤ δ * (n : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      D * B * 2 = 2 * D * B := by ring
      _ ≤ (n : ℝ) * δ := hprod
      _ = δ * (n : ℝ) := mul_comm _ _
  have hmain : δ * (n : ℝ) / 2 ≤ D * (C : ℝ) := by
    calc
      _ = δ * (n : ℝ) - δ * (n : ℝ) / 2 := by ring
      _ ≤ δ * (n : ℝ) - D * B := sub_le_sub_left hhalf _
      _ ≤ D * ((C : ℝ) + B) - D * B := sub_le_sub_right hbound _
      _ = _ := by ring
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (hJpos.trans_le hJn)
  change δ / (2 * D) ≤ (C : ℝ) / (n : ℝ)
  apply (le_div_iff₀ hnpos).mpr
  calc
    δ / (2 * D) * (n : ℝ) = δ * (n : ℝ) / (2 * D) := by ring
    _ = (δ * (n : ℝ) / 2) / D := (div_div _ _ _).symm
    _ ≤ (C : ℝ) := (div_le_iff₀ hD).mpr
      (hmain.trans_eq (mul_comm _ _))

/-- The list representation of the lookahead buffer is the same
word used in the candidate count. -/
theorem trailerWindowArrival_positiveDensity {b q : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (hx : IsNormal x)
    (hun : ∀ K, ∃ n, K ≤ G.position x n 0)
    (L K : ℕ) (w : List (Fin b)) (hw : w.length = L + 1) :
    PositiveDensity (fun n => K ≤ n ∧ trailerArrival G x n = true ∧
      List.ofFn (trailerWindow G x L n) = w) := by
  apply positiveDensity_mono (trailerWordArrival_positiveDensity hb G x hx hun w K)
  intro n hn
  refine ⟨hn.1, hn.2.1, ?_⟩
  change prefixList (fun j => x (G.position x n 0 + j)) (L + 1) = w
  rw [← hw]
  exact beq_iff_eq.mp hn.2.2

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trailerCandidateCount_lower
#print axioms Agafonov.Algthermo.trailerWordArrival_positiveDensity
#print axioms Agafonov.Algthermo.trailerWindowArrival_positiveDensity
