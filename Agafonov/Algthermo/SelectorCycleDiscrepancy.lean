import Agafonov.Algthermo.SelectorNormalRuns

/-!
# Cycle balance and discrepancy on normal runs

The common cycle ratio yields a bound on centered physical counts.
Conversely, repeated closed words following a prescribed state force
all closed-word ratios to coincide when the physical discrepancy is
bounded.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead

private theorem selector_wordDiscrepancy_to_run {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (x : ℕ → Fin 2)
    (N : ℕ) (δ B : ℝ) (hδ : 0 < δ)
    (hwords : ∀ w : List (Fin 2),
      |((S.select (S.run S.start (prefixList x N)) w).length : ℝ) -
        δ * (w.length : ℝ)| ≤ B) :
    BoundedDiscrepancy (selectorPhysicalFlag S x) := by
  let P := selectorPhysicalFlag S x
  let A : ℝ := (retained P N : ℝ) - δ * (N : ℝ)
  refine ⟨δ, max (|A| + B) ((1 + δ) * (N : ℝ)), hδ, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    let w := prefixList (fun i => x (N + i)) m
    have hword := hwords w
    have hwl : w.length = m := prefix_length _ _
    rw [hwl] at hword
    have hsum :
        (retained P (N + m) : ℝ) - δ * ((N + m : ℕ) : ℝ) =
          A + (((S.select (S.run S.start (prefixList x N)) w).length : ℝ) -
            δ * (m : ℝ)) := by
      change (retained (selectorPhysicalFlag S x) (N + m) : ℝ) -
        δ * ((N + m : ℕ) : ℝ) = _
      rw [selectorRetained_add, Nat.cast_add, Nat.cast_add]
      dsimp [A, P, w]
      ring
    change |(retained P (N + m) : ℝ) - δ * ((N + m : ℕ) : ℝ)| ≤ _
    rw [hsum]
    calc
      |A + (((S.select (S.run S.start (prefixList x N)) w).length : ℝ) -
          δ * (m : ℝ))| ≤
          |A| + |((S.select (S.run S.start (prefixList x N)) w).length : ℝ) -
            δ * (m : ℝ)| := abs_add_le A _
      _ ≤ |A| + B := add_le_add le_rfl hword
      _ ≤ max (|A| + B) ((1 + δ) * (N : ℝ)) := le_max_left _ _
  · have hle : n ≤ N := by omega
    have hr : (retained P n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (retained_le P n).trans hle
    have hnr : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    have hret : (0 : ℝ) ≤ (retained P n : ℝ) := Nat.cast_nonneg _
    have hnonneg : 0 ≤ δ * (n : ℝ) :=
      mul_nonneg hδ.le (Nat.cast_nonneg _)
    calc
      |(retained P n : ℝ) - δ * (n : ℝ)| ≤
          (retained P n : ℝ) + δ * (n : ℝ) := by
        calc
          |(retained P n : ℝ) - δ * (n : ℝ)| ≤
              |(retained P n : ℝ)| + |-(δ * (n : ℝ))| := by
            rw [sub_eq_add_neg]
            exact abs_add_le (retained P n : ℝ) (-(δ * (n : ℝ)))
          _ = (retained P n : ℝ) + δ * (n : ℝ) := by
            rw [abs_of_nonneg hret, abs_neg, abs_of_nonneg hnonneg]
      _ ≤ (N : ℝ) + δ * (N : ℝ) :=
        add_le_add hr (mul_le_mul_of_nonneg_left hnr hδ.le)
      _ = (1 + δ) * (N : ℝ) := by ring
      _ ≤ _ := le_max_right _ _

/-- Cycle balance gives bounded discrepancy on every proper normal run. -/
theorem selectorBalance_implies_normalDiscrepancy {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbalance : SelectorCycleBalance S) :
    ∀ x, IsNormal x → PositiveDensity (selectorPhysicalFlag S x) →
      BoundedDiscrepancy (selectorPhysicalFlag S x) := by
  intro x hx hp
  obtain ⟨C, hC, N, hN⟩ := selectorNormal_enters_class S x hx
  have hkept := selectorClass_exists_keep S C hC x N hN hp
  obtain ⟨δ, hδ, B, hB⟩ :=
    selectorCycleBalance_word_discrepancy S hbalance C hC
      ⟨prefixList x N, hN⟩ hkept
  exact selector_wordDiscrepancy_to_run S x N δ B hδ (hB _ hN)

private def repeatedWord {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | k + 1 => repeatedWord w k ++ w

private theorem repeatedWord_length {α : Type*} (w : List α) (k : ℕ) :
    (repeatedWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatedWord]
  | succ k ih => simp only [repeatedWord, List.length_append, ih, Nat.succ_mul]

private theorem repeatedWord_closed {α Q : Type*}
    (S : Selector α Q) (s : Q) (w : List α) (h : S.run s w = s) (k : ℕ) :
    S.run s (repeatedWord w k) = s ∧
      (S.select s (repeatedWord w k)).length = k * (S.select s w).length := by
  induction k with
  | zero => simp [repeatedWord]
  | succ k ih =>
      constructor
      · rw [repeatedWord, Selector.run_append, ih.1, h]
      · rw [repeatedWord, Selector.select_append, ih.1, List.length_append,
          ih.2, Nat.succ_mul]

/-- A run with bounded discrepancy has bounded centered count on
every finite physical interval, not just initial segments. -/
theorem discrepancy_interval {P : ℕ → Prop} (δ B : ℝ)
    (hB : ∀ n, |(retained P n : ℝ) - δ * (n : ℝ)| ≤ B)
    (n m : ℕ) :
    |(retained P (n + m) : ℝ) - (retained P n : ℝ) -
        δ * (m : ℝ)| ≤ 2 * B := by
  have he :
      (retained P (n + m) : ℝ) - (retained P n : ℝ) - δ * (m : ℝ) =
        ((retained P (n + m) : ℝ) - δ * ((n + m : ℕ) : ℝ)) -
          ((retained P n : ℝ) - δ * (n : ℝ)) := by
    rw [Nat.cast_add]
    ring
  rw [he]
  calc
    _ ≤ |(retained P (n + m) : ℝ) - δ * ((n + m : ℕ) : ℝ)| +
        |(retained P n : ℝ) - δ * (n : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le ((retained P (n + m) : ℝ) - δ * ((n + m : ℕ) : ℝ))
          (-((retained P n : ℝ) - δ * (n : ℝ))))
    _ ≤ B + B := add_le_add (hB (n + m)) (hB n)
    _ = 2 * B := by ring

/-- A single run with bounded discrepancy on normal input forces
the same ratio on every closed word of its eventual class. -/
theorem selectorClass_discrepancy_cycles {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C)
    (x : ℕ → Fin 2) (hx : IsNormal x) (N : ℕ)
    (hN : S.run S.start (prefixList x N) ∈ C)
    (δ B : ℝ)
    (hB : ∀ n, |(retained (selectorPhysicalFlag S x) n : ℝ) -
      δ * (n : ℝ)| ≤ B) :
    ∀ s ∈ C, ∀ w : List (Fin 2), S.run s w = s →
      ((S.select s w).length : ℝ) = δ * (w.length : ℝ) := by
  intro s hs w hw
  let e : ℝ := ((S.select s w).length : ℝ) - δ * (w.length : ℝ)
  have hrep (k : ℕ) : (k : ℝ) * |e| ≤ 2 * B := by
    let v := repeatedWord w k
    let P : ℕ → Prop := fun n =>
      S.run S.start (prefixList x n) = s ∧
        prefixList (fun j => x (n + j)) v.length = v
    have hd : PositiveDensity P :=
      selectorClass_word_density (by decide) S C hC x hx N hN s hs v
    obtain ⟨n, hn, _⟩ := positiveDensity_rank_exists P hd 0
    have hinterval := discrepancy_interval δ B hB n v.length
    rw [selectorRetained_add, hn.1, hn.2, Nat.cast_add] at hinterval
    have hsel : (S.select s v).length = k * (S.select s w).length :=
      (repeatedWord_closed S s w hw k).2
    have hlen : v.length = k * w.length := repeatedWord_length w k
    rw [hsel, hlen, Nat.cast_mul, Nat.cast_mul] at hinterval
    have he :
        ((retained (selectorPhysicalFlag S x) n : ℝ) +
          (k : ℝ) * ((S.select s w).length : ℝ)) -
          (retained (selectorPhysicalFlag S x) n : ℝ) -
          δ * ((k : ℝ) * (w.length : ℝ)) = (k : ℝ) * e := by
      dsimp [e]
      ring
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    rw [he, abs_mul, abs_of_nonneg hk0] at hinterval
    exact hinterval
  have hezero : e = 0 := by
    by_cases he : e = 0
    · exact he
    · exfalso
      have hpos : 0 < |e| := abs_pos.mpr he
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / |e|)
      exact (not_lt_of_ge (hrep k)) ((div_lt_iff₀ hpos).mp hk)
  exact sub_eq_zero.mp hezero

/-- Requiring bounded discrepancy for every proper normal input
forces cycle balance in every reachable positive-rate terminal class. -/
theorem normalDiscrepancy_implies_selectorBalance {q : ℕ}
    (S : Selector (Fin 2) (Fin q))
    (H : ∀ x, IsNormal x → PositiveDensity (selectorPhysicalFlag S x) →
      BoundedDiscrepancy (selectorPhysicalFlag S x)) :
    SelectorCycleBalance S := by
  intro C hC hreach hkeep
  obtain ⟨u, hu⟩ := hreach
  obtain ⟨x, hx, hword⟩ := normal_extends_word (b := 2) (by decide) u
  have hN : S.run S.start (prefixList x u.length) ∈ C := by
    rw [hword]
    exact hu
  have hp := selectorClass_positiveDensity (by decide) S C hC x hx u.length hN hkeep
  obtain ⟨δ, B, hδ, hB⟩ := H x hx hp
  refine ⟨δ, hδ, ?_⟩
  intro s hs w _ hw
  exact selectorClass_discrepancy_cycles S C hC x hx u.length hN δ B hB s hs w hw

/-- The normal-input bounded-discrepancy clause of cycle
characterization, with exactly the original pre-read flag. -/
theorem selectorCycleBalance_iff_normalDiscrepancy {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) :
    SelectorCycleBalance S ↔ ∀ x, IsNormal x →
      let P := fun n => S.keep (S.run S.start (prefixList x n)) = true
      PositiveDensity P → BoundedDiscrepancy P := by
  exact ⟨selectorBalance_implies_normalDiscrepancy S,
    normalDiscrepancy_implies_selectorBalance S⟩

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectorBalance_implies_normalDiscrepancy
#print axioms Agafonov.Algthermo.discrepancy_interval
#print axioms Agafonov.Algthermo.selectorClass_discrepancy_cycles
#print axioms Agafonov.Algthermo.normalDiscrepancy_implies_selectorBalance
#print axioms Agafonov.Algthermo.selectorCycleBalance_iff_normalDiscrepancy
