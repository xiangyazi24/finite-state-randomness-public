module
public import Agafonov.Algthermo.AffinePhaseCuts
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
@[expose] public section

/-!
# Affine phase boundaries

An exact affine partition and its nominal scaled partition agree outside
uniformly bounded integer neighborhoods of the nominal cuts. This is the
boundary estimate used in Lemma R of the affine Kamae–Weiss proof (note 35,
§3.4.2).
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo

noncomputable section

/-- The nominal cuts of the exact phase family, restricted to the interior
of the unit interval. -/
def nominalPhaseCuts (P : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact (P.image Prod.fst).filter (fun x => 0 < x ∧ x < 1)

/-- The integer sample points within a fixed radius of any scaled phase cut. -/
def phaseBoundaryPoints (Q : Finset ℝ) (N B : ℕ) : Finset ℕ := by
  classical
  exact Q.biUnion fun p =>
    (Finset.Icc 1 N).filter (fun t => |(t : ℝ) - (N : ℝ) * p| ≤ B)

/-- A real interval of integer radius B contains at most 2B+1 integers. -/
theorem integerNeighborhood_card (I : Finset ℕ) (x : ℝ) (B : ℕ) :
    ((I.filter fun (t : ℕ) => |(t : ℝ) - x| ≤ (B : ℝ)).card : ℕ) ≤ 2 * B + 1 := by
  classical
  let L : ℤ := ⌊x⌋ - (B : ℤ)
  let U : ℤ := ⌊x⌋ + (B : ℤ)
  have hcast : ((I.filter fun (t : ℕ) => |(t : ℝ) - x| ≤ (B : ℝ)).card : ℕ) ≤
      (Finset.Icc L U).card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ => (t : ℤ))
    · intro t ht
      have hh := abs_le.mp (Finset.mem_filter.mp ht).2
      apply Finset.mem_Icc.mpr
      constructor
      · have hlo : ((L : ℤ) : ℝ) ≤ (t : ℝ) := by
          push_cast [L]
          linarith [Int.floor_le x]
        exact_mod_cast hlo
      · have hle : (t : ℤ) - (B : ℤ) ≤ ⌊x⌋ := by
          apply Int.le_floor.mpr
          push_cast
          linarith
        dsimp [U]
        omega
    · intro a _ b _ hab
      change (a : ℤ) = (b : ℤ) at hab
      exact Int.ofNat_inj.mp hab
  refine hcast.trans ?_
  rw [Int.card_Icc]
  dsimp [L, U]
  omega

/-- The number of boundary points is independent of the sample horizon for
fixed cuts and radius. -/
theorem phaseBoundaryPoints_card (Q : Finset ℝ) (N B : ℕ) :
    (phaseBoundaryPoints Q N B).card ≤ Q.card * (2 * B + 1) := by
  classical
  unfold phaseBoundaryPoints
  calc
    _ ≤ ∑ p ∈ Q, ((Finset.Icc 1 N).filter fun (t : ℕ) =>
        |(t : ℝ) - (N : ℝ) * p| ≤ (B : ℝ)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Q, (2 * B + 1) := by
      exact Finset.sum_le_sum fun p _ =>
        integerNeighborhood_card (Finset.Icc 1 N) ((N : ℝ) * p) B
    _ = _ := by simp

/-- A bounded displacement of a cut does not change the side of a point
outside the cut's boundary neighborhood. -/
private theorem cutSide_of_far {x y d B : ℝ} (hfar : B < |x - y|)
    (hd : |d| ≤ B) : (x ≤ y + d ↔ x ≤ y) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  by_cases hx : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hfar
    exact iff_of_true (by linarith) hx
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hx))] at hfar
    exact iff_of_false (by linarith) hx

/-- Away from the endpoints and the interior nominal cut neighborhoods,
exact affine cuts determine the same equivalence relation as the nominal
phase cuts. -/
theorem exactPhaseCutAgreement_iff_nominal (P : Finset (ℝ × ℝ)) (N B s t : ℕ)
    (hδ : ∀ q ∈ P, |q.2| ≤ (B : ℝ))
    (hs : s ∈ Finset.Icc 1 N) (ht : t ∈ Finset.Icc 1 N)
    (hs' : s ∉ phaseBoundaryPoints (insert 0 (insert 1 (nominalPhaseCuts P))) N B)
    (ht' : t ∉ phaseBoundaryPoints (insert 0 (insert 1 (nominalPhaseCuts P))) N B) :
    phaseCutAgreement (exactPhaseCuts P N) s t ↔
      phaseCutAgreement (exactPhaseCuts ((nominalPhaseCuts P).image (fun p => (p, 0))) N)
        s t := by
  classical
  let Q := insert 0 (insert 1 (nominalPhaseCuts P))
  have far (u : ℕ) (hu : u ∈ Finset.Icc 1 N)
      (hu' : u ∉ phaseBoundaryPoints Q N B) (p : ℝ) (hp : p ∈ Q) :
      (B : ℝ) < |(u : ℝ) - (N : ℝ) * p| := by
    apply lt_of_not_ge
    intro h
    exact hu' (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hu, h⟩⟩)
  have shift (q : ℝ × ℝ) (hq : q ∈ P) (hqi : q.1 ∈ nominalPhaseCuts P) :
      (((s : ℝ) ≤ (N : ℝ) * q.1 + q.2 ↔ (t : ℝ) ≤ (N : ℝ) * q.1 + q.2) ↔
        ((s : ℝ) ≤ (N : ℝ) * q.1 ↔ (t : ℝ) ≤ (N : ℝ) * q.1)) := by
    have hmem : q.1 ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqi)
    rw [cutSide_of_far (far s hs hs' q.1 hmem) (hδ q hq),
      cutSide_of_far (far t ht ht' q.1 hmem) (hδ q hq)]
  have outside (u : ℕ) (hu : u ∈ Finset.Icc 1 N)
      (hu' : u ∉ phaseBoundaryPoints Q N B) (q : ℝ × ℝ) (hq : q ∈ P) :
      (q.1 ≤ 0 → ¬ (u : ℝ) ≤ (N : ℝ) * q.1 + q.2) ∧
      (1 ≤ q.1 → (u : ℝ) ≤ (N : ℝ) * q.1 + q.2) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hδ q hq)
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    constructor
    · intro hq0
      have hf := far u hu hu' 0 (Finset.mem_insert_self _ _)
      simp only [mul_zero, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ u from Nat.cast_nonneg u)] at hf
      have hm : (N : ℝ) * q.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN hq0
      linarith
    · intro hq1
      have hf := far u hu hu' 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have huN : (u : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hu).2
      simp only [mul_one, abs_of_nonpos (sub_nonpos.mpr huN)] at hf
      have hm : (N : ℝ) ≤ (N : ℝ) * q.1 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 hN
      linarith
  constructor
  · intro H x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    have hqi : a.1 ∈ nominalPhaseCuts P := he.symm ▸ hp
    have h := H ((N : ℝ) * a.1 + a.2) (Finset.mem_image_of_mem _ ha)
    simpa only [he, add_zero] using (shift a ha hqi).mp h
  · intro H x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    by_cases hqi : 0 < q.1 ∧ q.1 < 1
    · have hm : q.1 ∈ nominalPhaseCuts P :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq, hqi⟩
      apply (shift q hq hm).mpr
      have hmem : (N : ℝ) * q.1 ∈
          exactPhaseCuts ((nominalPhaseCuts P).image (fun p => (p, 0))) N := by
        unfold exactPhaseCuts
        exact Finset.mem_image.mpr ⟨(q.1, 0), Finset.mem_image.mpr ⟨q.1, hm, rfl⟩,
          add_zero _⟩
      exact H _ hmem
    · by_cases h0 : q.1 ≤ 0
      · exact iff_of_false ((outside s hs hs' q hq).1 h0) ((outside t ht ht' q hq).1 h0)
      · have h1 : 1 ≤ q.1 := le_of_not_gt fun hlt => hqi ⟨lt_of_not_ge h0, hlt⟩
        exact iff_of_true ((outside s hs hs' q hq).2 h1) ((outside t ht ht' q hq).2 h1)

end

end Agafonov.Algthermo.Affine
