import Agafonov.MultiheadHierarchyExpansion
import Agafonov.MultiheadHierarchyDirectionAssembly
import Mathlib.Tactic.Ring

/-!
# External paths for the finite-state hierarchy

The two finite arithmetic lemmas used in the external-report argument
for Theorem 5.1 of Huang, Li, Lutz, and Lutz,
*Multi-Head Finite-State Dimension* (arXiv:2509.22912v2).
-/

namespace Agafonov.MultiheadHierarchyExternalPaths

open scoped BigOperators
open MultiheadSequenceMap
open MultiheadHierarchyDirection
open MultiheadHierarchyDirectionAssembly
open MultiheadHierarchyExpansion
open MultiheadRepairedMachine

/-- The product of an ordered choice word, split at its first letter. -/
private theorem choiceProduct_succ_local {h : ℕ}
    (A : Schedule h) (J : Finset (Fin h)) {e : ℕ}
    (w : Fin (e + 1) → J) :
    choiceProduct A J w =
      A.rate (w 0).val * choiceProduct A J (Fin.tail w) := by
  unfold choiceProduct
  rw [Fin.prod_univ_succ]
  rfl

/-- Replacing each selected prime in a choice product by the larger
prime gives an exact path in the inverse-step relation. -/
theorem choice_inverse_path {h e : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (s : ℕ) (hs : 0 < s)
    (w : Fin e → J) :
    Relation.ReflTransGen
      (inverseStep P.schedule.period P.schedule.rate)
      (s * choiceProduct P.schedule J w)
      (s * P.schedule.period ^ e) := by
  induction e generalizing s with
  | zero =>
      have hprod : choiceProduct P.schedule J w = 1 := by
        simp [choiceProduct]
      rw [hprod, pow_zero, mul_one]
  | succ e ih =>
      rw [choiceProduct_succ_local P.schedule J w]
      let l : Fin h := (w 0).val
      let t : ℕ := choiceProduct P.schedule J (Fin.tail w)
      have htpos : 0 < t := by
        dsimp [t]
        exact choiceProduct_pos P.schedule J (Fin.tail w)
      have hstep :
          inverseStep P.schedule.period P.schedule.rate
            (s * (P.schedule.rate l * t))
            (s * P.schedule.period * t) := by
        constructor
        · exact Nat.mul_pos hs
            (Nat.mul_pos (P.schedule.rate_pos l) htpos)
        · refine ⟨l, ?_, ?_⟩
          · refine ⟨s * t, ?_⟩
            dsimp [l, t]
            ring
          · dsimp [l, t]
            ring
      have htail := ih (s * P.schedule.period)
        (Nat.mul_pos hs P.schedule.period_pos) (Fin.tail w)
      have hpath := Relation.ReflTransGen.head hstep htail
      simpa [l, t, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hpath

/-- A pivot's source index is positive, since its arithmetic
coordinate is a positive nonmultiple of the larger prime. -/
private theorem pivotIndex_pos {h : ℕ}
    (C : MultiheadHierarchyExpansion.BlockData h)
    (i : Fin C.rank) :
    0 < C.pivotIndex i := by
  have hnot : ¬ C.primes.schedule.period ∣ C.pivot (C.rowValue i) :=
    (C.pivot_free i).2
  have hrem :
      C.pivot (C.rowValue i) % C.primes.schedule.period ≠ 0 := by
    intro hz
    exact hnot (Nat.dvd_of_mod_eq_zero hz)
  have hrempos :
      0 < C.pivot (C.rowValue i) % C.primes.schedule.period :=
    Nat.pos_of_ne_zero hrem
  change 0 < freeIndex C.primes.schedule.period
    (C.pivot (C.rowValue i))
  unfold freeIndex
  omega

/-- Outside the inverse closure of the block pivots, changing the
hidden pivot bits does not change the transformed coordinate. This is
the external-image statement in the proof of Theorem 5.1. -/
theorem source_image_eq_outside {h : ℕ}
    (C : MultiheadHierarchyExpansion.BlockData h)
    (u : ℕ → Bool) (a a' : Fin C.rank → Bool) (x : ℕ)
    (hx : x ∉ inverseClosure C.primes.schedule.period
      C.primes.schedule.rate C.direction.val C.d C.b C.n) :
    F C.primes.schedule C.selected (C.source u a) x =
      F C.primes.schedule C.selected (C.source u a') x := by
  classical
  by_cases hxzero : x = 0
  · subst x
    rw [F_zero, F_zero]
    exact
      (C.source_revealed u a 0
        (fun i hi => (Nat.ne_of_gt (pivotIndex_pos C i)) hi)).trans
      (C.source_revealed u a' 0
        (fun i hi => (Nat.ne_of_gt (pivotIndex_pos C i)) hi)).symm
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hxzero
    let e : ℕ := x.factorization C.primes.schedule.period
    let s : ℕ := x / C.primes.schedule.period ^ e
    have hediv : C.primes.schedule.period ^ e ∣ x := by
      apply (Nat.Prime.pow_dvd_iff_le_factorization
        C.primes.period_prime (Nat.ne_of_gt hxpos)).2
      exact le_rfl
    have hspos : 0 < s := by
      dsimp [s]
      exact Nat.div_pos (Nat.le_of_dvd hxpos hediv)
        (pow_pos C.primes.schedule.period_pos e)
    have hnot : ¬ C.primes.schedule.period ∣ s := by
      dsimp [s]
      rintro ⟨v, hv⟩
      have hrep : x =
          (x / C.primes.schedule.period ^ e) *
            C.primes.schedule.period ^ e :=
        (Nat.div_mul_cancel hediv).symm
      have hmore : C.primes.schedule.period ^ (e + 1) ∣ x := by
        refine ⟨v, ?_⟩
        calc
          x = (x / C.primes.schedule.period ^ e) *
              C.primes.schedule.period ^ e := hrep
          _ = (C.primes.schedule.period * v) *
              C.primes.schedule.period ^ e := by rw [hv]
          _ = C.primes.schedule.period ^ (e + 1) * v := by
            rw [pow_succ]
            ring
      have hval :=
        (Nat.Prime.pow_dvd_iff_le_factorization
          C.primes.period_prime (Nat.ne_of_gt hxpos)).1 hmore
      change e + 1 ≤ e at hval
      omega
    have hxrep : x = s * C.primes.schedule.period ^ e := by
      dsimp [s]
      exact (Nat.div_mul_cancel hediv).symm
    rw [hxrep]
    rw [F_expansion C.primes.schedule C.selected
      C.primes.period_prime (C.source u a) s e hspos hnot]
    rw [F_expansion C.primes.schedule C.selected
      C.primes.period_prime (C.source u a') s e hspos hnot]
    apply congrArg xorOver
    funext w
    let k := freeIndex C.primes.schedule.period
      (s * choiceProduct C.primes.schedule C.selected w)
    have hno : ∀ i : Fin C.rank, C.pivotIndex i ≠ k := by
      intro i hi
      change freeIndex C.primes.schedule.period
          (C.pivot (C.rowValue i)) =
        freeIndex C.primes.schedule.period
          (s * choiceProduct C.primes.schedule C.selected w) at hi
      have hleaf := expansion_coordinate_free
        C.primes.schedule C.selected C.primes.period_prime
        s hspos hnot w
      have hpivotfree := C.pivot_free i
      have hcoordinate := congrArg
        (freePosition C.primes.schedule.period) hi
      rw [freePosition_freeIndex C.primes.schedule.period
        (C.pivot (C.rowValue i))
        C.primes.period_prime.two_le
        (fun hz => hpivotfree.2 (Nat.dvd_of_mod_eq_zero hz))] at hcoordinate
      rw [freePosition_freeIndex C.primes.schedule.period
        (s * choiceProduct C.primes.schedule C.selected w)
        C.primes.period_prime.two_le
        (fun hz => hleaf.2 (Nat.dvd_of_mod_eq_zero hz))] at hcoordinate
      have hrow := C.row_mem i
      obtain ⟨hcofactor, hcofactor_not, hrowrep, he, hpivot⟩ :=
        C.representation (C.rowValue i) hrow
      have hpivotSet :
          C.pivot (C.rowValue i) ∈
            pivotSet C.primes.schedule.period C.primes.schedule.rate
              C.direction.val C.d C.b C.n := by
        refine ⟨C.exponent (C.rowValue i),
          C.cofactor (C.rowValue i), he,
          hcofactor, hcofactor_not, ?_, ?_, hpivot⟩
        · rw [← hrowrep]
          exact (C.row_bounds i).1
        · rw [← hrowrep]
          exact (C.row_bounds i).2
      have hpath :
          Relation.ReflTransGen
            (inverseStep C.primes.schedule.period
              C.primes.schedule.rate)
            (C.pivot (C.rowValue i)) x := by
        rw [hcoordinate, hxrep]
        exact choice_inverse_path C.primes C.selected s hspos w
      have hclosure :
          x ∈ inverseClosure C.primes.schedule.period
            C.primes.schedule.rate C.direction.val C.d C.b C.n :=
        ⟨hxpos, C.pivot (C.rowValue i), hpivotSet, hpath⟩
      exact hx hclosure
    exact
      (C.source_revealed u a k hno).trans
      (C.source_revealed u a' k hno).symm

end Agafonov.MultiheadHierarchyExternalPaths

#print axioms Agafonov.MultiheadHierarchyExternalPaths.choice_inverse_path
#print axioms Agafonov.MultiheadHierarchyExternalPaths.source_image_eq_outside
