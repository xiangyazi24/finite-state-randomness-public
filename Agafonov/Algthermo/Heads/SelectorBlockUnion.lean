module
public import Agafonov.Algthermo.Heads.SelectorExitMeasure
@[expose] public section

/-!
# Noncontact capital union for a selector phase block

In the finite union for *Selection-based multi-head Kamae–Weiss*
(§3.9.2), source and target times, their two states, a partial
length, and every gambler configuration are chosen before the
probability bound. The actual configuration is covered by the union.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The capital event for a given guessed two-boundary interface. -/
def selectorBlockExcess {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s midEntry endEntry : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (state : Fin r) (pos : Fin k → ℕ) (g : ℕ → ℕ) (initial : List (Fin 2))
    (lag R p τ N m : ℕ) (T : ℝ) : Set (SelectorCopyRoots → Fin 2) :=
  let read := selectorCopyRoot S s g
  {x | ∃ z, selectorCopyAtRank S s g x (2*(R-lag)) z ∧
    (S.select s (freshQueryWord read x τ)).length = 2*(R-lag+p) ∧
    S.run s (freshQueryWord read x τ) = midEntry ∧
    (S.select s (freshQueryWord read x N)).length = 2*R ∧
    S.run s (freshQueryWord read x N) = endEntry ∧
    (∀ i j, pos i ≤ j → j ≤ pos i+m →
      j < initial.length+z ∨ initial.length+τ ≤ j) ∧
    T ≤ (blockTrace G (initial++freshQueryWord read x N) state pos
      (prefixList (fun i => freshQueryTape read x (N+i)) m)).factors.prod}

/-- The union over every bounded interface and configuration
costs only the cardinality of the deterministic index set. -/
theorem selectorBlockExcess_tail {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (g : ℕ → ℕ)
    (initial : List (Fin 2)) (a R p U : ℕ) (hp : 0 < p) (hlag : p < g a)
    (hspace : a+2*g a < R) (hflat : ∀ j, a ≤ j → j ≤ R+p → g j = g a)
    (T : ℝ) (hT : 0 < T) :
    fairRootLaw SelectorCopyRoots {x | ∃ τ N m, τ ≤ N ∧ N ≤ U ∧ m ≤ 2*p ∧
      ∃ midEntry endEntry state pos, (∀ i, pos i ≤ initial.length+U) ∧
        x ∈ selectorBlockExcess S s midEntry endEntry G state pos g initial (g a) R p τ N m T} ≤
      ((U+1 : ℕ) : ℝ≥0∞)^2*((2*p+1 : ℕ) : ℝ≥0∞)*(q : ℝ≥0∞)^2*
        (r : ℝ≥0∞)*((initial.length+U+1 : ℕ) : ℝ≥0∞)^k*ENNReal.ofReal (1/T) := by
  let D := Fin (U+1) × Fin (U+1) × Fin (2*p+1) × Fin q × Fin q × Fin r ×
    (Fin k → Fin (initial.length+U+1))
  let E (d : D) : Set (SelectorCopyRoots → Fin 2) :=
    let (τ,N,m,midEntry,endEntry,state,pos) := d
    {x | τ.val ≤ N.val ∧ x ∈ selectorBlockExcess S s midEntry endEntry G state
      (fun i => (pos i).val) g initial (g a) R p τ.val N.val m.val T}
  have hrow (d : D) : fairRootLaw SelectorCopyRoots (E d) ≤ ENNReal.ofReal (1/T) := by
    rcases d with ⟨τ,N,m,midEntry,endEntry,state,pos⟩
    by_cases h : τ.val ≤ N.val
    · have hsub : E (τ,N,m,midEntry,endEntry,state,pos) ⊆
          selectorBlockExcess S s midEntry endEntry G state
            (fun i => (pos i).val) g initial (g a) R p τ.val N.val m.val T := by
        intro x hx
        exact hx.2
      apply (measure_mono hsub).trans
      exact selectorExitCapital_tail_atRank S s midEntry endEntry G state
        (fun i => (pos i).val) g initial a R p τ.val N.val m.val hp hlag hspace hflat h
        (Nat.le_of_lt_succ m.isLt) T hT
    · have he : E (τ,N,m,midEntry,endEntry,state,pos) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => h hx.1)
      rw [he,measure_empty]
      exact zero_le
  have hsub : {x | ∃ τ N m, τ ≤ N ∧ N ≤ U ∧ m ≤ 2*p ∧
      ∃ midEntry endEntry state pos, (∀ i, pos i ≤ initial.length+U) ∧
        x ∈ selectorBlockExcess S s midEntry endEntry G state pos g initial (g a) R p τ N m T} ⊆
      ⋃ d, E d := by
    rintro x ⟨τ,N,m,hτ,hN,hm,midEntry,endEntry,state,pos,hpos,hx⟩
    exact Set.mem_iUnion.mpr ⟨(⟨τ,by omega⟩,⟨N,by omega⟩,⟨m,by omega⟩,midEntry,endEntry,state,
      fun i => ⟨pos i,Nat.lt_succ_of_le (hpos i)⟩),hτ,hx⟩
  have hcard : Fintype.card D = (U+1)^2*(2*p+1)*q^2*r*(initial.length+U+1)^k := by
    simp only [D,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,pow_two]
    ac_rfl
  calc
    _ ≤ ∑ d, fairRootLaw SelectorCopyRoots (E d) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _d : D, ENNReal.ofReal (1/T) := Finset.sum_le_sum (fun d _ => hrow d)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
      push_cast
      rfl

end
end Agafonov.Algthermo.Heads
