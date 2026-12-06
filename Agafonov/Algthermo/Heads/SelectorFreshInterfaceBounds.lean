module
public import Agafonov.Algthermo.Heads.SelectorStageSupplyLaw
public import Agafonov.Algthermo.Heads.SelectorGatedPhysicalMatch
@[expose] public section

/-!
# Uniform retained supply for all raw windows in a geometric stage

The raw-window stage test in *Selection-based multi-head
Kamae–Weiss* (§3.14.9, §3.14.16) fixes only a finite control,
physical start, trailer position and duration. Unioning those
choices makes the lower supply estimate available at every later
data-dependent raw-window selection.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

/-- A finite raw-window interface in an absolute physical horizon. -/
abbrev SelectorFreshInterface (q H : ℕ) := (Fin q × Fin 2) × Fin (H+1) × Fin (H+1) × Fin (H+1)

/-- A failed long-window retained supply estimate on a fixed matched interface. -/
def selectorFreshInterfaceBad {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (C : Finset (Fin q × Fin 2))
    (H minLen : ℕ) (δ : ℝ) (tape : (ℕ → Fin 2) → ℕ → Fin 2) (θ : SelectorFreshInterface q H) : Set (ℕ → Fin 2) :=
  let s := θ.1
  let a := θ.2.1.val
  let l := θ.2.2.1.val
  let n := θ.2.2.2.val
  {raw | s ∈ C ∧ minLen ≤ n ∧ a+n ≤ H ∧
    ∃ w : List (Fin 2 × Fin 2), w.length = n ∧ SelectorFreshWindowMatch R (tape raw) raw s w a l H ∧
      (retained (adaptiveFlag R (tape raw)) (a+n) : ℝ)-(retained (adaptiveFlag R (tape raw)) a : ℝ) ≤ δ*n/2}

/-- The probability of any failed matched fresh window is bounded
by a cubic interface factor times the uniform exponential tail. -/
theorem selectorFreshInterfaceBad_class_bound {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ ∃ n₀ : ℕ, ∀ H minLen : ℕ, n₀ ≤ minLen →
      ∀ tape : (ℕ → Fin 2) → ℕ → Fin 2,
      fairRootLaw ℕ (⋃ θ : SelectorFreshInterface q H, selectorFreshInterfaceBad R C H minLen δ tape θ) ≤
        (q : ℝ≥0∞)*2*((H+1 : ℕ) : ℝ≥0∞)^3*ENNReal.ofReal (Real.exp (-γ*minLen)) := by
  obtain ⟨δ,γ,hδ,hγ,n₀,hsupply⟩ := selectorPairedCount_supply_tail R C hC z hz hk
  refine ⟨δ,γ,hδ,hγ,n₀,?_⟩
  intro H minLen hmin tape
  let B := ENNReal.ofReal (Real.exp (-γ*minLen))
  have hrow (θ : SelectorFreshInterface q H) : fairRootLaw ℕ (selectorFreshInterfaceBad R C H minLen δ tape θ) ≤ B := by
    let s := θ.1
    let a := θ.2.1.val
    let l := θ.2.2.1.val
    let n := θ.2.2.2.val
    let P := selectorFreshInterfaceBad R C H minLen δ tape θ
    by_cases h : P.Nonempty
    · obtain ⟨raw,hraw⟩ := h
      have hs : s ∈ C := hraw.1
      have hn : minLen ≤ n := hraw.2.1
      have hH : a+n ≤ H := hraw.2.2.1
      have hfree := hsupply s hs false n (hmin.trans hn)
      have htail : ENNReal.ofReal (Real.exp (-γ*n)) ≤ B := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have H' : (minLen : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith only [mul_le_mul_of_nonneg_left H' hγ.le]
      exact selectorFreshWindow_supply_le R tape s a l H n hH δ B (hfree.trans htail) P (fun raw h => h.2.2.2)
    · change fairRootLaw ℕ P ≤ B
      rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact zero_le
  calc
    _ ≤ ∑ θ : SelectorFreshInterface q H, fairRootLaw ℕ (selectorFreshInterfaceBad R C H minLen δ tape θ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _θ : SelectorFreshInterface q H, B := Finset.sum_le_sum (fun θ _ => hrow θ)
    _ = _ := by
      simp only [SelectorFreshInterface,Fintype.card_prod,Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.cast_mul,pow_succ,pow_zero,B]
      norm_num only [Nat.cast_ofNat]
      ring

/-- Any raw physical subinterval of an open stage matches its
complete free history in the fixed quiet corridor. -/
theorem selectorGatedTape_freshWindowMatch {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j) (a n : ℕ)
    (ha : corridorStageStart K (j+1) ≤ a) (hn : a+n ≤ corridorStageStart K (j+1)+corridorStageWidth K (j+1)) :
    let x := selectorGatedTape R K M P u raw
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let H := A+W
    corridorStageGate K M (j+1) ((R.run x A).2 0) → (∀ i < n, x (a+i) = raw (a+i)) →
      ∃ w : List (Fin 2 × Fin 2), w.length = n ∧ SelectorFreshWindowMatch R x raw (selectorFreeState R x a) w a ((R.run x a).2 0) H := by
  intro x A W H hgate hraw
  let w := selectorPhysicalHistory R x (fun j => raw (H+2*(j-a))) a n
  have hlen : w.length = n := selectorPhysicalHistory_length _ _ _ _ _
  have hquiet := corridorStageGate_quiet K M j ((R.run x A).2 0) hM hK hgate
  have hpos : (R.run x (a+n)).2 0 ≤ (R.run x A).2 0+W := by
    have H := selectorPhysicalPosition_growth R x A (a+n-A)
    rw [Nat.add_sub_of_le (by omega : A ≤ a+n)] at H
    omega
  refine ⟨w,hlen,rfl,rfl,?_,?_,?_,?_⟩
  · rw [hlen]
  · rw [hlen]
    have H := (hquiet.2.2 W le_rfl).2
    omega
  · intro i hlo hhi
    rw [hlen] at hhi
    have hl := (selectorPhysicalPosition_monotone R x ha).trans hlo.le
    have H := selectorGatedTape_corridor_fresh R K M P j ((R.run x A).2 0) hM hK u raw hu hgate
      (i-(R.run x A).2 0) (by omega)
    rwa [Nat.add_sub_of_le hl] at H
  · intro i hi
    exact hraw i (hlen ▸ hi)

end
end Agafonov.Algthermo.Heads
