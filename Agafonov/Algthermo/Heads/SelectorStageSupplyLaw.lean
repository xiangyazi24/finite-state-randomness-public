module
public import Agafonov.Algthermo.Heads.SelectorPhysicalFreshWindow
public import Agafonov.Algthermo.Heads.SelectorPhysicalRangeTransfer
@[expose] public section

/-!
# Retained supply in raw and aligned-copy physical windows

The stage supply in *Selection-based multi-head Kamae–Weiss*
(§3.14.9, §3.14.16) requires lower retained counts in long
intervals of either kind. The common original closed class has
one positive retained drift, and the matching-cylinder law
transfers its lower-tail estimate to each prescribed interval.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

/-- A raw matched window inherits a lower retained-count tail. -/
theorem selectorFreshWindow_supply_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s : Fin q × Fin 2) (a l H n : ℕ) (hH : a+n ≤ H)
    (δ : ℝ) (bound : ℝ≥0∞)
    (hfree : fairRootLaw SelectorPairedRoots {y | (selectorFreeCount R s (selectorPairedWord R s false y n) : ℝ) ≤
      δ*n/2} ≤ bound)
    (bad : Set (ℕ → Fin 2))
    (hmatch : ∀ raw ∈ bad, ∃ w : List (Fin 2 × Fin 2), w.length = n ∧
      SelectorFreshWindowMatch R (tape raw) raw s w a l H ∧
      (retained (adaptiveFlag R (tape raw)) (a+n) : ℝ)-(retained (adaptiveFlag R (tape raw)) a : ℝ) ≤ δ*n/2) :
    fairRootLaw ℕ bad ≤ bound := by
  apply (selectorFreshWindow_test_le R tape s a l H n hH
    (fun w => (selectorFreeCount R s w : ℝ) ≤ δ*n/2) bad ?_).trans hfree
  intro raw hraw
  obtain ⟨w,hlen,hm,hcount⟩ := hmatch raw hraw
  let x := tape raw
  have hstate := selectorPhysicalHistory_state R x (fun j => raw (H+2*(j-a))) a n false
  rw [← hlen,← hm.word,← hm.state] at hstate
  have he := (selectorFreeReadState_vertex_count R s false w).2
  have H' : selectorFreeCount R s w+retained (adaptiveFlag R x) a = retained (adaptiveFlag R x) (a+n) := by
    have H₀ := hstate.2.1
    rw [hlen] at H₀
    simp only [Bool.toNat_false,Nat.zero_add] at H₀ he
    omega
  have hreal : (selectorFreeCount R s w : ℝ)+retained (adaptiveFlag R x) a = retained (adaptiveFlag R x) (a+n) := by exact_mod_cast H'
  exact ⟨w,hlen,by linarith,hm⟩

/-- The middle of a matched copied phase has the same lower
retained-count bound in its front marginal. -/
theorem selectorCopyPhase_supply_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s t : Fin q × Fin 2)
    (a b l m H k cap N M : ℕ) (δ : ℝ) (bound : ℝ≥0∞)
    (hfree : fairRootLaw SelectorPairedRoots {y | (selectorFreeCount R t (selectorPairedWord R t true y M) : ℝ) ≤ δ*M/2} ≤ bound)
    (P : Set (ℕ → Fin 2))
    (hmatch : ∀ raw ∈ P, ∃ w : SelectorClockWords, w.1.length = N ∧ w.2.length = M ∧
      selectorClockWordsValid R (s,t) k cap w ∧ a+N ≤ b ∧ b+M ≤ H ∧
      SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H ∧
      (retained (adaptiveFlag R (tape raw)) (b+M) : ℝ)-(retained (adaptiveFlag R (tape raw)) b : ℝ) ≤ δ*M/2) :
    fairRootLaw ℕ P ≤ bound := by
  let test : Set (SelectorPairedRoots → Fin 2) :=
    {y | (selectorFreeCount R t (selectorPairedWord R t true y M) : ℝ) ≤ δ*M/2}
  apply (selectorPhysicalClockTransfer_le R tape s t a b l m H k cap P test
    (fun w => w.1.length = N ∧ w.2.length = M) ?_ ?_).trans hfree
  · intro raw hraw
    obtain ⟨w,hN,hM,hw,ha,hb,hm,_⟩ := hmatch raw hraw
    exact ⟨w,⟨hN,hM⟩,hw,hN.symm ▸ ha,hM.symm ▸ hb,hm⟩
  · intro raw hraw w hlen hw _ _ hm y hy
    obtain ⟨v,_,_,hv,_,_,hmv,hcount⟩ := hmatch raw hraw
    let x := tape raw
    have hstate := selectorPhysicalHistory_state R x (fun j => raw (H+2*(j-b)+1)) b M true
    have hword : w.2 = selectorPhysicalHistory R x (fun j => raw (H+2*(j-b)+1)) b M := by
      conv_lhs => rw [hm.frontWord,hlen.2]
    rw [← hword,← hm.frontState] at hstate
    have he := (selectorFreeReadState_vertex_count R t true w.2).2
    have H' : selectorFreeCount R t w.2+retained (adaptiveFlag R x) b = retained (adaptiveFlag R x) (b+M) := by
      have H₀ := hstate.2.1
      omega
    have hreal : (selectorFreeCount R t w.2 : ℝ)+retained (adaptiveFlag R x) b = retained (adaptiveFlag R x) (b+M) := by exact_mod_cast H'
    have hy' := hy.2
    rw [hlen.2] at hy'
    change (selectorFreeCount R t (selectorPairedWord R t true y M) : ℝ) ≤ δ*M/2
    rw [hy']
    linarith

/-- A positive retained drift gives a uniform exponential lower
supply tail, on sufficiently long complete free windows. -/
theorem selectorPairedCount_supply_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (t : Fin q × Fin 2) (ht : t ∈ C) (hk : R.accepts t.1 = true) :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ ∃ n₀ : ℕ, ∀ s ∈ C, ∀ p : Bool, ∀ n ≥ n₀,
      fairRootLaw SelectorPairedRoots {x | (selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ) ≤ δ*n/2} ≤
        ENNReal.ofReal (Real.exp (-γ*n)) := by
  obtain ⟨δ,hδ,M,B,hM,hB,H⟩ := selectorPairedCount_drift_tail R C hC t ht hk
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max 1 (8*M/δ))
  refine ⟨δ,δ^2/(32*B^2),hδ,by positivity,n₀,?_⟩
  intro s hs p n hn
  have hnR : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) < n := (lt_of_le_of_lt (le_max_left _ _) hn₀).trans_le hnR
  have hτ : 0 < δ*(n : ℝ)/4 := by positivity
  have hM' : 2*M < δ*(n : ℝ)/4 := by
    have h := ((le_max_right (1 : ℝ) (8*M/δ)).trans_lt hn₀).trans_le hnR
    have h' := (div_lt_iff₀ hδ).mp h
    linarith
  have hsub : {x : SelectorPairedRoots → Fin 2 | (selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ) ≤ δ*n/2} ⊆
      {x | δ*(n : ℝ)/4+2*M < (-1 : ℝ)*((selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ)-δ*n)} := by
    intro x hx
    change (selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ) ≤ δ*n/2 at hx
    change δ*(n : ℝ)/4+2*M < (-1 : ℝ)*((selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ)-δ*n)
    linarith only [hx,hM']
  refine ((measure_mono hsub).trans (H s hs p n (by exact_mod_cast (show (0 : ℝ) < n by linarith))
    (δ*(n : ℝ)/4) (-1) hτ (by norm_num))).trans_eq ?_
  congr 2
  have hnpos : (0 : ℝ) < n := by linarith
  field_simp [hB.ne',hnpos.ne']
  ring

end Agafonov.Algthermo.Heads
