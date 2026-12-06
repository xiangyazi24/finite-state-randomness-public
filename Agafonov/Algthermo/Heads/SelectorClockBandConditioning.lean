module
public import Agafonov.Algthermo.Heads.SelectorClockBands
public import Agafonov.Algthermo.Heads.ConditionalHitTail
@[expose] public section

/-!
# Conditional physical-clock bands at synchronized rank cuts

The physical occupation tests in *Selection-based multi-head
Kamae–Weiss* (§3.14.10–12) require uniform row tails rather than
unconditional one-point probabilities. Finite stopped-cylinder
masses factor at each common rank cut.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

/-- A later completed band restricted to a prescribed earlier
history has mass at most the earlier cylinder mass times the
shifted fresh-clock band bound. -/
theorem selectorClockBand_cylinder_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (a b H : ℕ) (lo : ℤ) (width : ℕ)
    (u : SelectorClockWords) (hu : selectorClockWordsValid R s a H u) (κ : ℝ≥0∞)
    (hband : fairRootLaw SelectorPairedRoots
      (selectorClockBand R (selectorClockControlsNext R s u) b H (lo-selectorClockWordsDelta u) width) ≤ κ) :
    fairRootLaw SelectorPairedRoots (selectorClockWordEvent R s u ∩ selectorClockBand R s (a+b) H lo width) ≤
      fairRootLaw SelectorPairedRoots (selectorClockWordEvent R s u)*κ := by
  let t := selectorClockControlsNext R s u
  let L := lo-selectorClockWordsDelta u
  let K := {v : SelectorClockWords // selectorClockWordsValid R t b H v ∧
    L ≤ selectorClockWordsDelta v ∧ selectorClockWordsDelta v < L+width}
  let E (v : K) := selectorClockWordEvent R s (u.1++v.val.1,u.2++v.val.2)
  let F (v : K) := selectorClockWordEvent R t v.val
  let μ := fairRootLaw SelectorPairedRoots
  have hcover : selectorClockWordEvent R s u ∩ selectorClockBand R s (a+b) H lo width ⊆ ⋃ v, E v := by
    rintro x ⟨hx,w,hw,hlo,hhi,hxw⟩
    obtain ⟨p,v,he,hp,hv⟩ := selectorClockWords_split R s a b H w hw
    have hxp := selectorClockWordEvent_prefix R s p v x (he ▸ hxw)
    have heq := selectorClockWord_unique R s a H u p hu hp x hx hxp
    subst p
    have hd : selectorClockWordsDelta w = selectorClockWordsDelta u+selectorClockWordsDelta v := by
      rw [he]
      simp only [selectorClockWordsDelta,List.length_append,Nat.cast_add]
      omega
    let k : K := ⟨v,hv,by dsimp [L]; omega,by dsimp [L]; omega⟩
    refine Set.mem_iUnion.mpr ⟨k,?_⟩
    change x ∈ selectorClockWordEvent R s (u.1++v.1,u.2++v.2)
    rw [← he]
    exact hxw
  have hmass (v : K) : μ (E v) = μ (selectorClockWordEvent R s u)*μ (F v) :=
    selectorPairedHistory_append_mass R s.1 s.2 u.1 u.2 v.val.1 v.val.2 a hu.2.2.1 hu.2.2.2
  have hdis : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro v w hne
    exact Set.disjoint_left.mpr (fun x hx hy => hne (Subtype.ext
      (selectorClockWord_unique R t b H v.val w.val v.property.1 w.property.1 x hx hy)))
  have hmeas (v : K) : MeasurableSet (F v) := by
    change MeasurableSet (selectorClockWordEvent R t v.val)
    rw [← selectorClockWordPrescription_eq]
    exact rootPrescription_measurable _
  have hsub : (⋃ v, F v) ⊆ selectorClockBand R t b H L width := by
    intro x hx
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
    exact ⟨v.val,v.property.1,v.property.2.1,v.property.2.2,hv⟩
  calc
    _ ≤ μ (⋃ v, E v) := measure_mono hcover
    _ ≤ ∑' v, μ (E v) := measure_iUnion_le _
    _ = μ (selectorClockWordEvent R s u)*∑' v, μ (F v) := by simp only [hmass,ENNReal.tsum_mul_left]
    _ = μ (selectorClockWordEvent R s u)*μ (⋃ v, F v) := by rw [measure_iUnion hdis hmeas]
    _ ≤ _ := mul_le_mul_right ((measure_mono hsub).trans hband) _

/-- A test stable on the earlier common-rank histories can be
included in the conditional band bound. -/
theorem selectorClockBand_inter_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (a b H : ℕ) (lo : ℤ) (width : ℕ) (κ : ℝ≥0∞)
    (P : Set (SelectorPairedRoots → Fin 2)) (hP : MeasurableSet P)
    (hstable : ∀ u, selectorClockWordsValid R s a H u → ∀ x y,
      x ∈ selectorClockWordEvent R s u → y ∈ selectorClockWordEvent R s u → (x ∈ P ↔ y ∈ P))
    (hbound : ∀ u, selectorClockWordsValid R s a H u → fairRootLaw SelectorPairedRoots
      (selectorClockBand R (selectorClockControlsNext R s u) b H (lo-selectorClockWordsDelta u) width) ≤ κ) :
    fairRootLaw SelectorPairedRoots (P ∩ selectorClockBand R s (a+b) H lo width) ≤
      fairRootLaw SelectorPairedRoots P*κ := by
  let μ := fairRootLaw SelectorPairedRoots
  let B := selectorClockBand R s (a+b) H lo width
  let K := {u : SelectorClockWords // selectorClockWordsValid R s a H u}
  let C (u : K) := selectorClockWordEvent R s u.val
  have hcover : P ∩ B ⊆ ⋃ u, (P ∩ C u) ∩ B := by
    rintro x ⟨hx,hb⟩
    have hb' := hb
    obtain ⟨w,hw,_,_,hxw⟩ := hb'
    obtain ⟨u,v,he,hu,_⟩ := selectorClockWords_split R s a b H w hw
    exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,⟨hx,selectorClockWordEvent_prefix R s u v x (he ▸ hxw)⟩,hb⟩
  have hdis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro u v hne
    exact Set.disjoint_left.mpr (fun x hx hy => hne (Subtype.ext
      (selectorClockWord_unique R s a H u.val v.val u.property v.property x hx hy)))
  have hmeas (u : K) : MeasurableSet (P ∩ C u) := hP.inter (by
    change MeasurableSet (selectorClockWordEvent R s u.val)
    rw [← selectorClockWordPrescription_eq]
    exact rootPrescription_measurable _)
  have hrow (u : K) : μ ((P ∩ C u) ∩ B) ≤ μ (P ∩ C u)*κ := by
    by_cases h : (P ∩ C u).Nonempty
    · obtain ⟨x,hx,hc⟩ := h
      have he : P ∩ C u = C u := Set.Subset.antisymm Set.inter_subset_right
        (fun y hy => ⟨(hstable u.val u.property x y hc hy).mp hx,hy⟩)
      rw [he]
      exact selectorClockBand_cylinder_le R s a b H lo width u.val u.property κ (hbound u.val u.property)
    · rw [Set.not_nonempty_iff_eq_empty.mp h,Set.empty_inter,measure_empty,zero_mul]
  calc
    _ ≤ μ (⋃ u, (P ∩ C u) ∩ B) := measure_mono hcover
    _ ≤ ∑' u, μ ((P ∩ C u) ∩ B) := measure_iUnion_le _
    _ ≤ ∑' u, μ (P ∩ C u)*κ := tsum_le_tsum hrow
    _ = μ (⋃ u, P ∩ C u)*κ := by
      rw [ENNReal.tsum_mul_right,measure_iUnion
        (fun i j h => (hdis h).mono Set.inter_subset_right Set.inter_subset_right) hmeas]
    _ ≤ μ P*κ := mul_le_mul_left (measure_mono (Set.iUnion_subset (fun _ => Set.inter_subset_left))) _

/-- A row of physical-clock bands separated by at least one
fixed rank increment obeys the conditional-hit upper tail. -/
theorem selectorClockBand_row_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (a : ℕ → ℕ) (b H : ℕ) (lo : ℤ) (width : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ) (horder : ∀ i j, i < j → a i+b ≤ a j)
    (hbound : ∀ i u, selectorClockWordsValid R s (a i) H u → fairRootLaw SelectorPairedRoots
      (selectorClockBand R (selectorClockControlsNext R s u) b H (lo-selectorClockWordsDelta u) width) ≤ ENNReal.ofReal κ)
    (n : ℕ) (t : ℝ) :
    fairRootLaw SelectorPairedRoots {x | 2*κ*n+t ≤ (bandHitCount
      (fun i : Fin n => decide (x ∈ selectorClockBand R s (a i.val+b) H lo width)) : ℝ)} ≤
      ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  classical
  let E (i : ℕ) := selectorClockBand R s (a i+b) H lo width
  have hE (i : ℕ) : MeasurableSet (E i) := selectorClockBand_measurable R s _ H lo width
  apply conditionalHitCount_tail_real (fairRootLaw SelectorPairedRoots) E hE κ hκ _ n t
  intro j v
  apply selectorClockBand_inter_le R s (a j) b H lo width (ENNReal.ofReal κ)
    (hitPattern E v) (measurableSet_hitPattern E hE v) _ (hbound j)
  intro u hu x y hx hy
  apply forall_congr'
  intro i
  exact iff_congr (selectorClockBand_stable R s (a i.val+b) (a j) H lo width
    (horder i.val j i.isLt) u hu x y hx hy) Iff.rfl

/-- Uniform row tails follow directly from the classwise completed
physical-time atom, including arbitrary stopped entrances in the
same reached parity class. -/
theorem selectorClockBand_uniformRow {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = p)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) (u v : List (Fin 2 × Fin 2))
    (hu : u.foldl (freeSelectorStep R) z = z) (hv : v.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z u*v.length ≠ selectorFreeCount R z v*u.length) :
    ∃ B : ℕ, 0 < B ∧ ∃ H₀ : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ H ≥ H₀, ∀ N r, ∀ s : SelectorClockPair R D, ∀ a : ℕ → ℕ,
      (∀ i j, i < j → a i+(N*B+r) ≤ a j) → ∀ lo : ℤ, ∀ width n : ℕ, ∀ t : ℝ,
      fairRootLaw SelectorPairedRoots {x |
        2*((width : ℝ)*(A/Real.sqrt ((N : ℝ)+1)))*n+t ≤ (bandHitCount
          (fun i : Fin n => decide (x ∈ selectorClockBand R (selectorClockPairControls R D s)
            (a i.val+(N*B+r)) H lo width)) : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  classical
  obtain ⟨B,hB,H₀,A,hA,hatom⟩ := selectorCompletedClock_atom R C hC D hD hproj hret z hz hk u v hu hv hneq
  refine ⟨B,hB,H₀,A,hA,?_⟩
  intro H hH N r s a horder lo width n t
  apply selectorClockBand_row_tail R (selectorClockPairControls R D s) a (N*B+r) H lo width
    ((width : ℝ)*(A/Real.sqrt ((N : ℝ)+1))) (by positivity) horder _ n t
  intro i w hw
  let s' : SelectorClockPair R D := (selectorClockWordExit R D hD false s.1 (a i) w.1 hw.2.2.1,
    selectorClockWordExit R D hD true s.2 (a i) w.2 hw.2.2.2)
  have he : selectorClockPairControls R D s' = selectorClockControlsNext R (selectorClockPairControls R D s) w :=
    Prod.ext (selectorClockWordExit_control R D hD false s.1 (a i) w.1 hw.2.2.1)
      (selectorClockWordExit_control R D hD true s.2 (a i) w.2 hw.2.2.2)
  rw [← he,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact selectorClockBand_le R (selectorClockPairControls R D s') (N*B+r) H
    (lo-selectorClockWordsDelta w) width _ (hatom H hH N r s')

end Agafonov.Algthermo.Heads
