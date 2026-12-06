module
public import Agafonov.Algthermo.Heads.SelectorLagAtoms
public import Agafonov.Algthermo.Heads.FairRootFiber
@[expose] public section

/-!
# Transferring a lag band bound to earlier observations

For the occupation estimate of *Selection-based multi-head
Kamae–Weiss* (§3.9.3), the next band's conditional estimate
holds on every stopped word. Any event determined by that
stopping word can be included by summing the disjoint cylinders.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Function MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

/-- Event that the copied delay is inside the given half-open
band of integer durations. -/
def selectorPairLagBand {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a p b w : ℕ) : Set (SelectorCopyRoots → Fin 2) :=
  {x | ∃ m, b ≤ m ∧ m < b+w ∧ selectorPairLag S s g x a p m}

/-- A specified retained physical time depends on finitely many
possible cylinders, hence is measurable. -/
theorem measurableSet_selectorCopyAtRank {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (r n : ℕ) : MeasurableSet {x | selectorCopyAtRank S s g x r n} := by
  let W := {w : List (Fin 2) // w.length = n ∧ selectorRankStop S s r w}
  let C (w : W) : Set (SelectorCopyRoots → Fin 2) :=
    {x | freshQueryWord (selectorCopyRoot S s g) x w.val.length = w.val}
  have hEq : {x | selectorCopyAtRank S s g x r n} = ⋃ w, C w := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro hx
      let u := freshQueryWord (selectorCopyRoot S s g) x n
      have hlen : u.length = n := by
        unfold u
        rw [← freshQueryTape_word (selectorCopyRoot S s g) x n]
        exact prefix_length _ _
      exact ⟨⟨u,hlen,hx⟩,by change freshQueryWord _ _ u.length = u; rw [hlen]⟩
    · rintro ⟨w,hw⟩
      change freshQueryWord (selectorCopyRoot S s g) x w.val.length = w.val at hw
      rw [w.property.1] at hw
      unfold selectorCopyAtRank
      exact hw.symm ▸ w.property.2
  rw [hEq]
  exact MeasurableSet.iUnion (fun w => measurableSet_of_finite_root_read
    (selectorCopyQueries S s g w.val) (C w) (selectorCopyCylinder_finite S s g w.val))

/-- A band of physical durations is a measurable countable union
of pairs of retained-time conditions. -/
theorem measurableSet_selectorPairLagBand {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a p b w : ℕ) : MeasurableSet (selectorPairLagBand S s g a p b w) := by
  have he : selectorPairLagBand S s g a p b w =
      ⋃ m : {m : ℕ // b ≤ m ∧ m < b+w}, ⋃ n : ℕ,
        {x | selectorCopyAtRank S s g x (2*(a+p)) n} ∩
          {x | selectorCopyAtRank S s g x (2*(a+2*p)) (n+m.val)} := by
    ext x
    simp only [selectorPairLagBand,selectorPairLag,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m,hl,hh,n,h₁,h₂⟩
      exact ⟨⟨m,hl,hh⟩,n,h₁,h₂⟩
    · rintro ⟨m,n,h₁,h₂⟩
      exact ⟨m.val,m.property.1,m.property.2,n,h₁,h₂⟩
  rw [he]
  exact MeasurableSet.iUnion (fun m => MeasurableSet.iUnion (fun n =>
    (measurableSet_selectorCopyAtRank S s g _ n).inter (measurableSet_selectorCopyAtRank S s g _ (n+m.val))))

/-- A preceding lag band is constant on every strictly later
stopped cylinder. -/
theorem selectorPairLagBand_congr_stop {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a p b w R N : ℕ) (hR : 2*(a+2*p) < R)
    (x y : SelectorCopyRoots → Fin 2)
    (hx : selectorCopyAtRank S s g x R N) (hy : selectorCopyAtRank S s g y R N)
    (he : freshQueryWord (selectorCopyRoot S s g) x N =
      freshQueryWord (selectorCopyRoot S s g) y N) :
    x ∈ selectorPairLagBand S s g a p b w ↔ y ∈ selectorPairLagBand S s g a p b w := by
  have H (x y : SelectorCopyRoots → Fin 2) (hx : selectorCopyAtRank S s g x R N)
      (he : freshQueryWord (selectorCopyRoot S s g) x N = freshQueryWord (selectorCopyRoot S s g) y N) :
      x ∈ selectorPairLagBand S s g a p b w → y ∈ selectorPairLagBand S s g a p b w := by
    rintro ⟨m,hl,hh,n,h₁,h₂⟩
    obtain ⟨t,ht,hcut⟩ := selectorCopyAtRank_exists_before S s g x _ R N hR hx
    have heq := selectorCopyAtRank_unique S s g x _ t (n+m) hcut h₂
    have hlt : n+m < N := by omega
    exact ⟨m,hl,hh,n,(selectorCopyAtRank_congr_prefix S s g x y N _ n (by omega) he).mp h₁,
      (selectorCopyAtRank_congr_prefix S s g x y N _ (n+m) hlt.le he).mp h₂⟩
  exact ⟨H x y hx he,H y x hy he.symm⟩

/-- A conditional band estimate on stopping cylinders transfers
to any measurable event constant on each such cylinder. -/
theorem selectorPairLagBand_inter_le {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a p b w : ℕ) (hp : 0 < p)
    (P : Set (SelectorCopyRoots → Fin 2)) (hP : MeasurableSet P) (κ : ℝ≥0∞)
    (hstable : ∀ v, selectorRankStop S s (2*a) v → ∀ (x y : SelectorCopyRoots → Fin 2),
      freshQueryWord (selectorCopyRoot S s g) x v.length = v →
      freshQueryWord (selectorCopyRoot S s g) y v.length = v → (x ∈ P ↔ y ∈ P))
    (hbound : ∀ v, selectorRankStop S s (2*a) v →
      fairRootLaw SelectorCopyRoots ({x | freshQueryWord (selectorCopyRoot S s g) x v.length = v} ∩
        selectorPairLagBand S s g a p b w) ≤
        fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v}*κ) :
    fairRootLaw SelectorCopyRoots (P ∩ selectorPairLagBand S s g a p b w) ≤
      fairRootLaw SelectorCopyRoots P*κ := by
  let μ := fairRootLaw SelectorCopyRoots
  let B := selectorPairLagBand S s g a p b w
  let U := {v : List (Fin 2) // selectorRankStop S s (2*a) v}
  let C (u : U) : Set (SelectorCopyRoots → Fin 2) :=
    {x | freshQueryWord (selectorCopyRoot S s g) x u.val.length = u.val}
  have hcover : P ∩ B ⊆ ⋃ u, (P ∩ C u) ∩ B := by
    rintro x ⟨h₀,hb⟩
    have hb' := hb
    obtain ⟨m,hl,hh,n,hn,hm⟩ := hb'
    obtain ⟨t,_,ht⟩ := selectorCopyAtRank_exists_before S s g x (2*a) (2*(a+p)) n
      (by omega) hn
    let v := freshQueryWord (selectorCopyRoot S s g) x t
    have hv : v.length = t := by
      unfold v
      rw [← freshQueryTape_word (selectorCopyRoot S s g) x t]
      exact prefix_length _ _
    apply Set.mem_iUnion.mpr
    exact ⟨⟨v,ht⟩,⟨h₀,by change freshQueryWord _ _ v.length = v; rw [hv]⟩,hb⟩
  have hdis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro u v hne
    apply Set.disjoint_left.mpr
    intro x hu hv
    have H := Set.disjoint_left.mp (selectorRankStop_cylinders_disjoint S s _ u.val v.val
      u.property v.property (fun h => hne (Subtype.ext h)))
    exact H ((freshQueryTape_word _ _ _).trans hu) ((freshQueryTape_word _ _ _).trans hv)
  have hm (u : U) : MeasurableSet (P ∩ C u) :=
    hP.inter (measurableSet_of_finite_root_read (selectorCopyQueries S s g u.val)
      (C u) (selectorCopyCylinder_finite S s g u.val))
  have hrow (u : U) : μ ((P ∩ C u) ∩ B) ≤ μ (P ∩ C u)*κ := by
    by_cases h : (P ∩ C u).Nonempty
    · obtain ⟨x,hx,hc⟩ := h
      have he : P ∩ C u = C u := Set.Subset.antisymm Set.inter_subset_right
        (fun y hy => ⟨(hstable u.val u.property x y hc hy).mp hx,hy⟩)
      rw [he]
      exact hbound u.val u.property
    · rw [Set.not_nonempty_iff_eq_empty.mp h,Set.empty_inter,measure_empty,zero_mul]
  calc
    _ ≤ μ (⋃ u, (P ∩ C u) ∩ B) := measure_mono hcover
    _ ≤ ∑' u, μ ((P ∩ C u) ∩ B) := measure_iUnion_le _
    _ ≤ ∑' u, μ (P ∩ C u)*κ := tsum_le_tsum hrow
    _ = μ (⋃ u, P ∩ C u)*κ := by
      rw [ENNReal.tsum_mul_right,measure_iUnion
        (fun i j h => (hdis h).mono Set.inter_subset_right Set.inter_subset_right) hm]
    _ ≤ μ P*κ := mul_le_mul_left (measure_mono (Set.iUnion_subset (fun _ => Set.inter_subset_left))) _

end
end Agafonov.Algthermo.Heads
