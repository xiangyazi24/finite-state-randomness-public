module
public import Agafonov.Algthermo.Heads.SelectorRegularCopyBlock
public import Agafonov.Algthermo.Heads.SelectorFreshBlockTail
@[expose] public section

/-!
# Exceptional block counts over one entire geometric stage

The adaptive input proof in *Selection-based multi-head
Kamae–Weiss* (§3.14.15) considers all complete fixed physical
blocks from this stage start to the next. Large raw blocks have
been excluded by their uniform capital test. Large copied blocks
are either at one of two boundaries or inject into the near-pair
count of the actual paired clock.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

private theorem physicalGrid_disjoint (a L i j : ℕ) (h : i < j) : a+i*L+L ≤ a+j*L := by
  have H := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at H
  omega

private theorem physicalGrid_contains_card (a L n t : ℕ) :
    ((Finset.range n).filter (fun i => a+i*L ≤ t ∧ t < a+i*L+L)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,hi₀,hi₁⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hj₀,hj₁⟩ := Finset.mem_filter.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt_of_ge (hj₀.trans' (physicalGrid_disjoint a L i j h))) hi₁)
  · exact h
  · exact False.elim ((not_lt_of_ge (hi₀.trans' (physicalGrid_disjoint a L j i h))) hj₁)

/-- The number of complete blocks whose actual multiplier reaches
`T` is at most two plus the uniform paired near-contact count. -/
theorem selectorStageBadBlockCount_le {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (D : Finset ((Fin q × Fin 2) × Bool)) (K M P j : ℕ)
    (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (L sourceWidth stride radius minLen : ℕ) (hL : 0 < L) (hmin : minLen ≤ sourceWidth)
    (κ τ δ δ' : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwidth : 2*(L+1 : ℕ) ≤ δ'*sourceWidth/2)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (T : ℝ) :
    let x := selectorGatedTape R K M P u raw
    let _F := adaptiveFlag R x
    let A := corridorStageStart K (j+1)
    let H := A+corridorStageWidth K (j+1)
    let O := corridorStageStart K (j+2)
    (∀ n ≥ A, selectorFreeState R x n ∈ C ∧ selectorActualParityVertex R x n ∈ D) →
    raw ∉ (⋃ θ : SelectorFreshInterface q H, selectorFreshInterfaceBad R C H minLen δ' (selectorGatedTape R K M P u) θ) →
    raw ∉ (⋃ θ : SelectorPairInterface R D H, selectorPairInterfaceBad R D H (corridorStageWidth K (j+1))
      stride (4*(sourceWidth+L)) radius minLen κ τ δ (selectorGatedTape R K M P u) θ) →
    raw ∉ (⋃ θ : SelectorNoncontactInterface q r k H, selectorNoncontactInterfaceBad R K M P j u H G T θ) →
    raw ∉ {raw | ∃ t L : ℕ, ∃ g : Fin r, ∃ p : Fin k → ℕ,
      u.length ≤ t ∧ t+L ≤ O ∧ (∀ i, p i ≤ O) ∧
      (let y := selectorGatedTape R K M P u raw;
        (∀ i < L, y (t+i) = raw (t+i)) ∧
        T ≤ (blockTrace G (prefixList y t) g p (prefixList (fun i => y (t+i)) L)).factors.prod)} →
    (((Finset.range ((O-A)/L)).filter (fun i =>
      let t := A+i*L
      T ≤ (blockTrace G (prefixList x t) (G.run x t).1 (G.run x t).2
        (prefixList (fun j => x (t+j)) L)).factors.prod)).card : ℝ) ≤
      2+(k : ℝ)*(2*κ*(H+1 : ℕ)+((2*radius/(2*(sourceWidth+L))+1 : ℕ) : ℝ)*(stride : ℝ)*(τ+1)) := by
  intro x F A H O hclass hfresh hpair hnoncontact hrawGood
  have hK₂ : 2 ≤ K := by omega
  have hprefix : u.length ≤ A := hu.trans (selectorStageEnd_le_next K j hK₂)
  obtain ⟨first,last,lag,hfl,hlast,hlagFirst,hinterval,hlag⟩ := selectorStageCopySchedule_exists R K M P (j+1)
    hK₂ u raw (hprefix.trans (Nat.le_add_right _ _))
  let n := (O-A)/L
  let t (i : ℕ) := A+i*L
  let B := (Finset.range n).filter (fun i => T ≤ (blockTrace G (prefixList x (t i)) (G.run x (t i)).1
      (G.run x (t i)).2 (prefixList (fun j => x (t i+j)) L)).factors.prod)
  have ht (i : ℕ) (hi : i < n) : t i+L ≤ O := by
    have H' := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at H'
    have H₀ := Nat.div_mul_le_self (O-A) L
    dsimp [n] at H'
    dsimp [t]
    omega
  have hhas (i : ℕ) (hi : i ∈ B) : ∃ a < L, selectorStagePhysicalCopy R K M P (j+1) x (t i+a) := by
    obtain ⟨hi,hcap⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    by_contra! hno
    apply hrawGood
    refine ⟨t i,L,(G.run x (t i)).1,(G.run x (t i)).2,by dsimp [t]; omega,ht i hi',?_,?_,hcap⟩
    · intro j
      exact (adaptivePhysicalPosition_le G x j (t i)).trans (by have H := ht i hi'; omega)
    · intro a ha
      apply selectorGatedTape_raw_of_noCopy R K M P (j+1) hK₂ u raw (t i+a) (by dsimp [t]; omega)
        (by dsimp [t]; omega) (by change t i+a < O; have H := ht i hi'; omega)
      exact hno a ha
  by_cases hnone : first = last
  · have he : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      obtain ⟨a,ha,hcp⟩ := hhas i hi
      have hf := (hinterval _).mp hcp.2.2
      omega)
    change (B.card : ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity
  · have hne : first < last := lt_of_le_of_ne hfl hnone
    let count := last-first
    let source := selectorStageSourceTime F first last lag
    let front := selectorStageFrontTime F first last
    let Cnt := (Finset.range count).filter (fun i => ∃ h : Fin k,
      |((G.run x (front i)).2 h : ℤ)-source i| ≤ (sourceWidth+L : ℕ))
    have hnear := (selectorStagePairGood_contacts R D K M P j hM hK u raw hu first last lag stride
      (sourceWidth+L) radius minLen hne hlagFirst (by omega) κ τ δ hκ hτ G hlast hinterval hlag
      (fun n hn => (hclass n hn).2) hpair).1
    let E₀ := (Finset.range n).filter (fun i => t i ≤ front 0 ∧ front 0 < t i+L)
    let E₁ := (Finset.range n).filter (fun i => t i ≤ H ∧ H < t i+L)
    let E := B.filter (fun i => front 0 ≤ t i ∧ t i+L ≤ H)
    have hmap (i : ℕ) (hi : i ∈ E) : ∃ b ∈ Cnt, t i ≤ front b ∧ front b < t i+L := by
      obtain ⟨hi,hfront,hend⟩ := Finset.mem_filter.mp hi
      have hc := (Finset.mem_filter.mp hi).2
      obtain ⟨b,hb,h₀,h₁,h,hc'⟩ := selectorRegularCopyBlock_contact R C K M P j hM hK u raw hu
        first last lag (t i) L sourceWidth minLen hne hlagFirst hL hmin δ' hwidth G T hlast hfront hend
        hinterval hlag (fun n hn => (hclass n hn).1) hfresh hnoncontact (hhas i hi) hc
      exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,h,hc'⟩,h₀,h₁⟩
    let f (i : E) := Classical.choose (hmap i.val i.property)
    have hfinj : Function.Injective f := by
      intro i j h
      have hi := (Classical.choose_spec (hmap i.val i.property)).2
      have hj := (Classical.choose_spec (hmap j.val j.property)).2
      change t i.val ≤ front (f i) ∧ front (f i) < t i.val+L at hi
      change t j.val ≤ front (f j) ∧ front (f j) < t j.val+L at hj
      rw [h] at hi
      apply Subtype.ext
      rcases lt_trichotomy i.val j.val with hij|hij|hij
      · have H' := physicalGrid_disjoint A L i.val j.val hij
        dsimp [t] at hi hj
        omega
      · exact hij
      · have H' := physicalGrid_disjoint A L j.val i.val hij
        dsimp [t] at hi hj
        omega
    have hE : E.card ≤ Cnt.card := by
      rw [← Fintype.card_coe E,← Fintype.card_coe Cnt]
      exact Fintype.card_le_of_injective (fun i : E => (⟨f i,(Classical.choose_spec (hmap i.val i.property)).1⟩ : Cnt))
        (fun i j h => hfinj (congrArg Subtype.val h))
    have hsub : B ⊆ (E₀∪E₁)∪E := by
      intro i hi
      have hin := (Finset.mem_filter.mp hi).1
      obtain ⟨a,ha,hcp⟩ := hhas i hi
      by_cases hfront : front 0 ≤ t i
      · by_cases hend : t i+L ≤ H
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hfront,hend⟩))
        · have H' := (selectorStagePhysicalCopy_time R K M P (j+1) x (t i+a) hcp).2
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨hin,by omega,lt_of_not_ge hend⟩))))
      · have hi₀ := (hinterval _).mp hcp.2.2
        have H' := selectorStagePairTimes_rank R K M P (j+1) x first last lag hne hinterval hlag 0 (by omega)
        have hr₀ : retained F (front 0) = 2*(first+0)+1 := H'.2.2.2.2.2.2.2
        have hfront' : front 0 ≤ t i+a := finiteSelectedRank_mono F _ _ hcp.1 (by
          have hodd : retained F (t i+a)%2 = 1 := hcp.2.1
          change first ≤ retained F (t i+a)/2 ∧ retained F (t i+a)/2 < last at hi₀
          rw [hr₀]
          omega)
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨hin,(le_of_not_ge hfront),by omega⟩))))
    have hcnt : B.card ≤ 2+Cnt.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (physicalGrid_contains_card A L n (front 0))
          (physicalGrid_contains_card A L n H))) hE))
    have hcount : (count : ℝ) ≤ (H+1 : ℕ) := by exact_mod_cast (show count ≤ H+1 by omega)
    change (B.card : ℝ) ≤ _
    have H' : (B.card : ℝ) ≤ 2+(Cnt.card : ℝ) := by exact_mod_cast hcnt
    refine H'.trans (add_le_add le_rfl (hnear.trans ?_))
    gcongr

end Agafonov.Algthermo.Heads
