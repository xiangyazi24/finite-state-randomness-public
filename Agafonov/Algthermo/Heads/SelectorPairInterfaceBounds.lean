module
public import Agafonov.Algthermo.Heads.SelectorPhysicalGridTail
public import Agafonov.Algthermo.Heads.SelectorPhysicalRangeTransfer
public import Agafonov.Algthermo.Heads.SelectorStageSupplyLaw
@[expose] public section

/-!
# Uniform finite interfaces for the actual paired stage

The adaptive corridor proof of *Selection-based multi-head
Kamae–Weiss* (§3.14.12–15) fixes both marked entrances and the
physical and retained endpoints before applying the probability
bounds. The possible matching interfaces are polynomial in the
stage horizon.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

/-- The two marked entrances and all finite physical/rank cuts. -/
structure SelectorPairInterface {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H : ℕ) where
  /-- Both entrance vertices in the common reached parity class. -/
  entrance : SelectorClockPair R D
  /-- Source physical entrance. -/
  sourceStart : Fin (H+1)
  /-- Front physical entrance. -/
  frontStart : Fin (H+1)
  /-- Source trailer entrance. -/
  sourceTail : Fin (H+1)
  /-- Front trailer entrance. -/
  frontTail : Fin (H+1)
  /-- Source physical duration. -/
  sourceLength : Fin (H+1)
  /-- Front physical duration. -/
  frontLength : Fin (H+1)
  /-- Completed synchronized common rank. -/
  rank : Fin (H+1)


/-- Explicit coordinates of the finite pair interface. -/
def selectorPairInterfaceEquiv {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H : ℕ) :
    SelectorPairInterface R D H ≃ SelectorClockPair R D × (Fin (H+1) × Fin (H+1) × Fin (H+1) ×
      Fin (H+1) × Fin (H+1) × Fin (H+1) × Fin (H+1)) :=
    ⟨fun θ => (θ.entrance,θ.sourceStart,θ.frontStart,θ.sourceTail,θ.frontTail,θ.sourceLength,θ.frontLength,θ.rank),
      fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2⟩,
      fun θ => by cases θ; rfl,fun p => by obtain ⟨s,a,b,l,m,N,M,k⟩ := p; rfl⟩

/-- The pair interface has a finite coordinate enumeration. -/
noncomputable instance {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H : ℕ) : Fintype (SelectorPairInterface R D H) :=
  Fintype.ofEquiv _ (selectorPairInterfaceEquiv R D H).symm

/-- The joint interface has seven finite coordinate choices beyond
its two finite marked entrance states. -/
theorem selectorPairInterface_card {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H : ℕ) :
    Fintype.card (SelectorPairInterface R D H) = Fintype.card (SelectorClockPair R D)*(H+1)^7 := by
  rw [Fintype.card_congr (selectorPairInterfaceEquiv R D H)]
  simp [pow_succ,Nat.mul_assoc]

/-- The pair interface matches an actual complete copied history. -/
def selectorPairInterfaceMatch {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H cap : ℕ) (tape : (ℕ → Fin 2) → ℕ → Fin 2)
    (θ : SelectorPairInterface R D H) (raw : ℕ → Fin 2) : Prop :=
  let s := selectorClockPairControls R D θ.entrance
  ∃ w : SelectorClockWords, w.1.length = θ.sourceLength.val ∧ w.2.length = θ.frontLength.val ∧
    selectorClockWordsValid R s θ.rank.val cap w ∧
    θ.sourceStart.val+θ.sourceLength.val ≤ θ.frontStart.val ∧ θ.frontStart.val+θ.frontLength.val ≤ H ∧
    SelectorPhysicalPairMatch R (tape raw) raw s.1 s.2 w.1 w.2 θ.sourceStart.val θ.frontStart.val
      θ.sourceTail.val θ.frontTail.val H

/-- The bad fixed-interface tests comprise the occupation bound,
centered displacement range and long-front retained supply. -/
def selectorPairInterfaceBad {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H cap d width radius minLen : ℕ)
    (κ τ δ : ℝ) (tape : (ℕ → Fin 2) → ℕ → Fin 2) (θ : SelectorPairInterface R D H) : Set (ℕ → Fin 2) :=
  let hit (raw : ℕ → Fin 2) (lo : ℤ) (i : ℕ) := selectorPhysicalClockHit R (tape raw)
    θ.sourceStart.val θ.frontStart.val θ.sourceLength.val θ.frontLength.val i lo width
  {raw | selectorPairInterfaceMatch R D H cap tape θ raw ∧
    ((∃ start L : ℕ, ∃ lo : ℤ, start+L ≤ θ.rank.val+1 ∧ |lo| ≤ (radius : ℤ) ∧
      2*κ*(L : ℝ)+(d : ℝ)*(τ+1) < (((Finset.Ico start (start+L)).filter (hit raw lo)).card : ℝ)) ∨
     (∃ i : ℕ, ∃ z : ℤ, (radius : ℤ) < |z| ∧ selectorPhysicalClockHit R (tape raw)
       θ.sourceStart.val θ.frontStart.val θ.sourceLength.val θ.frontLength.val i z 1) ∨
     (minLen ≤ θ.frontLength.val ∧
       (retained (adaptiveFlag R (tape raw)) (θ.frontStart.val+θ.frontLength.val) : ℝ)-
       (retained (adaptiveFlag R (tape raw)) θ.frontStart.val : ℝ) ≤ δ*θ.frontLength.val/2))}

/-- The uniform finite-interface union of the three actual paired
stage tests. Each premise is a uniform free-clock estimate proved
by the marked paired process. -/
theorem selectorPairInterfaceBad_bound {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H cap d width radius minLen : ℕ)
    (hd : 0 < d) (κ τ δ threshold : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hR : threshold ≤ (radius : ℝ))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (rangeBound supplyBound : ℝ≥0∞)
    (hrow : ∀ s : SelectorClockPair R D, ∀ (lo : ℤ) (start n : ℕ),
      fairRootLaw SelectorPairedRoots {y | 2*κ*n+τ ≤ (bandHitCount
        (fun i : Fin n => decide (y ∈ selectorClockBand R (selectorClockPairControls R D s)
          (start+(i.val+1)*d) cap lo width)) : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ)^(-τ)))
    (hrange : ∀ s : SelectorClockPair R D,
      fairRootLaw SelectorPairedRoots {y | ∃ i : ℕ, ∃ w : SelectorClockWords,
        selectorClockWordsValid R (selectorClockPairControls R D s) i cap w ∧ threshold < |(selectorClockWordsDelta w : ℝ)| ∧
        y ∈ selectorClockWordEvent R (selectorClockPairControls R D s) w} ≤ rangeBound)
    (hsupply : ∀ s : SelectorClockPair R D, ∀ n ≥ minLen,
      fairRootLaw SelectorPairedRoots {y | (selectorFreeCount R s.2.val.val.1
        (selectorPairedWord R s.2.val.val.1 true y n) : ℝ) ≤ δ*n/2} ≤ supplyBound) :
    fairRootLaw ℕ (⋃ θ : SelectorPairInterface R D H,
      selectorPairInterfaceBad R D H cap d width radius minLen κ τ δ tape θ) ≤
      (Fintype.card (SelectorClockPair R D) : ℝ≥0∞)*((H+1 : ℕ) : ℝ≥0∞)^7*
      (((H+2 : ℕ) : ℝ≥0∞)^2*((2*radius+1 : ℕ) : ℝ≥0∞)*(d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-τ))+
        rangeBound+supplyBound) := by
  let G := ((H+2 : ℕ) : ℝ≥0∞)^2*((2*radius+1 : ℕ) : ℝ≥0∞)*(d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-τ))
  have hθ (θ : SelectorPairInterface R D H) : fairRootLaw ℕ
      (selectorPairInterfaceBad R D H cap d width radius minLen κ τ δ tape θ) ≤ G+rangeBound+supplyBound := by
    let s := selectorClockPairControls R D θ.entrance
    let a := θ.sourceStart.val
    let b := θ.frontStart.val
    let l := θ.sourceTail.val
    let m := θ.frontTail.val
    let N := θ.sourceLength.val
    let M := θ.frontLength.val
    let k := θ.rank.val
    let P : Set (ℕ → Fin 2) := {raw | selectorPairInterfaceMatch R D H cap tape θ raw}
    let hit (raw : ℕ → Fin 2) (lo : ℤ) (i : ℕ) := selectorPhysicalClockHit R (tape raw) a b N M i lo width
    let E : Set (ℕ → Fin 2) := P ∩ {raw | ∃ start L : ℕ, ∃ lo : ℤ, start+L ≤ k+1 ∧ |lo| ≤ (radius : ℤ) ∧
      2*κ*(L : ℝ)+(d : ℝ)*(τ+1) < (((Finset.Ico start (start+L)).filter (hit raw lo)).card : ℝ)}
    let F : Set (ℕ → Fin 2) := P ∩ {raw | ∃ i : ℕ, ∃ z : ℤ, (radius : ℤ) < |z| ∧
      selectorPhysicalClockHit R (tape raw) a b N M i z 1}
    let U : Set (ℕ → Fin 2) := P ∩ {raw | minLen ≤ M ∧
      (retained (adaptiveFlag R (tape raw)) (b+M) : ℝ)-(retained (adaptiveFlag R (tape raw)) b : ℝ) ≤ δ*M/2}
    have hcover : ∀ raw ∈ P, ∃ w : SelectorClockWords, w.1.length = N ∧ w.2.length = M ∧
        selectorClockWordsValid R s k cap w ∧ a+N ≤ b ∧ b+M ≤ H ∧
        SelectorPhysicalPairMatch R (tape raw) raw s.1 s.2 w.1 w.2 a b l m H := fun _ h => h
    have hE : fairRootLaw ℕ E ≤ G := by
      have he := selectorPhysicalGrid_uniform_tail R tape s.1 s.2 a b l m H k cap N M d hd width radius κ τ hκ hτ
        P hcover (hrow θ.entrance)
      apply he.trans
      unfold G
      gcongr
      exact Nat.le_of_lt_succ θ.rank.isLt
    have hF : fairRootLaw ℕ F ≤ rangeBound :=
      (selectorPhysicalRange_le R tape s.1 s.2 a b l m H k cap N M radius threshold hR P hcover).trans (hrange θ.entrance)
    have hU : fairRootLaw ℕ U ≤ supplyBound := by
      by_cases hlen : minLen ≤ M
      · apply selectorCopyPhase_supply_le R tape s.1 s.2 a b l m H k cap N M δ supplyBound
          (hsupply θ.entrance M hlen) U
        intro raw hraw
        obtain ⟨w,hN,hM,hw,ha,hb,hm⟩ := hcover raw hraw.1
        exact ⟨w,hN,hM,hw,ha,hb,hm,hraw.2.2⟩
      · have hEmpty : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hlen h.2.1)
        rw [hEmpty,measure_empty]
        exact zero_le
    have hsub : selectorPairInterfaceBad R D H cap d width radius minLen κ τ δ tape θ ⊆ (E∪F)∪U := by
      rintro raw ⟨hm,hb|hb|hb⟩
      · exact Or.inl (Or.inl ⟨hm,hb⟩)
      · exact Or.inl (Or.inr ⟨hm,hb⟩)
      · exact Or.inr ⟨hm,hb⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hE hF)) hU))
  calc
    _ ≤ ∑ θ : SelectorPairInterface R D H, fairRootLaw ℕ
      (selectorPairInterfaceBad R D H cap d width radius minLen κ τ δ tape θ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _θ : SelectorPairInterface R D H, (G+rangeBound+supplyBound) := Finset.sum_le_sum (fun θ _ => hθ θ)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,selectorPairInterface_card,Nat.cast_mul,Nat.cast_pow,G]

/-- A reached lifted bad class supplies all constants for the
uniform physical pair stage bound, including the long-front supply. -/
theorem selectorPairInterfaceBad_class_bound {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = p)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) (u v : List (Fin 2 × Fin 2))
    (hu : u.foldl (freeSelectorStep R) z = z) (hv : v.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z u*v.length ≠ selectorFreeCount R z v*u.length) :
    ∃ B H₀ n₀ : ℕ, ∃ A δ γ δ' M B' : ℝ,
      0 < B ∧ 0 < A ∧ 0 < δ ∧ 0 < γ ∧ 0 < δ' ∧ 0 ≤ M ∧ 0 < B' ∧
      ∀ H cap N width radius minLen : ℕ, H₀ ≤ cap → 0 < cap → 0 < N → n₀ ≤ minLen →
      ∀ τ T : ℝ, 0 ≤ τ → 0 < T → 2*(T+2*M)/δ' ≤ (radius : ℝ) →
      ∀ tape : (ℕ → Fin 2) → ℕ → Fin 2,
      let d := N*B
      let κ := (width : ℝ)*(A/Real.sqrt ((N : ℝ)+1))
      fairRootLaw ℕ (⋃ θ : SelectorPairInterface R D H,
        selectorPairInterfaceBad R D H cap d width radius minLen κ τ δ tape θ) ≤
        (Fintype.card (SelectorClockPair R D) : ℝ≥0∞)*((H+1 : ℕ) : ℝ≥0∞)^7*
        (((H+2 : ℕ) : ℝ≥0∞)^2*((2*radius+1 : ℕ) : ℝ≥0∞)*(d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-τ))+
          (4*(cap+1) : ℕ)*ENNReal.ofReal (Real.exp (-T^2/(2*(cap : ℝ)*B'^2)))+
          ENNReal.ofReal (Real.exp (-γ*minLen))) := by
  obtain ⟨B,hB,H₀,A,hA,hrow⟩ := selectorClockBand_uniformRow R C hC D hD hproj hret z hz hk u v hu hv hneq
  obtain ⟨δ,γ,hδ,hγ,n₀,hsupply⟩ := selectorPairedCount_supply_tail R C hC z hz hk
  obtain ⟨δ',hδ',M,B',hM,hB',hrange⟩ := selectorPairedClock_range_tail R C hC z hz hk
  refine ⟨B,H₀,n₀,A,δ,γ,δ',M,B',hB,hA,hδ,hγ,hδ',hM,hB',?_⟩
  intro H cap N width radius minLen hcap hcap' hN hmin τ T hτ hT hR tape d κ
  have hstate (s : SelectorClockPair R D) : s.1.val.val.1 ∈ C ∧ s.2.val.val.1 ∈ C := by
    rw [← hproj]
    exact ⟨Finset.mem_image_of_mem Prod.fst s.1.val.property,Finset.mem_image_of_mem Prod.fst s.2.val.property⟩
  apply selectorPairInterfaceBad_bound R D H cap d width radius minLen (Nat.mul_pos hN hB) κ τ δ _
    (by positivity) hτ hR tape _ _
  · intro s lo start n
    let a (i : ℕ) := start+i*d
    have horder (i j : ℕ) (hij : i < j) : a i+d ≤ a j := by
      have H := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hij)
      rw [Nat.succ_mul] at H
      dsimp [a]
      omega
    have H := hrow cap hcap N 0 s a (by simpa only [Nat.add_zero] using horder) lo width n τ
    have he (i : ℕ) : a i+N*B = start+(i+1)*d := by dsimp [a,d]; ring
    simpa only [Nat.add_zero,he,κ] using H
  · intro s
    exact hrange (selectorClockPairControls R D s) (hstate s).1 (hstate s).2 cap hcap' T hT
  · intro s n hn
    apply (hsupply s.2.val.val.1 (hstate s).2 true n (hmin.trans hn)).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have H : (minLen : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_left H hγ.le]

end
end Agafonov.Algthermo.Heads
