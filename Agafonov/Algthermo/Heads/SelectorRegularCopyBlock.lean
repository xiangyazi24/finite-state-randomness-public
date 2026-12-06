module
public import Agafonov.Algthermo.Heads.SelectorStageGoodProperties
public import Agafonov.Algthermo.Heads.SelectorNoncontactInterfaceBounds
@[expose] public section

/-!
# An actual large copied block must contact a paired source

The noncontact estimate in *Selection-based multi-head Kamae–Weiss*
(§3.14.14–15) hides a physical source interval beginning at the
source of the target's first possible odd rank. Long raw-window
supply bounds the interval's length while retaining all needed
source ranks. A large matched block is therefore a contact block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- A unit-speed adaptive trailing head cannot be beyond its
current leading time. -/
theorem adaptivePhysicalPosition_le {r k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : ℕ → Fin 2) (i : Fin k) (n : ℕ) : (G.run x n).2 i ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.run]
      exact (Nat.add_le_add ih (Bool.toNat_le _))

/-- A matched copied block within the active physical interval
has a source hole of bounded width. If its capital multiplier
exceeds the good-event threshold, one trailer contacts that source
at the first paired front time inside the block. -/
theorem selectorRegularCopyBlock_contact {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (K M P j : ℕ)
    (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (first last lag t L sourceWidth minLen : ℕ) (hfl : first < last) (hlagFirst : lag ≤ first)
    (hL : 0 < L) (hmin : minLen ≤ sourceWidth) (δ : ℝ)
    (hwidth : 2*(L+1 : ℕ) ≤ δ*sourceWidth/2)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (T : ℝ) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let H := A+W
    let source := selectorStageSourceTime F first last lag
    let front := selectorStageFrontTime F first last
    last ≤ H+1 → front 0 ≤ t → t+L ≤ H →
    (∀ i, selectorStageCopyPair R K M P (j+1) x i ↔ first ≤ i ∧ i < last) →
    (∀ i, first ≤ i → i < last → sparseSelectorSource P (output x F) i = i-lag) →
    (∀ n ≥ A, selectorFreeState R x n ∈ C) →
    raw ∉ (⋃ θ : SelectorFreshInterface q H, selectorFreshInterfaceBad R C H minLen δ (selectorGatedTape R K M P u) θ) →
    raw ∉ (⋃ θ : SelectorNoncontactInterface q r k H, selectorNoncontactInterfaceBad R K M P j u H G T θ) →
    (∃ i < L, selectorStagePhysicalCopy R K M P (j+1) x (t+i)) →
    T ≤ (blockTrace G (prefixList x t) (G.run x t).1 (G.run x t).2
      (prefixList (fun i => x (t+i)) L)).factors.prod →
    ∃ b < last-first, t ≤ front b ∧ front b < t+L ∧
      ∃ h : Fin k, |((G.run x (front b)).2 h : ℤ)-source b| ≤ (sourceWidth+L : ℕ) := by
  intro x F A W H source front hlast ht₀ ht₁ hinterval hlag hclass hfresh hnoncontact hcopy hcapital
  let r₁ := retained F t
  let i₀ := r₁/2
  obtain ⟨i,hi,hcp⟩ := hcopy
  let j₀ := retained F (t+i)/2
  have hj₀ : first ≤ j₀ ∧ j₀ < last := (hinterval j₀).mp hcp.2.2
  have hmono := selectorStagePairTimes_mono R K M P (j+1) x first last lag hfl hinterval hlag
  have htimes (i : ℕ) (hi : i < last-first) := selectorStagePairTimes_rank R K M P (j+1) x first last lag hfl hinterval hlag i hi
  have h0 := htimes 0 (by omega)
  have hret := retainedMonotone F ht₀
  rw [h0.2.2.2.2.2.2.2] at hret
  have hupper := retainedMonotone F (Nat.le_add_right t i)
  have hi₀ : first ≤ i₀ ∧ i₀ < last := by
    dsimp [i₀,r₁,j₀] at *
    omega
  let b := i₀-first
  have hb : b < last-first := by omega
  have htime := htimes b hb
  let a := source b
  let f := front b
  let c := min (A+W/2) (a+sourceWidth)
  have hbidx : first+b = i₀ := Nat.add_sub_of_le hi₀.1
  have hr₀ : retained F a = 2*(i₀-lag) := by
    have H' : retained F a = 2*(first+b-lag) := htime.2.2.2.2.2.2.1
    simpa only [hbidx] using H'
  have hfrontRank : retained F f = 2*i₀+1 := by
    have H' : retained F f = 2*(first+b)+1 := htime.2.2.2.2.2.2.2
    simpa only [hbidx] using H'
  have hf₀ : t ≤ f := finiteSelectedRank_mono F t f htime.2.2.2.2.2.1 (by rw [hfrontRank]; dsimp [i₀,r₁]; omega)
  have hf' : f ≤ t+i := finiteSelectedRank_mono F f (t+i) hcp.1 (by
    rw [hfrontRank]
    have H' : retained F (t+i)%2 = 1 := hcp.2.1
    change 2*(retained F t/2)+1 ≤ retained F (t+i)
    omega)
  have hf₁ : f < t+L := by omega
  have hgate := ((hinterval first).mpr ⟨le_rfl,hfl⟩).1
  have hha : A ≤ a := htime.1
  have hmid : a < A+W/2 := htime.2.1
  have hac : a ≤ c := le_min hmid.le (Nat.le_add_right _ _)
  have hc : c ≤ A+W/2 := min_le_left _ _
  have hct : A+W/2 ≤ t := (h0.2.2.1).trans ht₀
  have hwidthC : c ≤ a+sourceWidth := min_le_right _ _
  have hprefix : u.length ≤ A := (hu.trans (selectorStageEnd_le_next K j (by omega)))
  have hsupply : ∀ n < L, F (t+n) → retained F (t+n)%2 = 1 → first ≤ retained F (t+n)/2 →
      retained F (t+n)/2 < last → 2*(retained F (t+n)/2-lag) < retained F c := by
    intro n hn hF hOdd hfirst hlast'
    let k₁ := retained F (t+n)/2
    have he := (hinterval k₁).mpr ⟨hfirst,hlast'⟩
    have hk := hlag k₁ hfirst hlast'
    by_cases hcap : A+W/2 ≤ a+sourceWidth
    · have hc' : c = A+W/2 := min_eq_left hcap
      rw [hc',← hk]
      exact he.2.2.2.2
    · have hc' : c = a+sourceWidth := min_eq_right (le_of_not_ge hcap)
      have H' := selectorStageFreshSupply_of_good R C K M P j hM hK u raw hu minLen δ hgate hclass hfresh
        a sourceWidth hha (by omega) hmin (fun v hv => selectorGatedTape_firstHalf_fresh R K M P (j+1) (by omega) u raw
          (a+v) (by omega) (by change A ≤ a+v; omega)
          (by change a+v < A+W/2; omega))
      have hcount := (retainedIntervalBound F t n).2
      have hcount' : retained F t ≤ retained F (t+n) := retainedMonotone F (Nat.le_add_right _ _)
      have hsource : 2*(k₁-lag) ≤ retained F a+2*(L+1) := by
        rw [hr₀]
        dsimp [k₁,i₀,r₁]
        omega
      have hcountReal : ((2*(k₁-lag) : ℕ) : ℝ) ≤ (retained F a : ℝ)+2*(L+1 : ℕ) := by exact_mod_cast hsource
      rw [hc']
      exact_mod_cast (show ((2*(k₁-lag) : ℕ) : ℝ) < (retained F (a+sourceWidth) : ℝ) by linarith)
  let p := (G.run x t).2
  by_cases haway : ∀ h : Fin k, p h+L < a ∨ c ≤ p h
  · let left := (R.run x A).2 0
    let exitRank := retained F c
    let r₀ := retained F a
    let sourceState := (R.run x a).1
    let frontState := (R.run x t).1
    let exitState := (R.run x c).1
    let sourceTail := (R.run x a).2 0
    let frontTail := (R.run x t).2 0
    let exitTail := (R.run x c).2 0-left
    have hbound : a ≤ H ∧ c ≤ H ∧ t ≤ H ∧ L ≤ H ∧ left ≤ H ∧ first ≤ H+1 ∧ last ≤ H+1 ∧ lag ≤ H+1 ∧
        r₀ ≤ H ∧ r₁ ≤ H ∧ exitRank ≤ H ∧ sourceTail ≤ H ∧ frontTail ≤ H ∧ exitTail ≤ H := by
      have hs := selectorPhysicalPosition_le R x a
      have ht := selectorPhysicalPosition_le R x t
      have hc' := selectorPhysicalPosition_le R x c
      have hleft := selectorPhysicalPosition_le R x A
      have hr₀ := retained_le F a
      have hr₁ := retained_le F t
      have hr₂ := retained_le F c
      dsimp [left,r₀,r₁,exitRank,sourceTail,frontTail,exitTail]
      omega
    let θ : SelectorNoncontactInterface q r k H := ⟨![sourceState,frontState,exitState],(G.run x t).1,
      fun h => ⟨p h,by have H' : p h ≤ t := adaptivePhysicalPosition_le G x h t; omega⟩,
      ![⟨a,by omega⟩,⟨c,by omega⟩,⟨t,by omega⟩,⟨L,by omega⟩,
        ⟨left,by omega⟩,⟨first,by omega⟩,⟨last,by omega⟩,⟨lag,by omega⟩,
        ⟨r₀,by omega⟩,⟨r₁,by omega⟩,⟨exitRank,by omega⟩,⟨sourceTail,by omega⟩,⟨frontTail,by omega⟩,⟨exitTail,by omega⟩]⟩
    have hmatch : SelectorHoleMatch R K M P j x a c t L left first last lag r₀ r₁ exitRank
        sourceState frontState exitState sourceTail frontTail exitTail :=
      ⟨rfl,hgate,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,hinterval,hlag,hsupply⟩
    exfalso
    apply hnoncontact
    refine Set.mem_iUnion.mpr ⟨θ,?_⟩
    change A ≤ a ∧ a ≤ c ∧ c ≤ A+W/2 ∧ A+W/2 ≤ t ∧ t+L ≤ H ∧ lag ≤ first ∧ first ≤ r₁/2 ∧
      r₀ = 2*(r₁/2-lag) ∧ (∀ h, p h+L < a ∨ c ≤ p h) ∧ _
    exact ⟨hha,hac,hc,hct,ht₁,hlagFirst,hi₀.1,hr₀,haway,hmatch,hcapital⟩
  · push Not at haway
    obtain ⟨h,hnear⟩ := haway
    refine ⟨b,hb,hf₀,hf₁,h,?_⟩
    exact selectorPhysicalContact_of_block G x h t L a c f sourceWidth hf₀ hf₁ hac hwidthC (by change ¬ (p h+L < a ∨ c ≤ p h); omega)

end Agafonov.Algthermo.Heads
