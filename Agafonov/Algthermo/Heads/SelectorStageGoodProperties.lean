module
public import Agafonov.Algthermo.Heads.SelectorStageRawCells
public import Agafonov.Algthermo.Heads.SelectorFreshInterfaceBounds
public import Agafonov.Algthermo.Heads.SelectorPhysicalContacts
@[expose] public section

/-!
# Deterministic consequences of the uniform physical stage tests

The geometric adaptive argument in *Selection-based multi-head
Kamae–Weiss* (§3.14.12–16) uses the already simultaneous bounds
on the actual copied interval, and the raw-window supply bound
at the later selected source hole. Nothing is conditioned on the
realized choice of interface.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- On the good fresh-interface event every sufficiently long
raw physical interval in an open stage has a linear retained count. -/
theorem selectorStageFreshSupply_of_good {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (C : Finset (Fin q × Fin 2))
    (K M P j : ℕ) (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j) (minLen : ℕ) (δ : ℝ) :
    let x := selectorGatedTape R K M P u raw
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let H := A+W
    corridorStageGate K M (j+1) ((R.run x A).2 0) →
    (∀ n ≥ A, selectorFreeState R x n ∈ C) →
    raw ∉ (⋃ θ : SelectorFreshInterface q H, selectorFreshInterfaceBad R C H minLen δ (selectorGatedTape R K M P u) θ) →
    ∀ a n, A ≤ a → a+n ≤ H → minLen ≤ n → (∀ i < n, x (a+i) = raw (a+i)) →
      δ*n/2 < (retained (adaptiveFlag R x) (a+n) : ℝ)-(retained (adaptiveFlag R x) a : ℝ) := by
  intro x A W H hgate hclass hgood a n ha hn hlen hraw
  by_contra! hb
  obtain ⟨w,hw,hm⟩ := selectorGatedTape_freshWindowMatch R K M P j hM hK u raw hu a n ha hn hgate hraw
  let θ : SelectorFreshInterface q H := (selectorFreeState R x a,⟨a,by omega⟩,
    ⟨(R.run x a).2 0,by have H := selectorPhysicalPosition_le R x a; omega⟩,⟨n,by omega⟩)
  apply hgood
  exact Set.mem_iUnion.mpr ⟨θ,hclass a ha,hlen,hn,w,hw,hm,hb⟩

/-- The simultaneous paired interface tests bound the actual
number of near pairs and give the front's long-interval supply. -/
theorem selectorStagePairGood_contacts {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (K M P j : ℕ)
    (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (first last lag stride width radius minLen : ℕ) (hfl : first < last) (hlagFirst : lag ≤ first)
    (hwidth : 0 < width) (κ τ δ : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let H := A+W
    let count := last-first
    let source := selectorStageSourceTime F first last lag
    let front := selectorStageFrontTime F first last
    last ≤ H+1 →
    (∀ i, selectorStageCopyPair R K M P (j+1) x i ↔ first ≤ i ∧ i < last) →
    (∀ i, first ≤ i → i < last → sparseSelectorSource P (output x F) i = i-lag) →
    (∀ n ≥ A, selectorActualParityVertex R x n ∈ D) →
    raw ∉ (⋃ θ : SelectorPairInterface R D H,
      selectorPairInterfaceBad R D H W stride (4*width) radius minLen κ τ δ (selectorGatedTape R K M P u) θ) →
    (((Finset.range count).filter (fun i => ∃ h : Fin k,
      |((G.run x (front i)).2 h : ℤ)-source i| ≤ (width : ℤ))).card : ℝ) ≤
      (k : ℝ)*(2*κ*count+((2*radius/(2*width)+1 : ℕ) : ℝ)*(stride : ℝ)*(τ+1)) ∧
      (minLen ≤ front (count-1)-front 0 →
        δ*(front (count-1)-front 0 : ℕ)/2 <
          (retained F (front (count-1)) : ℝ)-(retained F (front 0) : ℝ)) := by
  intro x F A W H count source front hlast hinterval hlag hclass hgood
  let d := count-1
  obtain ⟨θ,hm,hrank,ha,hb,haEnd,hbEnd⟩ := selectorStagePairInterface_actual R D K M P j hM hK u raw hu
    first last lag hfl hlagFirst hlast hinterval hlag hclass
  let a := θ.sourceStart.val
  let b := θ.frontStart.val
  let N := θ.sourceLength.val
  let U := θ.frontLength.val
  change a = source 0 at ha
  change b = front 0 at hb
  change a+N = source d at haEnd
  change b+U = front d at hbEnd
  change θ.rank.val = d at hrank
  have hs (i : ℕ) (hi : i < count) := selectorStagePairTimes_rank R K M P (j+1) x first last lag hfl hinterval hlag i hi
  have hmono := selectorStagePairTimes_mono R K M P (j+1) x first last lag hfl hinterval hlag
  have hcuts (i : ℕ) (hi : i < count) : a ≤ source i ∧ source i ≤ a+N ∧ b ≤ front i ∧ front i ≤ b+U ∧
      F (source i) ∧ F (front i) ∧ retained F (source i) = retained F a+2*i ∧ retained F (front i) = retained F b+2*i := by
    obtain ⟨_,_,_,_,hf,hg,hr₀,hr₁⟩ := hs i hi
    obtain ⟨_,_,_,_,_,_,hstart₀,hstart₁⟩ := hs 0 (by omega)
    change retained F (source i) = 2*(first+i-lag) at hr₀
    change retained F (front i) = 2*(first+i)+1 at hr₁
    change retained F (source 0) = 2*(first+0-lag) at hstart₀
    change retained F (front 0) = 2*(first+0)+1 at hstart₁
    refine ⟨?_,?_,?_,?_,hf,hg,?_,?_⟩
    · rw [ha]; exact hmono.1 (Nat.zero_le i)
    · rw [show a+N = source d from haEnd]; exact hmono.1 (by omega)
    · rw [hb]; exact hmono.2 (Nat.zero_le i)
    · rw [show b+U = front d from hbEnd]; exact hmono.2 (by omega)
    · rw [ha,hr₀,hstart₀]; omega
    · rw [hb,hr₁,hstart₁]; omega
  have hbad (h : raw ∈ selectorPairInterfaceBad R D H W stride (4*width) radius minLen κ τ δ (selectorGatedTape R K M P u) θ) : False :=
    hgood (Set.mem_iUnion.mpr ⟨θ,h⟩)
  have hRange (i : ℕ) (hi : i < count) : |(front i : ℤ)-source i-((b : ℤ)-a)| ≤ (radius : ℤ) := by
    by_contra! hlarge
    let z := (front i : ℤ)-source i-((b : ℤ)-a)
    obtain ⟨ha,ha',hb,hb',hf,hg,hr₀,hr₁⟩ := hcuts i hi
    let n := source i-a
    let m := front i-b
    have hn : a+n = source i := Nat.add_sub_of_le ha
    have hm' : b+m = front i := Nat.add_sub_of_le hb
    have hδ : (m : ℤ)-n = z := by
      dsimp [m,n,z]
      rw [Nat.cast_sub hb,Nat.cast_sub ha]
      ring
    apply hbad
    refine ⟨hm,Or.inr (Or.inl ⟨i,z,hlarge,n,by omega,m,by omega,hn.symm ▸ hf,hm'.symm ▸ hg,hn.symm ▸ hr₀,hm'.symm ▸ hr₁,?_,?_⟩)⟩
    · rw [hδ]
    · rw [hδ]; omega
  have hgrid (start L : ℕ) (lo : ℤ) (hL : start+L ≤ count) (hlo : |lo| ≤ (radius : ℤ)) :
      (((Finset.Ico start (start+L)).filter (fun i => selectorPhysicalClockHit R x a b N U i lo (4*width))).card : ℝ) ≤
        2*κ*L+(stride : ℝ)*(τ+1) := by
    by_contra! h
    apply hbad
    exact ⟨hm,Or.inl ⟨start,L,lo,by rw [hrank]; omega,hlo,h⟩⟩
  have hcontacts := selectorPhysicalContacts_count R G x source front a b N U count width radius hwidth hmono.2
    hcuts hRange (2*κ) ((stride : ℝ)*(τ+1)) (by positivity) (by positivity) hgrid
  constructor
  · convert hcontacts using 1
    ring
  · intro hlen
    have hMlen : U = front d-front 0 := by have H' := hbEnd; change b+U = front d at H'; rw [hb] at H'; omega
    by_contra! hlow
    apply hbad
    refine ⟨hm,Or.inr (Or.inr ⟨?_,?_⟩)⟩
    · change minLen ≤ U
      rwa [hMlen]
    · change (retained F (b+U) : ℝ)-(retained F b : ℝ) ≤ δ*(U : ℝ)/2
      rw [hbEnd,hb,hMlen]
      exact hlow

end Agafonov.Algthermo.Heads
