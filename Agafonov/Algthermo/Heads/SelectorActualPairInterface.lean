module
public import Agafonov.Algthermo.Heads.SelectorStageReplaySchedule
public import Agafonov.Algthermo.Heads.SelectorActualParityClass
public import Agafonov.Algthermo.Heads.SelectorPairInterfaceBounds
@[expose] public section

/-!
# Actual synchronized pair times in an open copy stage

The adaptive physical coupling in *Selection-based multi-head
Kamae–Weiss* (§3.14.12) uses the first and last eligible pair
ranks as the guessed interval endpoints. The corresponding
physical times belong to one reached absolute-parity class.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The selected physical time at a finite retained rank is its
`Nat.nth` position, whether or not eventual density is known. -/
theorem finiteSelectedRank_nth (F : ℕ → Prop) (n : ℕ) (hf : F n) : Nat.nth F (retained F n) = n := by
  rw [retained_eq_natCount]
  exact Nat.nth_count hf

/-- The physical source time of a copied pair, clamped to the
last eligible pair beyond the finite copied interval. -/
noncomputable def selectorStageSourceTime (F : ℕ → Prop) (first last lag i : ℕ) : ℕ :=
  Nat.nth F (2*(first+min i (last-first-1)-lag))

/-- The corresponding physical front odd time. -/
noncomputable def selectorStageFrontTime (F : ℕ → Prop) (first last i : ℕ) : ℕ :=
  Nat.nth F (2*(first+min i (last-first-1))+1)

/-- Any eligible pair has its exact finite source and front times
in the first and second halves of the stage. -/
theorem selectorStagePairTimes_rank {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (x : ℕ → Fin 2) (first last lag : ℕ) (hfl : first < last)
    (hinterval : ∀ i, selectorStageCopyPair R K M P j x i ↔ first ≤ i ∧ i < last)
    (hlag : ∀ i, first ≤ i → i < last → sparseSelectorSource P (output x (adaptiveFlag R x)) i = i-lag) :
    let F := adaptiveFlag R x
    let A := corridorStageStart K j
    let W := corridorStageWidth K j
    ∀ i < last-first,
      let a := selectorStageSourceTime F first last lag i
      let b := selectorStageFrontTime F first last i
      A ≤ a ∧ a < A+W/2 ∧ A+W/2 ≤ b ∧ b < A+W ∧ F a ∧ F b ∧
      retained F a = 2*(first+i-lag) ∧ retained F b = 2*(first+i)+1 := by
  intro F A W i hi a b
  have hmin : min i (last-first-1) = i := min_eq_left (by omega)
  have hgood := (hinterval (first+i)).mpr ⟨by omega,by omega⟩
  have hs := hlag (first+i) (by omega) (by omega)
  obtain ⟨t,ht,hf,hr⟩ := finiteSelectedRank_exists F (A+W/2) (2*(first+i-lag)) (by rw [← hs]; exact hgood.2.2.2.2)
  obtain ⟨u,hu,hg,hcount⟩ := finiteSelectedRank_exists F (A+W) (2*(first+i)+1) hgood.2.2.1
  have ha : a = t := by
    unfold a selectorStageSourceTime
    rw [hmin,← hr,finiteSelectedRank_nth F t hf]
  have hb : b = u := by
    unfold b selectorStageFrontTime
    rw [hmin,← hcount,finiteSelectedRank_nth F u hg]
  have ht' : A ≤ t := (finiteSelectedRank_between F A (A+W/2) t hf
    (by rw [hr,← hs]; exact hgood.2.2.2.1) (by rw [hr,← hs]; exact hgood.2.2.2.2)).1
  have hu' : A+W/2 ≤ u := (finiteSelectedRank_between F (A+W/2) (A+W) u hg
    (by rw [hcount]; exact hgood.2.1) (by rw [hcount]; exact hgood.2.2.1)).1
  rw [ha,hb]
  exact ⟨ht',ht,hu',hu,hf,hg,hr,hcount⟩

/-- The clamped physical source and front clocks are monotone. -/
theorem selectorStagePairTimes_mono {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (x : ℕ → Fin 2) (first last lag : ℕ) (hfl : first < last)
    (hinterval : ∀ i, selectorStageCopyPair R K M P j x i ↔ first ≤ i ∧ i < last)
    (hlag : ∀ i, first ≤ i → i < last → sparseSelectorSource P (output x (adaptiveFlag R x)) i = i-lag) :
    let F := adaptiveFlag R x
    Monotone (selectorStageSourceTime F first last lag) ∧ Monotone (selectorStageFrontTime F first last) := by
  intro F
  let cut (i : ℕ) := min i (last-first-1)
  have hf (i : ℕ) := selectorStagePairTimes_rank R K M P j x first last lag hfl hinterval hlag (cut i) (by
    have H : cut i ≤ last-first-1 := min_le_right _ _
    omega)
  have hs (i : ℕ) : selectorStageSourceTime F first last lag i = selectorStageSourceTime F first last lag (cut i) := by
    unfold selectorStageSourceTime cut
    rw [min_assoc,min_self]
  have ht (i : ℕ) : selectorStageFrontTime F first last i = selectorStageFrontTime F first last (cut i) := by
    unfold selectorStageFrontTime cut
    rw [min_assoc,min_self]
  constructor
  · intro i j hij
    rw [hs i,hs j]
    apply finiteSelectedRank_mono F _ _ (hf j).2.2.2.2.1
    rw [(hf i).2.2.2.2.2.2.1,(hf j).2.2.2.2.2.2.1]
    have H : cut i ≤ cut j := min_le_min_right (last-first-1) hij
    omega
  · intro i j hij
    rw [ht i,ht j]
    apply finiteSelectedRank_mono F _ _ (hf j).2.2.2.2.2.1
    rw [(hf i).2.2.2.2.2.2.2,(hf j).2.2.2.2.2.2.2]
    have H : cut i ≤ cut j := min_le_min_right (last-first-1) hij
    omega

/-- A two-head selector's read-before tail is never beyond its
leader time. -/
theorem selectorPhysicalPosition_le {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) (n : ℕ) :
    (R.run x n).2 0 ≤ n := by
  have h := selectorPhysicalPosition_growth R x 0 n
  simpa only [Nat.zero_add,SelectionRule.run] using h

/-- For a nonempty copied rank interval the first and last actual
marked cuts give one of the finite paired stage interfaces. -/
theorem selectorStagePairInterface_actual {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (K M P j : ℕ)
    (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j) (first last lag : ℕ) (hfl : first < last) (hlagFirst : lag ≤ first) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let H := A+W
    let d := last-first-1
    let source := selectorStageSourceTime F first last lag
    let front := selectorStageFrontTime F first last
    last ≤ H+1 →
    (∀ i, selectorStageCopyPair R K M P (j+1) x i ↔ first ≤ i ∧ i < last) →
    (∀ i, first ≤ i → i < last → sparseSelectorSource P (output x F) i = i-lag) →
    (∀ n ≥ A, selectorActualParityVertex R x n ∈ D) →
    ∃ θ : SelectorPairInterface R D H,
      selectorPairInterfaceMatch R D H W (selectorGatedTape R K M P u) θ raw ∧
      θ.rank.val = d ∧ θ.sourceStart.val = source 0 ∧ θ.frontStart.val = front 0 ∧
      θ.sourceStart.val+θ.sourceLength.val = source d ∧ θ.frontStart.val+θ.frontLength.val = front d := by
  intro x F A W H d source front hlast hinterval hlag hclass
  have hf := (hinterval first).mpr ⟨le_rfl,hfl⟩
  have hd := (hinterval (first+d)).mpr ⟨by omega,by omega⟩
  obtain ⟨a,b,n,m,w,ha,han,hb,hbm,hfa,hfb,hra,hrb,hfa',hfb',hra',hrb',hn,hm,hw,hmatch⟩ :=
    selectorStageCopyPair_histories R K M P j hM hK u raw first d hu hf hd
  change A ≤ a at ha
  change a+n < A+W/2 at han
  change A+W/2 ≤ b at hb
  change b+m < H at hbm
  change retained F a = 2*sparseSelectorSource P (output x F) first at hra
  change retained F b = 2*first+1 at hrb
  have ha' : a = source 0 := by
    unfold source selectorStageSourceTime
    rw [min_eq_left (Nat.zero_le _),Nat.add_zero,← hlag first le_rfl hfl,← hra,finiteSelectedRank_nth F a hfa]
  have hb' : b = front 0 := by
    unfold front selectorStageFrontTime
    rw [min_eq_left (Nat.zero_le _)]
    change b = Nat.nth F (2*first+1)
    rw [← hrb,finiteSelectedRank_nth F b hfb]
  have haEnd : a+n = source d := by
    unfold source selectorStageSourceTime
    rw [show min d (last-first-1) = d from min_self _]
    have hr : 2*(first+d-lag) = retained F (a+n) := by
      rw [hra',hra,hlag first le_rfl hfl]
      omega
    rw [hr,finiteSelectedRank_nth F (a+n) hfa']
  have hfrontEnd : b+m = front d := by
    unfold front selectorStageFrontTime
    rw [show min d (last-first-1) = d from min_self _]
    have hr : 2*(first+d)+1 = retained F (b+m) := by rw [hrb',hrb]; omega
    rw [hr,finiteSelectedRank_nth F (b+m) hfb']
  let s₀ := selectorActualClockVertex R D x a false (hclass a ha) hfa (by change retained F a%2 = Bool.toNat false; simp only [Bool.toNat_false]; rw [hra]; omega)
  let s₁ := selectorActualClockVertex R D x b true (hclass b (by omega)) hfb (by change retained F b%2 = Bool.toNat true; simp only [Bool.toNat_true]; rw [hrb]; omega)
  let θ : SelectorPairInterface R D H := ⟨(s₀,s₁),⟨a,by omega⟩,⟨b,by omega⟩,
    ⟨(R.run x a).2 0,by have H' := selectorPhysicalPosition_le R x a; omega⟩,
    ⟨(R.run x b).2 0,by have H' := selectorPhysicalPosition_le R x b; omega⟩,
    ⟨n,by omega⟩,⟨m,by omega⟩,⟨d,by omega⟩⟩
  refine ⟨θ,?_,rfl,ha',hb',haEnd,hfrontEnd⟩
  exact ⟨w,hn,hm,hw,by change a+n ≤ b; omega,by change b+m ≤ H; omega,hmatch⟩

end Agafonov.Algthermo.Heads
