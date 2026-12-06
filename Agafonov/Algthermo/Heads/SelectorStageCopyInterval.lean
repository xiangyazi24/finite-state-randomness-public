module
public import Agafonov.Algthermo.Heads.SelectorGatedPhysicalMatch
@[expose] public section

/-!
# The finite contiguous copied rank interval of a geometric stage

The adaptive construction of *Selection-based multi-head
Kamae–Weiss* (§3.14.11–12) uses a global sparse cursor. Within a
stage the source rank is monotone; eligible odd ranks form an
interval, and throughout that interval the cursor lag is constant.
These finite statements require no density assumption.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- Every rank strictly below the finite retained count has a
selected physical position before the cutoff. -/
theorem finiteSelectedRank_exists (F : ℕ → Prop) (N r : ℕ) (hr : r < retained F N) :
    ∃ n < N, F n ∧ retained F n = r := by
  induction N with
  | zero => simp [retained] at hr
  | succ N ih =>
      by_cases h : r < retained F N
      · obtain ⟨n,hn,hf,hcount⟩ := ih h
        exact ⟨n,hn.trans (Nat.lt_succ_self N),hf,hcount⟩
      · have H := hr
        rw [retained_succ] at H
        by_cases hF : F N
        · rw [ite_eq_left hF] at H
          exact ⟨N,Nat.lt_succ_self _,hF,by omega⟩
        · rw [ite_eq_right hF,Nat.add_zero] at H
          exact (h H).elim

/-- A selected physical time is in a half-open physical interval
exactly when its rank is between the interval's retained counts. -/
theorem finiteSelectedRank_between (F : ℕ → Prop) (a b n : ℕ) (hf : F n)
    (ha : retained F a ≤ retained F n) (hb : retained F n < retained F b) : a ≤ n ∧ n < b := by
  constructor
  · by_contra! h
    have H := retainedMonotone F (show n+1 ≤ a by omega)
    rw [retained_succ,ite_eq_left hf] at H
    omega
  · by_contra! h
    exact (not_lt_of_ge (retainedMonotone F h)) hb

/-- The source cursor on pair indices is monotone. -/
theorem sparseSelectorSource_monotone (P : ℕ) (y : ℕ → Fin 2) : Monotone (sparseSelectorSource P y) :=
  monotone_nat_of_le_succ (fun i => (sparseSelectorSource_step P y i).1)

/-- A pair index is copied in the specified stage precisely when its
odd rank belongs to the second half and its source belongs to the
fresh first half, with the stage gate open. -/
def selectorStageCopyPair {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (x : ℕ → Fin 2) (i : ℕ) : Prop :=
  let a := corridorStageStart K j
  let mid := a+corridorStageWidth K j/2
  let stop := a+corridorStageWidth K j
  let F := adaptiveFlag R x
  let y := output x F
  corridorStageGate K M j ((R.run x a).2 0) ∧ retained F mid ≤ 2*i+1 ∧
    2*i+1 < retained F stop ∧ retained F a ≤ 2*sparseSelectorSource P y i ∧
    2*sparseSelectorSource P y i < retained F mid

/-- The eligible copied indices of one finite geometric stage are
order-convex. -/
theorem selectorStageCopyPair_interval {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (x : ℕ → Fin 2) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : selectorStageCopyPair R K M P j x a) (hc : selectorStageCopyPair R K M P j x c) :
    selectorStageCopyPair R K M P j x b := by
  unfold selectorStageCopyPair at ha hc ⊢
  have h₀ := sparseSelectorSource_monotone P (output x (adaptiveFlag R x)) hab
  have h₁ := sparseSelectorSource_monotone P (output x (adaptiveFlag R x)) hbc
  exact ⟨ha.1,by omega,by omega,by omega,by omega⟩

/-- Every eligible finite pair has the physical matching odd copy
and a source even position in the fresh first half. -/
theorem selectorStageCopyPair_actual {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2) (i : ℕ)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j/2) :
    let x := selectorGatedTape R K M P u raw
    let y := output x (adaptiveFlag R x)
    selectorStageCopyPair R K M P j x i →
    y (2*i+1) = y (2*sparseSelectorSource P y i) := by
  intro x y hi
  let A := corridorStageStart K j
  let W := corridorStageWidth K j
  let F := adaptiveFlag R x
  obtain ⟨hgate,hlo,hhi,hsrc,hmid⟩ := hi
  obtain ⟨t,ht,hf,hr⟩ := finiteSelectedRank_exists F (A+W) (2*i+1) hhi
  have htm : A+W/2 ≤ t := (finiteSelectedRank_between F (A+W/2) (A+W) t hf (hr.symm ▸ hlo) (hr.symm ▸ hhi)).1
  have H := selectorGatedTape_selected_copy R K M P j t hK u raw (hu.trans htm) htm ht hgate hf
    (by rw [hr]; omega)
  have hhalf : retained F t/2 = i := by rw [hr]; omega
  rw [hhalf] at H
  have h := (H hsrc hmid).2
  rwa [hr] at h

/-- Throughout the eligible interval the source indices are
consecutive and the sparse cursor lag is unchanged. -/
theorem selectorStageCopyPair_source {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2) (a d : ℕ)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j/2) :
    let x := selectorGatedTape R K M P u raw
    let y := output x (adaptiveFlag R x)
    selectorStageCopyPair R K M P j x a → selectorStageCopyPair R K M P j x (a+d) →
    ∀ k ≤ d, sparseSelectorSource P y (a+k) = sparseSelectorSource P y a+k := by
  intro x y ha hd k hk
  apply (sparseSelectorSource_on_copy_interval P y a k ?_).2
  intro i hi
  exact selectorStageCopyPair_actual R K M P j hK u raw (a+i) hu
    (selectorStageCopyPair_interval R K M P j x a (a+i) (a+d) (by omega) (by omega) ha hd)

/-- Among selected positions, the retained rank order is the
physical time order. -/
theorem finiteSelectedRank_mono (F : ℕ → Prop) (a b : ℕ) (hb : F b)
    (h : retained F a ≤ retained F b) : a ≤ b := by
  by_contra! htime
  have H := retainedMonotone F (show b+1 ≤ a by omega)
  rw [retained_succ,ite_eq_left hb] at H
  omega

/-- A subinterval of eligible pairs has the actual marked source
and front histories at both endpoints, matching the free clock
throughout the copy interval. -/
theorem selectorStageCopyPair_histories {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2) (i d : ℕ)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j) :
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let H := A+W
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let y := output x F
    selectorStageCopyPair R K M P (j+1) x i → selectorStageCopyPair R K M P (j+1) x (i+d) →
    ∃ a b n m : ℕ, ∃ w : SelectorClockWords,
      A ≤ a ∧ a+n < A+W/2 ∧ A+W/2 ≤ b ∧ b+m < H ∧
      F a ∧ F b ∧ retained F a = 2*sparseSelectorSource P y i ∧ retained F b = 2*i+1 ∧
      F (a+n) ∧ F (b+m) ∧ retained F (a+n) = retained F a+2*d ∧ retained F (b+m) = retained F b+2*d ∧
      w.1.length = n ∧ w.2.length = m ∧
      selectorClockWordsValid R (selectorFreeState R x a,selectorFreeState R x b) d W w ∧
      SelectorPhysicalPairMatch R x raw (selectorFreeState R x a) (selectorFreeState R x b) w.1 w.2
        a b ((R.run x a).2 0) ((R.run x b).2 0) H := by
  intro A W H x F y hi hd
  have hK₂ : 2 ≤ K := by omega
  have hgate := hi.1
  have hquiet := corridorStageGate_quiet K M j ((R.run x A).2 0) hM hK hgate
  have hprefix : u.length ≤ A+W/2 := by
    have h₀ := hquiet.1
    have h₁ := (hquiet.2.2 0 (Nat.zero_le _)).2
    omega
  let c := sparseSelectorSource P y i
  have hsource (k : ℕ) (hk : k ≤ d) : sparseSelectorSource P y (i+k) = c+k :=
    selectorStageCopyPair_source R K M P (j+1) hK₂ u raw i d hprefix hi hd k hk
  obtain ⟨a,ha,haf,har⟩ := finiteSelectedRank_exists F (A+W/2) (2*c) hi.2.2.2.2
  obtain ⟨b,hb,hbf,hbr⟩ := finiteSelectedRank_exists F H (2*i+1) hi.2.2.1
  obtain ⟨a',ha',haf',har'⟩ := finiteSelectedRank_exists F (A+W/2)
    (2*sparseSelectorSource P y (i+d)) hd.2.2.2.2
  obtain ⟨b',hb',hbf',hbr'⟩ := finiteSelectedRank_exists F H (2*(i+d)+1) hd.2.2.1
  have ha₀ : A ≤ a := (finiteSelectedRank_between F A (A+W/2) a haf (har.symm ▸ hi.2.2.2.1)
    (har.symm ▸ hi.2.2.2.2)).1
  have hb₀ : A+W/2 ≤ b := (finiteSelectedRank_between F (A+W/2) H b hbf (hbr.symm ▸ hi.2.1)
    (hbr.symm ▸ hi.2.2.1)).1
  have haOrd : a ≤ a' := finiteSelectedRank_mono F a a' haf' (by rw [har,har',hsource d le_rfl]; omega)
  have hbOrd : b ≤ b' := finiteSelectedRank_mono F b b' hbf' (by rw [hbr,hbr']; omega)
  let n := a'-a
  let m := b'-b
  have han : a+n = a' := Nat.add_sub_of_le haOrd
  have hbm : b+m = b' := Nat.add_sub_of_le hbOrd
  let v₀ := selectorPhysicalHistory R x (fun k => raw (H+2*(k-a))) a n
  let v₁ := selectorPhysicalHistory R x (fun k => raw (H+2*(k-b)+1)) b m
  have hlen₀ : v₀.length = n := selectorPhysicalHistory_length _ _ _ _ _
  have hlen₁ : v₁.length = m := selectorPhysicalHistory_length _ _ _ _ _
  have hlag (r : ℕ) (hr : r < m) (k : ℕ) (hf : F (b+r))
      (hc : retained F (b+r) = retained F b+2*k) :
      sparseSelectorSource P y (retained F (b+r)/2) = retained F a/2+k ∧
        retained F a+2*k < retained F (A+W/2) := by
    have hrank := retainedMonotone F (show b+r ≤ b' by omega)
    have hk : k ≤ d := by omega
    have he : retained F (b+r)/2 = i+k := by omega
    have hs := hsource k hk
    rw [he,hs,har]
    refine ⟨by omega,?_⟩
    have H' := (selectorStageCopyPair_interval R K M P (j+1) x i (i+k) (i+d) (by omega) (by omega) hi hd).2.2.2.2
    change 2*sparseSelectorSource P y (i+k) < retained F (A+W/2) at H'
    rw [hs] at H'
    omega
  have hmatch := selectorGatedTape_physicalMatch R K M P j hM hK u raw hu a b n m hgate ha₀
    (by change a+n ≤ A+W/2; rw [han]; exact ha'.le) hb₀
    (by change b+m ≤ H; rw [hbm]; exact hb'.le)
    (by change retained F a%2=0; omega) (by change retained F b%2=1; omega) hlag
  have hstop₀ : selectorClockBoundary R (selectorFreeState R x a) false d v₀ := by
    apply selectorPhysicalHistory_boundary R x _ a n d false
    · rwa [han]
    · change retained F (a+n) = retained F a+2*d
      rw [han,har,har',hsource d le_rfl]
      omega
  have hstop₁ : selectorClockBoundary R (selectorFreeState R x b) true d v₁ := by
    apply selectorPhysicalHistory_boundary R x _ b m d true
    · rwa [hbm]
    · rw [hbm,hbr,hbr']
      omega
  have hsourceEnd : retained F (a+n) = retained F a+2*d := by
    rw [han,har,har',hsource d le_rfl]
    omega
  have hfrontEnd : retained F (b+m) = retained F b+2*d := by
    rw [hbm,hbr,hbr']
    omega
  refine ⟨a,b,n,m,(v₀,v₁),ha₀,by omega,hb₀,by omega,haf,hbf,har,hbr,han.symm ▸ haf',hbm.symm ▸ hbf',
    hsourceEnd,hfrontEnd,hlen₀,hlen₁,?_,hmatch⟩
  exact ⟨by rw [hlen₀]; omega,by rw [hlen₁]; omega,hstop₀,hstop₁⟩

end Agafonov.Algthermo.Heads
