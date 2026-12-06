module
public import Agafonov.Algthermo.Heads.SelectorGatedPhysicalMatch
public import Agafonov.Algthermo.Heads.SelectorCorridorFinite
public import Agafonov.Algthermo.Heads.PaddedRetainedSampling
@[expose] public section

/-!
# Predictable source marks and finite target controls on an actual corridor

The withheld-source replay in *Selection-based multi-head
Kamae–Weiss* (§3.14.14) uses the physical leader history and a fixed
corridor table. The finite reader follows the real control and
retained count, so its even source marks and its front copy
addresses are predictable from the respective leader words.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- A finite corridor replay of actual leader letters reproduces
its actual state, relative trailer movement and retained count. -/
theorem corridorFiniteSelector_actual {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x side : ℕ → Fin 2) (a H : ℕ)
    (hside : ∀ i < H, side ((R.run x (a+i)).2 0-(R.run x a).2 0) = x ((R.run x (a+i)).2 0)) :
    let S := corridorFiniteSelector R (R.run x a).1 side H
    ∀ n ≤ H, let w := prefixList (fun i => x (a+i)) n
      (S.run S.start w).1 = (R.run x (a+n)).1 ∧
      (S.run S.start w).2.val+(R.run x a).2 0 = (R.run x (a+n)).2 0 ∧
      (S.select S.start w).length+retained (adaptiveFlag R x) a = retained (adaptiveFlag R x) (a+n) := by
  intro S n hn
  induction n with
  | zero => simp [S,corridorFiniteSelector,prefix_zero]
  | succ n ih =>
    let w := prefixList (fun i => x (a+i)) n
    let z := S.run S.start w
    have h := ih (Nat.le_of_succ_le hn)
    have hs : z.1 = (R.run x (a+n)).1 := h.1
    have hp : z.2.val+(R.run x a).2 0 = (R.run x (a+n)).2 0 := h.2.1
    have hk : (S.select S.start w).length+retained (adaptiveFlag R x) a = retained (adaptiveFlag R x) (a+n) := h.2.2
    have hpos : z.2.val = (R.run x (a+n)).2 0-(R.run x a).2 0 := by omega
    have hview : (fun _ : Fin 1 => side z.2.val) = fun i => x ((R.run x (a+n)).2 i) := by
      funext i
      rw [hpos,hside n (Nat.lt_of_succ_le hn),Subsingleton.elim i (0 : Fin 1)]
    let d := R.step (R.run x (a+n)).1 (fun i => x ((R.run x (a+n)).2 i),x (a+n))
    have hrun : R.run x (a+n+1) = (d.1,fun i => (R.run x (a+n)).2 i+(d.2 i).toNat) := rfl
    have hgrowth := selectorPhysicalPosition_growth R x a n
    have hclamp : z.2.val+(d.2 0).toNat ≤ H := by
      have H' := Bool.toNat_le (d.2 0)
      omega
    rw [AdaptiveMultiheadGambler.prefixList_snoc']
    dsimp only
    rw [Selector.run_append,Selector.select_append]
    change (S.step z (x (a+n))).1 = _ ∧
      (S.step z (x (a+n))).2.val+_ = _ ∧
      (S.select S.start w++S.select z [x (a+n)]).length+_ = _
    have he : S.step z (x (a+n)) = (d.1,⟨z.2.val+(d.2 0).toNat,Nat.lt_succ_of_le hclamp⟩) := by
      apply Prod.ext
      · change (R.step z.1 (fun _ => side z.2.val,x (a+n))).1 = d.1
        simp only [hs,hview,d]
      · apply Fin.ext
        change min H (z.2.val+((R.step z.1 (fun _ => side z.2.val,x (a+n))).2 0).toNat) =
          z.2.val+(d.2 0).toNat
        rw [hs,hview]
        exact min_eq_right hclamp
    rw [he,show a+(n+1) = a+n+1 by omega,hrun]
    refine ⟨rfl,?_,?_⟩
    · change z.2.val+(d.2 0).toNat+(R.run x a).2 0 = (R.run x (a+n)).2 0+(d.2 0).toNat
      omega
    ·
      rw [List.length_append,retained_succ]
      by_cases hf : adaptiveFlag R x (a+n)
      · have hkeep : S.keep z = true := by change R.accepts z.1 = true; rw [hs]; exact hf
        rw [ite_eq_left hf]
        simp only [Selector.select,hkeep,ite_true,List.length_cons,List.length_nil]
        omega
      · have hkeep : ¬ S.keep z = true := by change ¬ R.accepts z.1 = true; rw [hs]; exact hf
        rw [ite_eq_right hf]
        simp only [Selector.select,ite_eq_right hkeep,List.length_nil]
        omega

/-- Mark an even retained leader read in the finite corridor replay. -/
def selectorEvenMark {Q : Type*} (S : Selector (Fin 2) Q) (s : Q) (r : ℕ) (w : List (Fin 2)) : Prop :=
  S.keep (S.run s w) = true ∧ (r+(S.select s w).length)%2 = 0

/-- From an entering even rank, the even pre-read marks count
exactly the rounded-up half of the retained word length. -/
theorem selectorEvenMark_count {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r : ℕ) (hr : r%2 = 0) (x : ℕ → Fin 2) (n : ℕ) :
    retained (fun j => selectorEvenMark S s r (prefixList x j)) n = ((S.select s (prefixList x n)).length+1)/2 := by
  induction n with
  | zero => simp [retained,prefix_zero]
  | succ n ih =>
      rw [retained_succ,ih,AdaptiveMultiheadGambler.prefixList_snoc',Selector.select_append,List.length_append]
      let k := (S.select s (prefixList x n)).length
      let q := S.run s (prefixList x n)
      change (k+1)/2+(@ite ℕ (S.keep q = true ∧ (r+k)%2 = 0) (Classical.propDecidable _) 1 0) =
        (k+(S.select q [x n]).length+1)/2
      by_cases hk : S.keep q = true
      · have hlen : (S.select q [x n]).length = 1 := by simp [Selector.select,hk]
        rw [hlen]
        by_cases hp : (r+k)%2 = 0
        · rw [ite_eq_left ⟨hk,hp⟩]
          omega
        · rw [ite_eq_right (fun h => hp h.2)]
          omega
      · have hlen : (S.select q [x n]).length = 0 := by simp [Selector.select,hk]
        rw [hlen,ite_eq_right (fun h => hk h.1)]
        omega

/-- A genuinely marked source read before the cap equals the
corresponding letter of the finite padded sampled vector. -/
theorem selectorEvenMark_padded_value {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r H m : ℕ) (hr : r%2 = 0) (x : ℕ → Fin 2) (v : Fin (H+m) → Fin 2)
    (hraw : ∀ t < H, paddedRetainedInput v t = x t)
    (t j : ℕ) (ht : t < H) (hkeep : S.keep (S.run s (prefixList x t)) = true)
    (hcount : (S.select s (prefixList x t)).length = 2*j) :
    paddedRetainedSample H (selectorEvenMark S s r) (paddedRetainedInput v) j = x t := by
  let z := paddedRetainedInput v
  let F := paddedRetainedFlag H (selectorEvenMark S s r) z
  let P (i : ℕ) := selectorEvenMark S s r (prefixList x i)
  have he (i : ℕ) (hi : i ≤ t) : F i ↔ P i := by
    have hw : prefixList z i = prefixList x i := congrArg List.ofFn (funext (fun j : Fin i => hraw j.val (j.isLt.trans_le hi |>.trans ht)))
    unfold F paddedRetainedFlag P
    rw [hw]
    exact or_iff_right (Nat.not_le_of_gt (hi.trans_lt ht))
  have hP : P t := ⟨hkeep,by rw [hcount]; omega⟩
  have hF : F t := (he t le_rfl).mpr hP
  have hc : retained F t = retained P t := by
    unfold retained
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (fun h => he i h.le)
  rw [selectorEvenMark_count S s r hr x t,hcount] at hc
  have hj : retained F t = j := by omega
  have hnth : Nat.nth F j = t := by rw [← hj,retained_eq_natCount]; exact Nat.nth_count hF
  unfold paddedRetainedSample
  change z (Nat.nth F j) = x t
  rw [hnth]
  exact hraw t ht

end Agafonov.Algthermo.Heads
