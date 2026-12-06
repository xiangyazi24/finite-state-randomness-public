module
public import Agafonov.Algthermo.Heads.SelectorFinitePhysicalReplay
public import Agafonov.Algthermo.Heads.SelectorPreparedBlockTail
@[expose] public section

/-!
# The prepared finite target word matches its physical leader word

In *Selection-based multi-head Kamae–Weiss* (§3.14.14), an even
source rank is sampled predictably from the hidden physical
interval, while a copied odd target reads its matching sampled
index. Each other target round reads the corresponding raw root.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- A prepared reader that has the correct letter on every
prescribed target query produces the entire prescribed word. -/
theorem selectorPreparedBlockWord_matches {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r H sourceWidth : ℕ) (copy : ℕ → Prop) (mark : List (Fin 2) → Prop)
    (w : Fin ((H+1)+(sourceWidth+(H+1))) → Fin 2) (x : ℕ → Fin 2)
    (h : ∀ (i : ℕ) (hi : i < H), let k := r+(S.select s (prefixList x i)).length
      (if S.keep (S.run s (prefixList x i)) = true ∧ k%2 = 1 ∧ copy k then
        paddedRetainedSample sourceWidth mark
          (paddedRetainedInput (fun j : Fin (sourceWidth+(H+1)) => w (j.natAdd (H+1)))) (k/2-r/2)
      else w ((⟨i,Nat.lt_succ_of_le hi.le⟩ : Fin (H+1)).castAdd (sourceWidth+(H+1)))) = x i) :
    List.ofFn (selectorPreparedBlockWord S s r H sourceWidth copy mark w) = prefixList x H := by
  let raw (i : Fin (H+1)) := w (i.castAdd (sourceWidth+(H+1)))
  let hidden (i : Fin (sourceWidth+(H+1))) := w (i.natAdd (H+1))
  let sampled (j : Fin (H+1)) := paddedRetainedSample sourceWidth mark (paddedRetainedInput hidden) j.val
  let read := selectorPreparedReader S s r H copy
  let omega : Fin ((H+1)+(H+1)) → Fin 2 := Fin.addCases raw sampled
  change prefixList (freshQueryTape read omega) H = prefixList x H
  rw [freshQueryTape_word read omega H]
  apply (freshQueryWord_iff read omega x H).mpr
  intro i hi
  let u := prefixList x i
  let k := r+(S.select s u).length
  have hindex : k/2-r/2 ≤ H := by
    have E := S.select_length_le s u
    have hlen : u.length = i := prefix_length _ _
    rw [hlen] at E
    dsimp [k]
    omega
  have hraw : u.length = i := prefix_length _ _
  have he := h i hi
  change (if S.keep (S.run s u) = true ∧ k%2 = 1 ∧ copy k then
    paddedRetainedSample sourceWidth mark (paddedRetainedInput hidden) (k/2-r/2)
    else raw ⟨i,by omega⟩) = x i at he
  by_cases hc : S.keep (S.run s u) = true ∧ k%2 = 1 ∧ copy k
  · have haddr : read u = (⟨k/2-r/2,Nat.lt_succ_of_le hindex⟩ : Fin (H+1)).natAdd (H+1) := by
      unfold read selectorPreparedReader selectorTargetReplayRead
      rw [ite_eq_left hc]
      apply Fin.ext
      change (H+1)+min H (k/2-r/2) = (H+1)+(k/2-r/2)
      rw [min_eq_right hindex]
    rw [show prefixList x i = u from rfl,haddr]
    dsimp only [omega]
    rw [Fin.addCases_right]
    rw [ite_eq_left hc] at he
    exact he
  · have haddr : read u = (⟨i,by omega⟩ : Fin (H+1)).castAdd (H+1) := by
      unfold read selectorPreparedReader selectorTargetReplayRead
      rw [ite_eq_right hc]
      apply Fin.ext
      change min H u.length = i
      rw [hraw,min_eq_right hi.le]
    rw [show prefixList x i = u from rfl,haddr]
    dsimp only [omega]
    rw [Fin.addCases_left]
    rw [ite_eq_right hc] at he
    exact he

/-- The source and target finite corridor controls match an actual
physical window whenever its copied ranks have corresponding marked
source positions inside the hidden source interval. -/
theorem selectorPreparedBlockWord_actual {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x raw sideSource sideFront : ℕ → Fin 2) (a t sourceWidth H : ℕ)
    (copy : ℕ → Prop) (w : Fin ((H+1)+(sourceWidth+(H+1))) → Fin 2)
    (hs : ∀ i < sourceWidth, sideSource ((R.run x (a+i)).2 0-(R.run x a).2 0) = x ((R.run x (a+i)).2 0))
    (hf : ∀ i < H, sideFront ((R.run x (t+i)).2 0-(R.run x t).2 0) = x ((R.run x (t+i)).2 0))
    (hSourceRaw : ∀ i < sourceWidth, paddedRetainedInput
      (fun j : Fin (sourceWidth+(H+1)) => w (j.natAdd (H+1))) i = x (a+i))
    (hFrontRaw : ∀ i : Fin (H+1), w (i.castAdd (sourceWidth+(H+1))) = raw (t+i.val)) :
    let F := adaptiveFlag R x
    let r := retained F t
    let r₀ := retained F a
    let S₀ := corridorFiniteSelector R (R.run x a).1 sideSource sourceWidth
    let S₁ := corridorFiniteSelector R (R.run x t).1 sideFront H
    r₀%2 = 0 →
    (∀ i < H, F (t+i) → retained F (t+i)%2 = 1 → copy (retained F (t+i)) →
      ∃ j < sourceWidth, F (a+j) ∧ retained F (a+j) = r₀+2*(retained F (t+i)/2-r/2) ∧ x (a+j) = x (t+i)) →
    (∀ i < H, ¬ (F (t+i) ∧ retained F (t+i)%2 = 1 ∧ copy (retained F (t+i))) → x (t+i) = raw (t+i)) →
    List.ofFn (selectorPreparedBlockWord S₁ S₁.start r H sourceWidth copy (selectorEvenMark S₀ S₀.start r₀) w) =
      prefixList (fun i => x (t+i)) H := by
  intro F r r₀ S₀ S₁ hr hcopy hraw
  apply selectorPreparedBlockWord_matches S₁ S₁.start r H sourceWidth copy (selectorEvenMark S₀ S₀.start r₀) w (fun i => x (t+i))
  intro i hi
  let u := prefixList (fun j => x (t+j)) i
  let k := r+(S₁.select S₁.start u).length
  have ht := corridorFiniteSelector_actual R x sideFront t H hf i hi.le
  have hk : k = retained F (t+i) := by
    change r+(S₁.select S₁.start u).length = _
    have H' : (S₁.select S₁.start u).length+r = retained F (t+i) := ht.2.2
    omega
  have hkeep : S₁.keep (S₁.run S₁.start u) = true ↔ F (t+i) := by
    change R.accepts (S₁.run S₁.start u).1 = true ↔ _
    rw [ht.1]
    rfl
  change (if S₁.keep (S₁.run S₁.start u) = true ∧ k%2 = 1 ∧ copy k then _ else _) = _
  by_cases h : F (t+i) ∧ retained F (t+i)%2 = 1 ∧ copy (retained F (t+i))
  · have hc : S₁.keep (S₁.run S₁.start u) = true ∧ k%2 = 1 ∧ copy k :=
      ⟨hkeep.mpr h.1,by rw [hk]; exact h.2.1,by rw [hk]; exact h.2.2⟩
    rw [ite_eq_left hc]
    change paddedRetainedSample sourceWidth (selectorEvenMark S₀ S₀.start r₀)
      (paddedRetainedInput (fun j : Fin (sourceWidth+(H+1)) => w (j.natAdd (H+1)))) (k/2-r/2) = x (t+i)
    rw [hk]
    obtain ⟨j,hj,hF,hcount,hletter⟩ := hcopy i hi h.1 h.2.1 h.2.2
    have hsrc := corridorFiniteSelector_actual R x sideSource a sourceWidth hs j hj.le
    have hS : S₀.keep (S₀.run S₀.start (prefixList (fun i => x (a+i)) j)) = true := by
      change R.accepts (S₀.run S₀.start (prefixList (fun i => x (a+i)) j)).1 = true
      rw [hsrc.1]
      exact hF
    have hN : (S₀.select S₀.start (prefixList (fun i => x (a+i)) j)).length = 2*(retained F (t+i)/2-r/2) := by
      have H' : (S₀.select S₀.start (prefixList (fun i => x (a+i)) j)).length+r₀ = retained F (a+j) := hsrc.2.2
      omega
    exact (selectorEvenMark_padded_value S₀ S₀.start r₀ sourceWidth (H+1) hr (fun i => x (a+i)) _ hSourceRaw
      j (retained F (t+i)/2-r/2) hj hS hN).trans hletter
  · have hc : ¬ (S₁.keep (S₁.run S₁.start u) = true ∧ k%2=1 ∧ copy k) := by
      rintro ⟨h₀,h₁,h₂⟩
      exact h ⟨hkeep.mp h₀,by simpa only [hk] using h₁,by simpa only [hk] using h₂⟩
    rw [ite_eq_right hc,hFrontRaw]
    exact (hraw i hi h).symm

end
end Agafonov.Algthermo.Heads
