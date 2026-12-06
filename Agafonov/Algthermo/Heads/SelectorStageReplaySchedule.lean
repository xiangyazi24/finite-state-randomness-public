module
public import Agafonov.Algthermo.Heads.SelectorStageCopyInterval
public import Agafonov.Algthermo.Heads.CorridorMaskedReplay
@[expose] public section

/-!
# A fixed-rank copy schedule for the actual stage

The finite adaptive copying phase of *Selection-based multi-head
Kamae–Weiss* (§3.14.11–14) has one interval of eligible odd ranks
and one constant cursor lag. Fixing these three integers turns the
whole stage into a prescribed causal corridor replay. Its selected
word is maintained in absolute retained rank order.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- A guessed copy phase and lag, expressed in absolute retained ranks. -/
def selectorStageReplaySchedule (first last lag : ℕ) (r : ℕ) : Option ℕ :=
  if r%2 = 1 ∧ first ≤ r/2 ∧ r/2 < last then some (2*(r/2-lag)) else none

/-- The eligible ranks of the finite stage form a single half-open
interval. Throughout the interval the source cursor has constant lag. -/
theorem selectorStageCopySchedule_exists {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j/2) :
    let x := selectorGatedTape R K M P u raw
    let y := output x (adaptiveFlag R x)
    let stop := corridorStageStart K j+corridorStageWidth K j
    ∃ first last lag : ℕ, first ≤ last ∧ last ≤ stop+1 ∧ lag ≤ first ∧
      (∀ i, selectorStageCopyPair R K M P j x i ↔ first ≤ i ∧ i < last) ∧
      (∀ i, first ≤ i → i < last → sparseSelectorSource P y i = i-lag) := by
  intro x y stop
  let A := (Finset.range (stop+1)).filter (selectorStageCopyPair R K M P j x)
  have hmem (i : ℕ) : i ∈ A ↔ selectorStageCopyPair R K M P j x i := by
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      have hr := h.2.2.1
      change 2*i+1 < retained (adaptiveFlag R x) stop at hr
      have ht := retained_le (adaptiveFlag R x) stop
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
  by_cases hA : A.Nonempty
  · let first := A.min' hA
    let endPair := A.max' hA
    let last := endPair+1
    let lag := sparseSelectorMisses P y first
    have hf : selectorStageCopyPair R K M P j x first := (hmem _).mp (A.min'_mem hA)
    have hl : selectorStageCopyPair R K M P j x endPair := (hmem _).mp (A.max'_mem hA)
    have hle : first ≤ endPair := A.min'_le _ (A.max'_mem hA)
    have hlast : endPair < stop+1 := Finset.mem_range.mp (Finset.mem_filter.mp (A.max'_mem hA)).1
    refine ⟨first,last,lag,by omega,by omega,sparseSelectorMisses_le_pair P y first,?_,?_⟩
    · intro i
      constructor
      · intro hi
        have ha := (hmem i).mpr hi
        exact ⟨A.min'_le _ ha,by have H := A.le_max' _ ha; omega⟩
      · rintro ⟨hi,hj⟩
        exact selectorStageCopyPair_interval R K M P j x first i endPair hi (by omega) hf hl
    · intro i hi hj
      have hc : first+(endPair-first) = endPair := Nat.add_sub_of_le hle
      have H := selectorStageCopyPair_source R K M P j hK u raw first (endPair-first) hu hf (hc.symm ▸ hl)
        (i-first) (by omega)
      change sparseSelectorSource P y (first+(i-first)) = sparseSelectorSource P y first+(i-first) at H
      rw [Nat.add_sub_of_le hi] at H
      change sparseSelectorSource P y i = _
      rw [H]
      unfold sparseSelectorSource lag
      have H' := sparseSelectorMisses_le_pair P y first
      omega
  · refine ⟨0,0,0,le_rfl,by omega,le_rfl,?_,?_⟩
    · intro i
      constructor
      · intro h
        exact False.elim (hA ⟨i,(hmem i).mpr h⟩)
      · omega
    · omega

/-- Full physical and selected prefixes, with the relative corridor
position, constitute the exact stage replay state. -/
def corridorActualTrace {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2)
    (left t : ℕ) : CorridorTrace (Fin q) :=
  ⟨(R.run x t).1,(R.run x t).2 0-left,prefixList x t,selectedWord x (adaptiveFlag R x) t⟩

/-- A physical step agreeing with the prescribed corridor and copy
letter is exactly one step of the corridor replay. -/
theorem corridorActualTrace_step {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x side raw : ℕ → Fin 2) (source : ℕ → Option ℕ) (left t : ℕ)
    (hle : left ≤ (R.run x t).2 0) (hs : side ((R.run x t).2 0-left) = x ((R.run x t).2 0))
    (hx : x t = corridorLetter R source (raw t) (corridorActualTrace R x left t)) :
    corridorActualTrace R x left (t+1) = corridorStep R side source (raw t) (corridorActualTrace R x left t) := by
  have hv : (fun i : Fin 1 => x ((R.run x t).2 i)) = fun _ => side ((R.run x t).2 0-left) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1),hs]
  have hrun : R.run x (t+1) = ((R.step (R.run x t).1
      (fun _ => side ((R.run x t).2 0-left),x t)).1,
      fun i => (R.run x t).2 i+((R.step (R.run x t).1 (fun _ => side ((R.run x t).2 0-left),x t)).2 i).toNat) := by
    rw [SelectionRule.run]
    rw [hv]
  unfold corridorActualTrace at hx
  unfold corridorActualTrace corridorStep
  rw [hrun,AdaptiveMultiheadGambler.prefixList_snoc',selectedWord_succ]
  dsimp only
  rw [← hx]
  have ht : adaptiveFlag R x t ↔ R.accepts (R.run x t).1 = true := Iff.rfl
  rw [ht]
  by_cases h : R.accepts (R.run x t).1 = true
  · simp only [ite_eq_left h]
    congr 1; omega
  · simp only [ite_eq_right h,List.append_nil]
    congr 1; omega

/-- The actual tape's fixed stage schedule gives its precise causal
letter on every physical step of that stage, including the fresh half. -/
theorem selectorStageCopySchedule_letter {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (first last lag left t : ℕ) (hu : u.length ≤ t)
    (ha : corridorStageStart K j ≤ t) (hb : t < corridorStageStart K j+corridorStageWidth K j) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let y := output x F
    (∀ i, selectorStageCopyPair R K M P j x i ↔ first ≤ i ∧ i < last) →
    (∀ i, first ≤ i → i < last → sparseSelectorSource P y i = i-lag) →
    x t = corridorLetter R (selectorStageReplaySchedule first last lag) (raw t) (corridorActualTrace R x left t) := by
  intro x F y hinterval hlag
  let A := corridorStageStart K j
  let W := corridorStageWidth K j
  let r := retained F t
  let i := r/2
  have hword : (corridorActualTrace R x left t).selected = prefixList y r := selectedWord_eq_output x F t
  have hlen : (corridorActualTrace R x left t).selected.length = r := (congrArg List.length hword).trans (prefix_length y r)
  have hflag : R.accepts (corridorActualTrace R x left t).state = true ↔ F t := Iff.rfl
  by_cases hf : F t
  · have hf₀ := hflag.mpr hf
    by_cases hc : r%2 = 1 ∧ first ≤ i ∧ i < last
    · have he := (hinterval i).mpr hc.2
      have hidx : 2*i+1 = r := by omega
      have hmid : A+W/2 ≤ t := (finiteSelectedRank_between F (A+W/2) (A+W) t hf
        (by change retained F (A+W/2) ≤ r; rw [← hidx]; exact he.2.1)
        (by change r < retained F (A+W); rw [← hidx]; exact he.2.2.1)).1
      have H := selectorGatedTape_stage_formula R K M P j t hK u raw hu hmid hb
      change x t = (if corridorStageGate K M j ((R.run x A).2 0) ∧ F t ∧ r%2 = 1 ∧
        retained F A ≤ 2*sparseSelectorSource P y i ∧ 2*sparseSelectorSource P y i < retained F (A+W/2)
        then y (2*sparseSelectorSource P y i) else raw t) at H
      rw [ite_eq_left ⟨he.1,hf,hc.1,he.2.2.2.1,he.2.2.2.2⟩,hlag i hc.2.1 hc.2.2] at H
      unfold corridorLetter
      rw [ite_eq_left hf₀,hlen,selectorStageReplaySchedule,ite_eq_left hc,hword]
      have hindex : 2*(i-lag) < r := by omega
      change 2*(r/2-lag) < r at hindex
      simpa only [prefixList,List.getElem?_ofFn,dite_eq_left hindex,Option.getD_some] using H
    · have H : x t = raw t := by
        by_cases hmid : t < A+W/2
        · exact selectorGatedTape_firstHalf_fresh R K M P j hK u raw t hu ha hmid
        · have H := selectorGatedTape_stage_formula R K M P j t hK u raw hu (le_of_not_gt hmid) hb
          change x t = (if corridorStageGate K M j ((R.run x A).2 0) ∧ F t ∧ r%2 = 1 ∧
            retained F A ≤ 2*sparseSelectorSource P y i ∧ 2*sparseSelectorSource P y i < retained F (A+W/2)
            then _ else raw t) at H
          apply H.trans
          apply ite_eq_right
          rintro ⟨hg,_,ho,hs,he⟩
          apply hc
          have hidx : 2*i+1 = r := by omega
          have hret₀ := retainedMonotone F (le_of_not_gt hmid)
          have hret₁ := retainedMonotone F (Nat.succ_le_of_lt hb)
          rw [retained_succ,ite_eq_left hf] at hret₁
          refine ⟨ho,(hinterval i).mp ⟨hg,?_,?_,hs,he⟩⟩
          · change retained F (A+W/2) ≤ 2*i+1
            rw [hidx]
            exact hret₀
          · change 2*i+1 < retained F (A+W)
            rw [hidx]
            change r+1 ≤ retained F (A+W) at hret₁
            omega
      unfold corridorLetter
      rw [ite_eq_left hf₀,hlen,selectorStageReplaySchedule,ite_eq_right hc]
      exact H
  · have hf₀ : ¬ R.accepts (corridorActualTrace R x left t).state = true := fun h => hf (hflag.mp h)
    unfold corridorLetter
    rw [ite_eq_right hf₀]
    exact selectorGatedTape_nonOdd_fresh R K M P u raw t hu (fun h => hf h.1)

end
end Agafonov.Algthermo.Heads
