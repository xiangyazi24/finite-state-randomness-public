module
public import Agafonov.Algthermo.Heads.SelectorHolePrefixView
@[expose] public section

/-!
# Noncontact capital on the actual geometric selector stage

In *Selection-based multi-head Kamae–Weiss* (§3.14.14–15), a
fixed interface specifies a hidden source interval and the
front block. Matched entrances, the constant copied-rank lag and
the quiet raw corridor give the prescribed old view and a uniform
finite target word. The Markov estimate is unconditional on the
matching event.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- In an open geometric stage, every trailer read lies in the
raw exterior quiet corridor before the hidden source hole. -/
theorem selectorHole_stageSide {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (a c t left n : ℕ) (ha : corridorStageStart K (j+1) ≤ a) (hat : a ≤ t)
    (hn₀ : corridorStageStart K (j+1) ≤ n) (hn₁ : n ≤ corridorStageStart K (j+1)+corridorStageWidth K (j+1)) :
    let x := selectorGatedTape R K M P u raw
    let v := fun i : selectorHoleOutside a c t => raw i.val
    left = (R.run x (corridorStageStart K (j+1))).2 0 → corridorStageGate K M (j+1) left →
    left ≤ (R.run x n).2 0 ∧ (R.run x n).2 0 < a ∧
      selectorHoleExterior a c t v ((R.run x n).2 0) = x ((R.run x n).2 0) := by
  intro x v hleft hgate
  let A := corridorStageStart K (j+1)
  let W := corridorStageWidth K (j+1)
  have hquiet := corridorStageGate_quiet K M j left hM hK hgate
  have hlo : left ≤ (R.run x n).2 0 := by rw [hleft]; exact selectorPhysicalPosition_monotone R x hn₀
  have hhi : (R.run x n).2 0 ≤ left+W := by
    have H := selectorPhysicalPosition_growth R x A (n-A)
    rw [Nat.add_sub_of_le hn₀,← hleft] at H
    omega
  have hlt : (R.run x n).2 0 < a := by
    have H := (hquiet.2.2 W le_rfl).2
    omega
  have hraw := selectorGatedTape_corridor_fresh R K M P j left hM hK u raw hu hgate
    ((R.run x n).2 0-left) (by omega)
  rw [Nat.add_sub_of_le hlo] at hraw
  exact ⟨hlo,hlt,(selectorHoleExterior_eq a c t raw _ (by omega) (Or.inl hlt)).trans hraw.symm⟩

/-- Fixed data required of a matching source-hole/front interface. -/
structure SelectorHoleMatch {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (x : ℕ → Fin 2) (a c t L left first last lag r₀ r₁ exitRank : ℕ)
    (sourceState frontState exitState : Fin q) (sourceTail frontTail exitTail : ℕ) : Prop where
  /-- The open stage's actual trailer entrance. -/
  leftMatch : left = (R.run x (corridorStageStart K (j+1))).2 0
  /-- The stage is open. -/
  gate : corridorStageGate K M (j+1) left
  /-- The source entrance control and position. -/
  sourceMatch : sourceState = (R.run x a).1 ∧ sourceTail = (R.run x a).2 0
  /-- The target entrance control and position. -/
  frontMatch : frontState = (R.run x t).1 ∧ frontTail = (R.run x t).2 0
  /-- The source exit control and stage-relative position. -/
  exitMatch : exitState = (R.run x c).1 ∧ exitTail = (R.run x c).2 0-left
  /-- The source and front entering retained ranks and guessed source exit rank. -/
  rankMatch : r₀ = retained (adaptiveFlag R x) a ∧ r₁ = retained (adaptiveFlag R x) t ∧
    exitRank = retained (adaptiveFlag R x) c
  /-- The finite copied rank interval. -/
  copyInterval : ∀ i, selectorStageCopyPair R K M P (j+1) x i ↔ first ≤ i ∧ i < last
  /-- The constant sparse lag on the copied rank interval. -/
  copyLag : ∀ i, first ≤ i → i < last → sparseSelectorSource P (output x (adaptiveFlag R x)) i = i-lag
  /-- Every copy in the target block has its source before the guessed hole exit. -/
  sourceSupply : ∀ i < L, adaptiveFlag R x (t+i) → retained (adaptiveFlag R x) (t+i)%2 = 1 →
    first ≤ retained (adaptiveFlag R x) (t+i)/2 → retained (adaptiveFlag R x) (t+i)/2 < last →
    2*(retained (adaptiveFlag R x) (t+i)/2-lag) < exitRank

/-- The fixed-interface actual noncontact block multiplier has a
Markov tail. This covers any additional matching restrictions
without conditioning on their occurrence. -/
theorem selectorNoncontactStage_tail {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2))
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (a c t L left first last lag r₀ r₁ exitRank : ℕ)
    (sourceState frontState exitState : Fin q) (sourceTail frontTail exitTail : ℕ)
    (ha : corridorStageStart K (j+1) ≤ a) (hac : a ≤ c)
    (hc : c ≤ corridorStageStart K (j+1)+corridorStageWidth K (j+1)/2)
    (ht : corridorStageStart K (j+1)+corridorStageWidth K (j+1)/2 ≤ t)
    (hH : t+L ≤ corridorStageStart K (j+1)+corridorStageWidth K (j+1))
    (hlag : lag ≤ first) (hfirst : first ≤ r₁/2) (hr : r₀ = 2*(r₁/2-lag))
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (g : Fin r) (p : Fin k → ℕ)
    (haway : ∀ i, p i+L < a ∨ c ≤ p i) (T : ℝ) (hT : 0 < T)
    (bad : Set (ℕ → Fin 2))
    (hbad : ∀ raw ∈ bad, let x := selectorGatedTape R K M P u raw
      SelectorHoleMatch R K M P j x a c t L left first last lag r₀ r₁ exitRank
        sourceState frontState exitState sourceTail frontTail exitTail ∧
      T ≤ (blockTrace G (prefixList x t) g p (prefixList (fun i => x (t+i)) L)).factors.prod) :
    fairRootLaw ℕ bad ≤ ENNReal.ofReal (1/T) := by
  let A := corridorStageStart K (j+1)
  let W := corridorStageWidth K (j+1)
  let H := A+W
  let d := c-a
  let outside := selectorHoleOutside a c t
  let addr := selectorHoleAddress a c t H L
  let extRaw (v : outside → Fin 2) := selectorHoleExterior a c t v
  let S₀ (v : outside → Fin 2) := corridorFiniteSelector R sourceState (fun i => extRaw v (sourceTail+i)) d
  let S₁ (v : outside → Fin 2) := corridorFiniteSelector R frontState (fun i => extRaw v (frontTail+i)) L
  let mark (v : outside → Fin 2) := selectorEvenMark (S₀ v) (S₀ v).start r₀
  let copy (n : ℕ) := first ≤ n/2 ∧ n/2 < last
  let old (v : outside → Fin 2) := selectorHolePrefixWord R K M P u a c t left first last lag exitState exitTail exitRank v
  have hct : c ≤ t := hc.trans ht
  apply selectorPreparedBlock_tail outside L d addr (selectorHoleAddress_injective a c t H L hac hct hH)
    (selectorHoleAddress_fresh a c t H L hac hct hH) S₁ (fun v => (S₁ v).start) r₁ copy mark G old g p T hT bad
  intro raw hraw v
  let x := selectorGatedTape R K M P u raw
  let F := adaptiveFlag R x
  let y := output x F
  obtain ⟨hm,hcapital⟩ := hbad raw hraw
  have hprefix : u.length ≤ a := by
    have hq := corridorStageGate_quiet K M j left hM hK hm.gate
    have H₀ := hq.1
    have H₁ := (hq.2.2 0 (Nat.zero_le _)).2
    omega
  have hside (n : ℕ) (hn₀ : A ≤ n) (hn₁ : n ≤ H) := selectorHole_stageSide R K M P j hM hK u raw hu a c t left n ha
    (by omega) hn₀ hn₁ hm.leftMatch hm.gate
  have hsource : retained F a = 2*(retained F t/2-lag) := by rw [← hm.rankMatch.1,← hm.rankMatch.2.1,hr]
  have hold := selectorHolePrefixWord_agrees R K M P (j+1) (by omega) u raw a c t left first last lag
    exitState exitTail exitRank ha hac hct (by omega) hprefix hlag hm.exitMatch.1 hm.exitMatch.2 hm.rankMatch.2.2
    hsource hm.copyInterval hm.copyLag (fun n hn hn' => by
      have H' := hside n (by omega) (by omega)
      exact ⟨H'.1,by
        have hle : left ≤ (R.run x n).2 0 := H'.1
        change extRaw v (left+((R.run x n).2 0-left)) = x ((R.run x n).2 0)
        rw [Nat.add_sub_of_le hle]
        exact H'.2.2⟩)
  let w := fun i => raw (addr i)
  have hSourceSide (i : ℕ) (hi : i < d) : extRaw v (sourceTail+((R.run x (a+i)).2 0-(R.run x a).2 0)) =
      x ((R.run x (a+i)).2 0) := by
    rw [hm.sourceMatch.2,Nat.add_sub_of_le (selectorPhysicalPosition_monotone R x (Nat.le_add_right _ _))]
    exact (hside (a+i) (by omega) (by omega)).2.2
  have hFrontSide (i : ℕ) (hi : i < L) : extRaw v (frontTail+((R.run x (t+i)).2 0-(R.run x t).2 0)) =
      x ((R.run x (t+i)).2 0) := by
    rw [hm.frontMatch.2,Nat.add_sub_of_le (selectorPhysicalPosition_monotone R x (Nat.le_add_right _ _))]
    exact (hside (t+i) (by omega) (by omega)).2.2
  have hSourceRaw (i : ℕ) (hi : i < d) : paddedRetainedInput
      (fun j : Fin (d+(L+1)) => w (j.natAdd (L+1))) i = x (a+i) := by
    have hlt : i < d+(L+1) := by omega
    let z : Fin d := ⟨i,hi⟩
    change paddedRetainedInput (fun j : Fin (d+(L+1)) => w (j.natAdd (L+1))) i = _
    rw [paddedRetainedInput,dite_eq_left hlt]
    change w ((z.castAdd (L+1)).natAdd (L+1)) = _
    simp only [w,addr,selectorHoleAddress,Fin.addCases_right,Fin.addCases_left,z]
    exact (selectorGatedTape_firstHalf_fresh R K M P (j+1) (by omega) u raw (a+i)
      (by omega) (by omega) (by omega)).symm
  have hFrontRaw (i : Fin (L+1)) : w (i.castAdd (d+(L+1))) = raw (t+i.val) := by
    change raw (selectorHoleAddress a c t H L (i.castAdd ((c-a)+(L+1)))) = raw (t+i.val)
    unfold selectorHoleAddress
    rw [Fin.addCases_left]
  have hCopy (i : ℕ) (hi : i < L) (hF : F (t+i)) (hOdd : retained F (t+i)%2 = 1)
      (hC : copy (retained F (t+i))) : ∃ z < d, F (a+z) ∧
        retained F (a+z) = retained F a+2*(retained F (t+i)/2-retained F t/2) ∧ x (a+z) = x (t+i) := by
    let b := retained F (t+i)/2
    have helig := (hm.copyInterval b).mpr hC
    have hindex : 2*b+1 = retained F (t+i) := by omega
    have hsrc := hm.copyLag b hC.1 hC.2
    have hsrcEnd : 2*(b-lag) < retained F c := by
      rw [← hm.rankMatch.2.2]
      exact hm.sourceSupply i hi hF hOdd hC.1 hC.2
    obtain ⟨z,hz,hflag,hrank⟩ := finiteSelectedRank_exists F c (2*(b-lag)) hsrcEnd
    have hb : retained F t/2 ≤ b := Nat.div_le_div_right (retainedMonotone F (Nat.le_add_right _ _))
    have hz₀ : a ≤ z := finiteSelectedRank_mono F a z hflag (by rw [hrank,hsource]; omega)
    let rel := z-a
    have he : a+rel = z := Nat.add_sub_of_le hz₀
    refine ⟨rel,by dsimp [rel,d]; omega,he.symm ▸ hflag,?_,?_⟩
    · rw [he,hrank,hsource]
      have hlag' : lag ≤ retained F t/2 := by rw [← hm.rankMatch.2.1]; omega
      dsimp only [b]
      omega
    · have H' := selectorGatedTape_selected_copy R K M P (j+1) (t+i) (by omega) u raw
        (by omega) (by omega) (by omega) (hm.leftMatch ▸ hm.gate) hF hOdd helig.2.2.2.1 helig.2.2.2.2
      have hletter := H'.2
      rw [output_at_selected x F _ hF,hsrc,← hrank,output_at_selected x F z hflag] at hletter
      rw [he]
      exact hletter.symm
  have hFresh (i : ℕ) (hi : i < L) (hN : ¬ (F (t+i) ∧ retained F (t+i)%2 = 1 ∧ copy (retained F (t+i)))) :
      x (t+i) = raw (t+i) := by
    have H' := selectorStageCopySchedule_letter R K M P (j+1) (by omega) u raw first last lag left (t+i)
      (by omega) (by omega) (by omega) hm.copyInterval hm.copyLag
    change x (t+i) = corridorLetter R (selectorStageReplaySchedule first last lag) (raw (t+i))
      (corridorActualTrace R x left (t+i)) at H'
    rw [H']
    unfold corridorLetter corridorActualTrace
    rw [selectedWord_length]
    by_cases hf : F (t+i)
    · have haccept : R.accepts (R.run x (t+i)).1 = true := hf
      rw [ite_eq_left haccept,selectorStageReplaySchedule,ite_eq_right (fun h => hN ⟨hf,h.1,h.2⟩)]
    · have haccept : ¬ R.accepts (R.run x (t+i)).1 = true := hf
      rw [ite_eq_right haccept]
  have hword := selectorPreparedBlockWord_actual R x raw (fun i => extRaw v (sourceTail+i))
    (fun i => extRaw v (frontTail+i)) a t d L copy w hSourceSide hFrontSide hSourceRaw hFrontRaw
    (by rw [← hm.rankMatch.1,hr]; omega) hCopy hFresh
  rw [← hm.sourceMatch.1,← hm.frontMatch.1,← hm.rankMatch.1,← hm.rankMatch.2.1] at hword
  change List.ofFn (selectorPreparedBlockWord (S₁ v) (S₁ v).start r₁ L d copy (mark v) w) = _ at hword
  rw [hword]
  have hfactors := maskedPhysicalBlock_factors G a c (prefixList x t) (old v) hold g p
    (prefixList (fun i => x (t+i)) L) (by simpa only [prefix_length] using haway)
  rw [← hfactors]
  exact hcapital

end
end Agafonov.Algthermo.Heads
