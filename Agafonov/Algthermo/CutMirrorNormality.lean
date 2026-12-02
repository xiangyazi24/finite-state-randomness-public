-- Agafonov/Algthermo/CutMirrorNormality.lean
import Agafonov.Algthermo.CutMirrorSchedule
import Agafonov.NivenCounts
import Agafonov.NormalityDimension
import Agafonov.RealNormality

/-!
# Normality under short mirrored cuts

A forward half preserves all internal occurrences of the tested word.
A reversed half preserves those of the reversed word. Both halves
lose at most the word length in boundary comparisons. These bounds
accumulate linearly in the number of stages, not in their lengths.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem cutTape_getElem? (x : Tape) (n i : ℕ) (hi : i<n) :
    (prefixList x n)[i]?=some (x i) := by
  have H : i<(prefixList x n).length := by rw [prefix_length]; exact hi
  rw [List.getElem?_eq_getElem H]
  simp [prefixList]

private theorem cutStage_getElem? (x : Tape) (J i : ℕ)
    (hi : i<2*cutSize (J+1)) :
    some (cutSourceTape x (cutHorizon J+i))=(cutSourceStage x (J+1))[i]? := by
  have hidx : cutHorizon J+i<cutHorizon (J+1) := by
    rw [cutHorizon_succ]
    omega
  have H : (prefixList (cutSourceTape x) (cutHorizon (J+1)))[cutHorizon J+i]?=
      (stageJoin (cutSourceStage x) (J+1))[cutHorizon J+i]? :=
    congrArg (fun v : Word => v[cutHorizon J+i]?)
      (cutSourceTape_at_horizon x (J+1))
  have hleft : (stageJoin (cutSourceStage x) J).length≤cutHorizon J+i := by
    rw [cutSourceJoin_length]
    omega
  rw [cutTape_getElem? _ _ _ hidx,stageJoin_succ,
    List.getElem?_append_right hleft,cutSourceJoin_length,
    show cutHorizon J+i-cutHorizon J=i by omega] at H
  exact H

/-- A position in the first half of a cut stage is the corresponding
position of the source chunk. -/
theorem cutSourceTape_forward_cell (x : Tape) (J t : ℕ)
    (ht : t<cutSize (J+1)) :
    cutSourceTape x (cutHorizon J+t)=x (cutHalfLength J+t) := by
  have H := cutStage_getElem? x J t (by omega)
  rw [cutSourceStage_succ,mirror] at H
  rw [List.getElem?_append_left (by rw [prefix_length]; exact ht),
    cutTape_getElem? _ _ _ ht] at H
  exact Option.some.inj H

/-- The second half of a stage reads exactly the reversed source
chunk, with no change in the source offset. -/
theorem cutSourceTape_reverse_cell (x : Tape) (J t : ℕ)
    (ht : t<cutSize (J+1)) :
    cutSourceTape x (cutHorizon J+cutSize (J+1)+t)=
      x (cutHalfLength J+(cutSize (J+1)-1-t)) := by
  let a := cutSize (J+1)
  let v := prefixList (fun n => x (cutHalfLength J+n)) a
  have H := cutStage_getElem? x J (a+t) (by omega)
  rw [cutSourceStage_succ,mirror] at H
  change some (cutSourceTape x (cutHorizon J+(a+t)))=(v++v.reverse)[a+t]? at H
  have hv : v.length=a := prefix_length _ _
  have hleft : v.length≤a+t := by rw [hv]; omega
  rw [List.getElem?_append_right hleft,hv,show a+t-a=t by omega] at H
  have hrev : t<v.reverse.length := by rw [List.length_reverse,hv]; exact ht
  have E : v.reverse[t]?=some (x (cutHalfLength J+(a-1-t))) := by
    rw [List.getElem?_eq_getElem hrev,List.getElem_reverse]
    simp [v,prefixList]
  simpa only [Nat.add_assoc,a] using Option.some.inj (H.trans E)

/-- A whole word inside the forward chunk has the same occurrence
indicator as the corresponding word in the source. -/
theorem cutSourceTape_forward_indicator (x : Tape) (w : Word) (J t : ℕ)
    (ht : t+w.length≤cutSize (J+1)) :
    blockIndicator (cutSourceTape x) w (cutHorizon J+t)=
      blockIndicator x w (cutHalfLength J+t) := by
  have H : prefixList (fun i => cutSourceTape x (cutHorizon J+t+i)) w.length =
      prefixList (fun i => x (cutHalfLength J+t+i)) w.length := by
    unfold prefixList
    apply congrArg List.ofFn
    funext i
    have hi : t+i.val<cutSize (J+1) := by
      have H := i.isLt
      omega
    simpa only [Nat.add_assoc] using cutSourceTape_forward_cell x J (t+i.val) hi
  unfold blockIndicator
  rw [H]

/-- A whole word inside the reversed chunk has the occurrence
indicator of its reverse in the corresponding forward window. -/
theorem cutSourceTape_reverse_indicator (x : Tape) (w : Word) (J t : ℕ)
    (ht : t+w.length≤cutSize (J+1)) :
    blockIndicator (cutSourceTape x) w (cutHorizon J+cutSize (J+1)+t)=
      blockIndicator x w.reverse
        (cutHalfLength J+(cutSize (J+1)-w.length-t)) := by
  let a := cutSize (J+1)
  let u := a-w.length-t
  let v := prefixList (fun i => x (cutHalfLength J+u+i)) w.length
  have hv : v.length=w.length := prefix_length _ _
  have H : prefixList (fun i => cutSourceTape x (cutHorizon J+a+t+i)) w.length =
      v.reverse := by
    apply List.ext_getElem (by rw [prefix_length,List.length_reverse,hv])
    intro i hi hj
    have hi' : i<w.length := by simpa only [prefix_length] using hi
    have hti : t+i<a := by omega
    have hleft : (prefixList (fun k => cutSourceTape x (cutHorizon J+a+t+k))
        w.length)[i]=cutSourceTape x (cutHorizon J+a+t+i) := by
      simp [prefixList]
    rw [hleft,List.getElem_reverse hj]
    have hright : v[v.length-1-i]'(Nat.sub_one_sub_lt_of_lt
        (by simpa only [List.length_reverse] using hj)) =
        x (cutHalfLength J+u+(v.length-1-i)) := by
      simp [v,prefixList]
    rw [hright,hv]
    have ha : a-1-(t+i)=u+(w.length-1-i) := by dsimp only [u]; omega
    have E : cutSourceTape x (cutHorizon J+a+(t+i))=
        x (cutHalfLength J+(a-1-(t+i))) :=
      cutSourceTape_reverse_cell x J (t+i) hti
    rw [ha] at E
    simpa only [Nat.add_assoc] using E
  have hiff : v.reverse=w ↔ v=w.reverse := by
    constructor
    · intro h
      simpa only [List.reverse_reverse] using congrArg List.reverse h
    · intro h
      simpa only [List.reverse_reverse] using congrArg List.reverse h
  unfold blockIndicator
  rw [show prefixList (fun i => cutSourceTape x (cutHorizon J+cutSize (J+1)+t+i))
      w.length=v.reverse from H,List.length_reverse]
  exact (show (if v.reverse == w then (1:ℕ) else 0)=
      (if v == w.reverse then 1 else 0) by
    by_cases h : v.reverse=w
    · rw [if_pos (beq_iff_eq.mpr h),if_pos (beq_iff_eq.mpr (hiff.mp h))]
    · have h' : v≠w.reverse := fun he => h (hiff.mpr he)
      have hb : ¬(v.reverse == w)=true := fun he => h (beq_iff_eq.mp he)
      have hb' : ¬(v == w.reverse)=true := fun he => h' (beq_iff_eq.mp he)
      rw [if_neg hb,if_neg hb'])

/-- Sliding starts in a translated interval, including starts whose
word extends beyond the interval. -/
def cutSegmentCount (x : Tape) (w : Word) (a n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,blockIndicator x w (a+i)

private theorem cutIndicator_le_one (x : Tape) (w : Word) (i : ℕ) :
    blockIndicator x w i≤1 := by
  unfold blockIndicator
  split <;> omega

theorem cutSegmentCount_le_length (x : Tape) (w : Word) (a n : ℕ) :
    cutSegmentCount x w a n≤n := by
  calc
    _≤∑ _i ∈ Finset.range n,(1:ℕ) :=
      Finset.sum_le_sum (fun i _ => cutIndicator_le_one x w (a+i))
    _=_ := by simp

theorem cutSegmentCount_add (x : Tape) (w : Word) (a n k : ℕ) :
    cutSegmentCount x w a (n+k)=cutSegmentCount x w a n+
      cutSegmentCount x w (a+n) k := by
  unfold cutSegmentCount
  simpa only [Nat.add_assoc] using
    Finset.sum_range_add (fun i => blockIndicator x w (a+i)) n k

theorem cutBlockCount_add (x : Tape) (w : Word) (n k : ℕ) :
    blockCount x w (n+k)=blockCount x w n+cutSegmentCount x w n k := by
  rw [blockCount_eq_sum x w (n+k),blockCount_eq_sum x w n]
  exact Finset.sum_range_add (blockIndicator x w) n k

theorem cutBlockCount_le_length (x : Tape) (w : Word) (n : ℕ) :
    blockCount x w n≤n := by
  rw [blockCount_eq_sum]
  calc
    _≤∑ _i ∈ Finset.range n,(1:ℕ) :=
      Finset.sum_le_sum (fun i _ => cutIndicator_le_one x w i)
    _=_ := by simp

/-- Extending a cutoff by a finite interval increases the number of
occurrences by at most the interval length. -/
theorem cutBlockCount_extension (x : Tape) (w : Word) {n m : ℕ} (h : n≤m) :
    blockCount x w n≤blockCount x w m ∧
      blockCount x w m≤blockCount x w n+(m-n) := by
  have H := cutBlockCount_add x w n (m-n)
  rw [Nat.add_sub_of_le h] at H
  have H' := cutSegmentCount_le_length x w n (m-n)
  omega

private theorem cutSegmentCount_compare (x y : Tape) (v w : Word)
    (a c L n : ℕ) (hL : L≤n)
    (he : cutSegmentCount x v a L=cutSegmentCount y w c L) :
    cutSegmentCount x v a n≤cutSegmentCount y w c n+(n-L) ∧
      cutSegmentCount y w c n≤cutSegmentCount x v a n+(n-L) := by
  have hx := cutSegmentCount_add x v a L (n-L)
  have hy := cutSegmentCount_add y w c L (n-L)
  rw [Nat.add_sub_of_le hL] at hx hy
  have hx' := cutSegmentCount_le_length x v (a+L) (n-L)
  have hy' := cutSegmentCount_le_length y w (c+L) (n-L)
  omega

private theorem cutSegmentCount_forward (x : Tape) (w : Word) (J : ℕ)
    (hw : 0<w.length) :
    cutSegmentCount (cutSourceTape x) w (cutHorizon J) (cutSize (J+1))≤
      cutSegmentCount x w (cutHalfLength J) (cutSize (J+1))+w.length ∧
    cutSegmentCount x w (cutHalfLength J) (cutSize (J+1))≤
      cutSegmentCount (cutSourceTape x) w (cutHorizon J) (cutSize (J+1))+w.length := by
  let a := cutSize (J+1)
  let L := a+1-w.length
  have hL : L≤a := by dsimp only [L]; omega
  have he : cutSegmentCount (cutSourceTape x) w (cutHorizon J) L =
      cutSegmentCount x w (cutHalfLength J) L := by
    unfold cutSegmentCount
    apply Finset.sum_congr rfl
    intro t ht
    have H := Finset.mem_range.mp ht
    have htw : t+w.length≤a := by dsimp only [L] at H; omega
    exact cutSourceTape_forward_indicator x w J t htw
  have H := cutSegmentCount_compare (cutSourceTape x) x w w
    (cutHorizon J) (cutHalfLength J) L a hL he
  have htail : a-L≤w.length := by dsimp only [L]; omega
  exact ⟨H.1.trans (Nat.add_le_add_left htail _),
    H.2.trans (Nat.add_le_add_left htail _)⟩

private theorem cutSegmentCount_reverse (x : Tape) (w : Word) (J : ℕ)
    (hw : 0<w.length) :
    cutSegmentCount (cutSourceTape x) w (cutHorizon J+cutSize (J+1)) (cutSize (J+1))≤
      cutSegmentCount x w.reverse (cutHalfLength J) (cutSize (J+1))+w.length ∧
    cutSegmentCount x w.reverse (cutHalfLength J) (cutSize (J+1))≤
      cutSegmentCount (cutSourceTape x) w (cutHorizon J+cutSize (J+1)) (cutSize (J+1))+w.length := by
  let a := cutSize (J+1)
  let L := a+1-w.length
  have hL : L≤a := by dsimp only [L]; omega
  have he : cutSegmentCount (cutSourceTape x) w (cutHorizon J+a) L =
      cutSegmentCount x w.reverse (cutHalfLength J) L := by
    unfold cutSegmentCount
    refine Finset.sum_bij (fun t _ => L-1-t) ?_ ?_ ?_ ?_
    · intro t ht
      have H := Finset.mem_range.mp ht
      exact Finset.mem_range.mpr (by omega)
    · intro t ht u hu h
      have H := Finset.mem_range.mp ht
      have H' := Finset.mem_range.mp hu
      omega
    · intro u hu
      have H := Finset.mem_range.mp hu
      exact ⟨L-1-u,Finset.mem_range.mpr (by omega),by omega⟩
    · intro t ht
      have H := Finset.mem_range.mp ht
      have htw : t+w.length≤a := by dsimp only [L] at H; omega
      have hr : a-w.length-t=L-1-t := by dsimp only [L]; omega
      rw [← hr]
      exact cutSourceTape_reverse_indicator x w J t htw
  have H := cutSegmentCount_compare (cutSourceTape x) x w w.reverse
    (cutHorizon J+a) (cutHalfLength J) L a hL he
  have htail : a-L≤w.length := by dsimp only [L]; omega
  exact ⟨H.1.trans (Nat.add_le_add_left htail _),
    H.2.trans (Nat.add_le_add_left htail _)⟩

/-- At completed stages the two source counts account for the entire
mirrored count, up to two boundary terms per stage. -/
theorem cutSourceTape_count_comparison (x : Tape) (w : Word)
    (hw : 0<w.length) (J : ℕ) :
    blockCount (cutSourceTape x) w (cutHorizon J)≤
      blockCount x w (cutHalfLength J)+blockCount x w.reverse (cutHalfLength J)+
        2*J*w.length ∧
    blockCount x w (cutHalfLength J)+blockCount x w.reverse (cutHalfLength J)≤
      blockCount (cutSourceTape x) w (cutHorizon J)+2*J*w.length := by
  induction J with
  | zero => simp [blockCount]
  | succ J ih =>
      let a := cutSize (J+1)
      have hY : blockCount (cutSourceTape x) w (cutHorizon (J+1))=
          blockCount (cutSourceTape x) w (cutHorizon J)+
            cutSegmentCount (cutSourceTape x) w (cutHorizon J) a+
            cutSegmentCount (cutSourceTape x) w (cutHorizon J+a) a := by
        rw [cutHorizon_succ]
        change blockCount (cutSourceTape x) w (cutHorizon J+2*a)=_
        rw [two_mul,← Nat.add_assoc,
          cutBlockCount_add (cutSourceTape x) w (cutHorizon J+a) a,
          cutBlockCount_add (cutSourceTape x) w (cutHorizon J) a]
      have hf := cutSegmentCount_forward x w J hw
      have hr := cutSegmentCount_reverse x w J hw
      rw [hY,cutHalfLength_succ,
        cutBlockCount_add x w (cutHalfLength J) (cutSize (J+1)),
        cutBlockCount_add x w.reverse (cutHalfLength J) (cutSize (J+1)),
        show 2*(J+1)*w.length=2*J*w.length+2*w.length by ring]
      dsimp only [a] at *
      constructor <;> omega

private theorem cutSourceTape_frequency_at_horizon (x : Tape) (hx : IsNormal x)
    (w : Word) (hw : 0<w.length) :
    Tendsto (fun J : ℕ =>
      (blockCount (cutSourceTape x) w (cutHorizon J):ℝ)/(cutHorizon J:ℝ))
      atTop (𝓝 (((2:ℝ)^w.length)⁻¹)) := by
  let p : ℝ := ((2:ℝ)^w.length)⁻¹
  let B (J : ℕ) := blockCount x w (cutHalfLength J)+
    blockCount x w.reverse (cutHalfLength J)
  let E (J : ℕ) : ℝ := ((2*J*w.length:ℕ):ℝ)/(cutHorizon J:ℝ)
  have hfreq := (isNormal_iff_blockFrequency_tendsto (by decide : 0<2)).mp hx
  have hF := (hfreq w).comp cutHalfLength_tendsto
  have hR := (hfreq w.reverse).comp cutHalfLength_tendsto
  rw [List.length_reverse] at hR
  have hmean : Tendsto (fun J : ℕ => (B J:ℝ)/(cutHorizon J:ℝ)) atTop (𝓝 p) := by
    have H := (hF.add hR).div_const (2:ℝ)
    change Tendsto (fun J : ℕ =>
      ((blockCount x w (cutHalfLength J):ℝ)/(cutHalfLength J:ℝ)+
        (blockCount x w.reverse (cutHalfLength J):ℝ)/(cutHalfLength J:ℝ))/2)
      atTop (𝓝 ((p+p)/2)) at H
    rw [show (p+p)/2=p by ring] at H
    apply H.congr
    intro J
    have hH : (cutHorizon J:ℝ)=2*(cutHalfLength J:ℝ) := by
      unfold cutHorizon
      simp only [Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [B]
    rw [hH,Nat.cast_add,← add_div,div_div,mul_comm (cutHalfLength J:ℝ)]
  have hE : Tendsto E atTop (𝓝 0) := by
    have H := cutHorizon_boundaryRate.const_mul (2*(w.length:ℝ))
    have H' : Tendsto (fun J : ℕ =>
        2*(w.length:ℝ)*((J:ℝ)/(cutHorizon J:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using H
    apply H'.congr
    intro J
    dsimp only [E]
    push_cast
    ring
  have hlower : Tendsto (fun J : ℕ => (B J:ℝ)/(cutHorizon J:ℝ)-E J)
      atTop (𝓝 p) := by simpa only [sub_zero] using hmean.sub hE
  have hupper : Tendsto (fun J : ℕ => (B J:ℝ)/(cutHorizon J:ℝ)+E J)
      atTop (𝓝 p) := by simpa only [add_zero] using hmean.add hE
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · apply Eventually.of_forall
    intro J
    have H : (B J:ℝ)≤(blockCount (cutSourceTape x) w (cutHorizon J):ℝ)+
        ((2*J*w.length:ℕ):ℝ) := by
      exact_mod_cast (cutSourceTape_count_comparison x w hw J).2
    have H' := div_le_div_of_nonneg_right H (Nat.cast_nonneg (α:=ℝ) (cutHorizon J))
    rw [add_div] at H'
    apply (sub_le_iff_le_add).mpr
    exact H'
  · apply Eventually.of_forall
    intro J
    have H : (blockCount (cutSourceTape x) w (cutHorizon J):ℝ)≤(B J:ℝ)+
        ((2*J*w.length:ℕ):ℝ) := by
      exact_mod_cast (cutSourceTape_count_comparison x w hw J).1
    have H' := div_le_div_of_nonneg_right H (Nat.cast_nonneg (α:=ℝ) (cutHorizon J))
    rw [add_div] at H'
    exact H'

/-- Changing the cutoff by a short continuation changes a normalized
count by at most the relative length of the continuation. -/
theorem cutBlockFrequency_extension (x : Tape) (w : Word) {n m : ℕ}
    (hn : 0<n) (hnm : n≤m) :
    |(blockCount x w m:ℝ)/(m:ℝ)-(blockCount x w n:ℝ)/(n:ℝ)|≤
      ((m-n:ℕ):ℝ)/(n:ℝ) := by
  let A := (blockCount x w n:ℝ)
  let B := (blockCount x w m:ℝ)
  let D := ((m-n:ℕ):ℝ)
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hnmR : (n:ℝ)≤m := Nat.cast_le.mpr hnm
  have hmR : (0:ℝ)<m := hnR.trans_le hnmR
  have hAB : A≤B := Nat.cast_le.mpr (cutBlockCount_extension x w hnm).1
  have hBD : B≤A+D := by
    dsimp only [A,B,D]
    exact_mod_cast (cutBlockCount_extension x w hnm).2
  have hA : 0≤A := Nat.cast_nonneg _
  have hD : 0≤D := Nat.cast_nonneg _
  have hBm : B≤(m:ℝ) := Nat.cast_le.mpr (cutBlockCount_le_length x w m)
  have hsum : (n:ℝ)+D=m := by
    dsimp only [D]
    exact_mod_cast Nat.add_sub_of_le hnm
  have hupper : B/(m:ℝ)≤A/(n:ℝ)+D/(n:ℝ) := by
    calc
      _≤(A+D)/(m:ℝ) := div_le_div_of_nonneg_right hBD hmR.le
      _≤(A+D)/(n:ℝ) := div_le_div_of_nonneg_left (add_nonneg hA hD) hnR hnmR
      _=_ := add_div _ _ _
  have hlower : A/(n:ℝ)≤B/(m:ℝ)+D/(n:ℝ) := by
    calc
      _≤B/(n:ℝ) := div_le_div_of_nonneg_right hAB hnR.le
      _=(B/(m:ℝ))*(m:ℝ)/(n:ℝ) := by rw [div_mul_cancel₀ _ hmR.ne']
      _=(B/(m:ℝ))*((n:ℝ)+D)/(n:ℝ) := by rw [hsum]
      _=B/(m:ℝ)+(B/(m:ℝ))*(D/(n:ℝ)) := by
        rw [mul_add,add_div,mul_div_cancel_right₀ _ hnR.ne',mul_div_assoc]
      _≤B/(m:ℝ)+1*(D/(n:ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ((div_le_one hmR).mpr hBm) (div_nonneg hD hnR.le))
      _=_ := by rw [one_mul]
  change |B/(m:ℝ)-A/(n:ℝ)|≤D/(n:ℝ)
  apply abs_le.mpr
  constructor
  · calc
      -(D/(n:ℝ))=B/(m:ℝ)-(B/(m:ℝ)+D/(n:ℝ)) := by ring
      _≤_ := sub_le_sub_left hlower _
  · calc
      _≤(A/(n:ℝ)+D/(n:ℝ))-A/(n:ℝ) := sub_le_sub_right hupper _
      _=_ := by ring

/-- The negligibility of the current stage upgrades convergence at
completed horizons to convergence at all horizons. -/
theorem cutHorizon_frequency_interpolation (x : Tape) (w : Word) (p : ℝ)
    (hend : Tendsto (fun J : ℕ =>
      (blockCount x w (cutHorizon J):ℝ)/(cutHorizon J:ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (blockCount x w n:ℝ)/(n:ℝ)) atTop (𝓝 p) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hend (ε/2) (half_pos hε)
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (cutHorizon_relative.eventually (eventually_lt_nhds (half_pos hε)))
  let T := max (max K L) 1
  refine ⟨cutHorizon T,?_⟩
  intro n hn
  obtain ⟨J,hJn,hnJ⟩ := cutHorizon_bracket n
  have hTJ : T≤J := cutHorizon_bracket_index hn hnJ
  have hKJ : K≤J := (le_max_left K L).trans ((le_max_left _ _).trans hTJ)
  have hLJ : L≤J := (le_max_right K L).trans ((le_max_left _ _).trans hTJ)
  have hpos : 0<cutHorizon J :=
    (Nat.zero_lt_one.trans_le ((le_max_right (max K L) 1).trans hTJ)).trans_le
      (cutHorizon_ge_rank J)
  have hgap : n-cutHorizon J≤2*cutSize (J+1) := by
    rw [cutHorizon_succ] at hnJ
    omega
  have hgapR : ((n-cutHorizon J:ℕ):ℝ)≤2*(cutSize (J+1):ℝ) := by
    exact_mod_cast hgap
  have herr := (cutBlockFrequency_extension x w hpos hJn).trans
    (div_le_div_of_nonneg_right hgapR (Nat.cast_nonneg (α:=ℝ) _))
  let f (m : ℕ) : ℝ := (blockCount x w m:ℝ)/(m:ℝ)
  have H : dist (f n) (f (cutHorizon J))<ε/2 := by
    rw [Real.dist_eq]
    exact herr.trans_lt (hL J hLJ)
  change dist (f n) p<ε
  calc
    _≤dist (f n) (f (cutHorizon J))+dist (f (cutHorizon J)) p :=
      dist_triangle _ _ _
    _<ε/2+ε/2 := add_lt_add H (hK J hKJ)
    _=ε := by ring

/-- Cutting any normal binary source according to the specified
integer schedule and reversing each chunk preserves normality. -/
theorem cutSourceTape_normal (x : Tape) (hx : IsNormal x) :
    IsNormal (cutSourceTape x) := by
  apply (isNormal_iff_blockFrequency_tendsto (by decide : 0<2)).mpr
  intro w
  by_cases hw : w=[]
  · subst w
    have H (n : ℕ) : blockCount (cutSourceTape x) [] n=n := by
      rw [blockCount_eq_sum]
      simp [blockIndicator]
    have h : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h' : Tendsto (fun n : ℕ => (blockCount (cutSourceTape x) [] n:ℝ)/(n:ℝ))
        atTop (𝓝 1) := by
      apply h.congr'
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hnR : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
      rw [H,div_self hnR]
    simpa using h'
  · have hwpos : 0<w.length := List.length_pos_iff.mpr hw
    exact cutHorizon_frequency_interpolation _ w _
      (cutSourceTape_frequency_at_horizon x hx w hwpos)

theorem cutMirrorTape_normal_of_lex (hx : IsNormal lexTape) : IsNormal cutMirrorTape :=
  cutSourceTape_normal lexTape hx

/-- A normal binary source gives dimension one in both finite-state
success conventions on its mirrored cut tape. -/
theorem cutSourceTape_fsDim_one (x : Tape) (hx : IsNormal x) (strong : Bool) :
    fsDim strong (cutSourceTape x)=1 := by
  have hn := cutSourceTape_normal x hx
  cases strong with
  | false => exact (finiteStateDimension_binary_eq_one_iff_normal _).mpr hn
  | true =>
      change finiteStateStrongDimension fairLaw (cutSourceTape x)=1
      have hf : fairLaw.FullSupport := by
        intro a
        change 0<(2:ℝ)⁻¹
        exact inv_pos.mpr (by norm_num)
      exact finiteStateStrongDimension_eq_one_of_normal (by decide : 2≤2)
        fairLaw hf ((isWeightedNormal_uniform_iff (by decide : 0<2) _).mpr hn)

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.cutSourceTape_forward_cell
#print axioms Agafonov.Algthermo.Storage.cutSourceTape_reverse_cell
#print axioms Agafonov.Algthermo.Storage.cutSourceTape_forward_indicator
#print axioms Agafonov.Algthermo.Storage.cutSourceTape_reverse_indicator
#print axioms Agafonov.Algthermo.Storage.cutSegmentCount_le_length
#print axioms Agafonov.Algthermo.Storage.cutSegmentCount_add
#print axioms Agafonov.Algthermo.Storage.cutBlockCount_add
#print axioms Agafonov.Algthermo.Storage.cutBlockCount_le_length
#print axioms Agafonov.Algthermo.Storage.cutBlockCount_extension
#print axioms Agafonov.Algthermo.Storage.cutSourceTape_count_comparison
#print axioms Agafonov.Algthermo.Storage.cutBlockFrequency_extension
#print axioms Agafonov.Algthermo.Storage.cutHorizon_frequency_interpolation
#print axioms Agafonov.Algthermo.Storage.cutSourceTape_normal
#print axioms Agafonov.Algthermo.Storage.cutMirrorTape_normal_of_lex
#print axioms Agafonov.Algthermo.Storage.cutSourceTape_fsDim_one
