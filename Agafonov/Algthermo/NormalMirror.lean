module
public import Agafonov.Algthermo.LexStageCounts
public import Agafonov.Algthermo.CutMirrorNormality
@[expose] public section

/-! Normality of the concatenated lexicographic stages and their mirrors. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators

private theorem tapeStartCount_compare (x : Tape) (v w : Word) (a n : Nat)
    (hw : 0 < w.length) (hn : n ≤ v.length)
    (hread : ∀ i < v.length, x (a+i) = (v[i]?).getD 0) :
    cutSegmentCount x w a n ≤ finiteWordStartCount v n w+w.length ∧
      finiteWordStartCount v n w ≤ cutSegmentCount x w a n+w.length := by
  let m := min n (v.length+1-w.length)
  have hm : m ≤ n := min_le_left _ _
  have hmw : n-m ≤ w.length := by
    dsimp [m]
    omega
  have eq : cutSegmentCount x w a m = finiteWordStartCount v m w := by
    unfold cutSegmentCount finiteWordStartCount
    apply Finset.sum_congr rfl
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    have htr : t+w.length ≤ v.length := by dsimp [m] at htm; omega
    have hword : prefixList (fun z => x (a+t+z)) w.length = finiteWordWindow v t w.length := by
      unfold prefixList finiteWordWindow
      congr 1
      funext i
      have hi := i.isLt
      change x (a+t+i.val) = _
      rw [Nat.add_assoc, hread _ (by omega)]
    simp [blockIndicator, hword]
  have hleft := cutSegmentCount_add x w a m (n-m)
  rw [Nat.add_sub_of_le hm] at hleft
  have hl := cutSegmentCount_le_length x w (a+m) (n-m)
  have hf := finiteWordStartCount_extension v w hm
  omega

private def listedMirrorStage (d : Bool) (j : Nat) : Word :=
  if d then mirror (lexStage j) else lexStage j

private theorem listedMirrorStage_length (d : Bool) (j : Nat) :
    (listedMirrorStage d j).length = (if d then 2 else 1)*j*2^j := by
  cases d <;> simp [listedMirrorStage, mirror, lexStage_length, Nat.two_mul, Nat.add_mul]

private theorem listedMirrorStage_pos (d : Bool) (j : Nat) :
    0 < (listedMirrorStage d (j+1)).length := by
  rw [listedMirrorStage_length]
  cases d <;> exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.two_pow_pos _)

private def listedMirrorHorizon (d : Bool) (j : Nat) : Nat :=
  (stageAssembly (listedMirrorStage d) j).length

private theorem listedMirrorHorizon_succ (d : Bool) (j : Nat) :
    listedMirrorHorizon d (j+1) = listedMirrorHorizon d j +
      (listedMirrorStage d (j+1)).length := by
  simp [listedMirrorHorizon, stageAssembly_succ]

private theorem listedMirrorTape_forward (d : Bool) (j i : Nat)
    (hi : i < (lexStage (j+1)).length) :
    concatenate (listedMirrorStage d) (listedMirrorHorizon d j+i) =
      ((lexStage (j+1))[i]?).getD 0 := by
  have hs : i < (listedMirrorStage d (j+1)).length := by
    cases d
    · exact hi
    · simp [listedMirrorStage, mirror, List.length_reverse]
      omega
  unfold listedMirrorHorizon
  rw [concatenate_stage_symbol (listedMirrorStage d) (listedMirrorStage_pos d) j i hs]
  cases d
  · rfl
  · simp only [listedMirrorStage, ite_true, mirror]
    rw [List.getElem?_append_left hi]

private theorem listedMirrorTape_reverse (j i : Nat)
    (hi : i < (lexStage (j+1)).reverse.length) :
    concatenate (listedMirrorStage true)
      ((listedMirrorHorizon true j+(lexStage (j+1)).length)+i) =
      ((lexStage (j+1)).reverse[i]?).getD 0 := by
  have hs : (lexStage (j+1)).length+i < (listedMirrorStage true (j+1)).length := by
    simp [listedMirrorStage, mirror] at *
    omega
  unfold listedMirrorHorizon
  rw [Nat.add_assoc, concatenate_stage_symbol (listedMirrorStage true)
    (listedMirrorStage_pos true) j _ hs]
  simp only [listedMirrorStage, ite_true, mirror]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private def tapeHalfError (w : Word) : Nat := stageHalfError w + 2^w.length*w.length

private theorem tapeHalf_error (x : Tape) (j a n : Nat) (w : Word) (d : Bool)
    (hw : 0 < w.length) (hn : n ≤ (lexStage j).length)
    (hread : ∀ i < (if d then (lexStage j).reverse else lexStage j).length,
      x (a+i) = ((if d then (lexStage j).reverse else lexStage j)[i]?).getD 0) :
    2^w.length*cutSegmentCount x w a n ≤ n+tapeHalfError w*2^j ∧
      n ≤ 2^w.length*cutSegmentCount x w a n+tapeHalfError w*2^j := by
  let v := if d then (lexStage j).reverse else lexStage j
  have hl : v.length = (lexStage j).length := by cases d <;> simp [v]
  have hc := tapeStartCount_compare x v w a n hw (hn.trans_eq hl.symm) hread
  have hleft := Nat.mul_le_mul_left (2^w.length) hc.1
  have hright := Nat.mul_le_mul_left (2^w.length) hc.2
  rw [Nat.mul_add] at hleft hright
  have he := stageHalf_error j n w d hw hn
  change 2^w.length*finiteWordStartCount v n w ≤ n+stageHalfError w*2^j ∧
    n ≤ 2^w.length*finiteWordStartCount v n w+stageHalfError w*2^j at he
  have hp : 2^w.length*w.length ≤ (2^w.length*w.length)*2^j :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  unfold tapeHalfError
  rw [Nat.add_mul]
  omega

private def tapeStageError (w : Word) : Nat := 2*tapeHalfError w

private theorem listedMirrorTape_stage_error (d : Bool) (j n : Nat) (w : Word)
    (hw : 0 < w.length) (hn : n ≤ (listedMirrorStage d (j+1)).length) :
    let c := cutSegmentCount (concatenate (listedMirrorStage d)) w (listedMirrorHorizon d j) n
    2^w.length*c ≤ n+tapeStageError w*2^(j+1) ∧
      n ≤ 2^w.length*c+tapeStageError w*2^(j+1) := by
  dsimp only
  let x := concatenate (listedMirrorStage d)
  let a := listedMirrorHorizon d j
  let L := (lexStage (j+1)).length
  have hf (t : Nat) (ht : t ≤ L) :=
    tapeHalf_error x (j+1) a t w false hw ht (listedMirrorTape_forward d j)
  by_cases h : n ≤ L
  · have he := hf n h
    have hE : tapeHalfError w*2^(j+1) ≤ tapeStageError w*2^(j+1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
    change 2^w.length*cutSegmentCount x w a n ≤ n+tapeStageError w*2^(j+1) ∧
      n ≤ 2^w.length*cutSegmentCount x w a n+tapeStageError w*2^(j+1)
    omega
  · cases d with
    | false =>
      exact False.elim (h hn)
    | true =>
      have hh : n ≤ L+L := by simpa [listedMirrorStage, mirror, L] using hn
      have hr := tapeHalf_error x (j+1) (a+L) (n-L) w true hw
        (by omega) (listedMirrorTape_reverse j)
      have hd := hf L (Nat.le_refl _)
      have he := cutSegmentCount_add x w a L (n-L)
      rw [Nat.add_sub_of_le (by omega : L≤n)] at he
      change 2^w.length*cutSegmentCount x w a n ≤ n+tapeStageError w*2^(j+1) ∧
        n ≤ 2^w.length*cutSegmentCount x w a n+tapeStageError w*2^(j+1)
      rw [he,Nat.mul_add,tapeStageError,Nat.mul_assoc]
      omega

private theorem listedMirrorHorizon_error (d : Bool) (j : Nat) (w : Word)
    (hw : 0 < w.length) :
    let n := listedMirrorHorizon d j
    let c := blockCount (concatenate (listedMirrorStage d)) w n
    2^w.length*c ≤ n+tapeStageError w*2^(j+1) ∧
      n ≤ 2^w.length*c+tapeStageError w*2^(j+1) := by
  dsimp only
  induction j with
  | zero => simp [listedMirrorHorizon, stageAssembly, blockCount]
  | succ j ih =>
    have h := listedMirrorTape_stage_error d j (listedMirrorStage d (j+1)).length w hw le_rfl
    dsimp only at h
    rw [listedMirrorHorizon_succ, cutBlockCount_add, Nat.mul_add]
    rw [show tapeStageError w*2^(j+1+1) =
      tapeStageError w*2^(j+1)+tapeStageError w*2^(j+1) by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]]
    omega

private theorem listedMirrorHorizon_mono (d : Bool) {j k : Nat} (h : j ≤ k) :
    listedMirrorHorizon d j ≤ listedMirrorHorizon d k := by
  obtain ⟨l, hl⟩ := stageAssembly_extend (listedMirrorStage d) h
  unfold listedMirrorHorizon
  rw [hl, List.length_append]
  omega

private theorem listedMirrorHorizon_lower (d : Bool) (j : Nat) :
    j*2^j ≤ listedMirrorHorizon d j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [listedMirrorHorizon_succ, listedMirrorStage_length]
    cases d
    · simp
    · change (j+1)*2^(j+1) ≤ _+(2*(j+1))*2^(j+1)
      rw [Nat.mul_assoc]
      exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (Nat.le_add_left _ _)

private theorem listedMirrorTape_normal (d : Bool) :
    IsNormal (concatenate (listedMirrorStage d)) := by
  classical
  intro w e he
  by_cases hw : 0 < w.length
  · let C := tapeStageError w
    let J := 4*(e*C)
    let H := listedMirrorHorizon d
    let x := concatenate (listedMirrorStage d)
    refine ⟨H J, fun n hn => ?_⟩
    have hex : ∃ j, n < H (j+1) := by
      refine ⟨n, (Nat.lt_succ_self n).trans_le ?_⟩
      exact stageAssembly_length_ge (listedMirrorStage d) (listedMirrorStage_pos d) (n+1)
    let j := Nat.find hex
    have hhigh : n < H (j+1) := Nat.find_spec hex
    have hlow : H j ≤ n := by
      by_cases hf : j=0
      · simp [hf, H, listedMirrorHorizon, stageAssembly]
      · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hf
        rw [hi]
        exact Nat.le_of_not_gt (Nat.find_min hex (by show i < j; omega))
    have hJ : J ≤ j := by
      apply Nat.le_of_not_gt
      intro hj
      have hh := listedMirrorHorizon_mono d (show j+1 ≤ J by omega)
      change H (j+1) ≤ H J at hh
      omega
    let t := n-H j
    have ht : H j+t = n := Nat.add_sub_of_le hlow
    have ht' : t ≤ (listedMirrorStage d (j+1)).length := by
      change n < listedMirrorHorizon d (j+1) at hhigh
      rw [listedMirrorHorizon_succ] at hhigh
      change H j+(listedMirrorStage d (j+1)).length > n at hhigh
      omega
    have h := listedMirrorHorizon_error d j w hw
    have h' := listedMirrorTape_stage_error d j t w hw ht'
    dsimp only at h h'
    have hcount := cutBlockCount_add x w (H j) t
    rw [ht] at hcount
    change e*(2^w.length*blockCount x w n) ≤ e*n+n ∧
      e*n ≤ e*(2^w.length*blockCount x w n)+n
    rw [hcount, Nat.mul_add]
    have hb : e*(C*2^(j+1)+C*2^(j+1)) ≤ n := by
      have hpow : e*(C*2^(j+1)+C*2^(j+1)) = J*2^j := by
        dsimp only [J]
        rw [Nat.pow_succ]
        ring
      rw [hpow]
      exact (Nat.mul_le_mul_right _ hJ).trans ((listedMirrorHorizon_lower d j).trans hlow)
    have htop : 2^w.length*blockCount x w (H j)+2^w.length*cutSegmentCount x w (H j) t ≤
        n+(C*2^(j+1)+C*2^(j+1)) := by
      change 2^w.length*blockCount x w (H j) ≤ H j+C*2^(j+1) ∧
        H j ≤ 2^w.length*blockCount x w (H j)+C*2^(j+1) at h
      change 2^w.length*cutSegmentCount x w (H j) t ≤ t+C*2^(j+1) ∧
        t ≤ 2^w.length*cutSegmentCount x w (H j) t+C*2^(j+1) at h'
      omega
    have hbot : n ≤
        2^w.length*blockCount x w (H j)+2^w.length*cutSegmentCount x w (H j) t+
          (C*2^(j+1)+C*2^(j+1)) := by
      change 2^w.length*blockCount x w (H j) ≤ H j+C*2^(j+1) ∧
        H j ≤ 2^w.length*blockCount x w (H j)+C*2^(j+1) at h
      change 2^w.length*cutSegmentCount x w (H j) t ≤ t+C*2^(j+1) ∧
        t ≤ 2^w.length*cutSegmentCount x w (H j) t+C*2^(j+1) at h'
      omega
    have ht := Nat.mul_le_mul_left e htop
    have hl := Nat.mul_le_mul_left e hbot
    simp only [Nat.mul_add] at ht hl hb ⊢
    omega
  · have hnil : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact ⟨0, fun n _ => by simp [blockCount_nil]⟩

/-- Concatenating the lexicographic words of successive lengths yields a normal tape. -/
theorem lexTape_isNormal : IsNormal lexTape := listedMirrorTape_normal false

/-- Concatenating each lexicographic stage and then its reversal yields a normal tape. -/
theorem mirrorTape_isNormal : IsNormal mirrorTape := listedMirrorTape_normal true

/-- The normal mirrored tape has ordinary finite-state dimension one. -/
theorem mirrorTape_fsDim_one : fsDim false mirrorTape = 1 :=
  normal_fsDim_one mirrorTape mirrorTape_isNormal

end Agafonov.Algthermo.Storage
