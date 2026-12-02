import Agafonov.Algthermo.CounterPinningTransfer
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.LiminfLimsup

/-! Comparison of free-start binary paths to hard-wall paths. -/

namespace Agafonov.Algthermo.PinningEstimate
open Filter Topology
open scoped BigOperators Classical
noncomputable section
private def pinStep (a : Fin 2) : ℤ := if a = 0 then -1 else 1

private def pinFlip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

private theorem pinFlip_flip (a : Fin 2) : pinFlip (pinFlip a) = a := by
  have h : a = 0 ∨ a = 1 := by
    have h := a.isLt
    by_cases z : a.val = 0
    · exact .inl (Fin.ext z)
    · exact .inr (Fin.ext (by change a.val = 1; omega))
  rcases h with rfl|rfl <;> decide

private theorem pinStep_flip (a : Fin 2) : pinStep (pinFlip a) = -pinStep a := by
  have h : a = 0 ∨ a = 1 := by
    have h := a.isLt
    by_cases z : a.val = 0
    · exact .inl (Fin.ext z)
    · exact .inr (Fin.ext (by change a.val = 1; omega))
  rcases h with rfl|rfl <;> decide

private theorem pinHeight_append (u v : List (Fin 2)) (j : ℕ) :
    walkHeight (u ++ v) (u.length + j) =
      walkHeight u u.length + walkHeight v j := by
  unfold walkHeight
  rw [List.take_append, Nat.add_sub_cancel_left,
    List.take_of_length_le (l := u) (Nat.le_add_right u.length j), List.take_length,
    List.map_append, List.sum_append]

private theorem pinHeight_append_left (u v : List (Fin 2)) (i : ℕ) (hi : i ≤ u.length) :
    walkHeight (u ++ v) i = walkHeight u i := by
  unfold walkHeight
  rw [List.take_append_of_le_length hi]

private def reflectPin (w : List (Fin 2)) : List (Fin 2) := (w.map pinFlip).reverse

private theorem reflectPin_length (w : List (Fin 2)) : (reflectPin w).length = w.length := by
  simp [reflectPin]

private theorem reflectPin_involution (w : List (Fin 2)) : reflectPin (reflectPin w) = w := by
  simp [reflectPin, List.map_reverse, List.map_map, Function.comp_def, pinFlip_flip]

private theorem reflectPin_height (w : List (Fin 2)) (i : ℕ) :
    walkHeight (reflectPin w) i =
      walkHeight w (w.length-i) - walkHeight w w.length := by
  have neg (xs : List (Fin 2)) :
      (xs.map (fun a => -pinStep a)).sum = -(xs.map pinStep).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  have split : walkHeight w w.length =
      walkHeight w (w.length-i) + ((w.drop (w.length-i)).map pinStep).sum := by
    simp only [walkHeight,List.take_length]
    change (w.map pinStep).sum = (((w.take (w.length-i)).map pinStep).sum) + _
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have R : walkHeight (reflectPin w) i = -((w.drop (w.length-i)).map pinStep).sum := by
    change (((reflectPin w).take i).map pinStep).sum = _
    rw [reflectPin, List.take_reverse, List.length_map, ← List.map_drop,
      List.map_reverse, List.sum_reverse, List.map_map]
    simpa only [Function.comp_def,pinStep_flip] using neg (w.drop (w.length-i))
  omega

private def pinTimes (w : List (Fin 2)) : Finset ℕ :=
  (Finset.range w.length).filter fun i =>
    ∀ j ≤ w.length, walkHeight w (i+1) ≤ walkHeight w j

private def FirstPin (w : List (Fin 2)) (k : ℕ) : Prop :=
  k≤w.length ∧ (∀ j≤w.length, walkHeight w k≤walkHeight w j) ∧
    ∀ j<k, walkHeight w k<walkHeight w j

private theorem firstPin_exists (w : List (Fin 2)) : ∃ k, FirstPin w k := by
  classical
  obtain ⟨j,hj,H⟩ := Finset.exists_min_image (Finset.range (w.length+1))
    (walkHeight w) ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let s := (Finset.range (w.length+1)).filter fun i => walkHeight w i=walkHeight w j
  let N : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
  let k := s.min' N
  obtain ⟨bound,level⟩ := Finset.mem_filter.mp (Finset.min'_mem s N)
  have kb : k≤w.length := Nat.le_of_lt_succ (Finset.mem_range.mp bound)
  refine ⟨k,kb,fun a aB=>level.trans_le (H a (Finset.mem_range.mpr (Nat.lt_succ_of_le aB))),?_⟩
  intro a A
  have mem : a∈Finset.range (w.length+1) := Finset.mem_range.mpr (by omega)
  have L : walkHeight w j≤walkHeight w a := H a mem
  apply lt_of_not_ge
  intro N'
  have E : walkHeight w a=walkHeight w j := le_antisymm (N'.trans_eq level) L
  exact (Nat.not_le_of_lt A) (Finset.min'_le s a (Finset.mem_filter.mpr ⟨mem,E⟩))

private def wallImage (w : List (Fin 2)) (k : ℕ) : List (Fin 2) :=
  w.drop k ++ reflectPin (w.take k)

private theorem wallImage_length (w : List (Fin 2)) (k : ℕ) (K : k≤w.length) :
    (wallImage w k).length=w.length := by
  simp only [wallImage,List.length_append,reflectPin_length,List.length_take,List.length_drop]
  omega

private theorem wallImage_admissible (w : List (Fin 2)) (k : ℕ) (K : FirstPin w k) :
    ∀ j≤w.length, 0≤walkHeight (wallImage w k) j := by
  let u := w.take k
  let v := w.drop k
  have U : u.length=k := List.length_take_of_le K.1
  have W : u++v=w := List.take_append_drop k w
  have H : walkHeight u u.length=walkHeight w k := by
    rw [←pinHeight_append_left u v _ (Nat.le_refl _),W,U]
  have V : ∀ j≤v.length, 0≤walkHeight v j := by
    intro j J
    have M := K.2.1 (u.length+j) (by rw [←W,List.length_append]; omega)
    rw [←W,pinHeight_append,W,←H] at M
    omega
  have R : ∀ j, 0≤walkHeight (reflectPin u) j := by
    intro j
    rw [reflectPin_height,H]
    have J : u.length-j≤w.length := by rw [U]; exact Nat.le_trans (Nat.sub_le ..) K.1
    have z := K.2.1 (u.length-j) J
    have E := pinHeight_append_left u v (u.length-j) (Nat.sub_le ..)
    rw [W] at E
    omega
  intro j _
  change 0≤walkHeight (v++reflectPin u) j
  by_cases left : j≤v.length
  · rw [pinHeight_append_left _ _ _ left]
    exact V j left
  · have E : j=v.length+(j-v.length) := by omega
    conv => rhs; rw [E,pinHeight_append]
    exact add_nonneg (V _ (Nat.le_refl _)) (R _)

private theorem wallImage_contact_bound (w : List (Fin 2)) (k : ℕ) (K : FirstPin w k) :
    (pinTimes w).card ≤ (pinTimes (wallImage w k)).card + 1 := by
  classical
  let s := pinTimes w
  have small : (s.filter fun i => i<k).card ≤ 1 := by
    have sub : (s.filter fun i => i<k) ⊆ {k-1} := by
      intro i mem
      obtain ⟨A,L⟩ := Finset.mem_filter.mp mem
      have A' := (Finset.mem_filter.mp A).2
      have E := A' k K.1
      have ge : k ≤ i+1 := by
        apply Nat.le_of_not_gt
        intro h
        exact (not_lt_of_ge E) (K.2.2 _ h)
      exact Finset.mem_singleton.mpr (by omega)
    simpa only [Finset.card_singleton] using Finset.card_le_card sub
  have large : (s.filter fun i=>¬i<k).card≤(pinTimes (wallImage w k)).card := by
    apply Finset.card_le_card_of_injOn (fun i=>i-k)
    · intro i mem
      obtain ⟨A,L⟩ := Finset.mem_filter.mp mem
      obtain ⟨ib, M⟩ := Finset.mem_filter.mp A
      have R := Finset.mem_range.mp ib
      let u := w.take k
      let v := w.drop k
      have U : u.length=k := List.length_take_of_le K.1
      have V : v.length=w.length-k := List.length_drop
      have W : u++v=w := List.take_append_drop k w
      have B : i-k+1≤v.length := by rw [V]; omega
      have Z : walkHeight v (i-k+1)=0 := by
        have E := M k K.1
        have F := K.2.1 (i+1) (Nat.succ_le_of_lt R)
        have eq : i+1=u.length+(i-k+1) := by omega
        have start : walkHeight w k=walkHeight u u.length := by
          have e := pinHeight_append_left u v u.length (Nat.le_refl _)
          rw [U] at e ⊢
          rw [W] at e
          exact e
        have shift := pinHeight_append u v (i-k+1)
        rw [W,←eq,←start] at shift
        omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by change i-k<(wallImage w k).length; rw [wallImage_length w k K.1]; omega),?_⟩
      intro j J
      change walkHeight (v++reflectPin u) (i-k+1) ≤ _
      rw [pinHeight_append_left _ _ _ B,Z]
      exact wallImage_admissible w k K j (by rwa [wallImage_length w k K.1] at J)
    · intro i I j J eq
      have l := (Finset.mem_filter.mp I).2
      have r := (Finset.mem_filter.mp J).2
      change i-k=j-k at eq
      omega
  have total := Finset.card_filter_add_card_filter_not (s := s) (p := fun i=>i<k)
  change s.card≤_
  omega

private theorem wallImage_injective_of_split {w z : List (Fin 2)} {k : ℕ}
    (L : w.length=z.length) (E : wallImage w k=wallImage z k) : w=z := by
  have len : (w.drop k).length=(z.drop k).length := by simp only [List.length_drop,L]
  have dropEq : w.drop k=z.drop k := by
    have T := congrArg (List.take ((w.drop k).length)) E
    calc
      w.drop k = (wallImage w k).take ((w.drop k).length) := List.take_left.symm
      _ = (wallImage z k).take ((w.drop k).length) := T
      _ = z.drop k := by rw [len]; exact List.take_left
  have takeEq : w.take k=z.take k := by
    unfold wallImage at E
    rw [dropEq] at E
    have R := List.append_cancel_left E
    have T := congrArg reflectPin R
    simpa only [reflectPin_involution] using T
  calc
    w = w.take k ++ w.drop k := (List.take_append_drop _ _).symm
    _ = z := by rw [takeEq,dropEq,List.take_append_drop]

/-- Reflecting the prefix at the first global minimum injects free-start
words into a split coordinate and same-length hard-wall words. For a
nonnegative reward exponent the lost contact costs at most one factor. -/
theorem pinning_partition_upper (ε β : ℝ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (n : ℕ) :
    wordPartition (pinningEnergy ε) β n ≤
      ((n : ℝ)+1) * ((2 : ℝ) ^ (β*ε) * hardWallPartition ε β n) := by
  classical
  let k := fun w : Fin n→Fin 2 => Classical.choose (firstPin_exists (List.ofFn w))
  have K (w : Fin n→Fin 2) : FirstPin (List.ofFn w) (k w) :=
    Classical.choose_spec (firstPin_exists (List.ofFn w))
  let image := fun w => wallImage (List.ofFn w) (k w)
  have length (w : Fin n→Fin 2) : (image w).length=n :=
    (wallImage_length _ _ (K w).1).trans List.length_ofFn
  let label := fun w : Fin n→Fin 2 =>
    ((⟨k w, by have h := (K w).1; rw [List.length_ofFn] at h; omega⟩ : Fin (n+1)),
      fun i : Fin n => (image w).get (i.cast (length w).symm))
  have W (w : Fin n→Fin 2) : List.ofFn (label w).2=image w := by
    have H (l : List (Fin 2)) (m : ℕ) (eq : l.length=m) :
        List.ofFn (fun i : Fin m=>l.get (i.cast eq.symm))=l := by
      subst m
      exact List.ofFn_get _
    exact H (image w) n (length w)
  have J : Function.Injective label := by
    intro w z eq
    have left : k w=k z := congrArg (fun a : Fin (n+1) × (Fin n→Fin 2) => a.1.val) eq
    have right : image w=image z := (W w).symm.trans
      ((congrArg (fun a : Fin (n+1) × (Fin n→Fin 2) => List.ofFn a.2) eq).trans (W z))
    unfold image at right
    rw [←left] at right
    exact List.ofFn_injective (wallImage_injective_of_split (by simp) right)
  let wgt := fun v : Fin (n+1) × (Fin n→Fin 2) => (2 : ℝ) ^ (β*ε) *
    (if ∀ j ≤ n, 0 ≤ walkHeight (List.ofFn v.2) j then
      (2 : ℝ) ^ (β * pinningEnergy ε (List.ofFn v.2)) else 0)
  have nonneg (v) : 0≤wgt v := by
    unfold wgt
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    split
    · exact Real.rpow_nonneg (by norm_num) _
    · exact le_refl _
  have dominates (w : Fin n→Fin 2) :
      (2 : ℝ) ^ (β * pinningEnergy ε (List.ofFn w)) ≤ wgt (label w) := by
    have H : ∀ j≤n, 0≤walkHeight (List.ofFn (label w).2) j := by
      rw [W]
      intro j jB
      exact wallImage_admissible _ _ (K w) j (by simpa only [List.length_ofFn] using jB)
    change _ ≤ (2 : ℝ) ^ (β*ε) * (if _ then _ else 0)
    rw [if_pos H,←Real.rpow_add (by norm_num : 0<(2:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have b : ((pinTimes (List.ofFn w)).card : ℝ) ≤
        (pinTimes (image w)).card + 1 := by exact_mod_cast wallImage_contact_bound _ _ (K w)
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b hε) hβ
    rw [mul_add,mul_one,mul_add,add_comm] at c
    rw [W]
    exact c
  calc
    wordPartition (pinningEnergy ε) β n ≤ ∑ w,wgt (label w) :=
      Finset.sum_le_sum (fun w _=>dominates w)
    _ = ∑ v ∈ Finset.univ.image label,wgt v := (Finset.sum_image J.injOn).symm
    _ ≤ ∑ v,wgt v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _=>nonneg v)
    _ = ((n : ℝ)+1) * ((2 : ℝ) ^ (β*ε) * hardWallPartition ε β n) := by
      rw [←Finset.univ_product_univ,Finset.sum_product]
      have H (i : Fin (n+1)) : (∑ v,wgt (i,v)) =
          (2 : ℝ) ^ (β*ε) * hardWallPartition ε β n := by
        unfold hardWallPartition
        rw [Finset.mul_sum]
      simp only [H,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]

/-- The hard-wall sum is a restricted free-start sum. -/
theorem pinning_partition_lower (ε β : ℝ) (n : ℕ) :
    hardWallPartition ε β n ≤ wordPartition (pinningEnergy ε) β n := by
  classical
  unfold hardWallPartition wordPartition
  apply Finset.sum_le_sum
  intro v _
  split
  · exact le_rfl
  · exact Real.rpow_nonneg (by norm_num) _

/-- A nonpositive reward exponent never gives mass above the unrestricted
binary word count. -/
theorem pinning_partition_nonpos (ε β : ℝ) (hε : 0≤ε) (hβ : β≤0) (n : ℕ) :
    wordPartition (pinningEnergy ε) β n ≤ (2 : ℝ)^n := by
  classical
  unfold wordPartition
  calc
    _ ≤ ∑ _ : Fin n→Fin 2, (1 : ℝ) := Finset.sum_le_sum (fun w _=>by
      rw [←Real.rpow_zero (2 : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg hβ (mul_nonneg hε (Nat.cast_nonneg _)))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,
        Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]


private theorem hardWall_pos_for_free (ε β : ℝ) (n : ℕ) :
    0<hardWallPartition ε β n := by
  classical
  let v : Fin n→Fin 2 := fun _=>1
  have W : ∀ j≤n,0≤walkHeight (List.ofFn v) j := by
    intro j _
    apply List.sum_nonneg
    intro k H
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp H
    have E : a=1 := by
      obtain ⟨i,eq⟩ := List.mem_ofFn.mp (List.mem_of_mem_take mem)
      exact eq.symm
    rw [E,if_neg (by decide : (1:Fin 2)≠0)]
    exact zero_le_one
  unfold hardWallPartition
  apply lt_of_lt_of_le _ (Finset.single_le_sum (a:=v) (fun i _=>?_) (Finset.mem_univ _))
  · rw [if_pos W]
    exact Real.rpow_pos_of_pos (by norm_num) _
  · split
    · exact Real.rpow_nonneg (by norm_num) _
    · exact le_rfl

/-- The finite free-start pressure has the same limit as the hard-wall
pressure. The reflection bound contributes only sublinear log overhead. -/
theorem free_pinning_limit {ε : ℝ} (he : 0<ε) (β : ℝ) :
    Tendsto (pressureAtLength (pinningEnergy ε) β) atTop
      (𝓝 (pinningFreePressure ε β)) := by
  let H := fun n : ℕ=>logBits (hardWallPartition ε β n)/(n:ℝ)
  have low (n : ℕ) : H n≤pressureAtLength (pinningEnergy ε) β n := by
    unfold H pressureAtLength logBits
    have hp := hardWall_pos_for_free ε β n
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.log_le_log hp (pinning_partition_lower ε β n))
      (Real.log_pos (by norm_num)).le) (Nat.cast_nonneg n)
  by_cases hb : 0≤β
  · let overhead := fun n : ℕ=> (Real.log ((n:ℝ)+1)+Real.log ((2:ℝ)^(β*ε)))/(n:ℝ)/Real.log 2
    have grow : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=1))
    have h₁ : Tendsto (fun n : ℕ=>Real.log ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def,add_assoc] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp grow
    have h₂ := (tendsto_const_nhds (x:=Real.log ((2:ℝ)^(β*ε)))).div_atTop tendsto_natCast_atTop_atTop
    have h₃ : Tendsto overhead atTop (𝓝 0) := by
      simpa only [overhead,add_div,zero_add,zero_div] using (h₁.add h₂).div_const (Real.log 2)
    have hu := (hardWall_pinning_limit he β).add h₃
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hardWall_pinning_limit he β) hu low
    intro n
    change pressureAtLength (pinningEnergy ε) β n ≤ H n + overhead n
    have U := pinning_partition_upper ε β he.le hb n
    have hwall := hardWall_pos_for_free ε β n
    have hfree := hwall.trans_le (pinning_partition_lower ε β n)
    have hpow : 0<(2:ℝ)^(β*ε) := Real.rpow_pos_of_pos (by norm_num) _
    have hn : 0<(n:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have h := Real.log_le_log hfree U
    rw [Real.log_mul hn.ne' (mul_pos hpow hwall).ne',Real.log_mul hpow.ne' hwall.ne'] at h
    unfold pressureAtLength H overhead logBits
    rw [div_right_comm (Real.log (wordPartition (pinningEnergy ε) β n)),
      div_right_comm (Real.log (hardWallPartition ε β n))]
    rw [←add_div,←add_div]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact h.trans_eq (by ring)
  · have hc : β≤1/ε := (le_of_not_ge hb).trans (div_nonneg zero_le_one he.le)
    have p : pinningFreePressure ε β=1 := if_pos hc
    rw [p]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((p ▸ hardWall_pinning_limit he β)) tendsto_const_nhds
      (Eventually.of_forall low)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hwall := hardWall_pos_for_free ε β n
    have hfree := hwall.trans_le (pinning_partition_lower ε β n)
    have h := Real.log_le_log hfree (pinning_partition_nonpos ε β he.le (le_of_not_ge hb) n)
    rw [Real.log_pow] at h
    have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
    have npos : 0<(n:ℝ) := by exact_mod_cast hn
    unfold pressureAtLength logBits
    exact (div_le_iff₀ npos).mpr (by rw [one_mul]; exact (div_le_iff₀ logpos).mpr h)

/-- The limsup pressure equals the common free/hard-wall limit. -/
theorem free_pinning_pressure_eq {ε : ℝ} (he : 0<ε) (β : ℝ) :
    wordPressure (pinningEnergy ε) β=pinningFreePressure ε β :=
  (free_pinning_limit he β).limsup_eq


end
end Agafonov.Algthermo.PinningEstimate

#print axioms Agafonov.Algthermo.PinningEstimate.pinning_partition_upper
#print axioms Agafonov.Algthermo.PinningEstimate.pinning_partition_lower
#print axioms Agafonov.Algthermo.PinningEstimate.pinning_partition_nonpos
#print axioms Agafonov.Algthermo.PinningEstimate.free_pinning_limit
#print axioms Agafonov.Algthermo.PinningEstimate.free_pinning_pressure_eq
