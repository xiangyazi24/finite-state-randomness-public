import Agafonov.Algthermo.PushdownEntropy
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The logarithmic cut schedule

The cumulative half-length counts the forward source cells consumed.
The physical horizon counts both halves. The actual integer logarithms
give eventual divisibility, as well as a vanishing relative stage size.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem cutSchedule_log_ge {n k : ℕ} (hn : n ≠ 0)
    (hk : 2^k ≤ n) : k ≤ Nat.log2 n := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).mpr hk

private theorem cutSchedule_pow_log_le {n : ℕ} (hn : n ≠ 0) :
    2^Nat.log2 n ≤ n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 hn

/-- Bounds on the integer cut size, retaining its literal nested logarithm. -/
theorem cutSize_integer_bounds (j : ℕ) (hj : 0<j) :
    2*j ≤ cutSize j ∧ cutSize j ≤ j*Nat.log2 (j+3) := by
  have hi : 2≤Nat.log2 (j+3) :=
    cutSchedule_log_ge (by omega) (by omega)
  have ho : 1≤Nat.log2 (Nat.log2 (j+3)) :=
    cutSchedule_log_ge (by omega) (by simpa only [pow_one] using hi)
  have hl : 2≤2^Nat.log2 (Nat.log2 (j+3)) := by
    calc
      2=2^1 := rfl
      _≤_ := Nat.pow_le_pow_right (by decide : 0<2) ho
  have hu : 2^Nat.log2 (Nat.log2 (j+3))≤Nat.log2 (j+3) :=
    cutSchedule_pow_log_le (by omega)
  constructor
  · change 2*j≤j*2^Nat.log2 (Nat.log2 (j+3))
    rw [Nat.mul_comm 2 j]
    exact Nat.mul_le_mul_left j hl
  · exact Nat.mul_le_mul_left j hu

theorem cutSize_positive (j : ℕ) (hj : 0<j) : 0<cutSize j :=
  (Nat.mul_pos (by decide : 0<2) hj).trans_le (cutSize_integer_bounds j hj).1

/-- Every sufficiently late cut is divisible by a prescribed dyadic
macro length. The threshold controls the nested logarithm, not merely
the magnitude of the cut. -/
theorem cutSize_dyadic_dvd (t j : ℕ) (hj : 2^(2^t)≤j) :
    2^t ∣ cutSize j := by
  have hi : 2^t≤Nat.log2 (j+3) :=
    cutSchedule_log_ge (by omega) (hj.trans (Nat.le_add_right j 3))
  have hn : Nat.log2 (j+3)≠0 :=
    Nat.ne_of_gt ((Nat.pow_pos (by decide : 0<2) : 0<2^t).trans_le hi)
  have ho : t≤Nat.log2 (Nat.log2 (j+3)) := cutSchedule_log_ge hn hi
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ho
  refine ⟨j*2^d,?_⟩
  unfold cutSize
  rw [hd,pow_add]
  ac_rfl

private theorem cutSchedule_log_le_real (n : ℕ) (hn : n≠0) :
    (Nat.log2 n : ℝ)≤Real.log (n : ℝ)/Real.log 2 := by
  have hp : (2 : ℝ)^Nat.log2 n≤(n : ℝ) := by
    exact_mod_cast cutSchedule_pow_log_le hn
  have H := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) hp
  rw [Real.log_pow] at H
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr H

/-- The real logarithmic upper bound needed for the relative stage size. -/
theorem cutSize_real_upper (j : ℕ) (hj : 0<j) :
    (cutSize j : ℝ) ≤ (j : ℝ)*(Real.log ((j:ℝ)+3)/Real.log 2) := by
  have H : (cutSize j : ℝ)≤(j : ℝ)*(Nat.log2 (j+3) : ℝ) := by
    exact_mod_cast (cutSize_integer_bounds j hj).2
  have K := cutSchedule_log_le_real (j+3) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at K
  exact H.trans (mul_le_mul_of_nonneg_left K (Nat.cast_nonneg j))

/-- Total source length of the first indicated number of nonempty stages. -/
def cutHalfLength (J : ℕ) : ℕ :=
  ∑ i ∈ Finset.range J, cutSize (i+1)

@[simp] theorem cutHalfLength_zero : cutHalfLength 0=0 := by
  simp [cutHalfLength]

theorem cutHalfLength_succ (J : ℕ) :
    cutHalfLength (J+1)=cutHalfLength J+cutSize (J+1) :=
  Finset.sum_range_succ (fun i => cutSize (i+1)) J

theorem cutHalfLength_offset (J : ℕ) :
    cutHalfLength J=∑ i ∈ Finset.range (J+1),cutSize i := by
  induction J with
  | zero => simp [cutSize]
  | succ J ih =>
      rw [cutHalfLength_succ,Finset.sum_range_succ cutSize (J+1),← ih]

/-- A quadratic lower bound for the length of the completed source chunks. -/
theorem cutHalfLength_quadratic (J : ℕ) : J*(J+1)≤cutHalfLength J := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [cutHalfLength_succ]
      calc
        (J+1)*(J+1+1)=J*(J+1)+2*(J+1) := by ring
        _≤_ := add_le_add ih (cutSize_integer_bounds (J+1) (Nat.succ_pos J)).1

theorem cutHalfLength_ge_rank (J : ℕ) : J≤cutHalfLength J := by
  have H : J*1≤J*(J+1) := Nat.mul_le_mul_left J (by omega)
  rw [Nat.mul_one] at H
  exact H.trans (cutHalfLength_quadratic J)

theorem cutHalfLength_strictMono : StrictMono cutHalfLength := by
  apply strictMono_nat_of_lt_succ
  intro J
  rw [cutHalfLength_succ]
  have H := cutSize_positive (J+1) (Nat.succ_pos J)
  omega

theorem cutHalfLength_tendsto : Tendsto cutHalfLength atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with J hJ
  exact hJ.trans (cutHalfLength_ge_rank J)

/-- The next half-stage is negligible relative to the cumulative
length already consumed. -/
theorem cutHalfLength_relative : Tendsto
    (fun J : ℕ => (cutSize (J+1) : ℝ)/(cutHalfLength J : ℝ)) atTop (𝓝 0) := by
  let g (J : ℕ) : ℝ := Real.log ((J:ℝ)+4)/(J:ℝ)
  have hshift : Tendsto (fun J : ℕ => (J:ℝ)+4) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop a)] with J hJ
    exact hJ.trans (le_add_of_nonneg_right (by norm_num))
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-4) 1
    (by norm_num)).comp hshift
  have hg : Tendsto g atTop (𝓝 0) := by
    apply hlog.congr
    intro J
    change Real.log ((J:ℝ)+4)^1/(1*((J:ℝ)+4)+(-4))=g J
    rw [pow_one,one_mul,show (J:ℝ)+4+(-4)=(J:ℝ) by ring]
  have hlim : Tendsto (fun J => g J/Real.log 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hg.div_const (Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun J => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
    have hJp : (0:ℝ)<J := Nat.cast_pos.mpr (by omega)
    have hAp : (0:ℝ)<cutHalfLength J :=
      Nat.cast_pos.mpr ((by omega : 0<J).trans_le (cutHalfLength_ge_rank J))
    have hc : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hA : (J:ℝ)*((J:ℝ)+1)≤(cutHalfLength J:ℝ) := by
      exact_mod_cast cutHalfLength_quadratic J
    have hu := cutSize_real_upper (J+1) (Nat.succ_pos J)
    have hu' : (cutSize (J+1):ℝ)≤((J:ℝ)+1)*
        (Real.log ((J:ℝ)+4)/Real.log 2) := by
      push_cast at hu
      rw [show (J:ℝ)+1+3=(J:ℝ)+4 by ring] at hu
      exact hu
    have hgpos : 0≤g J/Real.log 2 := by
      dsimp only [g]
      exact div_nonneg (div_nonneg (Real.log_nonneg (by
        have H : (0:ℝ)≤(J:ℝ) := Nat.cast_nonneg J
        calc
          (1:ℝ)≤4 := by norm_num
          _≤(J:ℝ)+4 := le_add_of_nonneg_left H)) hJp.le) hc.le
    have hcancel : (g J/Real.log 2)*(J:ℝ)=Real.log ((J:ℝ)+4)/Real.log 2 := by
      dsimp only [g]
      calc
        _=(Real.log ((J:ℝ)+4)/Real.log 2)/(J:ℝ)*(J:ℝ) := by ring
        _=_ := div_mul_cancel₀ _ hJp.ne'
    apply (div_le_iff₀ hAp).mpr
    calc
      _≤((J:ℝ)+1)*(Real.log ((J:ℝ)+4)/Real.log 2) := hu'
      _=(g J/Real.log 2)*((J:ℝ)*((J:ℝ)+1)) := by
        rw [← mul_assoc,hcancel,mul_comm]
      _≤_ := mul_le_mul_of_nonneg_left hA hgpos

/-- Physical length at the end of a complete pair of chunks. -/
def cutHorizon (J : ℕ) : ℕ := 2*cutHalfLength J

@[simp] theorem cutHorizon_zero : cutHorizon 0=0 := by
  simp [cutHorizon]

theorem cutHorizon_succ (J : ℕ) :
    cutHorizon (J+1)=cutHorizon J+2*cutSize (J+1) := by
  unfold cutHorizon
  rw [cutHalfLength_succ,Nat.mul_add]

theorem cutHorizon_strictMono : StrictMono cutHorizon := by
  apply strictMono_nat_of_lt_succ
  intro J
  rw [cutHorizon_succ]
  have H := cutSize_positive (J+1) (Nat.succ_pos J)
  omega

theorem cutHorizon_ge_rank (J : ℕ) : J≤cutHorizon J := by
  have H := cutHalfLength_ge_rank J
  unfold cutHorizon
  omega

theorem cutHorizon_tendsto : Tendsto cutHorizon atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with J hJ
  exact hJ.trans (cutHorizon_ge_rank J)

theorem cutHorizon_relative : Tendsto
    (fun J : ℕ => (2*(cutSize (J+1):ℝ))/(cutHorizon J:ℝ)) atTop (𝓝 0) := by
  apply cutHalfLength_relative.congr
  intro J
  have H : (cutHorizon J:ℝ)=2*(cutHalfLength J:ℝ) := by
    unfold cutHorizon
    simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [H,mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

/-- The number of completed stages is negligible compared with the
physical length. -/
theorem cutHorizon_boundaryRate : Tendsto
    (fun J : ℕ => (J:ℝ)/(cutHorizon J:ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun J : ℕ => (J:ℝ)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop a)] with J hJ
    exact hJ.trans (le_add_of_nonneg_right zero_le_one)
  have hinv : Tendsto (fun J : ℕ => ((J:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hshift
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
  · exact Eventually.of_forall (fun J => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
    have hA : (J:ℝ)*((J:ℝ)+1)≤(cutHalfLength J:ℝ) := by
      exact_mod_cast cutHalfLength_quadratic J
    have hpos : (0:ℝ)<cutHorizon J := Nat.cast_pos.mpr
      ((by omega : 0<J).trans_le (cutHorizon_ge_rank J))
    have hle : (cutHalfLength J:ℝ)≤(cutHorizon J:ℝ) := by
      unfold cutHorizon
      push_cast
      calc
        (cutHalfLength J:ℝ)=1*(cutHalfLength J:ℝ) := (one_mul _).symm
        _≤_ := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have hJpos : 0<(J:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg J) zero_lt_one
    apply (div_le_iff₀ hpos).mpr
    calc
      (J:ℝ)=((J:ℝ)+1)⁻¹*((J:ℝ)*((J:ℝ)+1)) := by
        rw [mul_comm (J:ℝ),← mul_assoc,inv_mul_cancel₀ hJpos.ne',one_mul]
      _≤_ := mul_le_mul_of_nonneg_left (hA.trans hle) (inv_nonneg.mpr hJpos.le)

/-- Every physical length is bracketed by two successive horizons. -/
theorem cutHorizon_bracket (n : ℕ) :
    ∃ J,cutHorizon J≤n ∧ n<cutHorizon (J+1) := by
  have h : ∃ k,n<cutHorizon k :=
    ⟨n+1,(Nat.lt_succ_self n).trans_le (cutHorizon_ge_rank (n+1))⟩
  let k := Nat.find h
  have hk : n<cutHorizon k := Nat.find_spec h
  have hkpos : 0<k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,cutHorizon_zero] at hk
    omega
  let J := k-1
  have hJ : J+1=k := by
    dsimp only [J]
    omega
  refine ⟨J,?_,?_⟩
  · apply le_of_not_gt
    intro H
    have H' : k≤J := Nat.find_min' h H
    omega
  · rw [hJ]
    exact hk

/-- A late physical length has a late bracket index. -/
theorem cutHorizon_bracket_index {n J K : ℕ}
    (hn : cutHorizon K≤n) (hJ : n<cutHorizon (J+1)) : K≤J := by
  apply le_of_not_gt
  intro h
  exact (not_le_of_gt hJ)
    ((cutHorizon_strictMono.monotone (by omega : J+1≤K)).trans hn)

/-- Concatenate the first given number of positive-index stages. -/
def stageJoin (stage : ℕ → Word) (J : ℕ) : Word :=
  (List.range J).flatMap (fun j => stage (j+1))

@[simp] theorem stageJoin_zero (stage : ℕ → Word) : stageJoin stage 0=[] := rfl

theorem stageJoin_succ (stage : ℕ → Word) (J : ℕ) :
    stageJoin stage (J+1)=stageJoin stage J++stage (J+1) := by
  simp only [stageJoin,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem stageJoin_extends (stage : ℕ → Word) {J K : ℕ} (h : J≤K) :
    ∃ v,stageJoin stage K=stageJoin stage J++v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[],(List.append_nil _).symm⟩
  | succ d ih =>
      obtain ⟨v,hv⟩ := ih (Nat.le_add_right J d)
      refine ⟨v++stage (J+d+1),?_⟩
      rw [Nat.add_succ,stageJoin_succ,hv,List.append_assoc]

theorem stageJoin_length_ge (stage : ℕ → Word)
    (hstage : ∀ j,0<(stage (j+1)).length) (J : ℕ) :
    J≤(stageJoin stage J).length := by
  induction J with
  | zero => exact Nat.zero_le _
  | succ J ih =>
      rw [stageJoin_succ,List.length_append]
      have H := hstage J
      omega

/-- The finite stage list gives the same symbol as the frozen
concatenation at every index which it covers. -/
theorem concatenate_agrees_stageJoin (stage : ℕ → Word)
    (hstage : ∀ j,0<(stage (j+1)).length) (J n : ℕ)
    (hn : n<(stageJoin stage J).length) :
    concatenate stage n=((stageJoin stage J)[n]?).getD 0 := by
  change ((stageJoin stage (n+1))[n]?).getD 0=((stageJoin stage J)[n]?).getD 0
  by_cases h : J≤n+1
  · obtain ⟨v,hv⟩ := stageJoin_extends stage h
    rw [hv,List.getElem?_append_left hn]
  · obtain ⟨v,hv⟩ := stageJoin_extends stage (by omega : n+1≤J)
    have hl := stageJoin_length_ge stage hstage (n+1)
    rw [hv,List.getElem?_append_left (by omega : n<(stageJoin stage (n+1)).length)]

theorem concatenate_stageJoin (stage : ℕ → Word)
    (hstage : ∀ j,0<(stage (j+1)).length) (J : ℕ) :
    prefixList (concatenate stage) (stageJoin stage J).length=stageJoin stage J := by
  apply List.ext_getElem (prefix_length _ _)
  intro i _ hi
  change (List.ofFn (fun a : Fin (stageJoin stage J).length =>
    concatenate stage a.val))[i] = (stageJoin stage J)[i]
  rw [List.getElem_ofFn,concatenate_agrees_stageJoin stage hstage J i hi,
    List.getElem?_eq_getElem hi]
  rfl

/-- The cut-and-reverse construction for an arbitrary source tape. -/
def cutSourceStage (x : Tape) (j : ℕ) : Word :=
  mirror (prefixList (fun n => x ((∑ i ∈ Finset.range j,cutSize i)+n)) (cutSize j))

def cutSourceTape (x : Tape) : Tape := concatenate (cutSourceStage x)

theorem cutSourceStage_succ (x : Tape) (J : ℕ) :
    cutSourceStage x (J+1)=
      mirror (prefixList (fun n => x (cutHalfLength J+n)) (cutSize (J+1))) := by
  unfold cutSourceStage
  rw [← cutHalfLength_offset J]

theorem cutSourceStage_length (x : Tape) (j : ℕ) :
    (cutSourceStage x j).length=2*cutSize j := by
  simp [cutSourceStage,mirror,two_mul]

theorem cutSourceJoin_length (x : Tape) (J : ℕ) :
    (stageJoin (cutSourceStage x) J).length=cutHorizon J := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [stageJoin_succ,List.length_append,ih,cutSourceStage_length,cutHorizon_succ]

/-- The completed physical word is exactly the list of mirrored
source chunks, with the frozen zero-based source offsets. -/
theorem cutSourceTape_at_horizon (x : Tape) (J : ℕ) :
    prefixList (cutSourceTape x) (cutHorizon J)=stageJoin (cutSourceStage x) J := by
  rw [← cutSourceJoin_length x J]
  exact concatenate_stageJoin _ (fun j => by
    rw [cutSourceStage_length]
    exact Nat.mul_pos (by decide) (cutSize_positive (j+1) (Nat.succ_pos j))) J

theorem cutMirrorTape_at_horizon (J : ℕ) :
    prefixList cutMirrorTape (cutHorizon J)=stageJoin (cutSourceStage lexTape) J :=
  cutSourceTape_at_horizon lexTape J

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.cutSize_integer_bounds
#print axioms Agafonov.Algthermo.Storage.cutSize_positive
#print axioms Agafonov.Algthermo.Storage.cutSize_dyadic_dvd
#print axioms Agafonov.Algthermo.Storage.cutSize_real_upper
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_zero
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_succ
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_offset
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_quadratic
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_ge_rank
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_strictMono
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_tendsto
#print axioms Agafonov.Algthermo.Storage.cutHalfLength_relative
#print axioms Agafonov.Algthermo.Storage.cutHorizon_zero
#print axioms Agafonov.Algthermo.Storage.cutHorizon_succ
#print axioms Agafonov.Algthermo.Storage.cutHorizon_strictMono
#print axioms Agafonov.Algthermo.Storage.cutHorizon_ge_rank
#print axioms Agafonov.Algthermo.Storage.cutHorizon_tendsto
#print axioms Agafonov.Algthermo.Storage.cutHorizon_relative
#print axioms Agafonov.Algthermo.Storage.cutHorizon_boundaryRate
#print axioms Agafonov.Algthermo.Storage.cutHorizon_bracket
#print axioms Agafonov.Algthermo.Storage.cutHorizon_bracket_index
#print axioms Agafonov.Algthermo.Storage.stageJoin_zero
#print axioms Agafonov.Algthermo.Storage.stageJoin_succ
#print axioms Agafonov.Algthermo.Storage.stageJoin_extends
#print axioms Agafonov.Algthermo.Storage.stageJoin_length_ge
#print axioms Agafonov.Algthermo.Storage.concatenate_agrees_stageJoin
#print axioms Agafonov.Algthermo.Storage.concatenate_stageJoin
#print axioms Agafonov.Algthermo.Storage.cutSourceStage_succ
#print axioms Agafonov.Algthermo.Storage.cutSourceStage_length
#print axioms Agafonov.Algthermo.Storage.cutSourceJoin_length
#print axioms Agafonov.Algthermo.Storage.cutSourceTape_at_horizon
#print axioms Agafonov.Algthermo.Storage.cutMirrorTape_at_horizon
