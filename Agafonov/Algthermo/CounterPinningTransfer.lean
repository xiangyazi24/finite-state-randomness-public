import Agafonov.Algthermo.CounterPinning
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-! Exponential estimates for the binary hard-wall transfer operator. -/

namespace Agafonov.Algthermo.PinningEstimate
open Filter Topology
open scoped BigOperators Classical
noncomputable section
private theorem logarithmic_exponential_tendsto (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun n : ℕ => Real.log (c*r^n)/(n:ℝ)) atTop (𝓝 (Real.log r)) := by
  have h := (tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n : ℕ => Real.log c/(n:ℝ) + Real.log r) atTop
      (𝓝 (Real.log r)) := by
    simpa using h.add (tendsto_const_nhds (x := Real.log r))
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hr.ne'), Real.log_pow, add_div]
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn']

/-- The logarithm divided by length tends to the logarithm of the common
exponential rate, even if the comparison constants depend on the bases. -/
theorem tendsto_normalized_log_of_exponential_comparison (F : ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (lower : ∀ a : ℝ, 0 < a → a < r →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*a^n ≤ F n)
    (upper : ∀ a : ℝ, r < a →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, F n ≤ C*a^n) :
    Tendsto (fun n : ℕ => Real.log (F n)/(n:ℝ)) atTop (𝓝 (Real.log r)) := by
  obtain ⟨c₀,hc₀,h₀⟩ := lower (r/2) (half_pos hr) (half_lt_self hr)
  have pos : ∀ᶠ n : ℕ in atTop, 0 < F n :=
    h₀.mono fun n h => (mul_pos hc₀ (pow_pos (half_pos hr) n)).trans_le h
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨u,hyu,hur⟩ := exists_between hy
    let a := Real.exp u
    have ha : 0 < a := Real.exp_pos _
    have har : a < r := by
      have H := Real.exp_lt_exp.mpr hur
      rwa [Real.exp_log hr] at H
    obtain ⟨c,hc,hcF⟩ := lower a ha har
    have hlog : y < Real.log a := by simpa [a] using hyu
    have hlim := (logarithmic_exponential_tendsto c a hc ha).eventually (Ioi_mem_nhds hlog)
    filter_upwards [hcF,hlim,eventually_gt_atTop (0:ℕ)] with n hn hg hnpos
    exact hg.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos hc (pow_pos ha _)) hn) (Nat.cast_nonneg n))
  · intro y hy
    obtain ⟨u,hru,huy⟩ := exists_between hy
    let a := Real.exp u
    have ha : 0 < a := Real.exp_pos _
    have hra : r < a := by
      have H := Real.exp_lt_exp.mpr hru
      rwa [Real.exp_log hr] at H
    obtain ⟨c,hc,hcF⟩ := upper a hra
    have hlog : Real.log a < y := by simpa [a] using huy
    have hlim := (logarithmic_exponential_tendsto c a hc ha).eventually (Iio_mem_nhds hlog)
    filter_upwards [hcF,hlim,pos] with n hn hg hpos
    exact (div_le_div_of_nonneg_right (Real.log_le_log hpos hn) (Nat.cast_nonneg n)).trans_lt hg

private def wallTransfer (u : ℝ) (f : ℕ→ℝ) : ℕ→ℝ
  | 0 => f 1
  | 1 => u*f 0+f 2
  | h+2 => f (h+1)+f (h+3)

private theorem wallTransfer_mono {u : ℝ} (hu : 0≤u) {f g : ℕ→ℝ}
    (h : ∀ i,f i≤g i) (i : ℕ) : wallTransfer u f i≤wallTransfer u g i := by
  cases i with
  | zero => exact h _
  | succ i =>
    cases i with
    | zero => exact add_le_add (mul_le_mul_of_nonneg_left (h _) hu) (h _)
    | succ i => exact add_le_add (h _) (h _)

private theorem wallTransfer_mul (u c : ℝ) (f : ℕ→ℝ) (i : ℕ) :
    wallTransfer u (fun h=>c*f h) i=c*wallTransfer u f i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => simp only [wallTransfer]; ring
    | succ i => simp only [wallTransfer]; ring

private theorem wallTransfer_add (u : ℝ) (f g : ℕ→ℝ) (i : ℕ) :
    wallTransfer u (fun h=>f h+g h) i=wallTransfer u f i+wallTransfer u g i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => simp only [wallTransfer]; ring
    | succ i => simp only [wallTransfer]; ring

/-- Weighted partition sum from height h after n further steps. -/
def wallCount (u : ℝ) : ℕ→ℕ→ℝ
  | 0, _ => 1
  | n+1, h => wallTransfer u (wallCount u n) h

private theorem wallCount_nonneg {u : ℝ} (hu : 0≤u) (n h : ℕ) : 0≤wallCount u n h := by
  induction n generalizing h with
  | zero => exact zero_le_one
  | succ n ih =>
    change 0≤wallTransfer u (wallCount u n) h
    cases h with
    | zero => exact ih _
    | succ h =>
      cases h with
      | zero => exact add_nonneg (mul_nonneg hu (ih _)) (ih _)
      | succ h => exact add_nonneg (ih _) (ih _)

private theorem wallCount_mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) (n h : ℕ) :
    wallCount u n h≤wallCount v n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    change wallTransfer u (wallCount u n) h≤wallTransfer v (wallCount v n) h
    refine (wallTransfer_mono hu ih h).trans ?_
    cases h with
    | zero => exact le_rfl
    | succ h =>
      cases h with
      | zero => exact add_le_add_left (mul_le_mul_of_nonneg_right huv
          (wallCount_nonneg (hu.trans huv) _ _)) _
      | succ h => exact le_rfl

private theorem wallCount_upper {u L : ℝ} (hu : 0≤u) (hL : 0≤L) {f : ℕ→ℝ}
    (base : ∀ h,1≤f h) (super : ∀ h,wallTransfer u f h≤L*f h) (n h : ℕ) :
    wallCount u n h≤L^n*f h := by
  induction n generalizing h with
  | zero => simpa [wallCount] using base h
  | succ n ih =>
    change wallTransfer u (wallCount u n) h≤L^(n+1)*f h
    refine (wallTransfer_mono hu ih h).trans ?_
    rw [wallTransfer_mul,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (super h) (pow_nonneg hL _)

private theorem wallCount_lower {u L : ℝ} (hu : 0≤u) (hL : 0≤L) {f : ℕ→ℝ}
    (base : ∀ h,f h≤1) (sub : ∀ h,L*f h≤wallTransfer u f h) (n h : ℕ) :
    L^n*f h≤wallCount u n h := by
  induction n generalizing h with
  | zero => simpa [wallCount] using base h
  | succ n ih =>
    change L^(n+1)*f h≤wallTransfer u (wallCount u n) h
    refine le_trans ?_ (wallTransfer_mono hu ih h)
    rw [wallTransfer_mul,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub h) (pow_nonneg hL _)

private def wallEigen (u r : ℝ) : ℕ→ℝ
  | 0 => 1
  | h+1 => u*r^(h+1)

private theorem wallEigen_eq {u r : ℝ} (hr : (u-1)*r^2=1) (h : ℕ) :
    wallTransfer u (wallEigen u r) h=(u*r)*wallEigen u r h := by
  cases h with
  | zero => simp [wallTransfer,wallEigen]
  | succ h =>
    cases h with
    | zero =>
      simp only [wallTransfer,wallEigen,Nat.zero_add,pow_one]
      calc
        u*1+u*r^2 = u*((u-1)*r^2)+u*r^2 := by rw [hr]
        _ = u*r*(u*r) := by ring
    | succ h =>
      simp only [wallTransfer,wallEigen,show h+1+1=h+2 by omega]
      have a : r^(h+1)+r^(h+3)=u*r^(h+3) := by
        calc
          _ = r^(h+1)*(1+r^2) := by
            rw [show h+3=(h+1)+2 by omega,pow_add]
            ring
          _ = r^(h+1)*(u*r^2) := by
            congr 1
            calc
              1+r^2 = (u-1)*r^2+r^2 := by rw [hr]
              _ = _ := by ring
          _ = _ := by rw [show h+3=(h+1)+2 by omega,pow_add]; ring
      calc
        _ = u*(r^(h+1)+r^(h+3)) := by ring
        _ = _ := by rw [a,show h+3=(h+2)+1 by omega,pow_succ]; ring

private theorem wallCount_subcritical_upper {u : ℝ} (hu : 0≤u) (hu₂ : u≤2) (n : ℕ) :
    wallCount u n 0≤(2:ℝ)^n := by
  apply (wallCount_mono hu hu₂ n 0).trans
  have base (h : ℕ) : 1≤wallEigen 2 1 h := by
    cases h <;> simp [wallEigen]
  have super (h : ℕ) : wallTransfer 2 (wallEigen 2 1) h≤2*wallEigen 2 1 h := by
    have E := wallEigen_eq (u:=2) (r:=1) (by norm_num) h
    simpa only [mul_one] using E.le
  simpa only [wallEigen,mul_one] using wallCount_upper (u:=2) (L:=2) (by norm_num)
    (by norm_num) base super n 0

private theorem wallCount_eigen_bounds {u r : ℝ} (hu : 2≤u) (rpos : 0<r)
    (rle : r≤1) (hr : (u-1)*r^2=1) :
    (∀ n : ℕ, (u*r)^n/u≤wallCount u n 0) ∧
    (∀ δ : ℝ, 0<δ → ∃ C : ℝ, 0<C ∧ ∀ n : ℕ,
      wallCount u n 0≤C*(u*r+δ)^n) := by
  have uPos : 0<u := lt_of_lt_of_le (by norm_num) hu
  let f := wallEigen u r
  let L := u*r
  have Lpos : 0<L := mul_pos uPos rpos
  have eq (h : ℕ) : wallTransfer u f h=L*f h := wallEigen_eq hr h
  have nn (h : ℕ) : 0≤f h := by
    cases h with
    | zero => exact zero_le_one
    | succ h => exact mul_nonneg uPos.le (pow_nonneg rpos.le _)
  constructor
  · intro n
    have base (h : ℕ) : u⁻¹*f h≤1 := by
      cases h with
      | zero =>
        change u⁻¹*1≤1
        rw [mul_one]
        exact inv_le_one_of_one_le₀ ((by norm_num : (1:ℝ)≤2).trans hu)
      | succ h =>
        change u⁻¹*(u*r^(h+1))≤1
        rw [← mul_assoc,inv_mul_cancel₀ uPos.ne',one_mul]
        exact pow_le_one₀ rpos.le rle
    have sub (h : ℕ) : L*(u⁻¹*f h)≤wallTransfer u (fun h=>u⁻¹*f h) h := by
      rw [wallTransfer_mul,eq]
      exact le_of_eq (by ring)
    simpa only [f,wallEigen,mul_one,div_eq_mul_inv] using
      wallCount_lower uPos.le Lpos.le base sub n 0
  · intro δ dpos
    have Lge : 2≤L := by
      have A : (L-2)*r=(r-1)^2 := by
        have H : u*r^2=1+r^2 := by calc
          _ = (u-1)*r^2+r^2 := by ring
          _ = _ := by rw [hr]
        calc
          _ = u*r^2-2*r := by dsimp [L]; ring
          _ = _ := by rw [H]; ring
      apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_left (A ▸ sq_nonneg (r-1)) rpos
    have lin : 0≤L+δ := add_nonneg Lpos.le dpos.le
    let D := (u+1)/(δ*L)
    have Dpos : 0<D := div_pos (by positivity) (mul_pos dpos Lpos)
    let g := fun h=>1+D*f h
    have base (h : ℕ) : 1≤g h := le_add_of_nonneg_right (mul_nonneg Dpos.le (nn h))
    have buffer (h : ℕ) : 0≤D*δ*f h :=
      mul_nonneg (mul_nonneg Dpos.le dpos.le) (nn h)
    have cap (h : ℕ) : wallTransfer u (fun _=>1) h≤L+δ+D*δ*f h := by
      cases h with
      | zero =>
        change 1≤_
        exact (by norm_num : (1:ℝ)≤2).trans
          ((Lge.trans (le_add_of_nonneg_right dpos.le)).trans (le_add_of_nonneg_right (buffer 0)))
      | succ h =>
        cases h with
        | zero =>
          have H : D*δ*f 1=u+1 := by
            change (u+1)/(δ*L)*δ*(u*r^(0+1))=u+1
            have E : u*r^(0+1)=L := by simp [L]
            rw [E,mul_assoc,div_mul_cancel₀ _ (mul_pos dpos Lpos).ne']
          simpa only [wallTransfer,mul_one,H] using le_add_of_nonneg_left (a:=u+1) lin
        | succ h =>
          have H : (2:ℝ)≤L+δ+D*δ*f (h+2) :=
            (Lge.trans (le_add_of_nonneg_right dpos.le)).trans (le_add_of_nonneg_right (buffer _))
          change (1:ℝ)+1≤L+δ+D*δ*f (h+2)
          norm_num at *
          exact H
    have super (h : ℕ) : wallTransfer u g h≤(L+δ)*g h := by
      unfold g
      rw [wallTransfer_add,wallTransfer_mul,eq]
      calc
        _ ≤ (L+δ+D*δ*f h)+D*(L*f h) := add_le_add_left (cap h) _
        _ = _ := by ring
    exact ⟨g 0,zero_lt_one.trans_le (base 0),fun n =>
      (wallCount_upper uPos.le lin base super n 0).trans_eq (mul_comm _ _)⟩

private def wallGood (h : ℤ) (w : List (Fin 2)) : Prop :=
  ∀ j≤w.length, 0≤h+walkHeight w j

private def wallVisits (h : ℤ) (w : List (Fin 2)) : ℕ :=
  ((Finset.range w.length).filter fun j=>h+walkHeight w (j+1)=0).card

private theorem walkHeight_cons_step (a : Fin 2) (w : List (Fin 2)) (j : ℕ) :
    walkHeight (a::w) (j+1)=(if a=0 then (-1:ℤ) else 1)+walkHeight w j := by
  simp [walkHeight]

private theorem wallGood_cons (a : Fin 2) (w : List (Fin 2)) (h : ℤ) :
    wallGood h (a::w) ↔ 0≤h ∧ wallGood (h+(if a=0 then -1 else 1)) w := by
  constructor
  · intro H
    have R := H 0 (Nat.zero_le _)
    refine ⟨by simpa [walkHeight] using R,?_⟩
    intro j hj
    have Z := H (j+1) (Nat.succ_le_succ hj)
    rwa [walkHeight_cons_step,← add_assoc] at Z
  · rintro ⟨h0,H⟩ j hj
    cases j with
    | zero => simpa [walkHeight] using h0
    | succ j =>
      rw [walkHeight_cons_step,← add_assoc]
      exact H j (Nat.le_of_succ_le_succ hj)

private theorem wallVisits_cons (a : Fin 2) (w : List (Fin 2)) (h : ℤ) :
    wallVisits h (a::w) =
      wallVisits (h+(if a=0 then -1 else 1)) w +
        (if h+(if a=0 then -1 else 1)=0 then 1 else 0) := by
  unfold wallVisits
  simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ',
    walkHeight_cons_step,← add_assoc]
  have Z : walkHeight w 0=0 := rfl
  rw [Z,add_zero]

private theorem pinningEnergy_eq_wallVisits (ε : ℝ) (w : List (Fin 2))
    (h : wallGood 0 w) : pinningEnergy ε w = ε*(wallVisits 0 w:ℝ) := by
  unfold pinningEnergy wallVisits
  congr 2
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  have eJ : j+1≤w.length := Finset.mem_range.mp hj
  constructor
  · intro H
    have Z := H 0 (Nat.zero_le _)
    have W : walkHeight w 0=0 := rfl
    rw [W] at Z
    have N := h (j+1) eJ
    omega
  · intro H k hk
    have N := h k hk
    omega

private def wallWeight (u : ℝ) (h : ℤ) (w : List (Fin 2)) : ℝ :=
  if wallGood h w then u^(wallVisits h w) else 0

private theorem wallWeight_step (u : ℝ) (h : ℤ) (hh : 0≤h)
    (a : Fin 2) (w : List (Fin 2)) :
    wallWeight u h (a::w) =
      (if h+(if a=0 then -1 else 1)=0 then u else 1) *
        wallWeight u (h+(if a=0 then -1 else 1)) w := by
  unfold wallWeight
  rw [wallGood_cons,wallVisits_cons]
  simp only [hh,true_and]
  let j := h+(if a=0 then -1 else 1)
  change (if wallGood j w then u^(wallVisits j w + (if j=0 then 1 else 0)) else 0)=
    (if j=0 then u else 1)*(if wallGood j w then u^wallVisits j w else 0)
  by_cases H : wallGood j w <;> by_cases J : j=0 <;>
    simp [H,J,pow_succ,mul_comm]

private theorem wallWeight_neg (u : ℝ) {h : ℤ} (hh : h<0) (w : List (Fin 2)) :
    wallWeight u h w=0 := by
  have hn : ¬wallGood h w := by
    intro H
    have A := H 0 (Nat.zero_le _)
    simp [walkHeight] at A
    omega
  simp [wallWeight,hn]

private theorem wallCount_eq_sum (u : ℝ) (n h : ℕ) :
    wallCount u n h =
      ∑ v : Fin n→Fin 2,wallWeight u (h:ℤ) (List.ofFn v) := by
  induction n generalizing h with
  | zero => simp [wallCount,wallWeight,wallGood,wallVisits,walkHeight]
  | succ n ih =>
    classical
    let e : (Fin 2 × (Fin n→Fin 2)) ≃ (Fin (n+1)→Fin 2) := (Fin.consEquiv (fun _=>Fin 2))
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have C : ∀ a : Fin 2,∀ v : Fin n→Fin 2, List.ofFn (e (a,v))=a::List.ofFn v := by
      intro a v
      exact List.ofFn_succ
    simp only [C, wallWeight_step u (h:ℤ) (Int.natCast_nonneg h), ← Finset.mul_sum]
    rw [Fin.sum_univ_two]
    cases h with
    | zero =>
      have N (v : Fin n→Fin 2) : wallWeight u (-1) (List.ofFn v)=0 :=
        wallWeight_neg u (by decide) _
      simpa [wallCount,wallTransfer,N] using ih 1
    | succ h =>
      cases h with
      | zero => simpa [wallCount,wallTransfer] using
          congrArg₂ (fun x y => u*x+y) (ih 0) (ih 2)
      | succ h =>
        have A : ((h:ℤ)+1+1)+(-1)=(h:ℤ)+1 := by omega
        have B : ((h:ℤ)+1+1)+1=(h:ℤ)+3 := by omega
        have H₁ : (h:ℤ)+1≠0 := by omega
        have H₂ : (h:ℤ)+3≠0 := by omega
        simpa [wallCount,wallTransfer,A,B,H₁,H₂] using
          congrArg₂ (·+·) (ih (h+1)) (ih (h+3))

/-- The height-zero transfer recurrence counts precisely the admissible weighted words. -/
theorem hardWallPartition_eq_wallCount (ε β : ℝ) (n : ℕ) :
    hardWallPartition ε β n=wallCount ((2:ℝ)^(β*ε)) n 0 := by
  unfold hardWallPartition
  rw [wallCount_eq_sum]
  apply Finset.sum_congr rfl
  intro w _
  unfold wallWeight
  simp only [Int.natCast_zero]
  have G : wallGood 0 (List.ofFn w) ↔ ∀ j≤n,0≤walkHeight (List.ofFn w) j := by
    simp [wallGood]
  by_cases H : wallGood 0 (List.ofFn w)
  · rw [if_pos (G.mp H),if_pos H,pinningEnergy_eq_wallVisits ε _ H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  · rw [if_neg (fun x=>H (G.mpr x)),if_neg H]

private def wallBulk (m h : ℕ) : ℝ :=
  if h≤m then (h:ℝ)*((m:ℝ)-(h:ℝ)) else 0

private theorem wallBulk_nonneg (m h : ℕ) : 0≤wallBulk m h := by
  unfold wallBulk
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr ‹_›))
  · exact le_rfl

private theorem wallBulk_le_square (m h : ℕ) : wallBulk m h≤(m:ℝ)^2 := by
  unfold wallBulk
  split
  · have H : (h:ℝ)≤m := Nat.cast_le.mpr ‹h≤m›
    have h0 : (0:ℝ)≤h := Nat.cast_nonneg _
    rw [sq]
    exact mul_le_mul H (sub_le_self _ h0) (sub_nonneg.mpr H) (Nat.cast_nonneg _)
  · exact sq_nonneg _

private theorem wallBulk_inside {m h : ℕ} (hh : 0<h) (hm : h<m) :
    (m:ℝ)-1≤wallBulk m h := by
  have A : (1:ℝ)≤h := by exact_mod_cast hh
  have B : (h:ℝ)+1≤m := by exact_mod_cast hm
  have H := mul_nonneg (sub_nonneg.mpr A) (sub_nonneg.mpr ((le_sub_iff_add_le).mpr (by simpa only [add_comm] using B)))
  rw [wallBulk,if_pos hm.le]
  calc
    _ ≤ ((h:ℝ)-1)*((m:ℝ)-1-(h:ℝ))+((m:ℝ)-1) := le_add_of_nonneg_left H
    _ = _ := by ring

private theorem wallBulk_subsolution {u : ℝ} (hu : 0≤u) {m : ℕ} (hm : 2≤m) (h : ℕ) :
    (2-2/((m:ℝ)-1))*wallBulk m h≤wallTransfer u (wallBulk m) h := by
  have mpos : 0<(m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<m by omega))
  have nonneg (j : ℕ) : 0≤wallTransfer u (wallBulk m) j := by
    cases j with
    | zero => exact wallBulk_nonneg _ _
    | succ j =>
      cases j with
      | zero => exact add_nonneg (mul_nonneg hu (wallBulk_nonneg _ _)) (wallBulk_nonneg _ _)
      | succ j => exact add_nonneg (wallBulk_nonneg _ _) (wallBulk_nonneg _ _)
  by_cases he : h=0
  · subst h
    have W : wallBulk m 0=0 := by simp [wallBulk]
    simpa only [W,mul_zero] using nonneg 0
  by_cases htop : m≤h
  · have W : wallBulk m h=0 := by
      by_cases hh : h=m
      · subst h
        simp [wallBulk]
      · simp [wallBulk,show ¬h≤m by omega]
    simpa only [W,mul_zero] using nonneg h
  have hh : 0<h := Nat.pos_of_ne_zero he
  have hj : h<m := Nat.lt_of_not_ge htop
  have laplace : wallTransfer u (wallBulk m) h=2*wallBulk m h-2 := by
    cases h with
    | zero => omega
    | succ h =>
      cases h with
      | zero =>
        simp only [wallTransfer,wallBulk,if_pos (Nat.zero_le m),if_pos hm,
          if_pos (show 1≤m by omega),Nat.cast_zero,
          show ((2:ℕ):ℝ)=2 by norm_num]
        ring
      | succ h =>
        simp only [wallTransfer,wallBulk,if_pos (show h+1≤m by omega),
          if_pos (show h+2≤m by omega),if_pos (show h+3≤m by omega),
          Nat.cast_succ]
        ring
  rw [laplace,sub_mul]
  apply sub_le_sub_left
  have z := mul_le_mul_of_nonneg_left (wallBulk_inside hh hj)
    (div_nonneg (by norm_num : (0:ℝ)≤2) mpos.le)
  rwa [div_mul_cancel₀ _ mpos.ne'] at z

private theorem wallCount_bulk_lower {u : ℝ} (hu : 0≤u) (m : ℕ) (hm : 2≤m) (n : ℕ) :
    (2-2/((m:ℝ)-1))^n*(((m:ℝ)-1)/(m:ℝ)^2)≤wallCount u (n+1) 0 := by
  have mlow : (2:ℝ)≤m := by exact_mod_cast hm
  have mpos : (0:ℝ)<m := lt_of_lt_of_le (by norm_num) mlow
  have onele : (1:ℝ)≤(m:ℝ)-1 := by
    apply (le_sub_iff_add_le).mpr
    simpa only [one_add_one_eq_two] using mlow
  let c := ((m:ℝ)^2)⁻¹
  have c0 : 0≤c := inv_nonneg.mpr (sq_nonneg _)
  have base (h : ℕ) : c*wallBulk m h≤1 := by
    rw [mul_comm]
    exact (mul_inv_le_iff₀ (pow_pos mpos _)).mpr (by simpa using wallBulk_le_square m h)
  have L0 : 0≤(2:ℝ)-2/((m:ℝ)-1) := by
    apply sub_nonneg.mpr
    exact div_le_self (by norm_num) onele
  have sub (h : ℕ) : (2-2/((m:ℝ)-1))*(c*wallBulk m h)≤
      wallTransfer u (fun h=>c*wallBulk m h) h := by
    rw [wallTransfer_mul,show (2-2/((m:ℝ)-1))*(c*wallBulk m h)=
      c*((2-2/((m:ℝ)-1))*wallBulk m h) by ring]
    exact mul_le_mul_of_nonneg_left (wallBulk_subsolution hu hm h) c0
  have C := wallCount_lower hu L0 base sub n 1
  change _ ≤ wallCount u n 1
  have W : wallBulk m 1=(m:ℝ)-1 := by
    simp [wallBulk,show 1≤m by omega]
  simpa only [W,c,div_eq_mul_inv,mul_comm ((m:ℝ)^2)⁻¹] using C

/-- The exponential base below criticality is two, even when returns are penalized. -/
private theorem wall_subcritical_limit {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) :
    Tendsto (fun n : ℕ => Real.log (wallCount u n 0)/(n:ℝ)) atTop (𝓝 (Real.log 2)) := by
  apply tendsto_normalized_log_of_exponential_comparison _ _ (by norm_num)
  · intro a ha ha'
    have hδ : 0 < 2-a := sub_pos.mpr ha'
    obtain ⟨m, hm⟩ := exists_nat_gt (2/(2-a)+2)
    have hmℝ : (2:ℝ) < m := by
      have hp : 0 ≤ 2/(2-a) := div_nonneg (by norm_num) hδ.le
      exact lt_of_le_of_lt (by simpa using add_le_add_left hp (2:ℝ)) hm
    have hmN : 2 ≤ m := by exact_mod_cast hmℝ.le
    have hsub : 0 < (m:ℝ)-1 := sub_pos.mpr (lt_trans (by norm_num) hmℝ)
    let v : ℝ := 2-2/((m:ℝ)-1)
    have hav : a ≤ v := by
      have HH : 2/(2-a) ≤ (m:ℝ)-1 := by
        apply (le_sub_iff_add_le).mpr
        exact le_trans (add_le_add_right (by norm_num : (1:ℝ) ≤ 2) _) (by simpa only [add_comm] using hm.le)
      have H := (div_le_iff₀ hδ).mp HH
      have J : 2 / ((m:ℝ)-1) ≤ 2-a :=
        (div_le_iff₀ hsub).mpr (mul_comm ((m:ℝ)-1) (2-a) ▸ H)
      exact (le_sub_comm).mp J
    have hv : 0 < v := ha.trans_le hav
    let C : ℝ := (((m:ℝ)-1)/(m:ℝ)^2)
    have hc : 0 < C := div_pos hsub (pow_pos (lt_trans (by norm_num) hmℝ) _)
    refine ⟨C/v,div_pos hc hv,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have H := wallCount_bulk_lower hu m hmN j
    have E : C/v * v^(j+1) = v^j*C := by rw [pow_succ]; field_simp [hv.ne']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hav _) (div_nonneg hc.le hv.le)).trans
      (E.symm ▸ H)
  · intro a ha
    refine ⟨1, zero_lt_one,Eventually.of_forall ?_⟩
    intro n
    rw [one_mul]
    exact (wallCount_subcritical_upper hu hu' n).trans (pow_le_pow_left₀ (by norm_num) ha.le _)

/-- An exponential comparison around the decaying eigenfunction gives the
supercritical limit. -/
private theorem wall_supercritical_limit {u : ℝ} (hu : 2 < u) :
    Tendsto (fun n : ℕ => Real.log (wallCount u n 0)/(n:ℝ)) atTop
      (𝓝 (Real.log (u/(Real.sqrt (u-1))))) := by
  have hpos : 0 < u := lt_trans (by norm_num) hu
  have hsqpos : 0 < u-1 := sub_pos.mpr (lt_trans (by norm_num) hu)
  have hs := Real.sqrt_pos.2 hsqpos
  let r := (Real.sqrt (u-1))⁻¹
  have hr : 0 < r := inv_pos.mpr hs
  have hrle : r ≤ 1 := inv_le_one_of_one_le₀ (by
    have H : Real.sqrt 1 ≤ Real.sqrt (u-1) := Real.sqrt_le_sqrt (by
      apply (le_sub_iff_add_le).mpr
      norm_num
      exact hu.le)
    simpa using H)
  have hrel : (u-1)*r^2=1 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt hsqpos.le, mul_inv_cancel₀ hsqpos.ne']
  change Tendsto _ atTop (𝓝 (Real.log (u*r)))
  apply tendsto_normalized_log_of_exponential_comparison _ _ (mul_pos hpos hr)
  · intro a ha har
    obtain ⟨lo,_⟩ := wallCount_eigen_bounds hu.le hr hrle hrel
    refine ⟨u⁻¹,inv_pos.mpr hpos,Eventually.of_forall ?_⟩
    intro n
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le har.le _) hpos.le).trans (lo n)
  · intro a ha
    obtain ⟨_,up⟩ := wallCount_eigen_bounds hu.le hr hrle hrel
    obtain ⟨C,hC,H⟩ := up (a-u*r) (sub_pos.mpr ha)
    refine ⟨C,hC,Eventually.of_forall fun n => ?_⟩
    convert H n using 2; ring

/-- The hard-wall pressure is the piecewise formula for the binary walk. -/
theorem hardWall_pinning_limit {ε : ℝ} (he : 0 < ε) (β : ℝ) :
    Tendsto (fun n : ℕ => logBits (hardWallPartition ε β n)/(n:ℝ)) atTop
      (𝓝 (pinningFreePressure ε β)) := by
  let u : ℝ := (2:ℝ)^(β*ε)
  have hu : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hlog : Real.log u = β*ε*Real.log 2 := by simp [u, Real.log_rpow]
  have Hz : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  by_cases Hb : β ≤ 1/ε
  · have hβ : β*ε ≤ 1 := (le_div_iff₀ he).mp Hb
    have hu₂ : u ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hβ
    have H := (wall_subcritical_limit hu.le hu₂).div_const (Real.log 2)
    rw [div_self Hz] at H
    simpa only [pinningFreePressure,if_pos Hb, logBits, hardWallPartition_eq_wallCount,
      div_right_comm] using H
  · have hβ : 1 < β*ε := (div_lt_iff₀ he).mp (lt_of_not_ge Hb)
    have hu₂ : 2 < u := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hβ
    have H := (wall_supercritical_limit hu₂).div_const (Real.log 2)
    have hs : 0 < u-1 := sub_pos.mpr (lt_trans (by norm_num) hu₂)
    have E : Real.log (u / Real.sqrt (u-1)) / Real.log 2 = pinningFreePressure ε β := by
      rw [pinningFreePressure,if_neg Hb, Real.log_div hu.ne' (Real.sqrt_pos.2 hs).ne',
        hlog, Real.log_sqrt hs.le]
      unfold logBits
      change _ = β*ε - Real.log (u-1)/Real.log 2/2
      field_simp [Hz]
    rw [E] at H
    simpa only [logBits, hardWallPartition_eq_wallCount,div_right_comm] using H

end
end Agafonov.Algthermo.PinningEstimate

#print axioms Agafonov.Algthermo.PinningEstimate.tendsto_normalized_log_of_exponential_comparison
#print axioms Agafonov.Algthermo.PinningEstimate.hardWallPartition_eq_wallCount
#print axioms Agafonov.Algthermo.PinningEstimate.hardWall_pinning_limit
