-- Agafonov/Algthermo/ConnectingPartitionBounds.lean
import Agafonov.Algthermo.PartitionConcatenation
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Ring

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Partition sum of an arbitrary nonnegative word mass.
The inverse temperature can already be incorporated in that mass. -/
def connectingPartition {b : ℕ} (ψ : List (Fin b) → ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin b, ψ (List.ofFn w)

private theorem connectingPartition_concat {b : ℕ}
    (f : List (Fin b) → ℝ) (n m : ℕ) :
    connectingPartition f (n+m) =
      ∑ u : Fin n → Fin b, ∑ v : Fin m → Fin b,
        f (List.ofFn u++List.ofFn v) := by
  unfold connectingPartition
  calc
    _ = ∑ p : (Fin n → Fin b) × (Fin m → Fin b),
        f (List.ofFn (Fin.append p.1 p.2)) :=
      (Fintype.sum_equiv (Fin.appendEquiv (α:=Fin b) n m)
        (fun p => f (List.ofFn (Fin.append p.1 p.2)))
        (fun w => f (List.ofFn w)) (by intro p; rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [List.ofFn_fin_append]

theorem connectingPartition_nonneg {b : ℕ}
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w,0≤ψ w) (n : ℕ) :
    0≤connectingPartition ψ n :=
  Finset.sum_nonneg (fun w _ => hψ (List.ofFn w))

/-- If some accepted word of each length has positive mass then
all the partition sums are strictly positive. -/
theorem connectingPartition_pos {b : ℕ}
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w,0≤ψ w)
    (n : ℕ) (h : ∃ w : List (Fin b),w.length=n ∧ 0<ψ w) :
    0<connectingPartition ψ n := by
  obtain ⟨w,hw,hpos⟩ := h
  subst n
  have H : 0<ψ (List.ofFn w.get) := by rwa [List.ofFn_get]
  exact H.trans_le (Finset.single_le_sum (fun v _ => hψ (List.ofFn v))
    (Finset.mem_univ w.get))

/-- The product inequality for positive-temperature partition
sums, valid even in the presence of zero cylinder weights. -/
theorem connectingPartition_submultiplicative {b : ℕ}
    (ψ : List (Fin b)→ℝ)
    (hsub : ∀ u v,ψ (u++v)≤ψ u*ψ v) (n m : ℕ) :
    connectingPartition ψ (n+m)≤
      connectingPartition ψ n*connectingPartition ψ m := by
  rw [connectingPartition_concat]
  calc
    _ ≤ ∑ u : Fin n→Fin b, ∑ v : Fin m→Fin b,
        ψ (List.ofFn u)*ψ (List.ofFn v) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
        hsub (List.ofFn u) (List.ofFn v)))
    _ = _ := by
      unfold connectingPartition
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]

private theorem connectingPartition_three {b : ℕ}
    (ψ : List (Fin b)→ℝ) (n i m : ℕ) :
    connectingPartition ψ (n+i+m)=
      ∑ u : Fin n→Fin b, ∑ t : Fin i→Fin b, ∑ v : Fin m→Fin b,
        ψ (List.ofFn u++List.ofFn t++List.ofFn v) := by
  rw [connectingPartition_concat ψ (n+i) m]
  change connectingPartition
    (fun w => ∑ v : Fin m→Fin b,ψ (w++List.ofFn v)) (n+i)=_
  exact connectingPartition_concat _ n i

/-- Summing a bounded connecting-word inequality yields the
partition estimate with a finite sum of lengths on the right.
For each fixed length, all three consecutive words are recovered
uniquely; no injectivity across different lengths is asserted. -/
theorem connectingPartition_sum_lower {b : ℕ}
    (ψ : List (Fin b)→ℝ) (hψ : ∀ w,0≤ψ w)
    (L : ℕ) (C : ℝ)
    (hconn : ∀ u v, ∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (n m : ℕ) :
    C*connectingPartition ψ n*connectingPartition ψ m≤
      ∑ i ∈ Finset.range (L+1), connectingPartition ψ (n+i+m) := by
  have hpair (u : Fin n→Fin b) (v : Fin m→Fin b) :
      C*ψ (List.ofFn u)*ψ (List.ofFn v)≤
        ∑ i ∈ Finset.range (L+1), ∑ t : Fin i→Fin b,
          ψ (List.ofFn u++List.ofFn t++List.ofFn v) := by
    obtain ⟨t,ht,h⟩ := hconn (List.ofFn u) (List.ofFn v)
    calc
      _ ≤ ψ (List.ofFn u++t++List.ofFn v) := h
      _ = ψ (List.ofFn u++List.ofFn t.get++List.ofFn v) := by
        rw [List.ofFn_get]
      _ ≤ ∑ s : Fin t.length→Fin b, ψ (List.ofFn u++List.ofFn s++List.ofFn v) :=
        Finset.single_le_sum
          (f := fun s : Fin t.length → Fin b =>
            ψ (List.ofFn u++List.ofFn s++List.ofFn v))
          (fun s _ => hψ (List.ofFn u++List.ofFn s++List.ofFn v))
          (Finset.mem_univ t.get)
      _ ≤ _ := Finset.single_le_sum
        (f := fun i : ℕ => ∑ s : Fin i → Fin b,
          ψ (List.ofFn u++List.ofFn s++List.ofFn v))
        (fun i _ => Finset.sum_nonneg
          (fun s _ => hψ (List.ofFn u++List.ofFn s++List.ofFn v)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  calc
    _ = ∑ u : Fin n→Fin b, ∑ v : Fin m→Fin b,
        C*ψ (List.ofFn u)*ψ (List.ofFn v) := by
      unfold connectingPartition
      rw [Finset.mul_sum (Finset.univ : Finset (Fin n → Fin b))
        (fun w => ψ (List.ofFn w)) C, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    _ ≤ ∑ u : Fin n→Fin b, ∑ v : Fin m→Fin b,
          ∑ i ∈ Finset.range (L+1), ∑ t : Fin i→Fin b,
            ψ (List.ofFn u++List.ofFn t++List.ofFn v) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hpair u v))
    _ = ∑ u : Fin n→Fin b, ∑ i ∈ Finset.range (L+1),
          ∑ v : Fin m→Fin b, ∑ t : Fin i→Fin b,
            ψ (List.ofFn u++List.ofFn t++List.ofFn v) :=
      Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ i ∈ Finset.range (L+1), ∑ u : Fin n→Fin b,
          ∑ v : Fin m→Fin b, ∑ t : Fin i→Fin b,
            ψ (List.ofFn u++List.ofFn t++List.ofFn v) :=
      Finset.sum_comm
    _ = ∑ i ∈ Finset.range (L+1), ∑ u : Fin n→Fin b,
          ∑ t : Fin i→Fin b, ∑ v : Fin m→Fin b,
            ψ (List.ofFn u++List.ofFn t++List.ofFn v) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
        (fun u _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl
      (fun i _ => (connectingPartition_three ψ n i m).symm)

/-- A submultiplicative mass with bounded connecting words has
quasi-supermultiplicative partition sums, with an explicit
positive uniform constant. -/
theorem connectingPartition_product_lower {b : ℕ}
    (ψ : List (Fin b)→ℝ) (hψ : ∀ w,0≤ψ w)
    (hzero : ψ []=1)
    (hsub : ∀ u v,ψ (u++v)≤ψ u*ψ v)
    (L : ℕ) (C : ℝ) (hC : 0<C)
    (hconn : ∀ u v, ∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v)) :
    ∃ c : ℝ,0<c ∧ ∀ n m : ℕ,
      c*connectingPartition ψ n*connectingPartition ψ m≤
        connectingPartition ψ (n+m) := by
  let K := ∑ i ∈ Finset.range (L+1), connectingPartition ψ i
  have hzero' : connectingPartition ψ 0=1 := by
    unfold connectingPartition
    have he (w : Fin 0→Fin b) : List.ofFn w=[] :=
      List.length_eq_zero_iff.mp (by simp)
    simp only [he,hzero]
    simp
  have hK : 0<K := by
    have H : connectingPartition ψ 0≤K :=
      Finset.single_le_sum (fun i _ => connectingPartition_nonneg ψ hψ i)
        (Finset.mem_range.mpr (Nat.succ_pos L))
    rw [hzero'] at H
    exact zero_lt_one.trans_le H
  refine ⟨C/K,div_pos hC hK,?_⟩
  intro n m
  have H :
      C*connectingPartition ψ n*connectingPartition ψ m≤
        connectingPartition ψ (n+m)*K := by
    calc
      _ ≤ ∑ i ∈ Finset.range (L+1),connectingPartition ψ (n+i+m) :=
        connectingPartition_sum_lower ψ hψ L C hconn n m
      _ ≤ ∑ i ∈ Finset.range (L+1),
          connectingPartition ψ (n+m)*connectingPartition ψ i := by
        apply Finset.sum_le_sum
        intro i _
        rw [show n+i+m=n+m+i by omega]
        exact connectingPartition_submultiplicative ψ hsub (n+m) i
      _ = _ := by rw [Finset.mul_sum]
  calc
    _ = (C*connectingPartition ψ n*connectingPartition ψ m)/K := by ring
    _ ≤ _ := (div_le_iff₀ hK).mpr H

private theorem connectingLog_mono {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    logBits x≤logBits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le

private theorem connectingLog_mul {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    logBits (x*y)=logBits x+logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne',add_div]

/-- Fekete applied to a positive partition sequence and to its
constant-shifted negative logarithm gives both uniform logarithmic
partition bounds at the same limiting pressure. -/
theorem connectingPartition_logBounds (Z : ℕ→ℝ)
    (hZ : ∀ n,0<Z n) (hzero : Z 0=1)
    (hsub : ∀ n m,Z (n+m)≤Z n*Z m)
    (c : ℝ) (hc : 0<c)
    (hsuper : ∀ n m,c*Z n*Z m≤Z (n+m)) :
    ∃ p : ℝ,
      Tendsto (fun n : ℕ => logBits (Z n)/(n : ℝ)) atTop (𝓝 p) ∧
      ∀ n : ℕ,(n : ℝ)*p≤logBits (Z n) ∧
        logBits (Z n)≤(n : ℝ)*p-logBits c := by
  let u (n : ℕ) := logBits (Z n)
  let a := logBits c
  let v (n : ℕ) := -(u n+a)
  have hu0 : u 0=0 := by
    change logBits (Z 0)=0
    rw [hzero]
    simp [logBits]
  have hc_le : c≤1 := by
    have H := hsuper 0 0
    simpa only [Nat.zero_add,hzero,mul_one] using H
  have ha : a≤0 := by
    change logBits c≤0
    have H := connectingLog_mono hc hc_le
    have hone : logBits 1=0 := by simp [logBits]
    rw [hone] at H
    exact H
  have hu : Subadditive u := by
    intro n m
    exact (connectingLog_mono (hZ (n+m)) (hsub n m)).trans_eq
      (connectingLog_mul (hZ n) (hZ m))
  have hv : Subadditive v := by
    intro n m
    have H := connectingLog_mono (mul_pos (mul_pos hc (hZ n)) (hZ m))
      (hsuper n m)
    rw [connectingLog_mul (mul_pos hc (hZ n)) (hZ m),
      connectingLog_mul hc (hZ n)] at H
    change a+u n+u m≤u (n+m) at H
    change -(u (n+m)+a)≤-(u n+a)+ -(u m+a)
    calc
      _ = -u (n+m)-a := by ring
      _ ≤ -(a+u n+u m)-a := sub_le_sub_right (neg_le_neg H) _
      _ = _ := by ring
  have huv (n : ℕ) : u n≤(n : ℝ)*u 1 := by
    have H := hu.apply_mul_add_le n 1 0
    simpa only [Nat.mul_one,Nat.add_zero,hu0,add_zero] using H
  have hvl (n : ℕ) : (n : ℝ)*(u 1+a)≤u n := by
    have H := hv.apply_mul_add_le n 1 0
    simp only [Nat.mul_one,Nat.add_zero] at H
    change -(u n+a)≤(n : ℝ)*(-(u 1+a))+ -(u 0+a) at H
    rw [hu0,zero_add] at H
    calc
      _ = -((n : ℝ)*(-(u 1+a))+ -a)-a := by ring
      _ ≤ -(-(u n+a))-a := sub_le_sub_right (neg_le_neg H) _
      _ = _ := by ring
  have hbu : BddBelow (Set.range (fun n : ℕ => u n/(n : ℝ))) := by
    refine ⟨min 0 (u 1+a),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n=0
    · subst n
      simp only [Nat.cast_zero,div_zero]
      exact min_le_left _ _
    · have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (min_le_right _ _).trans ((le_div_iff₀ hnR).mpr
        (by rw [mul_comm]; exact hvl n))
  have hbv : BddBelow (Set.range (fun n : ℕ => v n/(n : ℝ))) := by
    refine ⟨min 0 (-u 1),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n=0
    · subst n
      simp only [Nat.cast_zero,div_zero]
      exact min_le_left _ _
    · have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have H : (-u 1)*(n : ℝ)≤v n := by
        calc
          _ = -((n : ℝ)*u 1) := by ring
          _ ≤ -u n := neg_le_neg (huv n)
          _ ≤ v n := by
            change -u n≤-(u n+a)
            exact neg_le_neg (add_le_of_nonpos_right ha)
      exact (min_le_right _ _).trans ((le_div_iff₀ hnR).mpr H)
  let p := hu.lim
  have ht : Tendsto (fun n : ℕ => u n/(n : ℝ)) atTop (𝓝 p) :=
    hu.tendsto_lim hbu
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have herr : Tendsto (fun n : ℕ => a/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using hinv.const_mul a
  have htneg : Tendsto (fun n : ℕ => v n/(n : ℝ)) atTop (𝓝 (-p)) := by
    have H : Tendsto (fun n : ℕ => -(u n/(n : ℝ))-a/(n : ℝ))
        atTop (𝓝 (-p-0)) := ht.neg.sub herr
    rw [sub_zero] at H
    have hfun : (fun n : ℕ => v n/(n : ℝ)) =
        (fun n : ℕ => -(u n/(n : ℝ))-a/(n : ℝ)) := by
      funext n
      change -(u n+a)/(n : ℝ) = _
      rw [neg_div,add_div,neg_add,sub_eq_add_neg]
    rw [hfun]
    exact H
  have he : hv.lim = -p := tendsto_nhds_unique (hv.tendsto_lim hbv) htneg
  refine ⟨p,ht,?_⟩
  intro n
  change (n : ℝ)*p≤u n ∧ u n≤(n : ℝ)*p-a
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,zero_mul,hu0,zero_sub]
    exact ⟨le_rfl,neg_nonneg.mpr ha⟩
  · have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlo := (le_div_iff₀ hnR).mp (hu.lim_le_div hbu hn)
    have hhi := hv.lim_le_div hbv hn
    rw [he] at hhi
    have H := (le_div_iff₀ hnR).mp hhi
    refine ⟨by rw [mul_comm]; exact hlo,?_⟩
    change (-p)*(n : ℝ)≤-(u n+a) at H
    calc
      _ = -(-(u n+a))-a := by ring
      _ ≤ -((-p)*(n : ℝ))-a := sub_le_sub_right (neg_le_neg H) _
      _ = _ := by ring

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.connectingPartition_nonneg
#print axioms Agafonov.Algthermo.connectingPartition_pos
#print axioms Agafonov.Algthermo.connectingPartition_submultiplicative
#print axioms Agafonov.Algthermo.connectingPartition_sum_lower
#print axioms Agafonov.Algthermo.connectingPartition_product_lower
#print axioms Agafonov.Algthermo.connectingPartition_logBounds
