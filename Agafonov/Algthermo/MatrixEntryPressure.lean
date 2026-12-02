import Agafonov.Algthermo.MatrixComponentGibbs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Pressure bounds from returning matrix entries

A fixed block length is sufficient to estimate the pressure by a
weighted row sum of the powered entry partitions. Reachability ranks
suppress irreversible transitions in these estimates.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Reachability by a word of positive endpoint-resolved mass. -/
def matrixMassReaches {b d : ℕ} (M : WeightedEdges b d) (p q : Fin d) : Prop :=
  ∃ w : List (Fin b), 0 < matrixEntryMass M p w q

theorem matrixMassReaches_refl {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    matrixMassReaches M p p := by
  exact ⟨[], by simp [matrixEntryMass]⟩

theorem matrixMassReaches_trans {b d : ℕ} (M : WeightedEdges b d)
    {p q r : Fin d} (hp : matrixMassReaches M p q)
    (hq : matrixMassReaches M q r) : matrixMassReaches M p r := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  exact ⟨u++v,(mul_pos hu hv).trans_le (matrixEntryMass_append_ge M u v p q r)⟩

private def matrixReachSet {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    Finset (Fin d) :=
  Finset.univ.filter (matrixMassReaches M p)

private theorem matrixReachSet_subset {b d : ℕ} (M : WeightedEdges b d)
    {p q : Fin d} (h : matrixMassReaches M p q) :
    matrixReachSet M q ⊆ matrixReachSet M p := by
  intro r hr
  have hqr : matrixMassReaches M q r := (Finset.mem_filter.mp hr).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,matrixMassReaches_trans M h hqr⟩

private theorem matrixReachSet_card_lt {b d : ℕ} (M : WeightedEdges b d)
    {p q : Fin d} (h : matrixMassReaches M p q)
    (hback : ¬matrixMassReaches M q p) :
    (matrixReachSet M q).card < (matrixReachSet M p).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (matrixReachSet_subset M h)).mpr
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,matrixMassReaches_refl M p⟩,?_⟩
  intro hp
  exact hback (Finset.mem_filter.mp hp).2

/-- The length-n partition of a single matrix entry, with zero mass
for forbidden words and a positive inverse temperature. -/
def matrixEntryPartition {b d : ℕ} (M : WeightedEdges b d)
    (β : ℝ) (n : ℕ) (p q : Fin d) : ℝ :=
  ∑ w : Fin n → Fin b,(matrixEntryMass M p (List.ofFn w) q)^β

theorem matrixEntryPartition_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (β : ℝ) (n : ℕ) (p q : Fin d) : 0 ≤ matrixEntryPartition M β n p q :=
  Finset.sum_nonneg (fun w _ =>
    Real.rpow_nonneg (matrixEntryMass_nonneg M (List.ofFn w) p q) β)

theorem matrixEntryPartition_eq_zero_of_not_reaches {b d : ℕ} (M : WeightedEdges b d)
    (β : ℝ) (hβ : 0<β) (n : ℕ) (p q : Fin d)
    (h : ¬matrixMassReaches M p q) : matrixEntryPartition M β n p q=0 := by
  unfold matrixEntryPartition
  apply Finset.sum_eq_zero
  intro w _
  have he : matrixEntryMass M p (List.ofFn w) q=0 :=
    le_antisymm (le_of_not_gt (fun hp => h ⟨_,hp⟩)) (matrixEntryMass_nonneg M _ p q)
  rw [he,Real.zero_rpow hβ.ne']

private theorem matrixEntryPartition_zero {b d : ℕ} (M : WeightedEdges b d)
    (β : ℝ) (hβ : 0<β) (p q : Fin d) :
    matrixEntryPartition M β 0 p q=if p=q then 1 else 0 := by
  by_cases h : p=q
  · simp [matrixEntryPartition,matrixEntryMass,h]
  · simp [matrixEntryPartition,matrixEntryMass,h,Real.zero_rpow hβ.ne']

private theorem matrixPoweredSum_le {d : ℕ} (hd : 0<d)
    (f : Fin d → ℝ) (hf : ∀ i,0≤f i) (β : ℝ) (hβ : 0≤β) :
    (∑ i,f i)^β≤(d : ℝ)^β*∑ i,(f i)^β := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f
    ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  have hs : (∑ i,f i)≤(d : ℝ)*f j := by
    calc
      _ ≤ ∑ _i : Fin d,f j := Finset.sum_le_sum (fun i hi => hj i hi)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ((d : ℝ)*f j)^β := Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => hf i)) hs hβ
    _ = (d : ℝ)^β*(f j)^β := Real.mul_rpow (Nat.cast_nonneg _) (hf j)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hf i) β) (Finset.mem_univ j))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem matrixBlockSum_split {b : ℕ} (f : List (Fin b) → ℝ) (n m : ℕ) :
    (∑ w : Fin (n+m) → Fin b,f (List.ofFn w)) =
      ∑ u : Fin n → Fin b,∑ v : Fin m → Fin b,f (List.ofFn u++List.ofFn v) := by
  calc
    _ = ∑ z : (Fin n → Fin b) × (Fin m → Fin b),
        f (List.ofFn (Fin.append z.1 z.2)) :=
      (Fintype.sum_equiv (Fin.appendEquiv (α:=Fin b) n m)
        (fun z => f (List.ofFn (Fin.append z.1 z.2)))
        (fun w => f (List.ofFn w)) (by intro z; rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [List.ofFn_fin_append]

/-- A cut of the word incurs only a fixed state-count factor in
the powered entry partition. -/
theorem matrixEntryPartition_append_le {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d) (β : ℝ) (hβ : 0≤β) (n m : ℕ) (p q : Fin d) :
    matrixEntryPartition M β (n+m) p q≤
      (d : ℝ)^β*∑ r,matrixEntryPartition M β n p r*matrixEntryPartition M β m r q := by
  let D : ℝ := (d : ℝ)^β
  let f (u : Fin n → Fin b) (r : Fin d) := (matrixEntryMass M p (List.ofFn u) r)^β
  let g (v : Fin m → Fin b) (r : Fin d) := (matrixEntryMass M r (List.ofFn v) q)^β
  have hpair (u : Fin n → Fin b) (v : Fin m → Fin b) :
      (matrixEntryMass M p (List.ofFn u++List.ofFn v) q)^β≤
        D*∑ r,f u r*g v r := by
    rw [matrixEntryMass_append]
    calc
      _ ≤ D*∑ r : Fin d,(matrixEntryMass M p (List.ofFn u) r*
          matrixEntryMass M r (List.ofFn v) q)^β :=
        matrixPoweredSum_le hd _
          (fun r => mul_nonneg (matrixEntryMass_nonneg M _ p r)
            (matrixEntryMass_nonneg M _ r q)) β hβ
      _ = _ := by
        apply congrArg (fun x : ℝ => D*x)
        apply Finset.sum_congr rfl
        intro r _
        exact Real.mul_rpow (matrixEntryMass_nonneg M _ p r)
          (matrixEntryMass_nonneg M _ r q)
  unfold matrixEntryPartition
  calc
    _ = ∑ u : Fin n → Fin b,∑ v : Fin m → Fin b,
        (matrixEntryMass M p (List.ofFn u++List.ofFn v) q)^β :=
      matrixBlockSum_split (fun w : List (Fin b) => (matrixEntryMass M p w q)^β) n m
    _ ≤ ∑ u : Fin n → Fin b,∑ v : Fin m → Fin b,D*∑ r,f u r*g v r :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hpair u v))
    _ = D*∑ u : Fin n → Fin b,∑ v : Fin m → Fin b,∑ r,f u r*g v r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    _ = D*∑ u : Fin n → Fin b,∑ r : Fin d,∑ v : Fin m → Fin b,f u r*g v r := by
      apply congrArg (fun x : ℝ => D*x)
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = D*∑ r : Fin d,∑ u : Fin n → Fin b,∑ v : Fin m → Fin b,f u r*g v r := by
      exact congrArg (fun x : ℝ => D*x) Finset.sum_comm
    _ = _ := by
      apply congrArg (fun x : ℝ => D*x)
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]

/-- The weighted sum of powered entries in a prescribed row. -/
def matrixWeightedEntryPartition {b d : ℕ} (M : WeightedEdges b d)
    (β : ℝ) (v : Fin d → ℝ) (n : ℕ) (p : Fin d) : ℝ :=
  ∑ q,matrixEntryPartition M β n p q*v q

private theorem matrixWeightedEntryPartition_zero {b d : ℕ} (M : WeightedEdges b d)
    (β : ℝ) (hβ : 0<β) (v : Fin d → ℝ) (p : Fin d) :
    matrixWeightedEntryPartition M β v 0 p=v p := by
  unfold matrixWeightedEntryPartition
  simp_rw [matrixEntryPartition_zero M β hβ]
  simp [ite_mul]

private theorem matrixWeightedEntryPartition_append_le {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d) (β : ℝ) (hβ : 0≤β) (v : Fin d → ℝ) (hv : ∀ q,0≤v q)
    (n m : ℕ) (p : Fin d) :
    matrixWeightedEntryPartition M β v (n+m) p≤
      (d : ℝ)^β*∑ r,matrixEntryPartition M β n p r*
        matrixWeightedEntryPartition M β v m r := by
  let D : ℝ := (d : ℝ)^β
  let f (r : Fin d) := matrixEntryPartition M β n p r
  let g (r q : Fin d) := matrixEntryPartition M β m r q
  calc
    _ ≤ ∑ q : Fin d,(D*∑ r,f r*g r q)*v q :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right
        (matrixEntryPartition_append_le M hd β hβ n m p q) (hv q))
    _ = ∑ q : Fin d,D*∑ r,f r*g r q*v q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [mul_assoc,Finset.sum_mul]
    _ = D*∑ q : Fin d,∑ r,f r*g r q*v q := by rw [Finset.mul_sum]
    _ = D*∑ r : Fin d,∑ q,f r*g r q*v q :=
      congrArg (fun x : ℝ => D*x) Finset.sum_comm
    _ = _ := by
      apply congrArg (fun x : ℝ => D*x)
      apply Finset.sum_congr rfl
      intro r _
      unfold matrixWeightedEntryPartition
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      exact mul_assoc _ _ _

private theorem matrixWordPartition_le_weighted {b d : ℕ}
    (M : WeightedEdges b d) (hM : M.Complete) (β : ℝ) (hβ : 0≤β)
    (v : Fin d → ℝ) (hv : ∀ q,1≤v q) (n : ℕ) :
    wordPartition (M.energy .matrixProduct) β n≤
      ((d : ℝ)^2)^β*∑ p,matrixWeightedEntryPartition M β v n p := by
  have hd := matrixComplete_states_pos M hM
  let D : ℝ := ((d : ℝ)^2)^β
  let f (w : Fin n → Fin b) (p q : Fin d) :=
    (matrixEntryMass M p (List.ofFn w) q)^β*v q
  have hword (w : Fin n → Fin b) :
      (2 : ℝ)^(β*M.energy .matrixProduct (List.ofFn w))≤D*∑ p,∑ q,f w p q := by
    obtain ⟨p,q,hpq⟩ := matrixMass_le_largeEntry M hd (List.ofFn w)
    have hmass := (matrixComponentMass_le_raw M hd (List.ofFn w)).trans hpq
    calc
      _ = (matrixComponentMass M (List.ofFn w))^β := by
        rw [matrixComponentMass_eq_fullEnergy M hM,← Real.rpow_mul (by norm_num : (0 : ℝ)≤2),
          mul_comm (M.energy .matrixProduct (List.ofFn w)) β]
      _ ≤ ((d : ℝ)^2*matrixEntryMass M p (List.ofFn w) q)^β :=
        Real.rpow_le_rpow (matrixComponentMass_nonneg M _) hmass hβ
      _ = D*(matrixEntryMass M p (List.ofFn w) q)^β :=
        Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _) (matrixEntryMass_nonneg M _ p q)
      _ ≤ D*f w p q := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
        calc
          _ = (matrixEntryMass M p (List.ofFn w) q)^β*1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hv q)
            (Real.rpow_nonneg (matrixEntryMass_nonneg M _ p q) _)
      _ ≤ D*∑ p,∑ q,f w p q := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
        have hf (i j : Fin d) : 0≤f w i j :=
          mul_nonneg (Real.rpow_nonneg (matrixEntryMass_nonneg M _ i j) _) (zero_le_one.trans (hv j))
        exact (Finset.single_le_sum (fun j _ => hf p j) (Finset.mem_univ q)).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hf i j))
            (Finset.mem_univ p))
  unfold wordPartition
  calc
    _ ≤ ∑ w : Fin n → Fin b,D*∑ p,∑ q,f w p q :=
      Finset.sum_le_sum (fun w _ => hword w)
    _ = D*∑ w : Fin n → Fin b,∑ p,∑ q,f w p q := by rw [Finset.mul_sum]
    _ = D*∑ p : Fin d,∑ w : Fin n → Fin b,∑ q,f w p q :=
      congrArg (fun x : ℝ => D*x) Finset.sum_comm
    _ = D*∑ p : Fin d,∑ q : Fin d,∑ w : Fin n → Fin b,f w p q := by
      apply congrArg (fun x : ℝ => D*x)
      exact Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = _ := by
      apply congrArg (fun x : ℝ => D*x)
      apply Finset.sum_congr rfl
      intro p _
      unfold matrixWeightedEntryPartition matrixEntryPartition
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_mul]

private theorem matrixBlockLog_mul {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    logBits (x*y)=logBits x+logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne',add_div]

private theorem matrixBlockLog_pow (x : ℝ) (n : ℕ) :
    logBits (x^n)=(n : ℝ)*logBits x := by
  unfold logBits
  rw [Real.log_pow,mul_div_assoc]

private theorem matrixBlockLog_two (x : ℝ) : logBits ((2 : ℝ)^x)=x := by
  unfold logBits
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']

/-- A weighted row bound at one positive block length gives an
upper bound on the asymptotic matrix pressure. The weights are
allowed to depend on that block length. -/
theorem matrixPressure_le_of_weightedBlock {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete) (β : ℝ) (hβ : 0<β)
    (m : ℕ) (hm : 0<m) (v : Fin d → ℝ) (hv : ∀ q,1≤v q)
    (T : ℝ) (hT : 0<T)
    (hrow : ∀ p,matrixWeightedEntryPartition M β v m p≤T*v p) :
    wordPressure (M.energy .matrixProduct) β≤logBits ((d : ℝ)^β*T)/(m : ℝ) := by
  have hd := matrixComplete_states_pos M hM
  have hvn (q : Fin d) : 0≤v q := zero_le_one.trans (hv q)
  have hdR : 0<(d : ℝ) := Nat.cast_pos.mpr hd
  let D : ℝ := (d : ℝ)^β
  have hD : 0<D := Real.rpow_pos_of_pos hdR _
  let U : ℝ := D*T
  have hU : 0<U := mul_pos hD hT
  have hiter (k : ℕ) (p : Fin d) :
      matrixWeightedEntryPartition M β v (k*m) p≤U^k*v p := by
    induction k with
    | zero => rw [Nat.zero_mul,pow_zero,one_mul,matrixWeightedEntryPartition_zero M β hβ]
    | succ k ih =>
      rw [Nat.succ_mul]
      calc
        _ ≤ D*∑ r,matrixEntryPartition M β (k*m) p r*
            matrixWeightedEntryPartition M β v m r :=
          matrixWeightedEntryPartition_append_le M hd β hβ.le v hvn (k*m) m p
        _ ≤ D*∑ r,matrixEntryPartition M β (k*m) p r*(T*v r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ =>
            mul_le_mul_of_nonneg_left (hrow r) (matrixEntryPartition_nonneg M β _ p r))) hD.le
        _ = U*matrixWeightedEntryPartition M β v (k*m) p := by
          change D*(∑ r : Fin d,matrixEntryPartition M β (k*m) p r*(T*v r)) =
            (D*T)*(∑ r : Fin d,matrixEntryPartition M β (k*m) p r*v r)
          calc
            _ = D*(∑ r : Fin d,T*(matrixEntryPartition M β (k*m) p r*v r)) := by
              apply congrArg (fun x : ℝ => D*x)
              apply Finset.sum_congr rfl
              intro r _
              ring
            _ = D*(T*(∑ r : Fin d,matrixEntryPartition M β (k*m) p r*v r)) :=
              congrArg (fun x : ℝ => D*x)
                (Finset.mul_sum (Finset.univ : Finset (Fin d))
                  (fun r => matrixEntryPartition M β (k*m) p r*v r) T).symm
            _ = _ := (mul_assoc D T _).symm
        _ ≤ U*(U^k*v p) := mul_le_mul_of_nonneg_left ih hU.le
        _ = _ := by rw [pow_succ']; ring
  let C : ℝ := ((d : ℝ)^2)^β*∑ p,v p
  have hC : 0<C := by
    apply mul_pos (Real.rpow_pos_of_pos (pow_pos hdR _) _)
    let p : Fin d := ⟨0,hd⟩
    exact (zero_lt_one.trans_le (hv p)).trans_le
      (Finset.single_le_sum (fun q _ => hvn q) (Finset.mem_univ p))
  have hpart (k : ℕ) : wordPartition (M.energy .matrixProduct) β (k*m)≤C*U^k := by
    calc
      _ ≤ ((d : ℝ)^2)^β*∑ p,matrixWeightedEntryPartition M β v (k*m) p :=
        matrixWordPartition_le_weighted M hM β hβ.le v hv (k*m)
      _ ≤ ((d : ℝ)^2)^β*∑ p,U^k*v p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => hiter k p))
          (Real.rpow_nonneg (pow_nonneg hdR.le _) _)
      _ = _ := by rw [← Finset.mul_sum]; unfold C; ring
  have hpositive (n : ℕ) : 0<wordPartition (M.energy .matrixProduct) β n := by
    let w : Fin n → Fin b := fun _ => ⟨0,by omega⟩
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2)
      (β*M.energy .matrixProduct (List.ofFn w))).trans_le
      (Finset.single_le_sum (fun z _ => Real.rpow_nonneg (by norm_num : (0 : ℝ)≤2)
        (β*M.energy .matrixProduct (List.ofFn z))) (Finset.mem_univ w))
  have hsub : Tendsto (fun k : ℕ => k*m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with k hk
    exact hk.trans (Nat.le_mul_of_pos_right k hm)
  have hp := ((energyPressure b hb (M.energy .matrixProduct) (matrixWordEnergy M hM)).1 β).comp hsub
  have hinv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hsub)
  have herr : Tendsto (fun k : ℕ => logBits C/((k*m : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using hinv.const_mul (logBits C)
  have hupp : Tendsto (fun k : ℕ => logBits U/(m : ℝ)+logBits C/((k*m : ℕ) : ℝ))
      atTop (𝓝 (logBits U/(m : ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=logBits U/(m : ℝ))).add herr
  apply le_of_tendsto_of_tendsto hp hupp
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hkR : 0<(k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkmR : 0<((k*m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm)
  have hl : logBits (wordPartition (M.energy .matrixProduct) β (k*m))≤
      logBits (C*U^k) :=
    div_le_div_of_nonneg_right (Real.log_le_log (hpositive (k*m)) (hpart k))
      (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  rw [matrixBlockLog_mul hC (pow_pos hU k),matrixBlockLog_pow] at hl
  calc
    pressureAtLength (M.energy .matrixProduct) β (k*m)≤
        (logBits C+(k : ℝ)*logBits U)/((k*m : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hl hkmR.le
    _ = _ := by
      rw [add_div,Nat.cast_mul,mul_div_mul_left _ _ hkR.ne',add_comm]

/-- Uniform exponential estimates on returning entries suffice for
the global pressure upper bound. Irreversible entries require no
uniform estimate: at a fixed block length they are suppressed by
weights increasing with the cardinality of the reachable state set. -/
theorem matrixPressure_le_of_returnBounds {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete) (β : ℝ) (hβ : 0<β)
    (P K : ℝ) (hK : 0<K)
    (hreturn : ∀ n : ℕ,0<n → ∀ p q : Fin d,matrixMassReaches M q p →
      matrixEntryPartition M β n p q≤K*(2 : ℝ)^((n : ℝ)*P)) :
    wordPressure (M.energy .matrixProduct) β≤P := by
  have hdR : 0<(d : ℝ) := Nat.cast_pos.mpr (matrixComplete_states_pos M hM)
  let D : ℝ := (d : ℝ)^β*(d : ℝ)*K
  have hD : 0<D := mul_pos (mul_pos (Real.rpow_pos_of_pos hdR _) hdR) hK
  have hpoint (n : ℕ) (hn : 0<n) :
      wordPressure (M.energy .matrixProduct) β≤P+logBits D/(n : ℝ) := by
    let B : ℝ := K*(2 : ℝ)^((n : ℝ)*P)
    have hB : 0<B := mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _)
    let S : ℝ := ∑ p : Fin d,∑ q : Fin d,matrixEntryPartition M β n p q
    have hS : 0≤S := Finset.sum_nonneg (fun p _ =>
      Finset.sum_nonneg (fun q _ => matrixEntryPartition_nonneg M β n p q))
    let C : ℝ := 1+S/B
    have hC : 1≤C := le_add_of_nonneg_right (div_nonneg hS hB.le)
    let v (p : Fin d) : ℝ := C^(matrixReachSet M p).card
    have hv (p : Fin d) : 1≤v p := one_le_pow₀ hC
    have hall (p q : Fin d) : matrixEntryPartition M β n p q≤C*B := by
      calc
        _ ≤ ∑ j : Fin d,matrixEntryPartition M β n p j :=
          Finset.single_le_sum (fun j _ => matrixEntryPartition_nonneg M β n p j) (Finset.mem_univ q)
        _ ≤ S := Finset.single_le_sum (fun i _ =>
          Finset.sum_nonneg (fun j _ => matrixEntryPartition_nonneg M β n i j)) (Finset.mem_univ p)
        _ ≤ B+S := le_add_of_nonneg_left hB.le
        _ = C*B := by unfold C; rw [add_mul,one_mul,div_mul_cancel₀ _ hB.ne']
    have hentry (p q : Fin d) : matrixEntryPartition M β n p q*v q≤B*v p := by
      by_cases h : matrixMassReaches M p q
      · by_cases hback : matrixMassReaches M q p
        · have hle : v q≤v p :=
            pow_le_pow_right₀ hC (Finset.card_le_card (matrixReachSet_subset M h))
          exact mul_le_mul (hreturn n hn p q hback) hle (zero_le_one.trans (hv q)) hB.le
        · have hle : C*v q≤v p := by
            calc
              _ = C^((matrixReachSet M q).card+1) := by rw [pow_succ']
              _ ≤ _ := pow_le_pow_right₀ hC (Nat.succ_le_of_lt (matrixReachSet_card_lt M h hback))
          calc
            _ ≤ (C*B)*v q := mul_le_mul_of_nonneg_right (hall p q) (zero_le_one.trans (hv q))
            _ = B*(C*v q) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hle hB.le
      · rw [matrixEntryPartition_eq_zero_of_not_reaches M β hβ n p q h,zero_mul]
        exact mul_nonneg hB.le (zero_le_one.trans (hv p))
    have hrow (p : Fin d) :
        matrixWeightedEntryPartition M β v n p≤((d : ℝ)*B)*v p := by
      calc
        _ ≤ ∑ _q : Fin d,B*v p := Finset.sum_le_sum (fun q _ => hentry p q)
        _ = _ := by simp [nsmul_eq_mul,mul_assoc]
    have H := matrixPressure_le_of_weightedBlock hb M hM β hβ n hn v hv
      ((d : ℝ)*B) (mul_pos hdR hB) hrow
    have he : (d : ℝ)^β*((d : ℝ)*B)=D*(2 : ℝ)^((n : ℝ)*P) := by
      unfold D B
      ring
    calc
      _ ≤ logBits ((d : ℝ)^β*((d : ℝ)*B))/(n : ℝ) := H
      _ = _ := by
        rw [he,matrixBlockLog_mul hD (Real.rpow_pos_of_pos (by norm_num) _),
          matrixBlockLog_two,add_div,mul_comm (n : ℝ) P,
          mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne',add_comm]
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have herr : Tendsto (fun n : ℕ => logBits D/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using hinv.const_mul (logBits D)
  have hupp : Tendsto (fun n : ℕ => P+logBits D/(n : ℝ)) atTop (𝓝 P) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=P)).add herr
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hupp
  exact (eventually_ge_atTop (1 : ℕ)).mono (fun n hn => hpoint n hn)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixMassReaches_refl
#print axioms Agafonov.Algthermo.matrixMassReaches_trans
#print axioms Agafonov.Algthermo.matrixEntryPartition_nonneg
#print axioms Agafonov.Algthermo.matrixEntryPartition_eq_zero_of_not_reaches
#print axioms Agafonov.Algthermo.matrixEntryPartition_append_le
#print axioms Agafonov.Algthermo.matrixPressure_le_of_weightedBlock
#print axioms Agafonov.Algthermo.matrixPressure_le_of_returnBounds
