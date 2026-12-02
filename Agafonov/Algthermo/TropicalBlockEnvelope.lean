import Agafonov.Algthermo.TropicalReachability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Block pressure envelopes
A fixed length is sufficient for the upper pressure estimate.
A potential on reachability ranks pays for blocks leaving a component.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Products over consecutive blocks of a prescribed length. -/
def pressureBlockProduct {b : ℕ} (L : ℕ) (χ : List (Fin b) → ℝ) :
    ℕ → List (Fin b) → ℝ
  | 0, _ => 1
  | k+1, w => χ (w.take L)*pressureBlockProduct L χ k (w.drop L)

theorem pressureBlockProduct_nonneg {b : ℕ} (L : ℕ)
    (χ : List (Fin b) → ℝ) (hχ : ∀ w,0≤χ w) :
    ∀ k w, 0≤pressureBlockProduct L χ k w := by
  intro k
  induction k with
  | zero => intro w; exact zero_le_one
  | succ k ih =>
      intro w
      exact mul_nonneg (hχ _) (ih _)

private theorem blockPartition_concat {b : ℕ} (f : List (Fin b) → ℝ)
    (n m : ℕ) :
    connectingPartition f (n+m) =
      ∑ u : Fin n → Fin b,∑ v : Fin m → Fin b,f (List.ofFn u++List.ofFn v) := by
  unfold connectingPartition
  calc
    _ = ∑ z : (Fin n → Fin b) × (Fin m → Fin b),
        f (List.ofFn (Fin.append z.1 z.2)) :=
      (Fintype.sum_equiv (Fin.appendEquiv (α:=Fin b) n m)
        (fun z => f (List.ofFn (Fin.append z.1 z.2)))
        (fun w => f (List.ofFn w)) (by intro z; rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [List.ofFn_fin_append]

private theorem blockProduct_append {b : ℕ} (L : ℕ)
    (χ : List (Fin b) → ℝ) (k : ℕ)
    (u v : List (Fin b)) (hu : u.length=L) :
    pressureBlockProduct L χ (k+1) (u++v) =
      χ u*pressureBlockProduct L χ k v := by
  subst L
  simp [pressureBlockProduct]

/-- Independent summation of the blocks at an aligned cutoff. -/
theorem pressureBlockProduct_partition {b : ℕ} (L : ℕ)
    (χ : List (Fin b) → ℝ) (k : ℕ) :
    connectingPartition (pressureBlockProduct L χ k) (k*L) =
      (connectingPartition χ L)^k := by
  induction k with
  | zero =>
      rw [Nat.zero_mul,pow_zero]
      change (∑ _w : Fin 0 → Fin b,(1 : ℝ))=1
      simp
  | succ k ih =>
      rw [show (k+1)*L=L+k*L by rw [Nat.succ_mul,Nat.add_comm],blockPartition_concat]
      calc
        _ = ∑ u : Fin L → Fin b,∑ v : Fin (k*L) → Fin b,
            χ (List.ofFn u)*pressureBlockProduct L χ k (List.ofFn v) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          exact blockProduct_append L χ k _ _ List.length_ofFn
        _ = connectingPartition χ L*
            connectingPartition (pressureBlockProduct L χ k) (k*L) := by
          unfold connectingPartition
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
        _ = _ := by rw [ih,pow_succ,mul_comm]

namespace WeightedEdges

/-- The normalized exponential of a specified run. -/
def tropicalRunDiscount {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (w : List (Fin b)) (z : Fin (w.length+1) → Fin d) : ℝ :=
  (2 : ℝ)^(β*M.tropicalRunWeight w z-t*(w.length : ℝ))

/-- A discounted word mass, including the zero mass of an unsupported word. -/
def tropicalDiscount {b : ℕ} (ψ : List (Fin b) → ℝ) (β t : ℝ)
    (w : List (Fin b)) : ℝ :=
  (2 : ℝ)^(-t*(w.length : ℝ))* (ψ w)^β

theorem tropicalDiscount_nonneg {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (β t : ℝ) (w : List (Fin b)) :
    0≤tropicalDiscount ψ β t w :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hψ _) _)

private theorem runDiscount_factor {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (w : List (Fin b)) (z : Fin (w.length+1) → Fin d) :
    M.tropicalRunDiscount β t w z =
      (2 : ℝ)^(-t*(w.length : ℝ))*
        ((2 : ℝ)^(M.tropicalRunWeight w z))^β := by
  unfold tropicalRunDiscount
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ)≤2),
    ← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
  congr 1
  ring

theorem tropicalRunDiscount_le_mass {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (hβ : 0≤β) (w : List (Fin b))
    (z : Fin (w.length+1) → Fin d) (hz : M.Legal w z) :
    M.tropicalRunDiscount β t w z≤tropicalDiscount M.tropicalWordMass β t w := by
  rw [runDiscount_factor]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _)
      (M.tropicalRunMass_le_wordMass w z hz) hβ)
    (Real.rpow_nonneg (by norm_num) _)

def tropicalComponentDiscountSum {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (w : List (Fin b)) : ℝ :=
  ∑ i : ↥M.tropicalCyclicStates,
    tropicalDiscount (M.tropicalClassAutomaton i.val).tropicalWordMass β t w

theorem tropicalComponentDiscountSum_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (w : List (Fin b)) :
    0≤M.tropicalComponentDiscountSum β t w :=
  Finset.sum_nonneg (fun i _ => tropicalDiscount_nonneg _
    ((M.tropicalClassAutomaton i.val).tropicalWordMass_nonneg) β t w)

theorem tropicalRunDiscount_le_componentSum {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (hβ : 0≤β) (w : List (Fin b)) (hw : w≠[])
    (z : Fin (w.length+1) → Fin d) (hz : M.Legal w z)
    (he : M.tropicalReachRank (z 0)=M.tropicalReachRank (z (Fin.last w.length))) :
    M.tropicalRunDiscount β t w z≤M.tropicalComponentDiscountSum β t w := by
  obtain ⟨hp,hin⟩ := M.tropicalRun_cyclic_of_rank_eq w hw z hz he
  let i : ↥M.tropicalCyclicStates := ⟨z 0,hp⟩
  let N := M.tropicalClassAutomaton i.val
  obtain ⟨q,hq,_,hwt⟩ := M.tropicalClass_liftRun (z 0) w z hz hin
  have heq : M.tropicalRunDiscount β t w z=N.tropicalRunDiscount β t w q := by
    unfold tropicalRunDiscount
    rw [hwt]
  calc
    _ = _ := heq
    _ ≤ tropicalDiscount N.tropicalWordMass β t w :=
      N.tropicalRunDiscount_le_mass β t hβ w q hq
    _ ≤ M.tropicalComponentDiscountSum β t w := by
      unfold tropicalComponentDiscountSum
      exact Finset.single_le_sum
        (f := fun j : ↥M.tropicalCyclicStates =>
          tropicalDiscount (M.tropicalClassAutomaton j.val).tropicalWordMass β t w)
        (fun j _ => tropicalDiscount_nonneg _
          ((M.tropicalClassAutomaton j.val).tropicalWordMass_nonneg) β t w)
        (Finset.mem_univ i)

def tropicalPenalizedBlock {b d : ℕ} (M : WeightedEdges b d)
    (β t η : ℝ) (w : List (Fin b)) : ℝ :=
  M.tropicalComponentDiscountSum β t w+
    η*tropicalDiscount M.tropicalWordMass β t w

theorem tropicalPenalizedBlock_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (β t η : ℝ) (hη : 0≤η) (w : List (Fin b)) :
    0≤M.tropicalPenalizedBlock β t η w :=
  add_nonneg (M.tropicalComponentDiscountSum_nonneg β t w)
    (mul_nonneg hη (tropicalDiscount_nonneg _ M.tropicalWordMass_nonneg β t w))

/-- Internal blocks need no penalty. Every other block decreases the
reachability rank by at least one and pays for its extra term. -/
theorem tropicalRunDiscount_rankPotential {b d : ℕ} (M : WeightedEdges b d)
    (β t η : ℝ) (hβ : 0≤β) (hη : 0<η) (hη₁ : η≤1)
    (w : List (Fin b)) (hw : w≠[])
    (z : Fin (w.length+1) → Fin d) (hz : M.Legal w z) :
    M.tropicalRunDiscount β t w z*η^M.tropicalReachRank (z 0)≤
      M.tropicalPenalizedBlock β t η w*η^M.tropicalReachRank (z (Fin.last w.length)) := by
  let s := M.tropicalReachRank (z 0)
  let r := M.tropicalReachRank (z (Fin.last w.length))
  have hsr : r≤s := M.tropicalReachRank_le ⟨w,z,hz,rfl,rfl⟩
  change M.tropicalRunDiscount β t w z*η^s≤M.tropicalPenalizedBlock β t η w*η^r
  have hmass : 0≤tropicalDiscount M.tropicalWordMass β t w :=
    tropicalDiscount_nonneg _ M.tropicalWordMass_nonneg β t w
  by_cases he : s=r
  · have H := M.tropicalRunDiscount_le_componentSum β t hβ w hw z hz he
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (H.trans (le_add_of_nonneg_right (mul_nonneg hη.le hmass))) (pow_nonneg hη.le _)
  · have hpow : η^s≤η^r*η := by
      rw [← pow_succ]
      exact pow_right_anti₀ hη.le hη₁ (show r+1≤s by omega)
    calc
      _ ≤ tropicalDiscount M.tropicalWordMass β t w*(η^r*η) :=
        mul_le_mul (M.tropicalRunDiscount_le_mass β t hβ w z hz) hpow
          (pow_nonneg hη.le _) hmass
      _ = (η*tropicalDiscount M.tropicalWordMass β t w)*η^r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (M.tropicalComponentDiscountSum_nonneg β t w))
        (pow_nonneg hη.le _)

private theorem runCut_at_append {b d : ℕ} (M : WeightedEdges b d)
    (w u v : List (Fin b)) (h : w=u++v)
    (z : Fin (w.length+1) → Fin d) (hz : M.Legal w z) :
    ∃ (p : Fin (u.length+1) → Fin d) (q : Fin (v.length+1) → Fin d),
      M.Legal u p ∧ M.Legal v q ∧ p 0=z 0 ∧ p (Fin.last u.length)=q 0 ∧
      q (Fin.last v.length)=z (Fin.last w.length) ∧
      M.tropicalRunWeight w z=M.tropicalRunWeight u p+M.tropicalRunWeight v q := by
  subst w
  exact M.tropicalRun_cut u v z hz

/-- Telescoping the potential requires no enumeration of component
changes and is uniform over all runs on aligned words. -/
theorem tropicalRunDiscount_blockProduct {b d : ℕ} (M : WeightedEdges b d)
    (β t η : ℝ) (hβ : 0≤β) (hη : 0<η) (hη₁ : η≤1)
    (L : ℕ) (hL : 0<L) :
    ∀ (k : ℕ) (w : List (Fin b)) (z : Fin (w.length+1) → Fin d),
      w.length=k*L → M.Legal w z →
      M.tropicalRunDiscount β t w z*η^M.tropicalReachRank (z 0)≤
        pressureBlockProduct L (M.tropicalPenalizedBlock β t η) k w*
          η^M.tropicalReachRank (z (Fin.last w.length)) := by
  intro k
  induction k with
  | zero =>
      intro w z hw _
      have he : w=[] := List.length_eq_zero_iff.mp (by simpa only [Nat.zero_mul] using hw)
      subst w
      change M.tropicalRunDiscount β t [] z*η^M.tropicalReachRank (z 0)≤
        (1 : ℝ)*η^M.tropicalReachRank (z 0)
      simp [tropicalRunDiscount,tropicalRunWeight]
  | succ k ih =>
      intro w z hw hz
      let u := w.take L
      let v := w.drop L
      have hlen : w.length=L+k*L := by rw [hw,Nat.succ_mul,Nat.add_comm]
      have hu : u.length=L := by
        change (w.take L).length=L
        rw [List.length_take,min_eq_left (by omega)]
      have hv : v.length=k*L := by
        change (w.drop L).length=k*L
        rw [List.length_drop]
        omega
      have happ : w=u++v := (List.take_append_drop L w).symm
      obtain ⟨p,q,hp,hq,hstart,hmeet,hend,hweight⟩ :=
        runCut_at_append M w u v happ z hz
      have hprod : M.tropicalRunDiscount β t w z =
          M.tropicalRunDiscount β t u p*M.tropicalRunDiscount β t v q := by
        unfold tropicalRunDiscount
        rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2),hweight]
        have H : w.length=u.length+v.length := by rw [hu,hv,hlen]
        rw [H,Nat.cast_add]
        congr 1
        ring
      have hblock := M.tropicalRunDiscount_rankPotential β t η hβ hη hη₁
        u (fun H => by
          have H' : u.length=0 := congrArg List.length H
          omega) p hp
      have htail := ih v q hv hq
      have hχ := M.tropicalPenalizedBlock_nonneg β t η hη.le u
      rw [hprod,← hstart,← hend]
      calc
        _ = (M.tropicalRunDiscount β t u p*η^M.tropicalReachRank (p 0))*
            M.tropicalRunDiscount β t v q := by ring
        _ ≤ (M.tropicalPenalizedBlock β t η u*η^M.tropicalReachRank (p (Fin.last u.length)))*
            M.tropicalRunDiscount β t v q :=
          mul_le_mul_of_nonneg_right hblock (Real.rpow_nonneg (by norm_num) _)
        _ = M.tropicalPenalizedBlock β t η u*
            (M.tropicalRunDiscount β t v q*η^M.tropicalReachRank (q 0)) := by
          rw [hmeet]
          ring
        _ ≤ M.tropicalPenalizedBlock β t η u*
            (pressureBlockProduct L (M.tropicalPenalizedBlock β t η) k v*
              η^M.tropicalReachRank (q (Fin.last v.length))) :=
          mul_le_mul_of_nonneg_left htail hχ
        _ = _ := by
          change _ = (M.tropicalPenalizedBlock β t η u*
            pressureBlockProduct L (M.tropicalPenalizedBlock β t η) k v)*
              η^M.tropicalReachRank (q (Fin.last v.length))
          rw [mul_assoc]

/-- The common potential costs at most η to the power minus the
number of states, independent of the number of blocks. -/
theorem tropicalDiscountedPartition_le {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (β t η : ℝ) (hβ : 0≤β) (hη : 0<η) (hη₁ : η≤1)
    (L : ℕ) (hL : 0<L)
    (hZ : connectingPartition (M.tropicalPenalizedBlock β t η) L≤1)
    (k : ℕ) :
    η^d*((2 : ℝ)^(-t*((k*L : ℕ) : ℝ))*
      wordPartition (M.energy .tropical) β (k*L))≤1 := by
  let χ := M.tropicalPenalizedBlock β t η
  have hχ : ∀ w,0≤χ w := M.tropicalPenalizedBlock_nonneg β t η hη.le
  have hpoint (w : Fin (k*L) → Fin b) :
      η^d*((2 : ℝ)^(-t*((k*L : ℕ) : ℝ))*
        (2 : ℝ)^(β*M.energy .tropical (List.ofFn w)))≤
          pressureBlockProduct L χ k (List.ofFn w) := by
    let u := List.ofFn w
    obtain ⟨z,hz,he⟩ := M.exists_tropicalMaximizer hM u
    have hpot := M.tropicalRunDiscount_blockProduct β t η hβ hη hη₁ L hL
      k u z List.length_ofFn hz
    have heq : (2 : ℝ)^(-t*((k*L : ℕ) : ℝ))*
        (2 : ℝ)^(β*M.energy .tropical u)=M.tropicalRunDiscount β t u z := by
      unfold tropicalRunDiscount
      rw [he,← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
      rw [show u.length=k*L from List.length_ofFn]
      congr 1
      ring
    change η^d*((2 : ℝ)^(-t*((k*L : ℕ) : ℝ))*
      (2 : ℝ)^(β*M.energy .tropical u))≤pressureBlockProduct L χ k u
    rw [heq]
    calc
      _ ≤ η^M.tropicalReachRank (z 0)*M.tropicalRunDiscount β t u z :=
        mul_le_mul_of_nonneg_right
          (pow_right_anti₀ hη.le hη₁ (M.tropicalReachRank_le_card (z 0)))
          (Real.rpow_nonneg (by norm_num) _)
      _ = M.tropicalRunDiscount β t u z*η^M.tropicalReachRank (z 0) := mul_comm _ _
      _ ≤ pressureBlockProduct L χ k u*η^M.tropicalReachRank (z (Fin.last u.length)) := hpot
      _ ≤ pressureBlockProduct L χ k u*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hη.le hη₁)
          (pressureBlockProduct_nonneg L χ hχ k u)
      _ = _ := mul_one _
  calc
    _ = ∑ w : Fin (k*L) → Fin b,η^d*((2 : ℝ)^(-t*((k*L : ℕ) : ℝ))*
        (2 : ℝ)^(β*M.energy .tropical (List.ofFn w))) := by
      unfold wordPartition
      rw [Finset.mul_sum (Finset.univ : Finset (Fin (k*L) → Fin b))
        (fun w => (2 : ℝ)^(β*M.energy .tropical (List.ofFn w)))
        ((2 : ℝ)^(-t*((k*L : ℕ) : ℝ)))]
      rw [Finset.mul_sum]
    _ ≤ connectingPartition (pressureBlockProduct L χ k) (k*L) :=
      Finset.sum_le_sum (fun w _ => hpoint w)
    _ = (connectingPartition χ L)^k := pressureBlockProduct_partition L χ k
    _ ≤ 1 := pow_le_one₀ (connectingPartition_nonneg χ hχ L) hZ

end WeightedEdges
end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.pressureBlockProduct_nonneg
#print axioms Agafonov.Algthermo.pressureBlockProduct_partition
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalDiscount_nonneg
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRunDiscount_le_mass
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalComponentDiscountSum_nonneg
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRunDiscount_le_componentSum
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalPenalizedBlock_nonneg
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRunDiscount_rankPotential
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRunDiscount_blockProduct
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalDiscountedPartition_le
