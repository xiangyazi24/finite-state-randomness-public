import Agafonov.Algthermo.AutomatonEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Sum-product run energies

Absent transitions have multiplicative weight zero. Summing products
over runs agrees with the restricted exponential sum in the energy
definition. Factoring a word at its first letter gives the usual
matrix multiplication recursion and the concatenation inequality.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

/-- The nonnegative matrix entry associated with a labeled edge. -/
def matrixEdgeMass {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (a : Fin b) (q : Fin d) : ℝ :=
  (M.weight p a q).elim 0 (fun x => (2 : ℝ)^x)

theorem matrixEdgeMass_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (a : Fin b) (q : Fin d) :
    0 ≤ matrixEdgeMass M p a q := by
  cases h : M.weight p a q with
  | none => simp [matrixEdgeMass,h]
  | some x =>
      simp only [matrixEdgeMass,h]
      exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) x).le

/-- The product associated with a state tuple, with illegal tuples
automatically contributing zero. -/
def matrixTupleMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length+1) → Fin d) : ℝ :=
  ∏ i : Fin w.length, matrixEdgeMass M (q i.castSucc) (w.get i) (q i.succ)

theorem matrixTupleMass_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length+1) → Fin d) :
    0 ≤ matrixTupleMass M w q :=
  Finset.prod_nonneg (fun i _ =>
    matrixEdgeMass_nonneg M (q i.castSucc) (w.get i) (q i.succ))

private theorem matrixOptionMass_eq (o : Option ℝ) (h : o.isSome = true) :
    o.elim 0 (fun x => (2 : ℝ)^x) = (2 : ℝ)^(o.getD 0) := by
  cases o with
  | none => cases h
  | some x => rfl

/-- On a legal run the product is the exponential of its total
additive weight; on an illegal run at least one factor is zero. -/
theorem matrixTupleMass_eq {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length+1) → Fin d) :
    matrixTupleMass M w q =
      if M.Legal w q then
        (2 : ℝ)^(∑ i : Fin w.length,
          (M.weight (q i.castSucc) (w.get i) (q i.succ)).getD 0)
      else 0 := by
  classical
  by_cases h : M.Legal w q
  · rw [if_pos h,Real.rpow_sum_of_pos (by norm_num : (0 : ℝ)<2)]
    unfold matrixTupleMass
    apply Finset.prod_congr rfl
    intro i _
    exact matrixOptionMass_eq
      (M.weight (q i.castSucc) (w.get i) (q i.succ)) (h i)
  · rw [if_neg h]
    have hex : ∃ i : Fin w.length,
        M.weight (q i.castSucc) (w.get i) (q i.succ)=none := by
      by_cases hh : ∃ i : Fin w.length,
          M.weight (q i.castSucc) (w.get i) (q i.succ)=none
      · exact hh
      · exfalso
        apply h
        intro i
        cases he : M.weight (q i.castSucc) (w.get i) (q i.succ) with
        | none => exact (hh ⟨i,he⟩).elim
        | some _ => rfl
    obtain ⟨i,hi⟩ := hex
    unfold matrixTupleMass
    have hz : matrixEdgeMass M (q i.castSucc) (w.get i) (q i.succ) = 0 := by
      change (M.weight (q i.castSucc) (w.get i) (q i.succ)).elim 0
        (fun x => (2 : ℝ)^x) = 0
      rw [hi]
      rfl
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

/-- Sum of the multiplicative weights of all runs from a specified
initial state, with every terminal state accepted. -/
def matrixMassFrom {b d : ℕ} (M : WeightedEdges b d) :
    Fin d → List (Fin b) → ℝ
  | _,[] => 1
  | p,a::w => ∑ q : Fin d, matrixEdgeMass M p a q * matrixMassFrom M q w

/-- All initial states are accepted as well. -/
def matrixMass {b d : ℕ} (M : WeightedEdges b d) (w : List (Fin b)) : ℝ :=
  ∑ p : Fin d, matrixMassFrom M p w

private def splitStateTuple (d n : ℕ) :
    (Fin d × (Fin n → Fin d)) ≃ (Fin (n+1) → Fin d) where
  toFun z := Fin.cons z.1 z.2
  invFun q := (q 0,fun i => q i.succ)
  left_inv z := by simp
  right_inv q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem matrixTupleMass_cons {b d : ℕ} (M : WeightedEdges b d)
    (a : Fin b) (w : List (Fin b)) (p : Fin d)
    (q : Fin (w.length+1) → Fin d) :
    matrixTupleMass M (a::w) (Fin.cons p q) =
      matrixEdgeMass M p a (q 0) * matrixTupleMass M w q := by
  unfold matrixTupleMass
  exact Fin.prod_univ_succ _

/-- The recursive mass with specified starting state is precisely the
sum over all remaining entries of the state tuple. -/
theorem matrixMassFrom_eq_sum {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (w : List (Fin b)) :
    matrixMassFrom M p w =
      ∑ q : Fin w.length → Fin d, matrixTupleMass M w (Fin.cons p q) := by
  classical
  induction w generalizing p with
  | nil => simp [matrixMassFrom,matrixTupleMass]
  | cons a w ih =>
      rw [matrixMassFrom]
      change _ = ∑ q : Fin (w.length+1) → Fin d,
        matrixTupleMass M (a::w) (Fin.cons p q)
      rw [← (splitStateTuple d w.length).sum_comp
        (fun q => matrixTupleMass M (a::w) (Fin.cons p q)),
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      rw [ih q,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change _ = matrixTupleMass M (a::w) (Fin.cons p (Fin.cons q z))
      exact (matrixTupleMass_cons M a w p (Fin.cons q z)).symm

/-- The all-initial-state recursion equals the sum over all state tuples. -/
theorem matrixMass_eq_tupleSum {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    matrixMass M w = ∑ q : Fin (w.length+1) → Fin d, matrixTupleMass M w q := by
  classical
  unfold matrixMass
  simp_rw [matrixMassFrom_eq_sum]
  calc
    (∑ p : Fin d, ∑ q : Fin w.length → Fin d,
        matrixTupleMass M w (Fin.cons p q)) =
      ∑ z : Fin d × (Fin w.length → Fin d),
        matrixTupleMass M w (Fin.cons z.1 z.2) :=
      (Fintype.sum_prod_type' (fun p q => matrixTupleMass M w (Fin.cons p q))).symm
    _ = _ := (splitStateTuple d w.length).sum_comp (fun q => matrixTupleMass M w q)

theorem matrixMassFrom_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (w : List (Fin b)) :
    0 ≤ matrixMassFrom M p w := by
  rw [matrixMassFrom_eq_sum]
  exact Finset.sum_nonneg (fun _ _ => matrixTupleMass_nonneg M _ _)

theorem matrixMass_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : 0 ≤ matrixMass M w :=
  Finset.sum_nonneg (fun p _ => matrixMassFrom_nonneg M p w)

/-- Completeness supplies a positive summand at every length,
including length zero. -/
theorem matrixMass_pos {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) : 0 < matrixMass M w := by
  obtain ⟨q,hq⟩ := hM w
  rw [matrixMass_eq_tupleSum]
  have hp : 0 < matrixTupleMass M w q := by
    rw [matrixTupleMass_eq,if_pos hq]
    exact Real.rpow_pos_of_pos (by norm_num) _
  exact hp.trans_le (Finset.single_le_sum
    (fun p _ => matrixTupleMass_nonneg M w p) (Finset.mem_univ q))

/-- The pinned sum-product run size is the logarithm of the recursive
mass, without normalizing the empty word. -/
theorem matrixRunSize_eq_logMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    M.runSize .matrixProduct w (fun _ => True) = logBits (matrixMass M w) := by
  unfold WeightedEdges.runSize
  rw [matrixMass_eq_tupleSum]
  simp only [and_true,Finset.sum_filter,matrixTupleMass_eq]

/-- Summing over arbitrary intermediate states only enlarges the
mass of a concatenation. -/
theorem matrixMassFrom_append_le {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (u v : List (Fin b)) :
    matrixMassFrom M p (u++v) ≤ matrixMassFrom M p u * matrixMass M v := by
  induction u generalizing p with
  | nil =>
      simp only [List.nil_append,matrixMassFrom,one_mul]
      exact Finset.single_le_sum
        (fun q _ => matrixMassFrom_nonneg M q v) (Finset.mem_univ p)
  | cons a u ih =>
      simp only [List.cons_append,matrixMassFrom,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro q _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih q) (matrixEdgeMass_nonneg M p a q)

/-- Sum-product total mass is submultiplicative. -/
theorem matrixMass_append_le {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) :
    matrixMass M (u++v) ≤ matrixMass M u * matrixMass M v := by
  unfold matrixMass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun p _ => matrixMassFrom_append_le M p u v)

private theorem matrixLog_mono {a c : ℝ} (ha : 0<a) (h : a≤c) :
    logBits a≤logBits c :=
  div_le_div_of_nonneg_right (Real.log_le_log ha h)
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le

private theorem matrixLog_mul {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    logBits (a*c)=logBits a+logBits c := by
  unfold logBits
  rw [Real.log_mul ha.ne' hc.ne',add_div]

private theorem matrixLog_rpow (a : ℝ) : logBits ((2 : ℝ)^a)=a := by
  unfold logBits
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2),mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']

/-- The normalized energy is subadditive, including concatenation with
the empty word where the pinned normalization is essential. -/
theorem matrixEnergy_append_le {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (u v : List (Fin b)) :
    M.energy .matrixProduct (u++v) ≤
      M.energy .matrixProduct u+M.energy .matrixProduct v := by
  have hnil : M.energy .matrixProduct [] = 0 := rfl
  cases u with
  | nil => simp [hnil]
  | cons a u =>
      cases v with
      | nil => simp [hnil]
      | cons c v =>
          simp only [WeightedEdges.energy,List.cons_append,List.isEmpty_cons,Bool.false_eq_true,if_false,
            matrixRunSize_eq_logMass]
          exact (matrixLog_mono (matrixMass_pos M hM _) (matrixMass_append_le M (a::u) (c::v))).trans_eq
            (matrixLog_mul (matrixMass_pos M hM (a::u)) (matrixMass_pos M hM (c::v)))

/-- Every edge magnitude is bounded by one finite constant. -/
def matrixEdgeBound {b d : ℕ} (M : WeightedEdges b d) : ℝ :=
  ∑ p : Fin d, ∑ a : Fin b, ∑ q : Fin d, |(M.weight p a q).getD 0|

theorem matrixEdgeBound_nonneg {b d : ℕ} (M : WeightedEdges b d) :
    0 ≤ matrixEdgeBound M :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

theorem matrixWeight_abs_le {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (a : Fin b) (q : Fin d) :
    |(M.weight p a q).getD 0|≤matrixEdgeBound M := by
  calc
    _ ≤ ∑ j : Fin d, |(M.weight p a j).getD 0| :=
      Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ q)
    _ ≤ ∑ s : Fin b, ∑ j : Fin d, |(M.weight p s j).getD 0| :=
      Finset.single_le_sum
        (f := fun s : Fin b => ∑ j : Fin d, |(M.weight p s j).getD 0|)
        (fun s _ => Finset.sum_nonneg (fun j _ => abs_nonneg ((M.weight p s j).getD 0)))
        (Finset.mem_univ a)
    _ ≤ matrixEdgeBound M := by
      unfold matrixEdgeBound
      exact Finset.single_le_sum
        (f := fun i : Fin d => ∑ s : Fin b, ∑ j : Fin d, |(M.weight i s j).getD 0|)
        (fun i _ => Finset.sum_nonneg (fun s _ =>
          Finset.sum_nonneg (fun j _ => abs_nonneg ((M.weight i s j).getD 0))))
        (Finset.mem_univ p)

/-- Every additive run weight is bounded in absolute value by the
edge bound times its input length. -/
theorem matrixTupleWeight_abs_le {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length+1) → Fin d) :
    |∑ i : Fin w.length, (M.weight (q i.castSucc) (w.get i) (q i.succ)).getD 0| ≤
      matrixEdgeBound M*(w.length : ℝ) := by
  calc
    _ ≤ ∑ i : Fin w.length, |(M.weight (q i.castSucc) (w.get i) (q i.succ)).getD 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin w.length, matrixEdgeBound M :=
      Finset.sum_le_sum (fun i _ => matrixWeight_abs_le M
        (q i.castSucc) (w.get i) (q i.succ))
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- A complete machine has at least one state. -/
theorem matrixComplete_states_pos {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) : 0<d := by
  obtain ⟨q,_⟩ := hM []
  exact Nat.zero_lt_of_lt (q 0).isLt

/-- The all-run mass lies between the weight of a least-weight
possible legal run and the number of all tuples times the largest
possible weight. -/
theorem matrixMass_bounds {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) :
    (2 : ℝ)^(-matrixEdgeBound M*(w.length : ℝ)) ≤ matrixMass M w ∧
    matrixMass M w ≤ (d : ℝ)^(w.length+1) *
      (2 : ℝ)^(matrixEdgeBound M*(w.length : ℝ)) := by
  obtain ⟨q,hq⟩ := hM w
  rw [matrixMass_eq_tupleSum]
  constructor
  · calc
      _ ≤ matrixTupleMass M w q := by
        rw [matrixTupleMass_eq,if_pos hq]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h := (abs_le.mp (matrixTupleWeight_abs_le M w q)).1
        simpa only [neg_mul] using h
      _ ≤ _ := Finset.single_le_sum (fun p _ => matrixTupleMass_nonneg M w p)
        (Finset.mem_univ q)
  · calc
      _ ≤ ∑ _ : Fin (w.length+1) → Fin d,
          (2 : ℝ)^(matrixEdgeBound M*(w.length : ℝ)) := by
        apply Finset.sum_le_sum
        intro p _
        rw [matrixTupleMass_eq]
        split_ifs
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (abs_le.mp (matrixTupleWeight_abs_le M w p)).2
        · exact Real.rpow_nonneg (by norm_num) _
      _ = _ := by simp [nsmul_eq_mul]

/-- A normalized sum-product energy has a uniform linear growth bound.
The extra initial-state choice costs at most a second log d per
letter on nonempty words. -/
theorem matrixEnergy_linear {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) :
    ∃ C : ℝ, ∀ w, |M.energy .matrixProduct w|≤C*(w.length : ℝ) := by
  let K := matrixEdgeBound M
  let C := K+2*logBits d
  have hd : 0<d := matrixComplete_states_pos M hM
  have hdR : (0 : ℝ)<d := Nat.cast_pos.mpr hd
  have hlog : 0≤logBits d := by
    unfold logBits
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤d by omega)))
      (Real.log_pos (by norm_num)).le
  refine ⟨C,fun w => ?_⟩
  cases w with
  | nil => simp [WeightedEdges.energy]
  | cons a w =>
      let u := a::w
      have hlen : 1≤(u.length : ℝ) := by
        exact_mod_cast (show 1≤u.length by simp [u])
      have hpos := matrixMass_pos M hM u
      obtain ⟨hl,hu⟩ := matrixMass_bounds M hM u
      have hlow := matrixLog_mono (Real.rpow_pos_of_pos (by norm_num) _) hl
      rw [matrixLog_rpow] at hlow
      have hup := matrixLog_mono hpos hu
      rw [matrixLog_mul (pow_pos hdR _) (Real.rpow_pos_of_pos (by norm_num) _),
        matrixLog_rpow] at hup
      have hpow : logBits ((d : ℝ)^(u.length+1)) =
          ((u.length : ℝ)+1)*logBits d := by
        unfold logBits
        rw [Real.log_pow]
        push_cast
        ring
      rw [hpow] at hup
      change |M.energy .matrixProduct u|≤C*(u.length : ℝ)
      have hE : M.energy .matrixProduct u=logBits (matrixMass M u) := by
        change M.runSize .matrixProduct u (fun _ => True) = logBits (matrixMass M u)
        exact matrixRunSize_eq_logMass M u
      rw [hE,abs_le]
      constructor
      · calc
          _ ≤ -K*(u.length : ℝ) := by
            dsimp [C]
            rw [add_mul,neg_add,neg_mul]
            exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg
              (mul_nonneg (by norm_num : (0 : ℝ)≤2) hlog) (Nat.cast_nonneg u.length)))
          _ ≤ _ := hlow
      · calc
          _ ≤ ((u.length : ℝ)+1)*logBits d+K*(u.length : ℝ) := hup
          _ ≤ C*(u.length : ℝ) := by
            have h := mul_le_mul_of_nonneg_right
              (add_le_add (le_refl (u.length : ℝ)) hlen) hlog
            calc
              _ ≤ ((u.length : ℝ)+(u.length : ℝ))*logBits d+K*(u.length : ℝ) :=
                add_le_add h (le_refl (K*(u.length : ℝ)))
              _ = _ := by dsimp [C]; ring

/-- Complete weighted automata satisfy the frozen word-energy gate
for matrix-product aggregation. -/
theorem matrixWordEnergy {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) : IsWordEnergy (M.energy .matrixProduct) :=
  ⟨rfl,matrixEnergy_append_le M hM,matrixEnergy_linear M hM⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixEdgeMass_nonneg
#print axioms Agafonov.Algthermo.matrixTupleMass_nonneg
#print axioms Agafonov.Algthermo.matrixTupleMass_eq
#print axioms Agafonov.Algthermo.matrixMassFrom_eq_sum
#print axioms Agafonov.Algthermo.matrixMass_eq_tupleSum
#print axioms Agafonov.Algthermo.matrixMassFrom_nonneg
#print axioms Agafonov.Algthermo.matrixMass_nonneg
#print axioms Agafonov.Algthermo.matrixMass_pos
#print axioms Agafonov.Algthermo.matrixRunSize_eq_logMass
#print axioms Agafonov.Algthermo.matrixMassFrom_append_le
#print axioms Agafonov.Algthermo.matrixMass_append_le
#print axioms Agafonov.Algthermo.matrixEnergy_append_le
#print axioms Agafonov.Algthermo.matrixEdgeBound_nonneg
#print axioms Agafonov.Algthermo.matrixWeight_abs_le
#print axioms Agafonov.Algthermo.matrixTupleWeight_abs_le
#print axioms Agafonov.Algthermo.matrixComplete_states_pos
#print axioms Agafonov.Algthermo.matrixMass_bounds
#print axioms Agafonov.Algthermo.matrixEnergy_linear
#print axioms Agafonov.Algthermo.matrixWordEnergy
