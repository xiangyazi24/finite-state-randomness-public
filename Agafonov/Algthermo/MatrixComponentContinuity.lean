import Agafonov.Algthermo.MatrixComponentGibbs
import Mathlib.Topology.MetricSpace.Basic

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem component_log_mono {x y : ℝ} (hx : 0<x) (h : x≤y) :
    logBits x≤logBits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h)
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le

private theorem component_log_mul {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    logBits (x*y)=logBits x+logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne',add_div]

private theorem component_log_two (r : ℝ) : logBits ((2 : ℝ)^r)=r := by
  unfold logBits
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']

private theorem component_exp_log (x : ℝ) (hx : 0<x) :
    (2 : ℝ)^logBits x=x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  unfold logBits
  rw [mul_comm,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne',
    Real.exp_log hx]

/-- Positivity of the raw matrix mass supplies a legal run even
in an incomplete weighted automaton. -/
theorem matrixMass_pos_legal {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (h : 0<matrixMass M w) :
    ∃ q : Fin (w.length+1) → Fin d,M.Legal w q := by
  by_cases he : ∃ q : Fin (w.length+1) → Fin d,M.Legal w q
  · exact he
  · exfalso
    have hz : matrixMass M w=0 := by
      rw [matrixMass_eq_tupleSum]
      apply Finset.sum_eq_zero
      intro q _
      rw [matrixTupleMass_eq,if_neg (fun hq => he ⟨q,hq⟩)]
    exact h.ne' hz

/-- The logarithmic growth bound on supported words of a component
does not require every word to be supported. -/
theorem matrixComponentMass_logBound {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d) :
    ∃ C : ℝ,0≤C ∧ ∀ w : List (Fin b),0<matrixComponentMass M w →
      |logBits (matrixComponentMass M w)| ≤ C*(w.length : ℝ) := by
  let K := matrixEdgeBound M
  let C := K+2*logBits d
  have hdR : (0 : ℝ)<d := Nat.cast_pos.mpr hd
  have hlog : 0≤logBits d := by
    unfold logBits
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤d by omega)))
      (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have hC : 0≤C := add_nonneg (matrixEdgeBound_nonneg M)
    (mul_nonneg (by norm_num) hlog)
  refine ⟨C,hC,?_⟩
  intro w hp
  by_cases hw : w=[]
  · subst w
    rw [matrixComponentMass_nil]
    simp [logBits]
  · rw [matrixComponentMass_of_ne_nil M w hw] at hp ⊢
    obtain ⟨q,hq⟩ := matrixMass_pos_legal M w hp
    have hl : (2 : ℝ)^(-K*(w.length : ℝ))≤matrixMass M w := by
      rw [matrixMass_eq_tupleSum]
      calc
        _ ≤ matrixTupleMass M w q := by
          rw [matrixTupleMass_eq,if_pos hq]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          change -matrixEdgeBound M*(w.length : ℝ)≤_
          simpa only [neg_mul] using (abs_le.mp (matrixTupleWeight_abs_le M w q)).1
        _ ≤ _ := Finset.single_le_sum
          (fun r _ => matrixTupleMass_nonneg M w r) (Finset.mem_univ q)
    have hu : matrixMass M w≤(d : ℝ)^(w.length+1)*(2 : ℝ)^(K*(w.length : ℝ)) := by
      rw [matrixMass_eq_tupleSum]
      calc
        _ ≤ ∑ _r : Fin (w.length+1) → Fin d,(2 : ℝ)^(K*(w.length : ℝ)) := by
          apply Finset.sum_le_sum
          intro r _
          rw [matrixTupleMass_eq]
          split_ifs
          · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (abs_le.mp (matrixTupleWeight_abs_le M w r)).2
          · exact Real.rpow_nonneg (by norm_num) _
        _ = _ := by simp [nsmul_eq_mul]
    have hlo := component_log_mono (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _) hl
    rw [component_log_two] at hlo
    have hup := component_log_mono hp hu
    rw [component_log_mul (pow_pos hdR _) (Real.rpow_pos_of_pos (by norm_num) _),
      component_log_two] at hup
    have hpow : logBits ((d : ℝ)^(w.length+1))=((w.length : ℝ)+1)*logBits d := by
      unfold logBits
      rw [Real.log_pow]
      push_cast
      ring
    rw [hpow] at hup
    have hlen : 1≤(w.length : ℝ) := by
      exact_mod_cast (show 1≤w.length from Nat.succ_le_of_lt (List.length_pos_iff.mpr hw))
    apply abs_le.mpr
    constructor
    · have hKC : K ≤ C :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog)
      have H : -(C * (w.length : ℝ)) ≤ -(K * (w.length : ℝ)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hKC (Nat.cast_nonneg w.length))
      exact H.trans (by simpa only [neg_mul] using hlo)
    · calc
        _ ≤ ((w.length : ℝ)+1)*logBits d+K*(w.length : ℝ) := hup
        _ ≤ ((w.length : ℝ)+(w.length : ℝ))*logBits d+K*(w.length : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (add_le_add (le_refl (w.length : ℝ)) hlen) hlog)
            (le_refl (K*(w.length : ℝ)))
        _ = _ := by dsimp [C]; ring

/-- A uniform logarithmic word bound gives a Lipschitz pressure
bound on the positive ray, without taking logarithms of zero
word masses. -/
theorem matrixComponentPressure_lipschitz {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d,∃ w : List (Fin b),0<matrixEntryMass M p w q)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q) :
    ∃ C : ℝ,0≤C ∧ ∀ s t : ℝ,0<s → 0<t →
      |matrixComponentPressure M s-matrixComponentPressure M t| ≤ C * |s-t| := by
  obtain ⟨C,hC,hbound⟩ := matrixComponentMass_logBound M hd
  let ψ := matrixComponentMass M
  let Z (s : ℝ) (n : ℕ) := connectingPartition (fun w => (ψ w)^s) n
  have hZ (s : ℝ) (n : ℕ) : 0<Z s n := by
    apply connectingPartition_pos (fun w => (ψ w)^s)
      (fun w => Real.rpow_nonneg (matrixComponentMass_nonneg M w) _) n
    obtain ⟨w,hw,hpos⟩ := matrixComponentMass_pos_at_length M hd hout n
    exact ⟨w,hw,Real.rpow_pos_of_pos hpos _⟩
  have hdir (s t : ℝ) (hs : 0<s) (ht : 0<t) :
      matrixComponentPressure M s≤matrixComponentPressure M t+C * |s-t| := by
    have hls := (matrixComponentPressure_gibbs M hd hconn hout s hs).1
    have hlt := (matrixComponentPressure_gibbs M hd hconn hout t ht).1
    apply le_of_tendsto_of_tendsto hls (hlt.add tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : 0<(n : ℝ) := Nat.cast_pos.mpr (by omega)
    let D := C * |s-t|
    have hterm (w : Fin n → Fin b) :
        (ψ (List.ofFn w))^s≤(2 : ℝ)^((n : ℝ)*D)*(ψ (List.ofFn w))^t := by
      let x := ψ (List.ofFn w)
      have hx : 0≤x := matrixComponentMass_nonneg M _
      change x^s≤(2 : ℝ)^((n : ℝ)*D)*x^t
      by_cases hz : x=0
      · rw [hz,Real.zero_rpow hs.ne',Real.zero_rpow ht.ne',mul_zero]
      · have hp : 0<x := lt_of_le_of_ne hx (fun he => hz (Eq.symm he))
        have hlog : |logBits x| ≤ C*(n : ℝ) := by
          simpa only [List.length_ofFn] using hbound (List.ofFn w) hp
        have hdiff : (s-t)*logBits x≤(n : ℝ)*D := by
          calc
            _ ≤ |(s-t)*logBits x| := le_abs_self _
            _ = |s-t| * |logBits x| := abs_mul _ _
            _ ≤ |s-t| * (C*(n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
            _ = _ := by dsimp [D]; ring
        have he (a : ℝ) : x^a=(2 : ℝ)^(a*logBits x) := by
          rw [mul_comm a,Real.rpow_mul (by norm_num : (0 : ℝ)≤2),component_exp_log x hp]
        calc
          _ = (2 : ℝ)^(s*logBits x) := he s
          _ ≤ (2 : ℝ)^((n : ℝ)*D+t*logBits x) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            calc
              _ = (s-t)*logBits x+t*logBits x := by ring
              _ ≤ _ := add_le_add hdiff (le_refl (t*logBits x))
          _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ)<2),← he t]
    have hpart : Z s n≤(2 : ℝ)^((n : ℝ)*D)*Z t n := by
      change (∑ w : Fin n → Fin b,(ψ (List.ofFn w))^s)≤
        (2 : ℝ)^((n : ℝ)*D)*∑ w : Fin n → Fin b,(ψ (List.ofFn w))^t
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun w _ => hterm w)
    have H := component_log_mono (hZ s n) hpart
    rw [component_log_mul
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * D)) (hZ t n),
      component_log_two] at H
    change logBits (Z s n)/(n : ℝ)≤logBits (Z t n)/(n : ℝ)+D
    apply (div_le_iff₀ hnR).mpr
    calc
      _ ≤ (n : ℝ)*D+logBits (Z t n) := H
      _ = _ := by
        rw [add_mul, div_mul_cancel₀ _ hnR.ne']
        ring
  refine ⟨C,hC,?_⟩
  intro s t hs ht
  have hst := hdir s t hs ht
  have hts := hdir t s ht hs
  rw [abs_sub_comm t s] at hts
  have hupper : matrixComponentPressure M s-matrixComponentPressure M t≤C * |s-t| := by
    calc
      _ ≤ matrixComponentPressure M t+C * |s-t| - matrixComponentPressure M t :=
        sub_le_sub_right hst _
      _ = _ := by ring
  have hlower : matrixComponentPressure M t-matrixComponentPressure M s≤C * |s-t| := by
    calc
      _ ≤ matrixComponentPressure M s+C * |s-t| - matrixComponentPressure M s :=
        sub_le_sub_right hts _
      _ = _ := by ring
  apply abs_le.mpr
  refine ⟨?_,hupper⟩
  calc
    _ ≤ -(matrixComponentPressure M t-matrixComponentPressure M s) := neg_le_neg hlower
    _ = _ := by ring

/-- Positive component pressure is continuous at every strictly
positive inverse temperature. -/
theorem matrixComponentPressure_continuousAt {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d,∃ w : List (Fin b),0<matrixEntryMass M p w q)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q)
    (c : ℝ) (hc : 0<c) :
    ContinuousAt (matrixComponentPressure M) c := by
  obtain ⟨C,hC,hLip⟩ := matrixComponentPressure_lipschitz M hd hconn hout
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hCpos : 0<C+1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let δ := min (c/2) (ε/(C+1))
  refine ⟨δ,lt_min_iff.mpr ⟨half_pos hc,div_pos hε hCpos⟩,?_⟩
  intro t ht
  rw [Real.dist_eq] at ht ⊢
  have htnear : |t-c| < c/2 := ht.trans_le (min_le_left _ _)
  have htpos : 0<t := (half_pos hc).trans (calc
    c/2=c+ -(c/2) := by ring
    _ < c+(t-c) := add_lt_add_of_le_of_lt (le_refl c) (abs_lt.mp htnear).1
    _ = t := by ring)
  calc
    _ ≤ C * |t-c| := hLip t c htpos hc
    _ ≤ (C+1) * |t-c| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ < (C+1)*(ε/(C+1)) :=
      mul_lt_mul_of_pos_left (ht.trans_le (min_le_right _ _)) hCpos
    _ = _ := by rw [mul_comm,div_mul_cancel₀ _ hCpos.ne']

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixMass_pos_legal
#print axioms Agafonov.Algthermo.matrixComponentMass_logBound
#print axioms Agafonov.Algthermo.matrixComponentPressure_lipschitz
#print axioms Agafonov.Algthermo.matrixComponentPressure_continuousAt
