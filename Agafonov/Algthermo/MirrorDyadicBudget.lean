
import Agafonov.Algthermo.MirrorMacroWeights
import Mathlib.Algebra.Order.Ring.Pow

namespace Agafonov.Algthermo.Storage
open scoped BigOperators Classical

noncomputable section

theorem macroPositionWeight_full_ge {k : ℕ} (hk : 0<k) (ε : ℚ)
    (hp : 0≤ε) (he : ε≤1/2) (v : MirrorMacroBlock k) (a : MirrorMacroSymbol k) :
    ε * (1/2 : ℚ)^(k-1) ≤ ∏ i : Fin k, macroPositionWeight ε v a i := by
  classical
  let W := macroPositionWeight ε v a
  by_cases h : ∃ j : Fin k, W j < 1/2
  · obtain ⟨j,hj⟩ := h
    let S := (Finset.univ : Finset (Fin k))
    have hjS : j ∈ S := Finset.mem_univ j
    have hg (i) (hi : i ∈ S.erase j) : (1/2 : ℚ) ≤ W i := by
      apply le_of_not_gt
      intro hi'
      exact (Finset.mem_erase.mp hi).1 (macroPositionWeight_low_unique ε he v a hi' hj)
    have hcard : (S.erase j).card = k-1 := by simp [S]
    have hprod : (1/2 : ℚ)^(k-1) ≤ ∏ i ∈ S.erase j, W i := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by norm_num) hg
    change _ ≤ ∏ i ∈ S, W i
    rw [← Finset.mul_prod_erase S W hjS]
    exact mul_le_mul (macroPositionWeight_ge_eps ε he v a j) hprod
      (by positivity) (hp.trans (macroPositionWeight_ge_eps ε he v a j))
  · have hg (i : Fin k) : (1/2 : ℚ) ≤ W i := le_of_not_gt (fun hi => h ⟨i,hi⟩)
    have ht : (1/2 : ℚ)^k ≤ ∏ i : Fin k, W i := by
      calc
        (1/2 : ℚ)^k = ∏ _ : Fin k, (1/2 : ℚ) := by simp
        _ ≤ ∏ i : Fin k, W i := Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => hg i)
    have hh : k-1+1=k := by omega
    calc
      ε*(1/2 : ℚ)^(k-1) ≤ (1/2 : ℚ)*(1/2 : ℚ)^(k-1) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = (1/2 : ℚ)^k := by rw [mul_comm, ← pow_succ, hh]
      _ ≤ _ := ht

/-- At this dyadic wager a complete matching macro costs at most one bit. -/
theorem dyadic_pop_budget (t : ℕ) :
    (1/2 : ℚ) ≤ (1-(1/2 : ℚ)^(t+1))^(2^t : ℕ) := by
  let e : ℚ := (1/2)^(t+1)
  have he : 0≤e := by dsimp [e]; positivity
  have htwo : (2 : ℚ)^t * e = 1/2 := by
    dsimp [e]
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have he' : e≤1/2 := by
    dsimp [e]
    simpa only [pow_one] using pow_le_pow_of_le_one (a:=(1/2 : ℚ)) (by norm_num) (by norm_num) (show 1≤t+1 by omega)
  have H := one_add_mul_le_pow (R:=ℚ) (a:= -e) (by linarith) (2^t)
  push_cast at H
  have hright : 1+(2:ℚ)^t * -e = 1/2 := by linarith
  rw [hright] at H
  simpa only [sub_eq_add_neg,e] using H

/-- Product model on complete macros; the literal snapshot bridge is a
separate theorem, so this definition makes no claim about arbitrary words. -/
def mirrorMacroListProduct {k : ℕ} (ε : ℚ)
    (l : List (MirrorMacroBlock k)) (s : List (MirrorMacroBlock k)) : ℚ :=
  match l with
  | [] => 1
  | v::vs => (∏ i, macroPositionWeight ε v s.head? i) *
      mirrorMacroListProduct ε vs (mirrorMacroStep macroWordReverse v s).1

private theorem mirrorMacroListProduct_append {k : ℕ} (ε : ℚ)
    (l u s : List (MirrorMacroBlock k)) (p : ℕ) :
    mirrorMacroListProduct ε (l++u) s =
      mirrorMacroListProduct ε l s *
        mirrorMacroListProduct ε u (l.foldl (mirrorMacroRead macroWordReverse) (s,p)).1 := by
  induction l generalizing s p with
  | nil => simp [mirrorMacroListProduct]
  | cons v vs ih =>
    simp only [List.cons_append,List.foldl_cons,mirrorMacroListProduct]
    rw [mul_assoc]
    congr 1
    simpa [mirrorMacroRead] using ih (mirrorMacroStep macroWordReverse v s).1
      (p+(mirrorMacroStep macroWordReverse v s).2.toNat)


private theorem macroDyadicFactor_pop (t : ℕ) (v : MirrorMacroBlock (2^t))
    (s : List (MirrorMacroBlock (2^t)))
    (hs : (mirrorMacroStep macroWordReverse v s).2 = true) :
    (1/2 : ℚ) ≤ ∏ i, macroPositionWeight ((1/2 : ℚ)^(t+1)) v s.head? i := by
  have h : s.head? = some (macroWordReverse v) := by
    by_contra h
    simp [mirrorMacroStep,h] at hs
  rw [h]
  have H := macroPositionWeight_match_prod ((1/2 : ℚ)^(t+1)) (macroWordReverse v)
  rw [macroWordReverse_involutive (2^t) v] at H
  rw [H]
  exact dyadic_pop_budget t

private theorem macroDyadicFactor_push_budget (t : ℕ) (v : MirrorMacroBlock (2^t))
    (s : List (MirrorMacroBlock (2^t))) :
    (1/2 : ℚ)^(2^t+t) ≤ ∏ i, macroPositionWeight ((1/2 : ℚ)^(t+1)) v s.head? i := by
  have hk : 0<(2^t : ℕ) := by positivity
  let e : ℚ := (1/2)^(t+1)
  have he : 0≤e := by dsimp [e]; positivity
  have hle : e≤1/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (a:=(1/2 : ℚ)) (by norm_num) (by norm_num) (show 1≤t+1 by omega)
  have H := macroPositionWeight_full_ge hk e he hle v s.head?
  have hcost : t+1+((2^t : ℕ)-1)=2^t+t := by omega
  simpa only [e,← pow_add,hcost] using H

/-- The integer budget on an abstract reflected stage. For actual word mass,
use the literal snapshot factors to identify each complete macro's part of
the product. No logarithmic estimate of a wager enters this bound. -/
theorem mirrorMacroListProduct_reflected_dyadic (t : ℕ)
    (l s : List (MirrorMacroBlock (2^t))) (hs : reducedMirrorStack macroWordReverse s) :
    (1/2 : ℚ)^(((2^t : ℕ)+t+1)*l.length) ≤
    mirrorMacroListProduct ((1/2 : ℚ)^(t+1))
      (l++reflectedMacros macroWordReverse l) s := by
  let e : ℚ := (1/2)^(t+1)
  let d : ℕ := 2^t+t
  let b : ℚ := 1/2
  induction l generalizing s with
  | nil => simp [reflectedMacros,mirrorMacroListProduct]
  | cons a l ih =>
    let z := mirrorMacroStep macroWordReverse a s
    let inner := l++reflectedMacros macroWordReverse l
    let v := macroWordReverse a
    have hz : reducedMirrorStack macroWordReverse z.1 :=
      mirrorMacroStep_reduced macroWordReverse a s hs
    have hword : (a::l)++reflectedMacros macroWordReverse (a::l) = a::(inner++[v]) := by
      rw [reflectedMacros_cons]
      simp only [List.cons_append,List.append_assoc,inner,v]
    have hmirror : (inner.foldl (mirrorMacroRead macroWordReverse) (z.1,0)).1=z.1 :=
      congrArg Prod.fst (fixedLengthMacroFold_reflection (2^t) l z.1 0 hz)
    have hi : mirrorMacroStep macroWordReverse v z.1 = (s,!z.2) :=
      mirrorMacroStep_inverse macroWordReverse (macroWordReverse_involutive (2^t)) a s hs
    let F : ℚ := ∏ i, macroPositionWeight e a s.head? i
    let G : ℚ := ∏ i, macroPositionWeight e v z.1.head? i
    have hpair : b^(d+1) ≤ F*G := by
      rw [pow_succ]
      cases hcase : z.2 with
      | false =>
        have hG : (mirrorMacroStep macroWordReverse v z.1).2=true := by
          rw [hi,hcase]
          rfl
        exact mul_le_mul (macroDyadicFactor_push_budget t a s)
          (macroDyadicFactor_pop t v z.1 hG) (by positivity)
          ((pow_nonneg (by norm_num) _).trans (macroDyadicFactor_push_budget t a s))
      | true =>
        have hF : b≤F := macroDyadicFactor_pop t a s hcase
        rw [mul_comm (b^d) b]
        exact mul_le_mul hF (macroDyadicFactor_push_budget t v z.1)
          (by positivity) ((by norm_num : (0:ℚ)≤b).trans hF)
    rw [hword]
    change b^((d+1)*(l.length+1)) ≤ F*mirrorMacroListProduct e (inner++[v]) z.1
    rw [mirrorMacroListProduct_append e inner [v] z.1 0,hmirror]
    change b^((d+1)*(l.length+1)) ≤ F*(mirrorMacroListProduct e inner z.1*(G*1))
    rw [mul_one, Nat.mul_succ, pow_add]
    have hinner : b^((d+1)*l.length) ≤ mirrorMacroListProduct e inner z.1 := ih z.1 hz
    calc
      _ ≤ mirrorMacroListProduct e inner z.1 * (F*G) :=
        mul_le_mul hinner hpair (by positivity) ((pow_nonneg (by norm_num) _).trans hinner)
      _ = _ := by ring

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.macroPositionWeight_full_ge
#print axioms Agafonov.Algthermo.Storage.dyadic_pop_budget
#print axioms Agafonov.Algthermo.Storage.mirrorMacroListProduct_reflected_dyadic

