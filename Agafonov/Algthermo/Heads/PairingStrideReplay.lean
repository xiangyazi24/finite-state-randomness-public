module
public import Agafonov.Algthermo.Heads.PairingRange
public import Agafonov.Algthermo.Heads.PairingExcursionEvents
public import Agafonov.Algthermo.Heads.PairingStripLaw
@[expose] public section

/-!
# Stride tests under the actual pairing flag law

The occupation estimate for the adaptive three-head separation
(§5) uses a deterministic starting pair rank, then tests after
each complete stride. The initial excursion word supplies an
arbitrary displacement and is integrated out at total weight one.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

private def stridedWordEquiv {A : Type*} (a m d : ℕ) :
    ((Fin a → A) × (Fin m → Fin d → A)) ≃ (Fin (a+m*d) → A) where
  toFun p := Fin.addCases p.1 (fun j =>
    p.2 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
  invFun w := (fun i => w (i.castAdd (m*d)),fun i j => w ((finProdFinEquiv (i,j)).natAdd a))
  left_inv := by
    rintro ⟨u,v⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp only [Fin.addCases_left]
    · funext i j
      simp only [Fin.addCases_right,Equiv.symm_apply_apply]
  right_inv w := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
      exact congrArg (fun j' : Fin (m*d) => w (j'.natAdd a))
        (finProdFinEquiv.apply_symm_apply j)

/-- Split an excursion vector into an initial segment and equal
strides, retaining the order inside each. -/
def pairingStrideSample (a m d : ℕ) (es : List PairingExcursion) :
    (Fin a → PairingExcursion) × (Fin m → Fin d → PairingExcursion) :=
  (fun i => es[i.val]?.getD (.equal 0),
    fun j i => es[a+j.val*d+i.val]?.getD (.equal 0))

private theorem pairingStrideSample_ofFn (a m d : ℕ)
    (p : (Fin a → PairingExcursion) × (Fin m → Fin d → PairingExcursion)) :
    pairingStrideSample a m d (List.ofFn (stridedWordEquiv a m d p)) = p := by
  have he : pairingStrideSample a m d (List.ofFn (stridedWordEquiv a m d p)) =
      (stridedWordEquiv a m d).symm (stridedWordEquiv a m d p) := by
    refine Prod.ext ?_ ?_
    · funext i
      change (List.ofFn (stridedWordEquiv a m d p))[i.val]?.getD (.equal 0) =
        stridedWordEquiv a m d p (i.castAdd (m*d))
      rw [List.getElem?_eq_getElem (by
        rw [List.length_ofFn]
        exact i.isLt.trans_le (Nat.le_add_right _ _)),
        Option.getD_some,List.getElem_ofFn]
      exact congrArg (stridedWordEquiv a m d p) (Fin.ext rfl)
    · funext j i
      let k : Fin (a+m*d) := (finProdFinEquiv (j,i)).natAdd a
      have hk : k.val = a+j.val*d+i.val := by simp [k,finProdFinEquiv,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]
      have hlt : a+j.val*d+i.val < a+m*d := hk ▸ k.isLt
      simp only [pairingStrideSample,stridedWordEquiv,Equiv.coe_fn_symm_mk]
      rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hlt),Option.getD_some,
        List.getElem_ofFn]
      exact congrArg (stridedWordEquiv a m d p) (Fin.ext hk.symm)
  exact he.trans ((stridedWordEquiv a m d).symm_apply_apply p)

private theorem paddedExcursionPrefix (es : List PairingExcursion) (n : ℕ) (hn : n ≤ es.length) :
    prefixList (fun i => es[i]?.getD (.equal 0)) n = es.take n := by
  apply List.ext_getElem (by rw [prefix_length,List.length_take,Nat.min_eq_left hn])
  intro i hi hj
  have hi' : i < n := by simpa only [prefix_length] using hi
  simp only [prefixList,List.getElem_ofFn,List.getElem?_eq_getElem (hi'.trans_le hn),
    Option.getD_some,List.getElem_take]

/-- The stride replay counts exactly the band hits at its successive
boundary ranks. The first counted rank is one full stride after the
starting rank. -/
theorem pairingStrideSample_count_eq (A B : ℕ → Fin 2) (a m d z w : ℕ) :
    let p := pairingStrideSample a m d (pairingExcursionPrefix A B (a+m*d))
    causalHitCount (pairingStrideHit (pairingStrideDisplacement p.1) z w) [] (List.ofFn p.2) =
      ((Finset.range m).filter (fun j =>
        let ℓ := Int.natAbs (4*pairingExcursionWalk A B (a+(j+1)*d)+1)
        z ≤ ℓ ∧ ℓ < z+4*w)).card := by
  intro p
  let es := pairingExcursionPrefix A B (a+m*d)
  let e (i : ℕ) := es[i]?.getD (.equal 0)
  let stride (j : ℕ) (i : Fin d) := e (a+j*d+i.val)
  let s := ∑ i ∈ Finset.range a, (e i).displacement
  have hW (l : ℕ) (hl : l ≤ m) :
      pairingExcursionWalk A B (a+l*d) = ∑ i ∈ Finset.range (a+l*d), (e i).displacement := by
    have hlen : a+l*d ≤ es.length := by
      rw [show es.length = a+m*d from pairingExcursionPrefix_length _ _ _]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right d hl) a
    have hpre := paddedExcursionPrefix es (a+l*d) hlen
    rw [pairingExcursionPrefix_take A B (Nat.add_le_add_left (Nat.mul_le_mul_right d hl) a)] at hpre
    unfold pairingExcursionWalk
    rw [← hpre]
    simp only [prefixList,List.map_ofFn,List.sum_ofFn,Finset.sum_range,e,Function.comp_apply]
  have hsum (l : ℕ) : s+(∑ j ∈ Finset.range l, pairingStrideDisplacement (stride j)) =
      ∑ i ∈ Finset.range (a+l*d), (e i).displacement := by
    induction l with
    | zero => simp [s]
    | succ l ih =>
      rw [Finset.sum_range_succ,← Nat.succ_eq_add_one,Nat.succ_mul,← Nat.add_assoc,
        Finset.sum_range_add,← add_assoc,ih]
      simp only [pairingStrideDisplacement,stride,Finset.sum_range,Nat.add_assoc]
  have hS : pairingStrideDisplacement p.1 = s := by
    simp only [pairingStrideDisplacement,p,pairingStrideSample,s,Finset.sum_range,e,es]
  change causalHitCount (pairingStrideHit (pairingStrideDisplacement p.1) z w) [] (prefixList stride m) = _
  rw [causalHitCount_prefix_sum,Finset.card_filter,hS]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j+1 ≤ m := Finset.mem_range.mp hj
  have H := (hsum (j+1)).trans (hW (j+1) hjm).symm
  rw [Finset.sum_range_succ,← add_assoc] at H
  have hmap : ((prefixList stride j).map pairingStrideDisplacement).sum =
      ∑ i ∈ Finset.range j, pairingStrideDisplacement (stride i) := by
    simp only [prefixList,List.map_ofFn,List.sum_ofFn,Finset.sum_range,Function.comp_apply]
  rw [pairingStrideHit,hmap,H]
  split <;> simp_all

/-- The weighted moment of a stride row gives a probability bound
for tests on the corresponding actual parsed flag excursions. -/
theorem pairingStrideSample_tail {I : Type*} [DecidableEq I] (A B : ℕ → I)
    (hA : Function.Injective A) (hB : Function.Injective B) (hab : ∀ i j, A i ≠ B j)
    (a m d z w : ℕ) (hw : 0 < w) (K : ℕ) :
    fairRootLaw I {x |
      let p := pairingStrideSample a m d (pairingExcursionPrefix (x ∘ A) (x ∘ B) (a+m*d))
      K ≤ causalHitCount (pairingStrideHit (pairingStrideDisplacement p.1) z w) [] (List.ofFn p.2)} ≤
      (1+((4*w : ℕ) : ℝ≥0∞)*pairingStrideAtomBound d)^m*((2 : ℝ≥0∞)⁻¹)^K := by
  let P (es : List PairingExcursion) :=
    let p := pairingStrideSample a m d es
    K ≤ causalHitCount (pairingStrideHit (pairingStrideDisplacement p.1) z w) [] (List.ofFn p.2)
  let C := (1+((4*w : ℕ) : ℝ≥0∞)*pairingStrideAtomBound d)^m*((2 : ℝ≥0∞)⁻¹)^K
  let R (u : Fin a → PairingExcursion) (v : Fin m → Fin d → PairingExcursion) :=
    if K ≤ causalHitCount (pairingStrideHit (pairingStrideDisplacement u) z w) [] (List.ofFn v)
    then ∏ i, pairingStrideWeight (v i) else 0
  have hs (p : (Fin a → PairingExcursion) × (Fin m → Fin d → PairingExcursion)) :
      (∏ i, pairingExcursionWeight (stridedWordEquiv a m d p i)) =
        pairingStrideWeight p.1*(∏ j, pairingStrideWeight (p.2 j)) := by
    rw [Fin.prod_univ_add]
    simp only [stridedWordEquiv,Equiv.coe_fn_mk,Fin.addCases_left,Fin.addCases_right,pairingStrideWeight]
    congr 1
    rw [← (finProdFinEquiv : Fin m × Fin d ≃ Fin (m*d)).prod_comp
      (fun j => pairingExcursionWeight (p.2 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))]
    simp only [Equiv.symm_apply_apply,Fintype.prod_prod_type]
  calc
    _ ≤ ∑' v : Fin (a+m*d) → PairingExcursion, if P (List.ofFn v) then ∏ i, pairingExcursionWeight (v i) else 0 := by
      refine (pairingExcursion_event_le A B hA hB hab (a+m*d) P).trans_eq ?_
      apply tsum_congr
      intro v
      by_cases hv : P (List.ofFn v) <;> simp [hv]
    _ = ∑' p : (Fin a → PairingExcursion) × (Fin m → Fin d → PairingExcursion),
        pairingStrideWeight p.1*R p.1 p.2 := by
      rw [← (stridedWordEquiv a m d).tsum_eq
        (fun v => if P (List.ofFn v) then ∏ i, pairingExcursionWeight (v i) else 0)]
      apply tsum_congr
      intro p
      simp only [P,pairingStrideSample_ofFn,R,hs,mul_ite,mul_zero]
    _ ≤ _ := by
      rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      calc
        _ ≤ ∑' u : Fin a → PairingExcursion, pairingStrideWeight u*C :=
          tsum_le_tsum (fun u => mul_le_mul_right
            (pairingStride_count_tail d z w hw (pairingStrideDisplacement u) m K) _)
        _ = _ := by
          have hweight : (∑' u : Fin a → PairingExcursion, pairingStrideWeight u) = 1 := by
            change (∑' u : Fin a → PairingExcursion, ∏ i, pairingExcursionWeight (u i)) = 1
            rw [finiteWordWeights_tsum,pairingExcursionWeight_tsum,one_pow]
          rw [ENNReal.tsum_mul_right,hweight,one_mul]

end
end Agafonov.Algthermo.Heads
