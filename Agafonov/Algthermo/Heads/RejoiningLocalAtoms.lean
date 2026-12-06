module
public import Agafonov.Algthermo.Heads.RejoiningAtomMeasure
public import Agafonov.Algthermo.Heads.RejoiningActiveCounts
public import Agafonov.Algthermo.Heads.MixedCountAtoms
@[expose] public section

/-!
# Uniform local atoms of the erased-chain displacement

In the restricted blind separator (§2.3), equal-length rejoining
words give a nonzero common branch increment. After revealing the
original words, independent branch signs remain on the active blocks.
The terminal contribution can be any function of the final state.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

private def extendBlockVector {W : Type*} {n : ℕ} (a : Fin n → W) (w : W) (i : ℕ) : W :=
  if hi : i < n then a ⟨i,hi⟩ else w

private theorem activeSignSum_eq_count (S : Finset ℕ) (z : ℕ → Fin 2) :
    (∑ i ∈ S, ((z i).val : ℤ)) =
      (finiteOneCount (fun j : Fin S.card => z (S.orderEmbOfFin rfl j)) : ℤ) := by
  calc
    _ = ∑ i : S, ((z i.val).val : ℤ) := by rw [← Finset.sum_attach S]; rfl
    _ = ∑ j : Fin S.card, ((z (S.orderEmbOfFin rfl j)).val : ℤ) :=
      ((S.orderIsoOfFin rfl).toEquiv.sum_comp (fun i : S => ((z i.val).val : ℤ))).symm
    _ = _ := by
      unfold finiteOneCount
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      let a := z (S.orderEmbOfFin rfl j)
      change (a.val : ℤ) = ((if a = 1 then 1 else 0 : ℕ) : ℤ)
      exact (show ∀ a : Fin 2, (a.val : ℤ) = ((if a = 1 then 1 else 0 : ℕ) : ℤ) by decide) a

/-- The point probability of the accumulated displacement is bounded
uniformly over the starting state and target integer. The same bound
includes any fixed terminal contribution from the reached state. -/
theorem rejoiningLocalAtom_le {W Q : Type*} [DecidableEq W] [Fintype W] [Nonempty W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (step : Q → W → Q) (wt : Q → W → ℤ) (terminal : Q → ℤ)
    (u v : Q → W) (hne : ∀ s, u s ≠ v s) (hjoin : ∀ s, step s (u s) = step s (v s))
    (δ : ℤ) (hδ : δ ≠ 0) (hinc : ∀ s, wt s (v s)-wt s (u s) = δ)
    (s : Q) (n : ℕ) (y : ℤ) :
    let c := Fintype.card W
    let K := n/(2*c)
    finiteUniformLaw (Fin n → W) {w | rejoiningPathWeight step wt terminal s (List.ofFn w) = y} ≤
      ENNReal.ofReal (Real.sqrt (2/(K+1 : ℝ)))+
        ENNReal.ofReal (Real.exp (-(n : ℝ)/(2*(c : ℝ)))) := by
  intro c K
  let test (l : List W) := rejoiningPathWeight step wt terminal s l = y
  let read (b : ℕ → Fin 2) (i : Fin n) := b i.val
  let P (a : Fin n → W) (b : Fin n → Fin 2) :=
    test (rejoiningWordList step u v s (List.ofFn (fun i => (a i,b i))))
  let w (a : Fin n → W) := extendBlockVector a (u s)
  let q (a : Fin n → W) := rejoiningBaseState step s (w a)
  let active (a : Fin n → W) (i : ℕ) := w a i = u (q a i) ∨ w a i = v (q a i)
  let S (a : Fin n → W) := (Finset.range n).filter (active a)
  let addr (a : Fin n → W) : Fin (S a).card → ℕ := (S a).orderEmbOfFin rfl
  let base (a : Fin n → W) := (∑ i ∈ Finset.range n,
    if active a i then wt (q a i) (u (q a i)) else wt (q a i) (w a i)) + terminal (q a n)
  let μ := finiteUniformLaw (Fin n → W)
  have hm : Measurable read := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hE : MeasurableSet {p : (Fin n → W) × (ℕ → Fin 2) | P p.1 (read p.2)} := by
    have hT : MeasurableSet {p : (Fin n → W) × (Fin n → Fin 2) | P p.1 p.2} :=
      (Set.toFinite _).measurableSet
    exact hT.preimage (measurable_fst.prodMk (hm.comp measurable_snd))
  have hkernel : {p : (Fin n → W) × (ℕ → Fin 2) | P p.1 (read p.2)} =
      {p | base p.1+δ*(finiteOneCount (fun i => p.2 (addr p.1 i)) : ℤ) = y} := by
    ext p
    rcases p with ⟨a,b⟩
    have he : rejoiningWordList step u v s (List.ofFn (fun i : Fin n => (a i,read b i))) =
        List.ofFn (fun i : Fin n => rejoiningEmittedWord step u v s (w a) b i.val) := by
      have H := rejoiningWordList_eq_vector step u v s (w a) b n
      simpa only [w,extendBlockVector,Fin.isLt,dite_eq_left,read] using H
    have hd := rejoiningEmitted_displacement step wt u v hjoin δ hinc s (w a) b n
    have heq : rejoiningPathWeight step wt terminal s
        (List.ofFn (fun i : Fin n => rejoiningEmittedWord step u v s (w a) b i.val)) =
        base a+δ*(finiteOneCount (fun i => b (addr a i)) : ℤ) := by
      rw [rejoiningPathWeight_vector]
      dsimp only at hd
      rw [hd,rejoiningEmitted_state_eq step u v hjoin]
      have hsign := activeSignSum_eq_count (S a) b
      rw [show (∑ i ∈ Finset.range n, if active a i then ((b i).val : ℤ) else 0) =
          (finiteOneCount (fun j => b (addr a j)) : ℤ) from by
        rw [← Finset.sum_filter]; exact hsign]
      dsimp only [base]
      ring
    change (rejoiningPathWeight step wt terminal s
      (rejoiningWordList step u v s (List.ofFn (fun i : Fin n => (a i,read b i)))) = y) ↔ _
    rw [he,heq]
    rfl
  have hcount (a : Fin n → W) : (S a).card = causalHitCount (rejoiningHit step u v s) [] (List.ofFn a) := by
    have H := (rejoiningHit_card step u v s (w a) n).symm
    simpa only [S,active,q,prefixList,w,extendBlockVector,Fin.isLt,dite_eq_left] using H
  have hcut : μ {a | (S a).card < K} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)/(2*(c : ℝ)))) := by
    simp only [μ,hcount]
    rw [finiteUniform_event,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have H := ENNReal.ofReal_le_ofReal (rejoiningHit_lower_tail step u v hne s n)
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,div_eq_mul_inv] at H
    simpa only [K,c] using H
  have hM : μ.prod (fairRootLaw ℕ) {p | P p.1 (read p.2)} ≤
      ENNReal.ofReal (Real.sqrt (2/(K+1 : ℝ)))+μ {a | (S a).card < K} := by
    rw [hkernel]
    exact mixedFairCount_atom_le μ (fun a => (S a).card) addr
      (fun a => (S a).orderEmbOfFin rfl |>.injective) base δ y hδ K
      (Set.toFinite _).measurableSet (hkernel ▸ hE)
  have he : μ {a | test (List.ofFn a)} = μ.prod (fairRootLaw ℕ) {p | P p.1 (read p.2)} := by
    rw [finiteUniform_root_product (fairRootLaw ℕ) read hm (fairRoot_map_initialVector n) P]
    exact (rejoiningWordList_uniform_event step u v hne s n test).symm
  rw [show finiteUniformLaw (Fin n → W) {a | rejoiningPathWeight step wt terminal s (List.ofFn a) = y} =
    μ {a | test (List.ofFn a)} from rfl,he]
  exact hM.trans (add_le_add le_rfl hcut)

/-- The exponential exceptional term and the binomial atom term
give one inverse-square-root bound at every horizon. -/
theorem rejoiningAtom_bound_sqrt (c n : ℕ) (hc : 0 < c) :
    Real.exp (-(n : ℝ)/(2*(c : ℝ))) + Real.sqrt (2/((n/(2*c) : ℕ)+1 : ℝ)) ≤
      (2*(c : ℝ)+Real.sqrt (4*(c : ℝ)))/Real.sqrt ((n : ℝ)+1) := by
  let D := 2*(c : ℝ)
  let N := (n : ℝ)+1
  let K := n/(2*c)
  have hc₁ : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c from hc)
  have hd : 0 < D := by positivity
  have hN : 0 < N := by positivity
  have hN₁ : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlarge : N ≤ D*((K : ℝ)+1) := by
    have hpos : 0 < 2*c := by omega
    have hmod := Nat.mod_lt n hpos
    have H := Nat.mod_add_div n (2*c)
    have hnat : n+1 ≤ (2*c)*(K+1) := by
      change n%(2*c)+(2*c)*K = n at H
      rw [Nat.mul_add,Nat.mul_one]
      omega
    dsimp [N,D]
    exact_mod_cast hnat
  have htail : Real.exp (-(n : ℝ)/D) ≤ D/Real.sqrt N := by
    have hinv : (1 : ℝ)/D ≤ 1 := (div_le_one hd).2 (by dsimp [D]; linarith)
    have hr : N/D ≤ Real.exp ((n : ℝ)/D) := by
      dsimp [N]
      rw [add_div]
      linarith only [hinv,Real.add_one_le_exp ((n : ℝ)/D)]
    have hs : Real.sqrt N ≤ N := by
      have hf := Real.sq_sqrt hN.le
      have hm := mul_nonneg (sub_nonneg.mpr hN₁) hN.le
      nlinarith [Real.sqrt_nonneg N]
    calc
      _ = (Real.exp ((n : ℝ)/D))⁻¹ := by rw [neg_div,Real.exp_neg]
      _ ≤ (N/D)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (div_pos hN hd)).2 hr
      _ = D/N := inv_div _ _
      _ ≤ _ := div_le_div_of_nonneg_left hd.le (Real.sqrt_pos.2 hN) hs
  have hatom : Real.sqrt (2/((K : ℝ)+1)) ≤ Real.sqrt (2*D)/Real.sqrt N := by
    rw [← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity) hN).2
    nlinarith only [hlarge]
  change Real.exp (-(n : ℝ)/D) + Real.sqrt (2/((K : ℝ)+1)) ≤
    (D+Real.sqrt (4*(c : ℝ)))/Real.sqrt N
  rw [add_div,show 4*(c : ℝ) = 2*D by dsimp [D]; ring]
  exact add_le_add htail hatom

end Agafonov.Algthermo.Heads
