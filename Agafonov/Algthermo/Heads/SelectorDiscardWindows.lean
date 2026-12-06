module
public import Agafonov.Algthermo.Heads.FairWindowIndependence
public import Agafonov.Algthermo.Heads.SelectorDiscardForcing
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# Uniform logarithmic waiting windows

For the causal selector source (§3.9.1), a discarded-only
physical span misses the common forcing word. A dyadic union
over deterministic offsets of the discarded root stream bounds
all such spans by a logarithmic window.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead Topology
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem fairRoot_wordMatch_mass (W : List (Fin 2)) :
    fairRootLaw (Fin W.length) {v | List.ofFn v = W} =
      ((2 : ℝ≥0∞)⁻¹)^W.length := by
  let a (i : Fin W.length) := W[i.val]
  have he : {v : Fin W.length → Fin 2 | List.ofFn v = W} =
      {v | ∀ i, v i = a i} := by
    ext v
    change List.ofFn v = W ↔ ∀ i, v i = a i
    have ha : List.ofFn a = W := List.ofFn_getElem
    exact ⟨fun h i => congrFun (List.ofFn_inj.mp (h.trans ha.symm)) i,
      fun h => (congrArg List.ofFn (funext h)).trans ha⟩
  rw [he]
  simpa only [id,Fintype.card_fin] using
    fairRoot_injective_mass (id : Fin W.length → Fin W.length) a Function.injective_id

private theorem fairRoot_wordAvoid_mass {I : Type*} (addr : ℕ → I)
    (ha : Function.Injective addr) (W : List (Fin 2)) (a n : ℕ) :
    fairRootLaw I {x | ∀ i < n, prefixList (fun j => x (addr (a+i*W.length+j))) W.length ≠ W} =
      (1-((2 : ℝ≥0∞)⁻¹)^W.length)^n := by
  let L := W.length
  let addrBlock (i : Fin n) (j : Fin L) := addr (a+i.val*L+j.val)
  let test (_ : Fin n) (w : Fin L → Fin 2) := decide (List.ofFn w ≠ W)
  have hinj : Function.Injective (fun p : (_ : Fin n) × Fin L => addrBlock p.1 p.2) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change addr (a+i.val*L+j.val) = addr (a+k.val*L+l.val) at h
    have he : i.val*L+j.val = k.val*L+l.val := by
      have H := ha h
      omega
    have hi : i.val ≤ k.val := by
      by_contra! hh
      have hmul := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hh)
      rw [Nat.succ_mul] at hmul
      have hj := j.isLt
      have hl := l.isLt
      omega
    have hk : k.val ≤ i.val := by
      by_contra! hh
      have hmul := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hh)
      rw [Nat.succ_mul] at hmul
      have hj := j.isLt
      have hl := l.isLt
      omega
    have hik := Fin.ext (Nat.le_antisymm hi hk)
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel he))
  have hE : {x : I → Fin 2 | ∀ i < n,
      prefixList (fun j => x (addr (a+i*L+j))) L ≠ W} =
      {x | (fun i => test i (fun j => x (addrBlock i j))) = fun _ => true} := by
    ext x
    simp only [Set.mem_ofPred_eq,funext_iff,test,decide_eq_true_eq,addrBlock,prefixList]
    exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  rw [hE,fairRoot_window_test_product (fun _ => L) addrBlock hinj test]
  have hrow (i : Fin n) : fairRootLaw (Fin L) {u | test i u = true} =
      1-((2 : ℝ≥0∞)⁻¹)^L := by
    have he : {u : Fin L → Fin 2 | test i u = true} = {u | List.ofFn u = W}ᶜ := by
      ext u
      simp [test]
    have hmeas : MeasurableSet {u : Fin L → Fin 2 | List.ofFn u = W} :=
      MeasurableSet.of_discrete
    rw [he,measure_compl hmeas (measure_ne_top _ _),measure_univ,fairRoot_wordMatch_mass]
  simp only [hrow,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

/-- Almost every root stream contains the given word among the
next logarithmically many aligned attempts, uniformly in each
starting offset up to the dyadic horizon. -/
theorem fairRoot_ae_wordMatch_window {I : Type*} (addr : ℕ → I) (ha : Function.Injective addr)
    (W : List (Fin 2)) (c : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ᵐ x ∂fairRootLaw I, ∀ᶠ j : ℕ in atTop,
      ∀ a ≤ 2^(j+c), ∃ i < K*(j+1),
        prefixList (fun k => x (addr (a+i*W.length+k))) W.length = W := by
  let p : ℝ := ((2 : ℝ)⁻¹)^W.length
  let r := 1-p
  have hp : 0 < p := by positivity
  have hp₁ : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 0 ≤ r := sub_nonneg.mpr hp₁
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_order.1 hT).2 (1/4) (by norm_num))
  let K := T+1
  have hK : r^K < 1/4 := hT K (Nat.le_succ _)
  refine ⟨K,by dsimp [K]; omega,?_⟩
  let E (j : ℕ) : Set (I → Fin 2) :=
    ⋃ a : Fin (2^(j+c)+1), {x | ∀ i < K*(j+1),
      prefixList (fun k => x (addr (a.val+i*W.length+k))) W.length ≠ W}
  have hmass (j : ℕ) : fairRootLaw I (E j) ≤
      ENNReal.ofReal (((2 : ℝ)^(j+c)+1)*r^(K*(j+1))) := by
    apply (measure_iUnion_fintype_le _ _).trans
    simp only [fairRoot_wordAvoid_mass addr ha W,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have he : ENNReal.ofReal r = 1-((2 : ℝ≥0∞)⁻¹)^W.length := by
      change ENNReal.ofReal ((1 : ℝ)-((2 : ℝ)⁻¹)^W.length) = _
      rw [ENNReal.ofReal_sub _ (show 0 ≤ ((2 : ℝ)⁻¹)^W.length by positivity),ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [← he,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    push_cast
    exact le_rfl
  have hsum : Summable (fun j : ℕ => ((2 : ℝ)^(j+c)+1)*r^(K*(j+1))) := by
    have H : ‖2*r^K‖ < 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      linarith
    apply Summable.of_nonneg_of_le (fun j => by positivity) ?_
      ((summable_geometric_of_norm_lt_one H).mul_left (((2 : ℝ)^c+1)*r^K))
    intro j
    rw [show (2 : ℝ)^(j+c) = 2^j*2^c from pow_add _ _ _,
      Nat.mul_succ, pow_add r, pow_mul, mul_pow]
    have hj : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (((2 : ℝ)^c+1)*2^j)*(r^K)^j*r^K := by
        have he : (2 : ℝ)^j*2^c+1 ≤ (2^c+1)*2^j := by nlinarith
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact he
      _ = _ := by ring
  have hnot := ae_eventually_notMem (μ := fairRootLaw I)
    (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum hmass))
  filter_upwards [hnot] with x hx
  filter_upwards [hx] with j hj
  intro a ha'
  by_contra! hbad
  exact hj (Set.mem_iUnion.mpr ⟨⟨a,by omega⟩,hbad⟩)

/-- The common forcing word bounds a discarded-only run starting
at any physical time before the given discarded-clock horizon. -/
theorem selectorDiscard_ae_short_gap {I : Type*} (addr : ℕ → I)
    (ha : Function.Injective addr) {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (t : Fin q)
    (ht : t ∈ C) (hk : S.keep t = true) (c : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᵐ x ∂fairRootLaw I, ∀ᶠ j : ℕ in atTop,
      ∀ s ∈ C, ∀ (y : ℕ → Fin 2) (N : ℕ),
        selectorDiscardCount S s y (fun i => x (addr i)) N ≤ 2^(j+c) →
        ∃ i < D*(j+1),
          S.keep (S.run s (selectorCausalWord S s y (fun i => x (addr i)) (N+i))) = true := by
  obtain ⟨W,hW⟩ := selectorClass_common_word S C hC t ht [0]
  have hL : 0 < W.length := by
    obtain ⟨a,b,h,_⟩ := hW t ht
    rw [h]
    simp
  obtain ⟨K,hK,hwin⟩ := fairRoot_ae_wordMatch_window addr ha W c
  refine ⟨K*W.length,Nat.mul_pos hK hL,?_⟩
  filter_upwards [hwin] with x hx
  filter_upwards [hx] with j hj
  intro s hs y N hN
  let z (i : ℕ) := x (addr i)
  let A := selectorDiscardCount S s y z
  obtain ⟨i,hi,hm⟩ := hj (A N) hN
  have htmax : i*W.length+W.length ≤ K*W.length*(j+1) := by
    rw [Nat.mul_right_comm K W.length,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  by_contra! hbad
  have hno (k : ℕ) (h : k < i*W.length) :
      S.keep (S.run s (selectorCausalWord S s y z (N+k))) = false := by
    simpa only [Bool.not_eq_true] using hbad k (by omega)
  have hA : A (N+i*W.length) = A N+i*W.length :=
    selectorDiscardCount_add_of_noRetain S s y z N _ hno
  obtain ⟨k,hk',hkeep⟩ := selectorDiscardMatch_forces_retain S C hC s hs t hk W hW
    y z (N+i*W.length) (by
      change prefixList (fun k => z (A (N+i*W.length)+k)) W.length = W
      rw [hA]
      exact hm)
  exact hbad (i*W.length+k) (by omega) (by simpa only [Nat.add_assoc] using hkeep)

end
end Agafonov.Algthermo.Heads
