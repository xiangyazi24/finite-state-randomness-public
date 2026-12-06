module
public import Agafonov.Algthermo.Heads.FiniteClassAtoms
public import Agafonov.Algthermo.Heads.IndependentRootTests
public import Agafonov.ResetMixtureLaw
@[expose] public section

/-!
# Point counts at fixed physical input times

The selector-cycle lag proof and the erased blind-chain proof
need additive atom bounds at physical times. Split the input
into equal blocks and a fixed-length remainder. Averaging the
remainder uses the block atom bound with its terminal weight.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem finiteClassWord_split {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    {C : Finset Q} (hC : ClosedLetterClass step C) (s : C) (z : ℕ → Fin 2) (L n r : ℕ) :
    rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val) (fun _ => 0) s
        (prefixList z (n*L+r)) =
      rejoiningPathWeight (finiteClassBlockStep step hC L) (finiteClassBlockWeight step wt hC L)
        (fun s' => rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val) (fun _ => 0) s'
          (prefixList (fun j => z (n*L+j)) r))
        s (List.ofFn (fun i : Fin n => fun j : Fin L => z (i.val*L+j.val))) := by
  induction n generalizing z s with
  | zero => simp [rejoiningPathWeight]
  | succ n ih =>
    rw [show (n+1)*L+r = L+(n*L+r) by ring, prefix_add,
      rejoiningPathWeight_append,ih]
    simp only [List.ofFn_succ,rejoiningPathWeight,Fin.val_zero,zero_mul,zero_add,Fin.val_succ,
      finiteClassBlockStep,finiteClassBlockWeight,prefixList]
    have h₁ (i : Fin n) (j : Fin L) : L+(i.val*L+j.val) = (i.val+1)*L+j.val := by ring
    have h₂ (j : Fin r) : L+(n*L+j.val) = (n+1)*L+j.val := by ring
    simp only [h₁,h₂]

private theorem uniform_reblock_test (n L : ℕ) (test : (Fin n → Fin L → Fin 2) → Prop) :
    rootTestFraction (test ∘ Agafonov.resetBlockEquiv 2 L n) =
      finiteUniformLaw (Fin n → Fin L → Fin 2) {w | test w} := by
  let e := Agafonov.resetBlockEquiv 2 L n
  have hc :
      ((Finset.univ : Finset (Fin (n*L) → Fin 2)).filter (test ∘ e)).card =
        ((Finset.univ : Finset (Fin n → Fin L → Fin 2)).filter test).card := by
    apply Finset.card_bij (fun w _ => e w)
    · intro w h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · intro u _ v _ h
      exact e.injective h
    · intro w hw
      refine ⟨e.symm w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply w⟩
      simpa only [Function.comp_apply,e.apply_symm_apply] using (Finset.mem_filter.mp hw).2
  unfold rootTestFraction
  dsimp [e] at hc
  rw [finiteUniform_event]
  calc
    _ = ((Finset.univ.filter test).card : ℝ≥0∞)*((2 : ℝ≥0∞)⁻¹)^(n*L) := by
      congr 1
      exact_mod_cast (by convert hc using 1 :
        ((Finset.univ : Finset (Fin (n*L) → Fin 2)).filter (test ∘ Agafonov.resetBlockEquiv 2 L n)).card =
          ((Finset.univ : Finset (Fin n → Fin L → Fin 2)).filter test).card)
    _ = _ := by
      rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
        ← pow_mul,Nat.mul_comm L n,Nat.cast_pow,Nat.cast_two,ENNReal.inv_pow]

/-- A uniform bound on complete-block atoms applies to a fair
physical prefix with any remainder. -/
theorem finiteClassPhysical_atom {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    {C : Finset Q} (hC : ClosedLetterClass step C) (L n r : ℕ) (s : C) (y : ℤ) (A : ℝ≥0∞)
    (hA : ∀ terminal : C → ℤ,
      finiteUniformLaw (Fin n → Fin L → Fin 2)
        {w | rejoiningPathWeight (finiteClassBlockStep step hC L) (finiteClassBlockWeight step wt hC L)
          terminal s (List.ofFn w) = y} ≤ A) :
    fairRootLaw ℕ {z | rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val)
      (fun _ => 0) s (prefixList z (n*L+r)) = y} ≤ A := by
  let a (i : Fin r) := n*L+i.val
  let b (i : Fin (n*L)) := i.val
  let e := Agafonov.resetBlockEquiv 2 L n
  let test (tail : Fin r → Fin 2) (w : Fin n → Fin L → Fin 2) :=
    rejoiningPathWeight (finiteClassBlockStep step hC L) (finiteClassBlockWeight step wt hC L)
      (fun s' => rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val)
        (fun _ => 0) s' (List.ofFn tail)) s (List.ofFn w) = y
  have he : {z | rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val)
      (fun _ => 0) s (prefixList z (n*L+r)) = y} =
      {z | test (fun i => z (a i)) (e (fun j => z (b j)))} := by
    ext z
    change rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val) (fun _ => 0) s (prefixList z (n*L+r)) = y ↔ _
    rw [finiteClassWord_split step wt hC s z L n r]
    simp only [test,prefixList,a]
    have H : e (fun j => z (b j)) = fun i j => z (i.val*L+j.val) := by
      funext i j
      change z (finProdFinEquiv (i,j)).val = _
      congr 1
      simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    change _ ↔ rejoiningPathWeight (finiteClassBlockStep step hC L) (finiteClassBlockWeight step wt hC L)
      (fun s' => rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val) (fun _ => 0) s'
        (List.ofFn fun i : Fin r => z (n*L+i.val))) s (List.ofFn (e (fun j => z (b j)))) = y
    rw [H]
  have ha : Function.Injective a := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  have hb : Function.Injective b := fun _ _ h => Fin.ext h
  have hab (i : Fin r) (j : Fin (n*L)) : a i ≠ b j := by
    have H := j.isLt
    unfold a b
    omega
  rw [he]
  change fairRootLaw ℕ {z | (test (fun i => z (a i)) ∘ e) (fun j => z (b j))} ≤ A
  rw [fairRoot_twoVectors_test a b ha hb hab (fun v => test v ∘ e)]
  have hrow (v : Fin r → Fin 2) : rootTestFraction (test v ∘ e) ≤ A := by
    rw [uniform_reblock_test]
    exact hA _
  calc
    _ ≤ ((2 : ℝ≥0∞)⁻¹)^r * ∑ _v : Fin r → Fin 2, A :=
      mul_le_mul_right (Finset.sum_le_sum (fun v _ => hrow v)) _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_two]
      rw [← mul_assoc,← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

/-- The no-potential estimate in units of physical input length. -/
theorem finiteClassPhysical_atom_of_no_potential {Q : Type}
    (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    (C : Finset Q) (hC : ClosedLetterClass step C)
    (hbad : ¬ ∃ d : ℝ, ∃ V : Q → ℝ, ∀ q ∈ C, ∀ a, (wt q a : ℝ) = d+V (step q a)-V q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : C) (m : ℕ) (y : ℤ),
      fairRootLaw ℕ {z | rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val)
        (fun _ => 0) s (prefixList z m) = y} ≤ ENNReal.ofReal (B/Real.sqrt ((m : ℝ)+1)) := by
  obtain ⟨L,hL,D,hD,hA⟩ := finiteClassBlock_atom step wt C hC hbad
  refine ⟨D*Real.sqrt L, mul_pos hD (Real.sqrt_pos.2 (Nat.cast_pos.mpr hL)),?_⟩
  intro s m y
  let n := m/L
  let r := m%L
  have he : n*L+r = m := by
    dsimp [n,r]
    simpa only [Nat.mul_comm (m/L) L, Nat.add_comm (L*(m/L))] using Nat.mod_add_div m L
  have H := finiteClassPhysical_atom step wt hC L n r s y _ (fun t => hA s t n y)
  rw [he] at H
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  have hm : m+1 ≤ L*(n+1) := by
    have hr : r < L := Nat.mod_lt _ hL
    rw [← he,Nat.mul_succ,Nat.mul_comm L n]
    omega
  have hmR : (m : ℝ)+1 ≤ (L : ℝ)*((n : ℝ)+1) := by exact_mod_cast hm
  have hsqrt := Real.sqrt_le_sqrt hmR
  rw [Real.sqrt_mul (Nat.cast_nonneg L)] at hsqrt
  have hp : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hp' : 0 < Real.sqrt ((m : ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  exact (div_le_div_iff₀ hp hp').2 (by nlinarith only [mul_le_mul_of_nonneg_left hsqrt hD.le])

end
end Agafonov.Algthermo.Heads
