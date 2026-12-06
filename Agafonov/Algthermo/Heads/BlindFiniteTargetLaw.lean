module
public import Agafonov.Algthermo.Heads.BlindNoisyProjection
public import Agafonov.Algthermo.Heads.BlindTargetLaw
public import Agafonov.MatrixNormality.UniformWordConcentration
@[expose] public section

/-!
# Exact projection for guarded writes in a finite source corridor

The fixed behavioral entrance in the restricted blind
separator (§2.3) determines a radius mask before each target
write. A requested source must fit entirely in the source
corridor. Averaging all its permitted center signs preserves
the mass of a prescribed target word and an outside-source test.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

/-- Accept a virtual request only when its two flanks on each
side lie in the same finite source corridor. -/
def blindFiniteTargetAddress (L m : ℕ) (w : List (Fin 2)) : Option (Fin L) :=
  (blindTargetSourceAt (blindWordTape w) m w.length).bind (fun c =>
    if h : 2 ≤ c ∧ c+2 < L then some ⟨c,by omega⟩ else none)

/-- The fixed-entrance finite source choice. Both the address
and the radius mask use only the preceding target word. -/
def blindFiniteTargetChoice {L : ℕ} (m : ℕ) (permit : List (Fin 2) → ℕ → Prop)
    (x : Fin L → Fin 2) (w : List (Fin 2)) : Option (Fin 2) :=
  (blindFiniteTargetAddress L m w).bind (fun i =>
    if permit w i.val ∧ blindFiniteQualified x i then some (x i) else none)

/-- An available finite candidate supplies its source bounds
and the underlying request at the current target word. -/
theorem blindFiniteTarget_address_some {L : ℕ} (m : ℕ) (w : List (Fin 2))
    (i : Fin L) (h : blindFiniteTargetAddress L m w = some i) :
    2 ≤ i.val ∧ i.val+2 < L ∧ blindTargetSourceAt (blindWordTape w) m w.length = some i.val := by
  unfold blindFiniteTargetAddress at h
  cases ha : blindTargetSourceAt (blindWordTape w) m w.length with
  | none => simp [ha] at h
  | some c =>
    simp only [ha,Option.bind_some] at h
    split at h
    next hc =>
      have H := congrArg Fin.val (Option.some.inj h)
      change c = i.val at H
      exact ⟨by omega,by omega,congrArg some H⟩
    next => contradiction

private theorem blindFiniteTarget_prescribed_address {L : ℕ} (m : ℕ) (w : List (Fin 2))
    (j : Fin w.length) (i : Fin L) (h : blindFiniteTargetAddress L m (w.take j.val) = some i) :
    2 ≤ i.val ∧ i.val+2 < L ∧ blindTargetSourceAt (blindWordTape w) m j.val = some i.val := by
  have hs := blindFiniteTarget_address_some m _ i h
  have hl : (w.take j.val).length = j.val := by simp [List.length_take,j.isLt.le]
  have hp (a : ℕ) (ha : a < j.val) : blindWordTape (w.take j.val) a = blindWordTape w a := by
    unfold blindWordTape
    rw [List.getElem?_take_of_lt ha]
  refine ⟨hs.1,hs.2.1,?_⟩
  rw [← blindTargetSourceAt_prefix_eq (blindWordTape (w.take j.val)) (blindWordTape w) m j.val hp]
  have H := hs.2.2
  rwa [hl] at H

/-- The fixed-entrance target experiment projects to a fair
word jointly with any test invariant under the requested source
flips. All requests and flank addresses come from the same
prescribed target word. -/
theorem blindFiniteTarget_mass {L : ℕ} (hL : 0 < L) (m : ℕ) (η : ℝ) (w : List (Fin 2))
    (permit : List (Fin 2) → ℕ → Prop) (base : (Fin L → Fin 2) → ℝ)
    (hb : ∀ (j : Fin w.length) (i : Fin L), blindFiniteTargetAddress L m (w.take j.val) = some i →
      ∀ x, base (blindSourceFlip i x) = base x) :
    (∑ x : Fin L → Fin 2, base x * ∑ v : Fin w.length → Bool × Fin 2,
      (∏ i, blindNoiseWeight η (v i))*
      (if causalEmitWord (blindNoisyStep (blindFiniteTargetChoice m permit x))
        (finiteEmissionDraws v) w.length = w then 1 else 0)) =
      ((1/2 : ℝ)^w.length)*∑ x : Fin L → Fin 2, base x := by
  let a (j : Fin w.length) := blindFiniteTargetAddress L m (w.take j.val)
  let T := Finset.univ.filter (fun j => (a j).isSome)
  let c (j : Fin w.length) := (a j).getD ⟨0,hL⟩
  have hon (j : Fin w.length) (hj : j ∈ T) : a j = some (c j) := by
    have H : (a j).isSome := (Finset.mem_filter.mp hj).2
    cases ha : a j with
    | none => simp [ha] at H
    | some u => simp only [c,ha,Option.getD_some]
  have hoff (j : Fin w.length) (hj : j ∉ T) : a j = none := by
    cases ha : a j with
    | none => rfl
    | some u => exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ha]⟩))
  have hA (j : Fin w.length) (hj : j ∈ T) := blindFiniteTarget_prescribed_address m w j (c j) (hon j hj)
  apply blindNoisyWord_average_guarded η w (blindFiniteTargetChoice m permit) T c
    (fun j => permit (w.take j.val) (c j).val) (fun j hj => (hA j hj).1) (fun j hj => (hA j hj).2.1)
  · intro i hi j hj hij
    let tape := blindWordTape w
    obtain ⟨u,_,hu,hgu,hcu⟩ := blindTargetSourceAt_some tape m i.val (c i).val (hA i hi).2.2
    obtain ⟨v,_,hv,hgv,hcv⟩ := blindTargetSourceAt_some tape m j.val (c j).val (hA j hj).2.2
    have hne : u ≠ v := by
      intro hh
      exact hij (Fin.ext (by omega))
    rw [hcu,hcv]
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · left
      have H := blindSlotSource_separated tape 0 u v hlt hgv
      unfold blindVirtualCenter
      omega
    · right
      have H := blindSlotSource_separated tape 0 v u hlt hgu
      unfold blindVirtualCenter
      omega
  · intro j hj x
    unfold blindFiniteTargetChoice
    rw [show blindFiniteTargetAddress L m (w.take j.val) = some (c j) from hon j hj]
    rfl
  · intro j hj x
    unfold blindFiniteTargetChoice
    rw [show blindFiniteTargetAddress L m (w.take j.val) = none from hoff j hj]
    rfl
  · intro j hj x
    exact hb j (c j) (hon j hj) x

/-- Averaging the finite guarded experiment over the independent
uniform source and target primitives gives the ordinary uniform
word probability for every target-only event. -/
theorem blindFiniteTarget_wordProb {L : ℕ} (hL : 0 < L) (m n : ℕ) (η : ℝ)
    (permit : List (Fin 2) → ℕ → Prop) (T : List (Fin 2) → Prop) :
    (∑ x : Fin L → Fin 2, ∑ v : Fin n → Bool × Fin 2,
      (∏ i, blindNoiseWeight η (v i))*
      (if T (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice m permit x)) (finiteEmissionDraws v) n)
        then (1/2 : ℝ)^L else 0)) = Agafonov.wordProb n (fun w => T (List.ofFn w)) := by
  let B (w : List (Fin 2)) : ℝ := if T w then (1/2 : ℝ)^L else 0
  have hrow (w : Fin n → Fin 2) :
      (∑ x : Fin L → Fin 2, B (List.ofFn w)*∑ v : Fin n → Bool × Fin 2,
        (∏ i, blindNoiseWeight η (v i))*
        (if causalEmitWord (blindNoisyStep (blindFiniteTargetChoice m permit x)) (finiteEmissionDraws v) n =
          List.ofFn w then 1 else 0)) = ((1/2 : ℝ)^n)*∑ _x : Fin L → Fin 2, B (List.ofFn w) := by
    generalize hw : List.ofFn w = u
    have hl : u.length = n := by rw [← hw,List.length_ofFn]
    subst n
    exact blindFiniteTarget_mass hL m η u permit (fun _ => B u) (fun _ _ _ _ => rfl)
  change (∑ x, ∑ v, (∏ i, blindNoiseWeight η (v i))*
    B (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice m permit x)) (finiteEmissionDraws v) n)) = _
  rw [blindNoisyWord_sum_projection η (blindFiniteTargetChoice m permit) (fun _ w => B w) hrow]
  have hnormal : ((Fintype.card (Fin L → Fin 2) : ℕ) : ℝ)*(1/2 : ℝ)^L = 1 := by
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  have he (w : Fin n → Fin 2) : (∑ _x : Fin L → Fin 2, B (List.ofFn w)) = if T (List.ofFn w) then 1 else 0 := by
    by_cases h : T (List.ofFn w)
    · simpa only [B,ite_eq_left h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hnormal
    · simp [B,h]
  simp_rw [he]
  unfold Agafonov.wordProb
  rw [Finset.card_filter,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [div_pow,one_pow,div_eq_mul_inv,one_mul,div_eq_mul_inv]
  exact mul_comm _ _

end
end Agafonov.Algthermo.Heads
