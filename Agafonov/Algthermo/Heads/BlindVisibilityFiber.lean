module
public import Agafonov.Algthermo.Heads.BlindFiniteExperiment
public import Agafonov.Algthermo.Heads.BlindVisibilityResidues
public import Agafonov.Algthermo.Heads.UniformRootFiberTest
@[expose] public section

/-!
# Probability of a blind visibility failure on a source residue

In the restricted blind separator (§2.4), earlier writes in
the replay read a bounded source prefix. Freezing the other
source coordinates preserves the fair law in the tested residue.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The number of coordinates of one residue in the interval. -/
def blindResidueLength (R r : ℕ) : ℕ := (R+2-r)/3

/-- The physical interval cap is exactly the residue's count cap. -/
theorem blindResidueAddress_lt (a R r j : ℕ) (_hr : r < 3) :
    blindResidueAddress a r j < a+R ↔ j < blindResidueLength R r := by
  unfold blindResidueAddress blindResidueLength
  omega

/-- The coordinates up to the supplied source horizon outside
the residue under test. The horizon also covers the flanks. -/
def blindResidueOutside (H a R r : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun c => ¬ (a ≤ c ∧ c < a+R ∧ (c-a)%3 = r))

/-- Complete the prescribed source-exterior coordinates by
zero on the hidden residue and beyond the sampled horizon. -/
def blindResidueOutsideTape (H a R r : ℕ) (v : blindResidueOutside H a R r → Fin 2) (c : ℕ) : Fin 2 :=
  if h : c ∈ blindResidueOutside H a R r then v ⟨c,h⟩ else 0

private def blindResidueFree {d : ℕ} (v : Fin d → Fin 2) (j : ℕ) : Fin 2 :=
  if h : j < d then v ⟨j,h⟩ else 0

private theorem blindBlockCoefficient_source_congr (a R r m : ℕ) (f u g v raw : ℕ → Fin 2)
    (allow : List (Fin 2) → ℕ → ℕ → Bool) (test : ℕ → ℕ → List (Fin 2) → Bool → ℝ)
    (he : ∀ c < a+R+2, blindBlockSource a R r f u c = blindBlockSource a R r g v c) (j : ℕ) :
    blindBlockCoefficient a R r m f raw allow test u j =
      blindBlockCoefficient a R r m g raw allow test v j := by
  let c := a+r+3*j
  unfold blindBlockCoefficient
  dsimp only
  split
  next H =>
    let t := Nat.find H.2.2
    let x := blindBlockSource a R r f u
    let y := blindBlockSource a R r g v
    have haddr : blindTargetSourceAt raw m t = some c := Nat.find_spec H.2.2
    have hp := blindTargetWrite_prefix_below raw x y m t c allow haddr (fun i hi => he i (by omega))
    have hq : blindFlankQualified x c = blindFlankQualified y c := by
      apply Bool.eq_iff_iff.mpr
      rw [blindFlankQualified_iff x c H.2.1,blindFlankQualified_iff y c H.2.1]
      change ∀ p < a+R+2, x p = y p at he
      rw [he (c-2) (by omega),he (c-1) (by omega),he (c+1) (by omega),he (c+2) (by omega)]
    change test c t
      (prefixList (blindTargetWrite raw x m (blindQualifiedTargetPermit raw x m allow)) t)
      (blindFlankQualified x c) =
      test c t (prefixList (blindTargetWrite raw y m (blindQualifiedTargetPermit raw y m allow)) t)
      (blindFlankQualified y c)
    rw [hp,hq]
  next => rfl

/-- Failure at a fixed prefix of one source residue has the
uniform predictable-sum bound even when the record table uses
the outside source vector. -/
theorem blindResidue_fiber_tail (H a R r m : ℕ) (hH : a+R+2 ≤ H) (hr : r < 3) (raw : ℕ → Fin 2)
    (allow : List (Fin 2) → ℕ → ℕ → Bool)
    (test : (blindResidueOutside H a R r → Fin 2) → ℕ → ℕ → List (Fin 2) → Bool → ℝ)
    (htest : ∀ v c t w q, |test v c t w q| ≤ 1) (b : ℝ) (hb : 0 < b) :
    let d := blindResidueLength R r
    fairRootLaw ℕ {src | b < |∑ j ∈ Finset.range d,
      blindBlockCoefficient a R r m src raw allow (test (fun c => src c.val))
        (fun j => src (blindResidueAddress a r j)) j*kernelLetterSign (src (blindResidueAddress a r j))|} ≤
      (2*(d+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-b^2/(2*(d : ℝ)))) := by
  intro d
  let Q := blindResidueOutside H a R r
  let A (j : Fin d) := blindResidueAddress a r j.val
  let T (v : Q → Fin 2) (w : Fin d → Fin 2) := b < |∑ j ∈ Finset.range d,
    blindBlockCoefficient a R r m (blindResidueOutsideTape H a R r v) raw allow (test v)
      (blindResidueFree w) j*kernelLetterSign (blindResidueFree w j)|
  let B := (2*(d+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-b^2/(2*(d : ℝ))))
  have hA : Function.Injective A := by
    intro i j h
    apply Fin.ext
    dsimp [A,blindResidueAddress] at h
    omega
  have hnew (i : Fin d) : A i ∉ Q := by
    intro hi
    have hlt := (blindResidueAddress_lt a R r i.val hr).2 i.isLt
    apply (Finset.mem_filter.mp hi).2
    dsimp only [A,blindResidueAddress] at hlt ⊢
    omega
  have hT (v : Q → Fin 2) : rootTestFraction (T v) ≤ B := by
    have he := fairRoot_finiteEvent_test (∅ : Finset ℕ) Set.univ (fun _ _ _ => Iff.rfl)
      (fun j : Fin d => j.val) Fin.val_injective (fun _ => Finset.notMem_empty _) (T v)
    simp only [Set.univ_inter,measure_univ,one_mul] at he
    have he' : fairRootLaw ℕ {x | T v (fun i => x i.val)} = rootTestFraction (T v) := he
    rw [← he']
    let f := blindBlockCoefficient a R r m (blindResidueOutsideTape H a R r v) raw allow (test v)
    have hf (x : ℕ → Fin 2) (j : ℕ) : |f x j| ≤ 1 := by
      unfold f blindBlockCoefficient
      dsimp only
      split
      · exact htest _ _ _ _ _
      · norm_num
    have Hp := blindPredictable_prefix_sum_tail d f hf
      (blindBlockCoefficient_predictable a R r m hr _ _ _ _) b hb
    refine (measure_mono ?_).trans Hp
    intro x hx
    refine ⟨d,le_rfl,?_⟩
    change T v (fun i => x i.val) at hx
    unfold T at hx
    have Hsum : (∑ j ∈ Finset.range d, f x j*kernelLetterSign (x j)) =
        ∑ j ∈ Finset.range d, f (blindResidueFree (fun i : Fin d => x i.val)) j*
          kernelLetterSign (blindResidueFree (fun i : Fin d => x i.val) j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjd := Finset.mem_range.mp hj
      rw [show f x j = f (blindResidueFree (fun i : Fin d => x i.val)) j from
        blindBlockCoefficient_predictable a R r m hr _ _ _ _ _ _ _ (fun i hi => by
          simp only [blindResidueFree,dite_eq_left (hi.trans hjd)])]
      simp only [blindResidueFree,dite_eq_left hjd]
    rwa [Hsum]
  refine (measure_mono ?_).trans (fairRoot_fiberTest_le Q A hA hnew T B hT)
  intro src hs
  let v : Q → Fin 2 := fun c => src c.val
  let w : Fin d → Fin 2 := fun i => src (A i)
  let u (j : ℕ) := src (blindResidueAddress a r j)
  have hsrc (c : ℕ) (hc : c < a+R+2) :
      blindBlockSource a R r src u c = blindBlockSource a R r (blindResidueOutsideTape H a R r v)
        (blindResidueFree w) c := by
    unfold blindBlockSource
    split
    next hinside =>
      have haddr : blindResidueAddress a r ((c-a)/3) = c := by
        have he := Nat.mod_add_div (c-a) 3
        rw [hinside.2.2] at he
        dsimp [blindResidueAddress]
        omega
      have hj := (blindResidueAddress_lt a R r ((c-a)/3) hr).1 (haddr.symm ▸ hinside.2.1)
      change u ((c-a)/3) = blindResidueFree w ((c-a)/3)
      unfold blindResidueFree
      rw [dite_eq_left (show (c-a)/3 < d from hj)]
    next houtside =>
      have hcQ : c ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hc.trans_le hH),houtside⟩
      change src c = blindResidueOutsideTape H a R r v c
      unfold blindResidueOutsideTape
      rw [dite_eq_left (show c ∈ blindResidueOutside H a R r from hcQ)]
  change T v w
  unfold T
  change b < |∑ j ∈ Finset.range d, blindBlockCoefficient a R r m src raw allow (test v) u j*
    kernelLetterSign (u j)| at hs
  have Hsum : (∑ j ∈ Finset.range d, blindBlockCoefficient a R r m src raw allow (test v) u j*
      kernelLetterSign (u j)) =
      ∑ j ∈ Finset.range d, blindBlockCoefficient a R r m (blindResidueOutsideTape H a R r v) raw allow
        (test v) (blindResidueFree w) j*kernelLetterSign (blindResidueFree w j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [blindBlockCoefficient_source_congr a R r m src u _ _ raw allow (test v) hsrc]
    simp only [blindResidueFree,dite_eq_left (Finset.mem_range.mp hj),w,A,u]
  rwa [Hsum] at hs

/-- The residue event depends on no source coordinate beyond
the specified finite horizon, so the same tail applies to
a finite uniform source vector. -/
theorem blindResidue_finite_tail (H a R r m : ℕ) (hH : a+R+2 ≤ H) (hr : r < 3)
    (raw : ℕ → Fin 2) (allow : List (Fin 2) → ℕ → ℕ → Bool)
    (test : (blindResidueOutside H a R r → Fin 2) → ℕ → ℕ → List (Fin 2) → Bool → ℝ)
    (htest : ∀ v c t w q, |test v c t w q| ≤ 1) (b : ℝ) (hb : 0 < b) :
    let d := blindResidueLength R r
    let source (v : Fin H → Fin 2) := finiteEmissionDraws v
    finiteUniformLaw (Fin H → Fin 2) {v | b < |∑ j ∈ Finset.range d,
      blindBlockCoefficient a R r m (source v) raw allow (test (fun c => source v c.val))
        (fun j => source v (blindResidueAddress a r j)) j*
          kernelLetterSign (source v (blindResidueAddress a r j))|} ≤
      (2*(d+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-b^2/(2*(d : ℝ)))) := by
  intro d source
  let P (x : ℕ → Fin 2) := b < |∑ j ∈ Finset.range d,
    blindBlockCoefficient a R r m x raw allow (test (fun c => x c.val))
      (fun j => x (blindResidueAddress a r j)) j*kernelLetterSign (x (blindResidueAddress a r j))|
  have hlocal (x y : ℕ → Fin 2) (h : ∀ i < H, x i = y i) : P x ↔ P y := by
    have htest' : (fun c : blindResidueOutside H a R r => x c.val) = fun c => y c.val := by
      funext c
      exact h _ (Finset.mem_range.mp (Finset.mem_filter.mp c.property).1)
    have hsum : (∑ j ∈ Finset.range d, blindBlockCoefficient a R r m x raw allow
        (test (fun c => x c.val)) (fun j => x (blindResidueAddress a r j)) j*
        kernelLetterSign (x (blindResidueAddress a r j))) =
        ∑ j ∈ Finset.range d, blindBlockCoefficient a R r m y raw allow
        (test (fun c => y c.val)) (fun j => y (blindResidueAddress a r j)) j*
        kernelLetterSign (y (blindResidueAddress a r j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjd := Finset.mem_range.mp hj
      have hj' : blindResidueAddress a r j < H := ((blindResidueAddress_lt a R r j hr).2 hjd).trans_le (by omega)
      rw [h _ hj',htest']
      congr 1
      apply blindBlockCoefficient_source_congr a R r m x (fun j => x (blindResidueAddress a r j))
        y (fun j => y (blindResidueAddress a r j)) raw allow _
      intro c hc
      unfold blindBlockSource
      split
      next H' =>
        have hc' : blindResidueAddress a r ((c-a)/3) = c := by
          have he := Nat.mod_add_div (c-a) 3
          rw [H'.2.2] at he
          unfold blindResidueAddress
          omega
        dsimp only
        rw [hc',h c (hc.trans_le hH)]
      next _ => exact h c (hc.trans_le hH)
    unfold P
    rw [hsum]
  have he : {x : ℕ → Fin 2 | P x} = {x | P (source (fun i : Fin H => x i.val))} := by
    ext x
    apply hlocal
    intro i hi
    simp only [source,finiteEmissionDraws,dite_eq_left hi]
  have H' := blindResidue_fiber_tail H a R r m hH hr raw allow test htest b hb
  change fairRootLaw ℕ {x | P x} ≤ _ at H'
  rw [he,fairRoot_finiteVector_event H (fun v : Fin H → Fin 2 => P (source v))] at H'
  exact H'

end
end Agafonov.Algthermo.Heads
