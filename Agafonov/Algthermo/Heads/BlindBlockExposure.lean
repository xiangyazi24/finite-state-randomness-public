module
public import Agafonov.Algthermo.Heads.BlindPredictableMaximum
public import Agafonov.Algthermo.Heads.BlindTargetWrite
@[expose] public section

/-!
# Predictable tests inside a fixed source interval

For the restricted blind separator (§2.4), freeze the raw
target and all source coordinates outside one residue in a
short interval. Earlier target writes and the present flanks
then depend only on earlier free coordinates or frozen letters.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Assign free independent letters at one residue of a fixed
source interval and keep all other source letters prescribed. -/
def blindBlockSource (a R r : ℕ) (fixed free : ℕ → Fin 2) (c : ℕ) : Fin 2 :=
  if a ≤ c ∧ c < a+R ∧ (c-a)%3 = r then free ((c-a)/3) else fixed c

private theorem blindBlockSource_below (a R r j : ℕ) (_hr : r < 3) (fixed u v : ℕ → Fin 2)
    (h : ∀ i < j, u i = v i) :
    ∀ c < a+r+3*j, blindBlockSource a R r fixed u c = blindBlockSource a R r fixed v c := by
  intro c hc
  unfold blindBlockSource
  split
  next H =>
    apply h
    have he := Nat.mod_add_div (c-a) 3
    rw [H.2.2] at he
    omega
  next => rfl

private theorem blindBlockSource_other (a R r j : ℕ) (_hr : r < 3) (fixed u v : ℕ → Fin 2)
    (c : ℕ) (hc : c%3 ≠ (a+r+3*j)%3) :
    blindBlockSource a R r fixed u c = blindBlockSource a R r fixed v c := by
  have h : ¬ (a ≤ c ∧ c < a+R ∧ (c-a)%3 = r) := by
    intro H
    have he := Nat.mod_add_div (c-a) 3
    rw [H.2.2] at he
    exact hc (by omega)
  rw [blindBlockSource,blindBlockSource,ite_eq_right h,ite_eq_right h]

/-- Bounded pre-read coefficient at one free source coordinate.
The test reads the rebuilt target prefix and the four-flank
qualification. Its remaining primitive inputs may be prescribed
in the test itself. -/
def blindBlockCoefficient (a R r m : ℕ) (fixed raw : ℕ → Fin 2)
    (allow : List (Fin 2) → ℕ → ℕ → Bool)
    (test : ℕ → ℕ → List (Fin 2) → Bool → ℝ) (u : ℕ → Fin 2) (j : ℕ) : ℝ :=
  let c := a+r+3*j
  let src := blindBlockSource a R r fixed u
  if h : c < a+R ∧ 2 ≤ c ∧ ∃ t, blindTargetSourceAt raw m t = some c then
    let t := Nat.find h.2.2
    let p := prefixList (blindTargetWrite raw src m (blindQualifiedTargetPermit raw src m allow)) t
    test c t p (blindFlankQualified src c)
  else 0

/-- The target replay may depend on any earlier free center.
The current center is still available as a fresh fair sign. -/
theorem blindBlockCoefficient_predictable (a R r m : ℕ) (hr : r < 3) (fixed raw : ℕ → Fin 2)
    (allow : List (Fin 2) → ℕ → ℕ → Bool) (test : ℕ → ℕ → List (Fin 2) → Bool → ℝ)
    (u v : ℕ → Fin 2) (j : ℕ) (h : ∀ i < j, u i = v i) :
    blindBlockCoefficient a R r m fixed raw allow test u j =
      blindBlockCoefficient a R r m fixed raw allow test v j := by
  let c := a+r+3*j
  unfold blindBlockCoefficient
  dsimp only
  split
  next H =>
    let t := Nat.find H.2.2
    have hc : blindTargetSourceAt raw m t = some c := Nat.find_spec H.2.2
    have hp := blindTargetWrite_prefix_below raw (blindBlockSource a R r fixed u)
      (blindBlockSource a R r fixed v) m t c allow hc (blindBlockSource_below a R r j hr fixed u v h)
    have hq := blindFlankQualified_congr_other_residues (blindBlockSource a R r fixed u)
      (blindBlockSource a R r fixed v) c H.2.1 (fun i hi => blindBlockSource_other a R r j hr fixed u v i hi)
    change test c t
      (prefixList (blindTargetWrite raw (blindBlockSource a R r fixed u) m
        (blindQualifiedTargetPermit raw (blindBlockSource a R r fixed u) m allow)) t)
      (blindFlankQualified (blindBlockSource a R r fixed u) c) =
      test c t
      (prefixList (blindTargetWrite raw (blindBlockSource a R r fixed v) m
        (blindQualifiedTargetPermit raw (blindBlockSource a R r fixed v) m allow)) t)
      (blindFlankQualified (blindBlockSource a R r fixed v) c)
    rw [hp,hq]
  next => rfl

/-- The signed test is small simultaneously at all prefixes
of the fixed physical source interval. -/
theorem blindBlockCoefficient_max_tail (a R r m : ℕ) (hr : r < 3) (fixed raw : ℕ → Fin 2)
    (allow : List (Fin 2) → ℕ → ℕ → Bool) (test : ℕ → ℕ → List (Fin 2) → Bool → ℝ)
    (htest : ∀ c t w b, |test c t w b| ≤ 1) (b : ℝ) (hb : 0 < b) :
    fairRootLaw ℕ {u | ∃ n ≤ R,
      b < |∑ j ∈ Finset.range n, blindBlockCoefficient a R r m fixed raw allow test u j*
        kernelLetterSign (u j)|} ≤
      (2*(R+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-b^2/(2*(R : ℝ)))) := by
  apply blindPredictable_prefix_sum_tail R _ _ _ b hb
  · intro u j
    unfold blindBlockCoefficient
    dsimp only
    split
    · exact htest _ _ _ _
    · norm_num
  · exact blindBlockCoefficient_predictable a R r m hr fixed raw allow test

end
end Agafonov.Algthermo.Heads
