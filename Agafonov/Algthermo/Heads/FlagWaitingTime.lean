module
public import Agafonov.Algthermo.Heads.FairBinomialAtoms
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Mathlib.Data.Finset.Powerset
@[expose] public section

/-!
# Atoms of the flag waiting time

The flag-and-copy construction of *Selection-based multi-head
Kamae–Weiss* (§3.7.2) bounds the distance to the preceding flag of a
given rank. The atom at the final flag is the usual negative-binomial
mass, obtained by counting the patterns on the preceding coordinates.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private def earlyOnes {m : ℕ} (w : Fin (m+1) → Fin 2) : Finset (Fin m) :=
  Finset.univ.filter (fun i => w i.castSucc = 1)

private def waitingWords (m j : ℕ) : Finset (Fin (m+1) → Fin 2) :=
  Finset.univ.filter (fun w => w (Fin.last m) = 1 ∧ (earlyOnes w).card = j)

private theorem waitingWords_card (m j : ℕ) : (waitingWords m j).card = m.choose j := by
  have hcard : (Finset.powersetCard j (Finset.univ : Finset (Fin m))).card = m.choose j := by
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_bij (fun w _ => earlyOnes w)
  · intro w hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hw).2.2⟩
  · intro u hu v hv he
    funext i
    refine Fin.lastCases ?_ (fun x => ?_) i
    · exact (Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hv).2.1.symm
    · have h := Iff.of_eq (congrArg (fun t : Finset (Fin m) => x ∈ t) he)
      simp only [earlyOnes, Finset.mem_filter, Finset.mem_univ, true_and] at h
      generalize u x.castSucc = a at h ⊢
      generalize v x.castSucc = b at h ⊢
      fin_cases a <;> fin_cases b <;> simp_all
  · intro t ht
    let w : Fin (m+1) → Fin 2 := Fin.lastCases 1 (fun i => if i ∈ t then 1 else 0)
    have hlast : w (Fin.last m) = 1 := by simp [w]
    have hset : earlyOnes w = t := by
      ext i
      by_cases hi : i ∈ t <;> simp [earlyOnes,w,hi]
    refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlast,?_⟩,hset⟩
    rw [hset]
    exact (Finset.mem_powersetCard.mp ht).2

/-- The probability that the last of `m+1` distinct queried flags is
one and that exactly `j` preceding flags are one. The query order
may run backward in physical time. -/
theorem fairFlags_wait_mass {I : Type*} [DecidableEq I] (m j : ℕ)
    (addr : Fin (m+1) → I) (hi : Function.Injective addr) :
    fairRootLaw I {z | z (addr (Fin.last m)) = 1 ∧
      (Finset.univ.filter (fun i : Fin m => z (addr i.castSucc) = 1)).card = j} =
        (m.choose j : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^(m+1) := by
  let E (w : Fin (m+1) → Fin 2) := {z : I → Fin 2 | ∀ i, z (addr i) = w i}
  have hE (w : Fin (m+1) → Fin 2) : fairRootLaw I (E w) = ((2 : ℝ≥0∞)⁻¹)^(m+1) := by
    simpa only [E,Fintype.card_fin] using fairRoot_injective_mass addr w hi
  have hunion : {z | z (addr (Fin.last m)) = 1 ∧
      (Finset.univ.filter (fun i : Fin m => z (addr i.castSucc) = 1)).card = j} =
      ⋃ w ∈ waitingWords m j, E w := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hz
      exact ⟨fun i => z (addr i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩, fun _ => rfl⟩
    · rintro ⟨w,hw,he⟩
      have hw' := (Finset.mem_filter.mp hw).2
      have Hz : (fun i => z (addr i)) = w := funext he
      simpa only [← Hz, earlyOnes] using hw'
  have hmeas (w : Fin (m+1) → Fin 2) : MeasurableSet (E w) := by
    have hm : Measurable (fun z : I → Fin 2 => fun i => z (addr i)) :=
      Measurable.of_eval (fun i => measurable_pi_apply (addr i))
    have he : E w = (fun z => fun i => z (addr i)) ⁻¹' {w} := by
      ext z
      exact ⟨fun h => funext h, fun h => congrFun h⟩
    rw [he]
    exact hm (measurableSet_singleton _)
  have hdis : ((waitingWords m j : Finset (Fin (m+1) → Fin 2)) : Set _).PairwiseDisjoint E := by
    intro w _ w' _ hn
    exact Set.disjoint_left.mpr (fun z hz hz' => hn (funext (fun i => (hz i).symm.trans (hz' i))))
  rw [hunion, measure_biUnion_finset hdis (fun w _ => hmeas w)]
  simp only [hE, Finset.sum_const, nsmul_eq_mul, waitingWords_card]

/-- In the support of the wait for the `κ`-th one, each atom is at
most `1/√κ`. -/
theorem fairFlags_wait_atom_le {I : Type*} [DecidableEq I] (m κ : ℕ) (hκ : 0 < κ)
    (addr : Fin (m+1) → I) (hi : Function.Injective addr) :
    fairRootLaw I {z | z (addr (Fin.last m)) = 1 ∧
      (Finset.univ.filter (fun i : Fin m => z (addr i.castSucc) = 1)).card = κ-1} ≤
        ENNReal.ofReal (1 / Real.sqrt (κ : ℝ)) := by
  rw [fairFlags_wait_mass m (κ-1) addr hi]
  by_cases hm : κ-1 ≤ m
  · have hmk : (κ : ℝ) ≤ m+1 := by exact_mod_cast (show κ ≤ m+1 by omega)
    have hκR : (0 : ℝ) < κ := Nat.cast_pos.mpr hκ
    have hs := fair_binomial_atom_le m (κ-1)
    have hbound : (m.choose (κ-1) : ℝ) / 2^(m+1) ≤ 1 / Real.sqrt (κ : ℝ) := by
      have hmono : 2/((m : ℝ)+1) ≤ 2/(κ : ℝ) := by gcongr
      have hhalf : Real.sqrt (2/(κ : ℝ)) / 2 ≤ 1 / Real.sqrt (κ : ℝ) := by
        have hpos := Real.sqrt_pos.2 hκR
        apply (le_div_iff₀ hpos).2
        rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity : 0 ≤ 2/(κ : ℝ))]
        rw [div_mul_cancel₀ _ hκR.ne']
        have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith only [h, Real.sqrt_nonneg 2]
      rw [pow_succ, ← div_div]
      exact (div_le_div_of_nonneg_right (hs.trans (Real.sqrt_le_sqrt hmono)) (by norm_num)).trans hhalf
    have H := ENNReal.ofReal_le_ofReal hbound
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow] at H
    exact H
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]

end
end Agafonov.Algthermo.Heads
