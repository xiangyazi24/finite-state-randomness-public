import Agafonov.Kamae1973.ReturnGapMass
import Agafonov.Kamae1973.ReturnGapTails
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite shortage of completed returns

For Kamae (1973), Lemma 4.2 and formula (4.14), a shortage records the
stationary mass of an initial one for which fewer than a specified number
of past returns fit inside a given physical span. This module constructs
the finite approximation and proves its exhaustion of the return mass,
without any ergodicity assumption or exclusion of an all-zero component.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The finite physical-return shortage B_(p,R), using complete positive
gap lengths rather than excess lengths; Kamae (1973), (4.14). -/
noncomputable def returnShortageMass (μ : BlockFamily Bool)
    (p R : ℕ) : ℝ :=
  returnGapOneMass μ -
    ∑ d : Fin p → Fin (R + 1),
      if (∑ i : Fin p, ((d i).val + 1)) ≤ R then
        returnGapMass μ (fun i => (d i).val)
      else 0

/-- The finite set of excess-gap tuples whose positive-gap total is
at most the physical horizon R. -/
private noncomputable def returnShortageSet (p R : ℕ) :
    Finset (ReturnGapTuple p) :=
  (((Finset.univ : Finset (Fin p → Fin (R + 1))).filter
    (fun d => (∑ i : Fin p, ((d i).val + 1)) ≤ R)).image
      (fun d i => (d i).val))

private theorem returnShortageSet_mem_iff
    (p R : ℕ) (d : ReturnGapTuple p) :
    d ∈ returnShortageSet p R ↔
      (∑ i : Fin p, (d i + 1)) ≤ R := by
  classical
  unfold returnShortageSet
  constructor
  · intro h
    obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp h
    have hspan := (Finset.mem_filter.mp hv).2
    have hd : (fun i : Fin p => (v i).val) = d := hval
    subst d
    exact hspan
  · intro hspan
    let v : Fin p → Fin (R + 1) := fun i =>
      ⟨d i, by
        have hterm : d i + 1 ≤ ∑ j : Fin p, (d j + 1) := by
          apply Finset.single_le_sum
            (f := fun j : Fin p => d j + 1)
            (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        omega⟩
    refine Finset.mem_image.mpr ⟨v, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ v, ?_⟩
      simpa only [v, Fin.val_mk] using hspan
    · funext i
      rfl

private theorem returnShortageMass_eq_set_sum
    (μ : BlockFamily Bool) (p R : ℕ) :
    returnShortageMass μ p R =
      returnGapOneMass μ -
        ∑ d ∈ returnShortageSet p R, returnGapMass μ d := by
  classical
  let s : Finset (Fin p → Fin (R + 1)) :=
    (Finset.univ : Finset (Fin p → Fin (R + 1))).filter
      (fun v => (∑ i : Fin p, ((v i).val + 1)) ≤ R)
  let embed : (Fin p → Fin (R + 1)) → ReturnGapTuple p :=
    fun v i => (v i).val
  have hinj : Function.Injective embed := by
    intro v w h
    funext i
    apply Fin.ext
    exact congrFun h i
  have himage :
      (∑ d ∈ s.image embed, returnGapMass μ d) =
        ∑ v ∈ s, returnGapMass μ (embed v) :=
    Finset.sum_image (fun v _ w _ h => hinj h)
  have hfilter :
      (∑ v : Fin p → Fin (R + 1),
          if (∑ i : Fin p, ((v i).val + 1)) ≤ R then
            returnGapMass μ (embed v) else 0) =
        ∑ v ∈ s, returnGapMass μ (embed v) := by
    dsimp [s]
    rw [Finset.sum_filter]
  unfold returnShortageMass
  change returnGapOneMass μ -
      (∑ v : Fin p → Fin (R + 1),
        if (∑ i : Fin p, ((v i).val + 1)) ≤ R then
          returnGapMass μ (embed v) else 0) =
      returnGapOneMass μ -
        (∑ d ∈ s.image embed, returnGapMass μ d)
  rw [hfilter, himage]

private theorem returnShortageSet_mono (p : ℕ) :
    Monotone (returnShortageSet p) := by
  intro R T hRT d hd
  apply (returnShortageSet_mem_iff p T d).2
  exact (returnShortageSet_mem_iff p R d).1 hd |>.trans hRT

private theorem returnShortageSet_cofinal
    (p : ℕ) (s : Finset (ReturnGapTuple p)) :
    ∃ R : ℕ, s ⊆ returnShortageSet p R := by
  classical
  let R := s.sup (fun d : ReturnGapTuple p =>
    ∑ i : Fin p, (d i + 1))
  refine ⟨R, ?_⟩
  intro d hd
  apply (returnShortageSet_mem_iff p R d).2
  exact Finset.le_sup (f := fun d : ReturnGapTuple p => ∑ i : Fin p, (d i + 1)) hd

/-- Shortage is nonnegative: every physically admissible finite return
tuple belongs to the summable complete return law; Kamae (1973), (4.14). -/
theorem returnShortageMass_nonneg
    (μ : BlockFamily Bool) (p R : ℕ) :
    0 ≤ returnShortageMass μ p R := by
  rw [returnShortageMass_eq_set_sum]
  have hle :
      (∑ d ∈ returnShortageSet p R, returnGapMass μ d) ≤
        returnGapOneMass μ := by
    calc
      (∑ d ∈ returnShortageSet p R, returnGapMass μ d) ≤
          ∑' d : ReturnGapTuple p, returnGapMass μ d :=
        (returnGapMass_summable μ p).sum_le_tsum
          (returnShortageSet p R)
          (fun d _ => returnGapMass_nonneg μ d)
      _ = returnGapOneMass μ := returnGapMass_total μ p
  exact sub_nonneg.mpr hle

/-- A shortage cannot exceed the mass of one at the initial coordinate;
Kamae (1973), (4.14). -/
theorem returnShortageMass_le_oneMass
    (μ : BlockFamily Bool) (p R : ℕ) :
    returnShortageMass μ p R ≤ returnGapOneMass μ := by
  rw [returnShortageMass_eq_set_sum]
  have hsum :
      0 ≤ ∑ d ∈ returnShortageSet p R, returnGapMass μ d :=
    Finset.sum_nonneg (fun d _ => returnGapMass_nonneg μ d)
  exact sub_le_self _ hsum

/-- There is no shortage if no earlier return is required;
Kamae (1973), (4.14). -/
theorem returnShortageMass_empty
    (μ : BlockFamily Bool) (R : ℕ) :
    returnShortageMass μ 0 R = 0 := by
  classical
  letI : Fintype (ReturnGapTuple 0) :=
    Fintype.ofSubsingleton (fun i : Fin 0 => i.elim0)
  have hall : returnShortageSet 0 R = Finset.univ := by
    ext d
    rw [returnShortageSet_mem_iff]
    exact iff_of_true (by simp) (Finset.mem_univ d)
  have hfinite :
      (∑ d ∈ returnShortageSet 0 R, returnGapMass μ d) =
        (∑' d : ReturnGapTuple 0, returnGapMass μ d) := by
    rw [hall]
    exact (tsum_fintype _).symm
  rw [returnShortageMass_eq_set_sum, hfinite,
    returnGapMass_empty μ, sub_self]

/-- A longer physical horizon only decreases the shortage;
Kamae (1973), (4.14). -/
theorem returnShortageMass_antitone
    (μ : BlockFamily Bool) (p : ℕ) :
    Antitone (returnShortageMass μ p) := by
  intro R T hRT
  have hsubset :
      returnShortageSet p R ⊆ returnShortageSet p T :=
    returnShortageSet_mono p hRT
  have hle :
      (∑ d ∈ returnShortageSet p R, returnGapMass μ d) ≤
        (∑ d ∈ returnShortageSet p T, returnGapMass μ d) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun d _ _ => returnGapMass_nonneg μ d)
  rw [returnShortageMass_eq_set_sum, returnShortageMass_eq_set_sum]
  exact sub_le_sub_left hle _

/-- Every fixed finite number of past returns lies within a sufficiently
large physical horizon, in the sense that the shortage mass tends to zero.
This is the quantitative backward non-escape claim of Kamae (1973),
(4.14), including stationary laws with a possible all-zero component. -/
theorem returnShortageMass_tendsto_zero
    (μ : BlockFamily Bool) (p : ℕ) :
    Tendsto (returnShortageMass μ p) atTop (𝓝 0) := by
  have hsets :
      Tendsto (returnShortageSet p) atTop
        (atTop : Filter (Finset (ReturnGapTuple p))) := by
    apply tendsto_atTop.2
    intro s
    obtain ⟨R, hR⟩ := returnShortageSet_cofinal p s
    exact Filter.eventually_atTop.2
      ⟨R, fun T hRT => hR.trans (returnShortageSet_mono p hRT)⟩
  have hsum :
      Tendsto
        (fun R => ∑ d ∈ returnShortageSet p R, returnGapMass μ d)
        atTop (𝓝 (∑' d : ReturnGapTuple p, returnGapMass μ d)) :=
    (returnGapMass_summable μ p).hasSum.comp hsets
  have hdiff :
      Tendsto
        (fun R =>
          returnGapOneMass μ -
            ∑ d ∈ returnShortageSet p R, returnGapMass μ d)
        atTop
        (𝓝 (returnGapOneMass μ -
          ∑' d : ReturnGapTuple p, returnGapMass μ d)) :=
    tendsto_const_nhds.sub hsum
  rw [returnGapMass_total μ p, sub_self] at hdiff
  have hfun : returnShortageMass μ p = fun R =>
      returnGapOneMass μ - ∑ d ∈ returnShortageSet p R, returnGapMass μ d :=
    funext (returnShortageMass_eq_set_sum μ p)
  rw [hfun]
  exact hdiff

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnShortageMass_nonneg
#print axioms Agafonov.Kamae1973.returnShortageMass_le_oneMass
#print axioms Agafonov.Kamae1973.returnShortageMass_empty
#print axioms Agafonov.Kamae1973.returnShortageMass_antitone
#print axioms Agafonov.Kamae1973.returnShortageMass_tendsto_zero
