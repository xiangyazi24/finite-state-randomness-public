module
public import Agafonov.Kamae1973.AbramovFiniteEntropyTools
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Finite empirical conditioning and deterministic factors

An empirical conditional entropy is represented by a normalized finite
joint law on the contexts actually observed in the sample. Deterministic
coarsening follows from finite strong subadditivity.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Empirical conditional entropy in bits for an arbitrary observation type. -/
def empiricalContextBits {A D : Type*}
    (v : ℕ → A) (c : ℕ → D) (N : ℕ) : ℝ := by
  classical
  let I := Finset.Icc 1 N
  exact (∑ t ∈ I, Real.logb 2
    (((I.filter (fun u => c u = c t)).card : ℝ) /
      (I.filter (fun u => c u = c t ∧ v u = v t)).card)) / N

private def sampleCount {D : Type*} [DecidableEq D]
    (c : ℕ → D) (N : ℕ) (a : D) : ℕ :=
  ((Finset.Icc 1 N).filter (fun t => c t = a)).card

private def sampleMass {D : Type*} [DecidableEq D]
    (c : ℕ → D) (N : ℕ) (a : D) : ℝ :=
  (sampleCount c N a : ℝ) / (N : ℝ)

private theorem sampleInterval_card (N : ℕ) (hN : 0 < N) :
    (Finset.Icc 1 N).card = N := by
  rw [Nat.card_Icc]
  omega

private theorem sampleCount_pos {D : Type*} [DecidableEq D]
    (c : ℕ → D) (N t : ℕ) (ht : t ∈ Finset.Icc 1 N) :
    0 < sampleCount c N (c t) := by
  unfold sampleCount
  exact Finset.card_pos.mpr
    ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩

private theorem sampleMean {D : Type*} [Fintype D] [DecidableEq D]
    (c : ℕ → D) (N : ℕ) (g : D → ℝ) :
    (∑ a : D, (sampleCount c N a : ℝ) * g a) =
      ∑ t ∈ Finset.Icc 1 N, g (c t) := by
  classical
  let I := Finset.Icc 1 N
  have hfib :
      (∑ a : D, ∑ t ∈ I.filter (fun t => c t = a), g (c t)) =
        ∑ t ∈ I, g (c t) := by
    exact Finset.sum_fiberwise_of_maps_to
      (s := I) (t := (Finset.univ : Finset D))
      (fun _ _ => Finset.mem_univ _) (fun t => g (c t))
  calc
    (∑ a : D, (sampleCount c N a : ℝ) * g a) =
        ∑ a : D, ∑ t ∈ I.filter (fun t => c t = a), g (c t) := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        (sampleCount c N a : ℝ) * g a =
            ∑ _t ∈ I.filter (fun t => c t = a), g a := by
          simp [sampleCount, I, nsmul_eq_mul]
        _ = ∑ t ∈ I.filter (fun t => c t = a), g (c t) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [(Finset.mem_filter.mp ht).2]
    _ = ∑ t ∈ I, g (c t) := hfib

private theorem sampleMass_sum {D : Type*} [Fintype D] [DecidableEq D]
    (c : ℕ → D) (N : ℕ) (hN : 0 < N) :
    (∑ a : D, sampleMass c N a) = 1 := by
  classical
  let I := Finset.Icc 1 N
  have hfib :=
    Finset.card_eq_sum_card_fiberwise
      (s := I) (t := (Finset.univ : Finset D)) (f := c)
      (fun _ _ => Finset.mem_univ _)
  have hcounts : (∑ a : D, sampleCount c N a) = N := by
    change (∑ a : D, (I.filter (fun t => c t = a)).card) = N
    exact hfib.symm.trans (sampleInterval_card N hN)
  have hNne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hN)
  calc
    (∑ a : D, sampleMass c N a) =
        (∑ a : D, (sampleCount c N a : ℝ)) / (N : ℝ) := by
      simp only [sampleMass, Finset.sum_div]
    _ = (N : ℝ) / (N : ℝ) := by
      rw [← Nat.cast_sum, hcounts]
    _ = 1 := div_self hNne

private theorem sampleEntropy_formula {D : Type*}
    [Fintype D] [DecidableEq D]
    (c : ℕ → D) (N : ℕ) (hN : 0 < N) :
    finiteLawEntropy (sampleMass c N) =
      Real.log (N : ℝ) -
        (∑ t ∈ Finset.Icc 1 N,
          Real.log (sampleCount c N (c t) : ℝ)) / (N : ℝ) := by
  classical
  let I := Finset.Icc 1 N
  have hI : I.card = N := sampleInterval_card N hN
  have hNne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hN)
  have hmean :
      (∑ a : D, sampleMass c N a * Real.log (sampleMass c N a)) =
        (∑ t ∈ I, Real.log (sampleMass c N (c t))) / (N : ℝ) := by
    calc
      (∑ a : D, sampleMass c N a * Real.log (sampleMass c N a)) =
          ∑ a : D,
            ((sampleCount c N a : ℝ) * Real.log (sampleMass c N a)) /
              (N : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        unfold sampleMass
        ring
      _ = (∑ a : D,
            (sampleCount c N a : ℝ) * Real.log (sampleMass c N a)) /
              (N : ℝ) := by rw [Finset.sum_div]
      _ = _ := by rw [sampleMean]
  have hlog (t : ℕ) (ht : t ∈ I) :
      Real.log (sampleMass c N (c t)) =
        Real.log (sampleCount c N (c t) : ℝ) - Real.log (N : ℝ) := by
    have hc : (sampleCount c N (c t) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (sampleCount_pos c N t ht))
    unfold sampleMass
    rw [Real.log_div hc hNne]
  have hsum :
      (∑ t ∈ I, Real.log (sampleMass c N (c t))) =
        (∑ t ∈ I, Real.log (sampleCount c N (c t) : ℝ)) -
          (N : ℝ) * Real.log (N : ℝ) := by
    calc
      _ = ∑ t ∈ I,
            (Real.log (sampleCount c N (c t) : ℝ) - Real.log (N : ℝ)) :=
          Finset.sum_congr rfl (fun t ht => hlog t ht)
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, hI]
  calc
    finiteLawEntropy (sampleMass c N) =
        -(∑ a : D, sampleMass c N a * Real.log (sampleMass c N a)) := by
      simp only [finiteLawEntropy, Real.negMulLog_eq_neg, Finset.sum_neg_distrib]
    _ = -((∑ t ∈ I, Real.log (sampleMass c N (c t))) / (N : ℝ)) := by
      rw [hmean]
    _ = _ := by
      rw [hsum]
      field_simp [hNne]
      ring

private theorem sampleJoint_marginal {D B : Type*}
    [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
    (c : ℕ → D) (z : ℕ → B) (N : ℕ) :
    finiteFstMarginal (sampleMass (fun t => (c t, z t)) N) =
      sampleMass c N := by
  classical
  let I := Finset.Icc 1 N
  have hcounts (a : D) :
      (∑ b : B, sampleCount (fun t => (c t, z t)) N (a, b)) =
        sampleCount c N a := by
    let S := I.filter (fun t => c t = a)
    have hfib :=
      Finset.card_eq_sum_card_fiberwise
        (s := S) (t := (Finset.univ : Finset B)) (f := z)
        (fun _ _ => Finset.mem_univ _)
    calc
      _ = ∑ b : B, (S.filter (fun t => z t = b)).card := by
        apply Finset.sum_congr rfl
        intro b _
        apply congrArg Finset.card
        ext t
        simp [S, I, Prod.mk.injEq, and_assoc, and_left_comm, and_comm]
      _ = S.card := hfib.symm
      _ = sampleCount c N a := rfl
  funext a
  change (∑ b : B, sampleMass (fun t => (c t, z t)) N (a, b)) =
    sampleMass c N a
  unfold sampleMass
  rw [← Finset.sum_div, ← Nat.cast_sum, hcounts]

private theorem sampleJoint_coarsen {D C B : Type*}
    [Fintype D] [Fintype C] [Fintype B]
    [DecidableEq D] [DecidableEq C] [DecidableEq B]
    (f : D → C) (c : ℕ → D) (z : ℕ → B) (N : ℕ) :
    Kamae1973.finiteJointCoarsen f
        (sampleMass (fun t => (c t, z t)) N) =
      sampleMass (fun t => (f (c t), z t)) N := by
  classical
  funext cb
  rcases cb with ⟨a, b⟩
  let I := Finset.Icc 1 N
  let S := I.filter (fun t => f (c t) = a ∧ z t = b)
  have hfib :=
    Finset.card_eq_sum_card_fiberwise
      (s := S) (t := (Finset.univ : Finset D)) (f := c)
      (fun _ _ => Finset.mem_univ _)
  have hcounts :
      (∑ d : D,
        if f d = a then sampleCount (fun t => (c t, z t)) N (d, b)
        else 0) = S.card := by
    rw [hfib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : f d = a
    · simp only [ite_eq_left hd]
      change
        ((Finset.Icc 1 N).filter (fun t => (c t, z t) = (d, b))).card =
          (S.filter (fun t => c t = d)).card
      apply congrArg Finset.card
      ext t
      constructor
      · intro ht
        rcases Finset.mem_filter.mp ht with ⟨htI, hpair⟩
        obtain ⟨hcd, hzb⟩ := Prod.mk.inj hpair
        apply Finset.mem_filter.mpr
        refine ⟨?_, hcd⟩
        apply Finset.mem_filter.mpr
        exact ⟨htI, (congrArg f hcd).trans hd, hzb⟩
      · intro ht
        rcases Finset.mem_filter.mp ht with ⟨htS, hcd⟩
        rcases Finset.mem_filter.mp htS with ⟨htI, hpair⟩
        apply Finset.mem_filter.mpr
        exact ⟨htI, Prod.ext hcd hpair.2⟩
    · simp only [ite_eq_right hd]
      have hempty : S.filter (fun t => c t = d) = ∅ := by
        ext t
        constructor
        · intro ht
          rcases Finset.mem_filter.mp ht with ⟨htS, hcd⟩
          have hfa : f (c t) = a := (Finset.mem_filter.mp htS).2.1
          exact False.elim (hd ((congrArg f hcd).symm.trans hfa))
        · intro ht
          simp at ht
      rw [hempty]
      rfl
  unfold Kamae1973.finiteJointCoarsen
  calc
    _ = (∑ d : D,
          (if f d = a then
            (sampleCount (fun t => (c t, z t)) N (d, b) : ℝ)
            else 0)) / (N : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : f d = a
      · simp [hd, sampleMass]
      · simp [hd]
    _ = (S.card : ℝ) / (N : ℝ) := by
      have hcast :
          (∑ d : D,
            (if f d = a then
              (sampleCount (fun t => (c t, z t)) N (d, b) : ℝ)
              else 0)) =
            ((∑ d : D,
              if f d = a then
                sampleCount (fun t => (c t, z t)) N (d, b)
              else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : f d = a
        · simp only [ite_eq_left hd]
        · simp only [ite_eq_right hd, Nat.cast_zero]
      rw [hcast, hcounts]
    _ = _ := by
      simp only [sampleMass, sampleCount]
      have hs :
          (I.filter (fun t => (f (c t), z t) = (a, b))) = S := by
        ext t
        simp [S, Prod.mk.injEq]
      rw [hs]

private theorem empiricalBits_table {D B : Type*}
    [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
    (c : ℕ → D) (z : ℕ → B) (N : ℕ) (hN : 0 < N) :
    empiricalContextBits z c N =
      finiteConditionalEntropy (sampleMass (fun t => (c t, z t)) N) /
        Real.log 2 := by
  classical
  let I := Finset.Icc 1 N
  let joint := fun t => (c t, z t)
  have hmargin := sampleJoint_marginal c z N
  have hjoint := sampleEntropy_formula joint N hN
  have hcontext := sampleEntropy_formula c N hN
  have hlog (t : ℕ) (ht : t ∈ I) :
      Real.logb 2
        (((I.filter (fun u => c u = c t)).card : ℝ) /
          (I.filter (fun u => c u = c t ∧ z u = z t)).card) =
        (Real.log (sampleCount c N (c t) : ℝ) -
          Real.log (sampleCount joint N (joint t) : ℝ)) /
          Real.log 2 := by
    have hctx : (sampleCount c N (c t) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (sampleCount_pos c N t ht))
    have hpair : (sampleCount joint N (joint t) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (sampleCount_pos joint N t ht))
    have hp :
        (I.filter (fun u => c u = c t ∧ z u = z t)).card =
          sampleCount joint N (joint t) := by
      apply congrArg Finset.card
      ext u
      simp [joint, I, Prod.mk.injEq]
    rw [hp]
    change Real.logb 2
      ((sampleCount c N (c t) : ℝ) /
        (sampleCount joint N (joint t) : ℝ)) = _
    rw [Real.logb, Real.log_div hctx hpair]
  have hsums :
      (∑ t ∈ I,
        (Real.log (sampleCount c N (c t) : ℝ) -
          Real.log (sampleCount joint N (joint t) : ℝ))) =
        (∑ t ∈ I, Real.log (sampleCount c N (c t) : ℝ)) -
          (∑ t ∈ I, Real.log (sampleCount joint N (joint t) : ℝ)) := by
    rw [Finset.sum_sub_distrib]
  have hdefinition :
      empiricalContextBits z c N =
        (∑ t ∈ I, Real.logb 2
          (((I.filter (fun u => c u = c t)).card : ℝ) /
            (I.filter (fun u => c u = c t ∧ z u = z t)).card)) / N := by
    dsimp only [empiricalContextBits]
    apply congrArg (fun v : ℝ => v / (N : ℝ))
    apply Finset.sum_congr rfl
    intro t _
    apply congrArg (Real.logb 2)
    apply congrArg₂ (fun x y : ℝ => x / y)
    · apply congrArg (fun n : ℕ => (n : ℝ))
      apply congrArg Finset.card
      ext u
      simp only [Finset.mem_filter]
      rfl
    · apply congrArg (fun n : ℕ => (n : ℝ))
      apply congrArg Finset.card
      ext u
      simp only [Finset.mem_filter]
      rfl
  rw [hdefinition]
  calc
    _ = (∑ t ∈ I,
          (Real.log (sampleCount c N (c t) : ℝ) -
            Real.log (sampleCount joint N (joint t) : ℝ)) /
              Real.log 2) / (N : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      exact hlog t ht
    _ = ((∑ t ∈ I, Real.log (sampleCount c N (c t) : ℝ)) -
          (∑ t ∈ I, Real.log (sampleCount joint N (joint t) : ℝ))) /
            (N : ℝ) / Real.log 2 := by
      rw [← Finset.sum_div I
        (fun t => Real.log (sampleCount c N (c t) : ℝ) -
          Real.log (sampleCount joint N (joint t) : ℝ)) (Real.log 2), hsums]
      ring
    _ = _ := by
      unfold finiteConditionalEntropy
      rw [hmargin, hjoint, hcontext]
      ring

/-- Coarsening a finite-valued empirical context can only increase the
empirical conditional entropy of the observed letter. -/
private theorem empiricalBits_finiteFactor {D C B : Type*}
    [Fintype D] [Fintype C] [Fintype B]
    [DecidableEq D] [DecidableEq C] [DecidableEq B]
    (z : ℕ → B) (c : ℕ → D) (f : D → C) (N : ℕ) :
    empiricalContextBits z c N ≤
      empiricalContextBits z (fun t => f (c t)) N := by
  classical
  by_cases hzero : N = 0
  · subst N
    simp [empiricalContextBits]
  · have hN : 0 < N := Nat.pos_of_ne_zero hzero
    let p : D × B → ℝ :=
      sampleMass (fun t => (c t, z t)) N
    have hp0 : ∀ db : D × B, 0 ≤ p db := by
      intro db
      change 0 ≤ (sampleCount (fun t => (c t, z t)) N db : ℝ) / (N : ℝ)
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp1 : (∑ db : D × B, p db) = 1 :=
      sampleMass_sum (fun t => (c t, z t)) N hN
    have hdata :=
      Kamae1973.finiteConditionalEntropy_le_coarsen f p hp0 hp1
    have hident := sampleJoint_coarsen f c z N
    change Kamae1973.finiteJointCoarsen f p =
      sampleMass (fun t => (f (c t), z t)) N at hident
    rw [hident] at hdata
    rw [empiricalBits_table c z N hN,
      empiricalBits_table (fun t => f (c t)) z N hN]
    exact div_le_div_of_nonneg_right hdata
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- Equal context fibers on the empirical sample give the same
conditional entropy, regardless of the ambient context types. -/
private theorem empiricalBits_congrFibers {A C D : Type*}
    (z : ℕ → A) (c : ℕ → C) (d : ℕ → D) (N : ℕ)
    (h : ∀ u t, u ∈ Finset.Icc 1 N → t ∈ Finset.Icc 1 N →
      (c u = c t ↔ d u = d t)) :
    empiricalContextBits z c N = empiricalContextBits z d N := by
  classical
  unfold empiricalContextBits
  apply congrArg (fun v : ℝ => v / (N : ℝ))
  apply Finset.sum_congr rfl
  intro t ht
  have hcoarse :
      (Finset.Icc 1 N).filter (fun u => c u = c t) =
        (Finset.Icc 1 N).filter (fun u => d u = d t) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hc⟩
      exact ⟨hu, (h u t hu ht).mp hc⟩
    · rintro ⟨hu, hd⟩
      exact ⟨hu, (h u t hu ht).mpr hd⟩
  have hjoint :
      (Finset.Icc 1 N).filter (fun u => c u = c t ∧ z u = z t) =
        (Finset.Icc 1 N).filter (fun u => d u = d t ∧ z u = z t) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hc, hz⟩
      exact ⟨hu, (h u t hu ht).mp hc, hz⟩
    · rintro ⟨hu, hd, hz⟩
      exact ⟨hu, (h u t hu ht).mpr hd, hz⟩
  rw [hcoarse, hjoint]

/-- Relabeling the sampled outcomes without changing equality of labels
preserves conditional entropy on the finite sample. -/
private theorem empiricalBits_congrLetters {A B D : Type*}
    (z : ℕ → A) (w : ℕ → B) (c : ℕ → D) (N : ℕ)
    (h : ∀ u t, u ∈ Finset.Icc 1 N → t ∈ Finset.Icc 1 N →
      (z u = z t ↔ w u = w t)) :
    empiricalContextBits z c N = empiricalContextBits w c N := by
  classical
  unfold empiricalContextBits
  apply congrArg (fun v : ℝ => v / (N : ℝ))
  apply Finset.sum_congr rfl
  intro t ht
  have heq :
      (Finset.Icc 1 N).filter (fun u => c u = c t ∧ z u = z t) =
        (Finset.Icc 1 N).filter (fun u => c u = c t ∧ w u = w t) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hc, hz⟩
      exact ⟨hu, hc, (h u t hu ht).mp hz⟩
    · rintro ⟨hu, hc, hw⟩
      exact ⟨hu, hc, (h u t hu ht).mpr hw⟩
  rw [heq]

/-- A deterministic factor of arbitrary empirical context values increases
conditional entropy: only the values observed at times 1 through N matter. -/
theorem empiricalBits_factor {A C D : Type*}
    (z : ℕ → A) (c : ℕ → D) (f : D → C) (N : ℕ) :
    empiricalContextBits z c N ≤
      empiricalContextBits z (fun t => f (c t)) N := by
  classical
  by_cases hzero : N = 0
  · subst N
    simp [empiricalContextBits]
  · have hN : 0 < N := Nat.pos_of_ne_zero hzero
    let I := Finset.Icc 1 N
    have hone : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    let Fine := I.image c
    let Coarse := I.image (fun t => f (c t))
    let Letters := I.image z
    let : Fintype Fine := inferInstance
    let : Fintype Coarse := inferInstance
    let : Fintype Letters := inferInstance
    let initialLetter : Letters :=
      ⟨z 1, Finset.mem_image.mpr ⟨1, hone, rfl⟩⟩
    let observed : ℕ → Letters := fun t =>
      if ht : t ∈ I then
        ⟨z t, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
      else initialLetter
    let initial : Fine := ⟨c 1, Finset.mem_image.mpr ⟨1, hone, rfl⟩⟩
    let d : ℕ → Fine := fun t =>
      if ht : t ∈ I then
        ⟨c t, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
      else initial
    let g : Fine → Coarse := fun a =>
      ⟨f a.1, by
        obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp a.2
        refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
        exact congrArg f heq⟩
    have hd (t : ℕ) (ht : t ∈ I) : (d t).1 = c t := by
      simp [d, ht]
    have hgf (t : ℕ) (ht : t ∈ I) : (g (d t)).1 = f (c t) := by
      exact congrArg f (hd t ht)
    have hfib : ∀ u t, u ∈ I → t ∈ I →
        (c u = c t ↔ d u = d t) := by
      intro u t hu ht
      constructor
      · intro heq
        apply Subtype.ext
        rw [hd u hu, hd t ht]
        exact heq
      · intro heq
        have hv := congrArg Subtype.val heq
        simpa only [hd u hu, hd t ht] using hv
    have hgfib : ∀ u t, u ∈ I → t ∈ I →
        (f (c u) = f (c t) ↔ g (d u) = g (d t)) := by
      intro u t hu ht
      constructor
      · intro heq
        apply Subtype.ext
        rw [hgf u hu, hgf t ht]
        exact heq
      · intro heq
        have hv := congrArg Subtype.val heq
        simpa only [hgf u hu, hgf t ht] using hv
    have hobserved (t : ℕ) (ht : t ∈ I) :
        (observed t).1 = z t := by
      simp [observed, ht]
    have hobservedFib : ∀ u t, u ∈ I → t ∈ I →
        (z u = z t ↔ observed u = observed t) := by
      intro u t hu ht
      constructor
      · intro heq
        apply Subtype.ext
        simpa only [hobserved u hu, hobserved t ht] using heq
      · intro heq
        have hv := congrArg Subtype.val heq
        simpa only [hobserved u hu, hobserved t ht] using hv
    have hleft :
        empiricalContextBits z c N = empiricalContextBits z d N :=
      empiricalBits_congrFibers z c d N hfib
    have hright :
        empiricalContextBits z (fun t => f (c t)) N =
          empiricalContextBits z (fun t => g (d t)) N :=
      empiricalBits_congrFibers z _ _ N hgfib
    have hlettersLeft :
        empiricalContextBits z d N = empiricalContextBits observed d N :=
      empiricalBits_congrLetters z observed d N hobservedFib
    have hlettersRight :
        empiricalContextBits z (fun t => g (d t)) N =
          empiricalContextBits observed (fun t => g (d t)) N :=
      empiricalBits_congrLetters z observed (fun t => g (d t)) N hobservedFib
    calc
      empiricalContextBits z c N = empiricalContextBits z d N := hleft
      _ = empiricalContextBits observed d N := hlettersLeft
      _ ≤ empiricalContextBits observed (fun t => g (d t)) N :=
        empiricalBits_finiteFactor observed d g N
      _ = empiricalContextBits z (fun t => g (d t)) N :=
        hlettersRight.symm
      _ = empiricalContextBits z (fun t => f (c t)) N := hright.symm

end

end Agafonov.Algthermo
