import Agafonov.Algthermo.SelectorRecurrentClass
import Agafonov.Algthermo.AdaptiveStateDensity
import Agafonov.AdaptiveEmbedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Positive lower speed of the gap clock

Record the previous movement bit in the finite control, without
changing the trajectory. An unbounded gap forces a recurrent stop
state. Positive lower density of recurrent states then bounds the
gap from below by a positive multiple of physical time.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

/-- Finite control recording the last hold decision. The initial
marker is false, since no physical step has yet occurred. -/
def trailerHoldRecorder {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) :
    AdaptiveMultiheadGambler (Fin b) (Fin q × Bool) 1 where
  alphabet_card := G.alphabet_card
  start := (G.start,false)
  step s obs a :=
    let z := G.step s.1 obs a
    ((z.1, !(z.2 0)), z.2)
  bet s a := G.bet s.1 a
  bet_nonneg s a := G.bet_nonneg s.1 a
  bet_sum s := G.bet_sum s.1

/-- The marker at positive time records precisely the preceding hold. -/
def trailerHoldMarker {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) : ℕ → Bool
  | 0 => false
  | n+1 => !(trailerAdvance G x n)

/-- Recording the hold bit leaves every original state and address unchanged. -/
theorem trailerHoldRecorder_run {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    (trailerHoldRecorder G).run x n =
      ((G.betState x n, trailerHoldMarker G x n), (G.run x n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact congrArg
        (fun st : (Fin q × Bool) × (Fin 1 → ℕ) =>
          let z := (trailerHoldRecorder G).step st.1 (fun i => x (st.2 i)) (x n)
          (z.1,fun i => st.2 i+(z.2 i).toNat)) ih

/-- The gap increases by one exactly when the current step holds the trailer. -/
theorem trailerGap_hold_step {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    trailerGap G x (n+1) =
      trailerGap G x n + (if trailerAdvance G x n = false then 1 else 0) := by
  have hstep : G.position x (n+1) 0 =
      G.position x n 0 + (trailerAdvance G x n).toNat :=
    trailerPosition_succ G x n
  unfold trailerGap
  rw [hstep]
  have hp : G.position x n 0 ≤ n := G.position_le x n 0
  cases trailerAdvance G x n with
  | false =>
      change n + 1 - (G.position x n 0 + 0) = n - G.position x n 0 + 1
      omega
  | true =>
      change n + 1 - (G.position x n 0 + 1) = n - G.position x n 0 + 0
      omega

/-- The cumulative count of preceding hold markers equals the gap,
with the exact one-step shift between the two clocks. -/
theorem trailerGap_eq_holdCount {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    retained (fun t => trailerHoldMarker G x t = true) (n+1) =
      trailerGap G x n := by
  classical
  induction n with
  | zero =>
      calc
        _ = 0 := by
          rw [retained_succ]
          simp [retained,trailerHoldMarker]
        _ = trailerGap G x 0 := rfl
  | succ n ih =>
      rw [retained_succ, ih, trailerGap_hold_step G x n]
      have hm : trailerHoldMarker G x (n+1) = true ↔
          trailerAdvance G x n = false := by
        change (!(trailerAdvance G x n)) = true ↔ trailerAdvance G x n = false
        cases trailerAdvance G x n <;> simp
      by_cases h : trailerAdvance G x n = false
      · rw [if_pos (hm.mpr h), if_pos h]
      · rw [if_neg (fun hh => h (hm.mp hh)), if_neg h]

/-- An unbounded gap contains hold steps arbitrarily late. -/
theorem trailerHold_frequent_of_unboundedGap {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b)
    (hgap : ¬ ∃ B : ℕ, ∀ n, trailerGap G x n ≤ B) :
    ∀ N : ℕ, ∃ n ≥ N, trailerAdvance G x n = false := by
  classical
  intro N
  by_cases h : ∃ n ≥ N, trailerAdvance G x n = false
  · exact h
  · exfalso
    have hmove (n : ℕ) (hn : N ≤ n) : trailerAdvance G x n = true := by
      cases hm : trailerAdvance G x n with
      | false => exact (h ⟨n,hn,hm⟩).elim
      | true => rfl
    have he (d : ℕ) : trailerGap G x (N+d) = trailerGap G x N := by
      induction d with
      | zero => rw [Nat.add_zero]
      | succ d ih =>
          calc
            _ = trailerGap G x (N+d) +
                (if trailerAdvance G x (N+d) = false then 1 else 0) :=
              trailerGap_hold_step G x (N+d)
            _ = trailerGap G x (N+d) := by
              simp [hmove (N+d) (Nat.le_add_right _ _)]
            _ = _ := ih
    apply hgap
    refine ⟨trailerGap G x N,?_⟩
    intro n
    by_cases hn : n ≤ N
    · exact trailerGap_monotone G x hn
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
      exact (he d).le

/-- Unbounded gap on a two-head dimension-one tape has positive
linear lower speed. This constant is obtained for the actual tape,
not claimed uniform over all tapes entering a specified class. -/
theorem trailerGap_positiveSpeed {b q : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (hx : DimensionNormal 2 x)
    (hgap : ¬ ∃ B : ℕ, ∀ n, trailerGap G x n ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, δ * (n : ℝ) ≤ (trailerGap G x n : ℝ) := by
  classical
  let J := trailerHoldRecorder G
  let e := Fintype.equivFin (Fin q × Bool)
  let H := reindexAdaptive J e
  have hstate (n : ℕ) :
      H.betState x n = e (G.betState x n, trailerHoldMarker G x n) := by
    calc
      H.betState x n = (H.wordTrace (prefixList x n)).state :=
        (H.wordTrace_prefix x n).1.symm
      _ = e (J.wordTrace (prefixList x n)).state := by
        change ((reindexAdaptive J e).wordTrace (prefixList x n)).state = _
        rw [reindexAdaptive_trace]
      _ = e (J.run x n).1 := congrArg e (J.wordTrace_prefix x n).1
      _ = _ := congrArg
        (fun st : (Fin q × Bool) × (Fin 1 → ℕ) => e st.1)
        (trailerHoldRecorder_run G x n)
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, (e.symm (H.betState x n)).2 = true := by
    intro N
    obtain ⟨n,hn,hm⟩ := trailerHold_frequent_of_unboundedGap G x hgap N
    refine ⟨n+1,by omega,?_⟩
    rw [hstate,e.symm_apply_apply]
    change (!(trailerAdvance G x n)) = true
    simp [hm]
  obtain ⟨s,hs,hrec⟩ := recurrentValue_of_frequent (H.betState x)
    (fun u => (e.symm u).2 = true) hfreq
  have hd : PositiveDensity (fun n => H.betState x n = s) :=
    stateRecurrence hb x hx _ H s hrec
  have hmark : PositiveDensity (fun n => trailerHoldMarker G x n = true) := by
    apply positiveDensity_mono hd
    intro n hn
    have he : (e.symm (H.betState x n)).2 = true := by rw [hn]; exact hs
    rw [hstate,e.symm_apply_apply] at he
    exact he
  obtain ⟨δ,hδ,hbound⟩ := positiveDensity_retained_lower _ hmark
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbound] with n hn
  have hle : retained (fun t => trailerHoldMarker G x t = true) n ≤
      trailerGap G x n := by
    rw [← trailerGap_eq_holdCount G x n, retained_succ]
    exact Nat.le_add_right _ _
  have hcast : (retained (fun t => trailerHoldMarker G x t = true) n : ℝ) ≤
      (trailerGap G x n : ℝ) := by
    exact_mod_cast hle
  exact hn.trans hcast

/-- In the diverging-clock case both coordinates have a positive
linear lower speed on the actual tape. -/
theorem selectorMotion_positiveCone {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2)
    (hx : DimensionNormal 2 x)
    (hun : ∀ K : ℕ, ∃ n, K ≤ (R.run x n).2 0)
    (hgap : ¬ ∃ B : ℕ, ∀ n, n-(R.run x n).2 0 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      ε*(n : ℝ) ≤ ((R.run x n).2 0 : ℝ) ∧
      ε*(n : ℝ) ≤ ((n-(R.run x n).2 0 : ℕ) : ℝ) := by
  let G := finiteSelectionDriver (b:=2) (by decide) R
  have hr (n : ℕ) : G.run x n = R.run x n :=
    finiteSelectionDriver_run (by decide) R x n
  have hp (n : ℕ) : G.position x n 0 = (R.run x n).2 0 :=
    congrFun (congrArg Prod.snd (hr n)) 0
  have hg (n : ℕ) : trailerGap G x n = n-(R.run x n).2 0 := by
    unfold trailerGap
    rw [hp]
  have hun' : ∀ K : ℕ, ∃ n, K ≤ G.position x n 0 := by
    intro K
    obtain ⟨n,hn⟩ := hun K
    exact ⟨n,by rw [hp]; exact hn⟩
  have hgap' : ¬ ∃ B : ℕ, ∀ n, trailerGap G x n ≤ B := by
    rintro ⟨B,hB⟩
    apply hgap
    refine ⟨B,?_⟩
    intro n
    have h := hB n
    rw [hg] at h
    exact h
  obtain ⟨a,ha,haSpeed⟩ :=
    trailerSpeed (by decide : 2 ≤ 2) x
      (dimensionNormal_isNormal (by decide : 2 ≤ 2) x hx) q G hun'
  obtain ⟨b,hb,hbSpeed⟩ :=
    trailerGap_positiveSpeed (by decide : 2 ≤ 2) G x hx hgap'
  let ε := min (min a b) (1/2 : ℝ)
  have hεa : ε ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ε,lt_min (lt_min ha hb) (by norm_num),min_le_right _ _,?_⟩
  filter_upwards [haSpeed,hbSpeed] with n hn hn'
  rw [hp] at hn
  rw [hg] at hn'
  exact ⟨(mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)).trans hn,
    (mul_le_mul_of_nonneg_right hεb (Nat.cast_nonneg _)).trans hn'⟩

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trailerHoldRecorder_run
#print axioms Agafonov.Algthermo.trailerGap_hold_step
#print axioms Agafonov.Algthermo.trailerGap_eq_holdCount
#print axioms Agafonov.Algthermo.trailerHold_frequent_of_unboundedGap
#print axioms Agafonov.Algthermo.trailerGap_positiveSpeed
#print axioms Agafonov.Algthermo.selectorMotion_positiveCone
