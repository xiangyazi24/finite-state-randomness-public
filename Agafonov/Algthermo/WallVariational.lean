import Agafonov.Algthermo.WallMarkedProfiles
import Agafonov.Algthermo.CounterPinningPressure
import Agafonov.Algthermo.EquilibriumApproximation
import Agafonov.Algthermo.NormalPressureEquilibria
import Agafonov.Kamae1973.BlockWindowMarginal
import Mathlib.Algebra.BigOperators.Fin

/-!
# Marked wall pressure bound

A return in a marked window is a visit to the minimum of its
projected binary word. Stationarity identifies the expected number
of marks with length times the one-site mark probability. The free
counter energy therefore bounds the marked reward, and its proved
pressure bounds the marked free energy.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The indicator of a marked step, as a real reward. -/
def wallMarkBit (b : Bool) : ℝ := if b = true then 1 else 0

/-- The one-site mark probability in a stationary marked law. -/
def wallMarkMass (μ : BlockFamily (Fin 2 × Bool)) : ℝ :=
  ∑ a : Fin 2, μ.law 1 (fun _ => (a,true))

/-- The mark indicator as a one-letter cylinder observable. -/
def wallMarkObservable (w : Fin 1 → Fin 2 × Bool) : ℝ :=
  wallMarkBit (w 0).2

/-- The number of marks in a finite marked block, in real arithmetic. -/
def wallMarkCount {n : ℕ} (w : Fin n → Fin 2 × Bool) : ℝ :=
  ∑ i : Fin n, wallMarkBit (w i).2

theorem wallMarkMass_nonneg (μ : BlockFamily (Fin 2 × Bool)) :
    0 ≤ wallMarkMass μ :=
  Finset.sum_nonneg (fun a _ => μ.nonneg 1 (fun _ => (a,true)))

private def oneMarkedLetter :
    (Fin 2 × Bool) ≃ (Fin 1 → Fin 2 × Bool) where
  toFun a := fun _ => a
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := by
    funext i
    exact congrArg w (Subsingleton.elim (0 : Fin 1) i)

/-- The expectation of the single-site observable is exactly the
mark probability used in the equilibrium condition. -/
theorem wallMarkMass_expectation (μ : BlockFamily (Fin 2 × Bool)) :
    (∑ w : Fin 1 → Fin 2 × Bool, μ.law 1 w * wallMarkObservable w) =
      wallMarkMass μ := by
  classical
  calc
    _ = ∑ a : Fin 2 × Bool, μ.law 1 (fun _ => a) * wallMarkBit a.2 :=
      (oneMarkedLetter.sum_comp
        (fun w => μ.law 1 w * wallMarkObservable w)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold wallMarkMass
      apply Finset.sum_congr rfl
      intro a _
      simp [wallMarkBit]

private theorem indicator_sum_card (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (∑ i ∈ Finset.range n, if P i then (1 : ℝ) else 0) =
      (((Finset.range n).filter P).card : ℝ) :=
  Finset.sum_boole P (Finset.range n)

/-- The physical return density is the empirical single-letter
mark observable, including the totalized value at length zero. -/
theorem wallReturnDensity_observable (x : ℕ → Fin 2) (n : ℕ) :
    Kamae1973.empiricalObservable (wallLift x) n 1 wallMarkObservable =
      returnDensity x n := by
  rw [Kamae1973.empiricalObservable_eq_windowAverage]
  change (∑ i ∈ Finset.range n,
    if (wallLift x i).2 = true then (1 : ℝ) else 0) / (n : ℝ) = _
  unfold returnDensity
  apply congrArg (fun a : ℝ => a / (n : ℝ))
  apply @indicator_sum_card

/-- Along any marked limit profile the physical density tends to its
single-site mark probability. -/
theorem wallProfile_returnDensity (x : ℕ → Fin 2)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    Tendsto (returnDensity x) (atTop ⊓ Filter.principal S)
      (𝓝 (wallMarkMass μ)) := by
  have h := Kamae1973.empiricalObservable_tendsto_of_limitProfile
    (wallLift x) hμ 1 wallMarkObservable
  simpa only [wallReturnDensity_observable, wallMarkMass_expectation] using h

/-- A stationary n-letter law has expected mark count n times its
one-site mark probability. -/
theorem wallMarkCount_expectation (μ : BlockFamily (Fin 2 × Bool)) (n : ℕ) :
    (∑ w : Fin n → Fin 2 × Bool, μ.law n w * wallMarkCount w) =
      (n : ℝ) * wallMarkMass μ := by
  classical
  have hsite (i : Fin n) :
      (∑ w : Fin n → Fin 2 × Bool, μ.law n w * wallMarkBit (w i).2) =
        wallMarkMass μ := by
    have h := Kamae1973.BlockFamily.sum_law_mul_window μ
      (i := i.val) (M := 1) (L := n) (by omega) wallMarkObservable
    rw [wallMarkMass_expectation] at h
    have hidx : (⟨i.val + (0 : Fin 1).val, by omega⟩ : Fin n) = i :=
      Fin.ext (Nat.add_zero i.val)
    change (∑ w : Fin n → Fin 2 × Bool,
      μ.law n w * wallMarkBit
        (w ⟨i.val + (0 : Fin 1).val, by omega⟩).2) = wallMarkMass μ at h
    rw [hidx] at h
    exact h
  unfold wallMarkCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i : Fin n, wallMarkMass μ := Finset.sum_congr rfl (fun i _ => hsite i)
    _ = _ := by simp

private theorem markedWord_minimum {n : ℕ} (w : Fin n → Fin 2 × Bool)
    (hw : wallWordDecode (wallWordCode w) = w)
    (i : Fin n) (hi : (w i).2 = true) :
    ∀ j ≤ n, walkHeight (List.ofFn (fun k => (w k).1)) (i.val+1) ≤
      walkHeight (List.ofFn (fun k => (w k).1)) j := by
  classical
  have htag : (wallWordCode w).2 = true := by
    change decide (∃ k : Fin n, (w k).2 = true) = true
    exact decide_eq_true ⟨i,hi⟩
  have h := congrArg Prod.snd (congrFun hw i)
  change (if (wallWordCode w).2 then wallMinimumFlag (fun k => (w k).1) i
    else false) = (w i).2 at h
  rw [htag, hi] at h
  have hf : wallMinimumFlag (fun k => (w k).1) i = true := h
  unfold wallMinimumFlag at hf
  exact decide_eq_true_eq.mp hf

/-- On the reconstructible support, every marked position contributes
to the free-start minimum-visit energy of the projection. -/
theorem wallMarkCount_le_pinningEnergy {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (w : Fin n → Fin 2 × Bool) (hw : wallWordDecode (wallWordCode w) = w) :
    ε * wallMarkCount w ≤ pinningEnergy ε (List.ofFn (fun i => (w i).1)) := by
  classical
  let P : ℕ → Prop := fun i =>
    ∀ j ≤ n, walkHeight (List.ofFn (fun k => (w k).1)) (i+1) ≤
      walkHeight (List.ofFn (fun k => (w k).1)) j
  unfold pinningEnergy
  rw [List.length_ofFn]
  apply mul_le_mul_of_nonneg_left _ hε
  change wallMarkCount w ≤ (((Finset.range n).filter P).card : ℝ)
  calc
    wallMarkCount w ≤ ∑ i : Fin n, if P i.val then (1 : ℝ) else 0 := by
      unfold wallMarkCount
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (w i).2 = true
      · have hp : P i.val := markedWord_minimum w hw i hi
        simp [wallMarkBit, hi, hp]
      · simp only [wallMarkBit, if_neg hi]
        split <;> norm_num
    _ = ∑ i ∈ Finset.range n, if P i then (1 : ℝ) else 0 :=
      (Finset.sum_range (fun i => if P i then (1 : ℝ) else 0)).symm
    _ = _ := by
      apply @indicator_sum_card

private def markedBlockEquiv (n : ℕ) :
    ((Fin n → Fin 2) × (Fin n → Bool)) ≃ (Fin n → Fin 2 × Bool) where
  toFun uv i := (uv.1 i,uv.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv uv := by rcases uv with ⟨u,v⟩; rfl
  right_inv w := by funext i; rfl

/-- Expectations of functions of the projected word are computed in
the bundled first marginal. -/
theorem wallProjected_expectation (μ : BlockFamily (Fin 2 × Bool))
    (n : ℕ) (F : (Fin n → Fin 2) → ℝ) :
    (∑ w : Fin n → Fin 2 × Bool, μ.law n w * F (fun i => (w i).1)) =
      ∑ u : Fin n → Fin 2, (Kamae1973.firstMarginal μ).law n u * F u := by
  classical
  calc
    _ = ∑ p : (Fin n → Fin 2) × (Fin n → Bool),
        μ.law n (fun i => (p.1 i,p.2 i)) * F p.1 :=
      ((markedBlockEquiv n).sum_comp
        (fun w => μ.law n w * F (fun i => (w i).1))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      change (∑ v : Fin n → Bool, μ.law n (fun i => (u i,v i)) * F u) =
        (∑ v : Fin n → Bool, μ.law n (fun i => (u i,v i))) * F u
      rw [Finset.sum_mul]

/-- The normalized free-start energy of the binary marginal is no
smaller than the marked reward, at every positive block length. -/
theorem wallProfile_blockEnergy_lower (ε : ℝ) (hε : 0 ≤ ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) (n : ℕ) (hn : 0 < n) :
    ε * wallMarkMass μ ≤
      blockMeanEnergy (pinningEnergy ε) (Kamae1973.firstMarginal μ) n := by
  classical
  unfold blockMeanEnergy
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).2
  calc
    ε * wallMarkMass μ * (n : ℝ) =
        ε * ((n : ℝ) * wallMarkMass μ) := by ring
    _ = ε * (∑ w : Fin n → Fin 2 × Bool, μ.law n w * wallMarkCount w) := by
      rw [wallMarkCount_expectation]
    _ = ∑ w : Fin n → Fin 2 × Bool, μ.law n w * (ε * wallMarkCount w) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ ≤ ∑ w : Fin n → Fin 2 × Bool,
        μ.law n w * pinningEnergy ε (List.ofFn (fun i => (w i).1)) := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : wallWordDecode (wallWordCode w) = w
      · exact mul_le_mul_of_nonneg_left
          (wallMarkCount_le_pinningEnergy ε hε w hw) (μ.nonneg n w)
      · rw [wallProfile_invalid_zero x hx S μ hμ n w hw]
        simp
    _ = _ := wallProjected_expectation μ n (fun u => pinningEnergy ε (List.ofFn u))

/-- The normalized energy comparison survives the stationary energy
limit. No ergodicity or renewal representation is needed. -/
theorem wallProfile_meanEnergy_lower (ε : ℝ) (hε : 0 ≤ ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    ε * wallMarkMass μ ≤
      lawMeanEnergy (pinningEnergy ε) (Kamae1973.firstMarginal μ) := by
  have ht : Tendsto
      (blockMeanEnergy (pinningEnergy ε) (Kamae1973.firstMarginal μ))
      atTop (𝓝 (lawMeanEnergy (pinningEnergy ε) (Kamae1973.firstMarginal μ))) :=
    stationaryWordEnergy_tendsto _ (pinningEnergy_isWordEnergy hε) _
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact wallProfile_blockEnergy_lower ε hε x hx S μ hμ n (by omega)

/-- The entropy rate of a wall profile is bounded by the binary
alphabet entropy, since the one-bit reconstruction cost vanishes. -/
theorem wallProfile_entropy_le_one (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    μ.entropyRate / Real.log 2 ≤ 1 := by
  rw [wallProfile_entropyRate x hx S μ hμ]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  rw [one_mul]
  have h := entropyRate_le_uniform (by decide : 0 < (2 : ℕ))
    (Kamae1973.firstMarginal μ)
  simpa only [Nat.cast_ofNat] using h

/-- The marked free energy of each actual wall limit profile is bounded
by the closed-form pressure at every real inverse temperature. -/
theorem wallProfile_variational (ε : ℝ) (hε : 0 < ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) (β : ℝ) :
    μ.entropyRate / Real.log 2 + β * ε * wallMarkMass μ ≤
      pinningFreePressure ε β := by
  by_cases hb : 0 ≤ β
  · have hv := stationaryVariational_bound (by decide : 2 ≤ (2 : ℕ))
      (pinningEnergy ε) (pinningEnergy_isWordEnergy hε.le)
      (Kamae1973.firstMarginal μ) β
    rw [PinningEstimate.free_pinning_pressure_eq hε] at hv
    rw [wallProfile_entropyRate x hx S μ hμ, mul_assoc β ε]
    exact (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left
        (wallProfile_meanEnergy_lower ε hε.le x hx S μ hμ) hb)).trans hv
  · have hcrit : β ≤ 1 / ε :=
      (le_of_not_ge hb).trans (one_div_pos.mpr hε).le
    rw [pinningFreePressure, if_pos hcrit]
    exact (add_le_add (wallProfile_entropy_le_one x hx S μ hμ)
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hε.le)
        (wallMarkMass_nonneg μ))).trans_eq (add_zero 1)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.wallMarkMass_nonneg
#print axioms Agafonov.Algthermo.wallMarkMass_expectation
#print axioms Agafonov.Algthermo.wallReturnDensity_observable
#print axioms Agafonov.Algthermo.wallProfile_returnDensity
#print axioms Agafonov.Algthermo.wallMarkCount_expectation
#print axioms Agafonov.Algthermo.wallMarkCount_le_pinningEnergy
#print axioms Agafonov.Algthermo.wallProjected_expectation
#print axioms Agafonov.Algthermo.wallProfile_blockEnergy_lower
#print axioms Agafonov.Algthermo.wallProfile_meanEnergy_lower
#print axioms Agafonov.Algthermo.wallProfile_entropy_le_one
#print axioms Agafonov.Algthermo.wallProfile_variational
