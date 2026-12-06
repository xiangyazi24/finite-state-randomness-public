module
public import Agafonov.Algthermo.Heads.ClassHoldWords
public import Agafonov.Algthermo.Heads.StoppedSelectionWitness
@[expose] public section

/-!
# Classwise movement constants for adaptive selectors

The diverging clause of the selection witness (Selection-based
multi-head Kamae–Weiss, §§3.14.5–6) uses the same motion bound
on the original and the constructed tapes. A finite prefix
determines the reached vertex once the two heads are separated.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead

private theorem selectorVertex_run {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n : ℕ) :
    trailerVertex (finiteSelectionDriver (by decide) R) x n = selectorFreeState R x n :=
  congrArg (fun st : Fin q × (Fin 1 → ℕ) => (st.1,x (st.2 0)))
    (finiteSelectionDriver_run (by decide) R x n)

/-- Closed classes with both move types have common constants for all
full two-head-dimension tapes entering with a sufficiently large gap. -/
theorem selectorClass_motionConstants {q : ℕ} (R : SelectionRule 2 1 (Fin q)) :
    ∃ (ε : Finset (Fin q × Fin 2) → ℝ) (T : Finset (Fin q × Fin 2) → ℕ),
      ∀ C, ClosedLetterClass (freeSelectorStep R) C →
        (∃ v ∈ C, ∃ a : Fin 2, (R.step v.1 (fun _ => v.2,a)).2 0 = true) →
        (∃ u ∈ C, ∃ c : Fin 2, (R.step u.1 (fun _ => u.2,c)).2 0 = false) →
        0 < ε C ∧ ε C ≤ 1/2 ∧ 0 < T C ∧
        ∀ x, DimensionNormal 2 x → ∀ K, 0 < K →
          (R.run x K).2 0+T C ≤ K → selectorFreeState R x K ∈ C →
          ∀ᶠ n : ℕ in atTop, selectorFreeState R x n ∈ C ∧
            ε C*(n : ℝ) ≤ (R.run x n).2 0 ∧ ε C*(n : ℝ) ≤ (n-(R.run x n).2 0 : ℕ) := by
  classical
  let G := finiteSelectionDriver (by decide : 2 ≤ 2) R
  have hp (x : ℕ → Fin 2) (n : ℕ) : G.position x n 0 = (R.run x n).2 0 :=
    congrArg (fun st : Fin q × (Fin 1 → ℕ) => st.2 0) (finiteSelectionDriver_run (by decide) R x n)
  let good (C : Finset (Fin q × Fin 2)) := ClosedLetterClass (freeSelectorStep R) C ∧
    (∃ v ∈ C, ∃ a : Fin 2, (R.step v.1 (fun _ => v.2,a)).2 0 = true) ∧
    (∃ u ∈ C, ∃ c : Fin 2, (R.step u.1 (fun _ => u.2,c)).2 0 = false)
  have hC (C : Finset (Fin q × Fin 2)) (h : good C) :
      ∃ (e : ℝ) (T : ℕ), 0 < e ∧ e ≤ 1/2 ∧ 0 < T ∧
        ∀ x, DimensionNormal 2 x → ∀ K, 0 < K →
          (R.run x K).2 0+T ≤ K → selectorFreeState R x K ∈ C →
          ∀ᶠ n : ℕ in atTop, selectorFreeState R x n ∈ C ∧
            e*(n : ℝ) ≤ (R.run x n).2 0 ∧ e*(n : ℝ) ≤ (n-(R.run x n).2 0 : ℕ) := by
    obtain ⟨hc,⟨v,hv,a,ha⟩,u,hu,c,hc'⟩ := h
    obtain ⟨e,T,he,hle,hcone⟩ := closedClass_uniformMotionCone (by decide) G C hc v hv a ha u hu c hc'
    refine ⟨e,max T 1,he,hle,Nat.zero_lt_one.trans_le (le_max_right _ _),?_⟩
    intro x hx K hK hgap hstart
    have hclass (n : ℕ) (hn : K ≤ n) : selectorFreeState R x n ∈ C := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      induction d with
      | zero => simpa only [Nat.add_zero] using hstart
      | succ d ih =>
          rw [Nat.add_succ,selectorFreeState_succ]
          exact hc.2.1 _ (ih (Nat.le_add_right _ _)) _
    have hfit : G.position x K 0+T ≤ K := by
      rw [hp]
      exact (Nat.add_le_add_left (le_max_left T 1) _).trans hgap
    have H := hcone x hx K hK hfit (fun n hn => (selectorVertex_run R x n).symm ▸ hclass n hn)
    filter_upwards [H,eventually_ge_atTop K] with n hn hnK
    change e*(n : ℝ) ≤ G.position x n 0 ∧ e*(n : ℝ) ≤ (n-G.position x n 0 : ℕ) at hn
    rw [hp] at hn
    exact ⟨hclass n hnK,hn⟩
  let ε (C : Finset (Fin q × Fin 2)) : ℝ := if h : good C then Classical.choose (hC C h) else 0
  let T (C : Finset (Fin q × Fin 2)) : ℕ := if h : good C then
    Classical.choose (Classical.choose_spec (hC C h)) else 1
  refine ⟨ε,T,?_⟩
  intro C hclosed hadv hhold
  have h : good C := ⟨hclosed,hadv,hhold⟩
  simpa only [ε,T,dite_eq_left h] using Classical.choose_spec (Classical.choose_spec (hC C h))

/-- The separated entrance vertex is determined by the physical prefix
through the preceding cell. -/
theorem selectorFreeState_congr_prefix {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x y : ℕ → Fin 2) (n : ℕ) (hg : (R.run x n).2 0 < n)
    (h : ∀ i<n, y i = x i) : selectorFreeState R y n = selectorFreeState R x n := by
  have hr := selectionRun_congr_prefix R x y n h
  unfold selectorFreeState
  rw [hr,h _ hg]

/-- A full two-head-dimension tape in a separating motion cone
has positive lower selection density once its closed class has
a retained vertex. -/
theorem selectorClass_positiveDensity_of_cone {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (v : Fin q × Fin 2) (hv : v ∈ C) (a : Fin 2)
    (ha : (R.step v.1 (fun _ => v.2,a)).2 0 = true)
    (u : Fin q × Fin 2) (hu : u ∈ C) (hk : R.accepts u.1 = true)
    (x : ℕ → Fin 2) (hx : DimensionNormal 2 x) (ε : ℝ) (hε : 0 < ε)
    (hcone : ∀ᶠ n : ℕ in atTop, selectorFreeState R x n ∈ C ∧
      ε*(n : ℝ) ≤ (R.run x n).2 0 ∧ ε*(n : ℝ) ≤ (n-(R.run x n).2 0 : ℕ)) :
    PositiveDensity (adaptiveFlag R x) := by
  let G := finiteSelectionDriver (by decide : 2 ≤ 2) R
  have hclosed : ClosedLetterClass (trailerFreeTransition G) C := hC
  obtain ⟨L,M,U,W,hU,hM,htrial⟩ := closedClass_hasVertexTrial G C hclosed v hv a ha u hu 0
  have hpos (n : ℕ) : G.position x n 0 = (R.run x n).2 0 :=
    congrArg (fun st : Fin q × (Fin 1 → ℕ) => st.2 0) (finiteSelectionDriver_run (by decide) R x n)
  have hspeed : ∀ᶠ n : ℕ in atTop, ε*(n : ℝ) ≤ G.position x n 0 :=
    hcone.mono (fun n h => by rw [hpos]; exact h.2.1)
  have hlarge : Tendsto (fun n : ℕ => ε*(n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((hcone.and (eventually_ge_atTop (1 : ℕ))).and
    (hlarge.eventually (eventually_ge_atTop ((L+1 : ℕ) : ℝ))))
  have hgapK := (hK K le_rfl).1.1.2.2
  have hKpos : 0 < K := (hK K le_rfl).1.2
  have hfit : G.position x K 0+(L+1) ≤ K := by
    have h : ((L+1 : ℕ) : ℝ) ≤ ((K-(R.run x K).2 0 : ℕ) : ℝ) := (hK K le_rfl).2.trans hgapK
    have h' : L+1 ≤ K-(R.run x K).2 0 := Nat.cast_le.mp h
    rw [hpos]
    omega
  let δ := ε/(4*(2 : ℝ)^U.length)
  have hδ : 0 < δ := by unfold δ; positivity
  have hcan := trialCandidate_lowerRate (by decide : 2 ≤ 2) G x (dimensionNormal_isNormal (by decide) x hx)
    L K U hU ε hε hspeed
  have hword (t : ℕ) (ht : trialCandidate G x L K U t)
      (hlead : ∀ i : Fin M, x (t+i.val) = W (G.betState x t) i) : ∃ j ≤ M, adaptiveFlag R x (t+j) := by
    have hclass (j : ℕ) : trailerVertex G x (t+j) ∈ C := by
      rw [selectorVertex_run R]
      exact (hK (t+j) (ht.1.trans (Nat.le_add_right _ _))).1.1.1
    obtain ⟨j,hj,hv',_⟩ := htrial x t hclass ht.2.2 hlead
    rw [selectorVertex_run R] at hv'
    refine ⟨j,hj.le,?_⟩
    change R.accepts (selectorFreeState R x (t+j)).1 = true
    rw [hv']
    exact hk
  have hr := trialTarget_lowerRate (by decide : 2 ≤ 2) hM G x hx L K hKpos hfit U W
    (adaptiveFlag R x) δ hδ hcan hword
  let g := Real.log (trialBalance 2 M M false : ℝ)
  let e := |Real.log (trialBalance 2 M M true : ℝ)-g|
  let d := (δ*g/(M : ℝ))/(4*(2*e+1))
  have hg : 0 < g := Real.log_pos (by exact_mod_cast trialBalance_good_gt_one (by decide : 2 ≤ 2) hM)
  have hd : 0 < d := by unfold d e; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [hr,eventually_ge_atTop (1 : ℕ)] with n h hn
  rw [frequency_eq_retained]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).2 h

end Agafonov.Algthermo.Heads
