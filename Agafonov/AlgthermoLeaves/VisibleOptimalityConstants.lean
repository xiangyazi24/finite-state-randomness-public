module
public import Agafonov.AlgthermoLeaves.VisibleOptimalityDimensions
@[expose] public section

/-!
# Sharp constants for visible stack actions

The half-barrier is admissible for every visible class. The witness
forces the sharp upper bound for the binary class and for their union.
-/

namespace Agafonov.Algthermo.Storage

private theorem visible_union_extendedDim_le_binary (x : Tape) :
    extendedDim false (⋃ action : Bit → StackAction, visibleMasses action) x ≤
      extendedDim false (visibleMasses binaryAction) x := by
  unfold extendedDim
  apply le_sInf
  intro v hv
  apply sInf_le
  rcases hv with ⟨s, μ, hμ, hs, hsuccess, rfl⟩
  exact ⟨s, μ, Set.mem_iUnion.mpr ⟨binaryAction, hμ⟩, hs, hsuccess, rfl⟩

private theorem visible_union_extendedDim_ne_top (x : Tape) :
    extendedDim false (⋃ action : Bit → StackAction, visibleMasses action) x ≠ ⊤ :=
  ne_top_of_le_ne_top (visible_extendedDim_ne_top binaryAction x)
    (visible_union_extendedDim_le_binary x)

private theorem visible_union_dimension_le_binary (x : Tape) :
    dimension false (⋃ action : Bit → StackAction, visibleMasses action) x ≤
      dimension false (visibleMasses binaryAction) x := by
  unfold dimension
  exact ENNReal.toReal_mono (visible_extendedDim_ne_top binaryAction x)
    (visible_union_extendedDim_le_binary x)

private theorem visible_union_dimension_lower (x : Tape) :
    fsDim false x / 2 ≤
      dimension false (⋃ action : Bit → StackAction, visibleMasses action) x := by
  have hA :
      ∀ μ ∈ (⋃ action : Bit → StackAction, visibleMasses action),
        ∃ G : PushdownGambler, μ = G.wordMass := by
    intro μ hμ
    rcases Set.mem_iUnion.mp hμ with ⟨action, hAction⟩
    change ∃ G : PushdownGambler, Visible action G ∧ μ = G.wordMass at hAction
    rcases hAction with ⟨G, _, hEq⟩
    exact ⟨G, hEq⟩
  have hbarrier :
      ENNReal.ofReal (fsDim false x) ≤
        2 * extendedDim false
          (⋃ action : (Bit → StackAction), visibleMasses action) x :=
    halfBarrier_holds.1 _ hA x false
  have htop :
      (2 : ENNReal) *
          extendedDim false
            (⋃ action : Bit → StackAction, visibleMasses action) x ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (visible_union_extendedDim_ne_top x)
  have hreal :=
    (ENNReal.ofReal_le_iff_le_toReal htop).mp hbarrier
  have hreal' :
      fsDim false x ≤
        2 * dimension false
          (⋃ action : Bit → StackAction, visibleMasses action) x := by
    simpa [dimension, ENNReal.toReal_mul] using hreal
  linarith

/-- The half-barrier lower bound for the binary visible class. -/
theorem visible_bestConstant_lower :
    (1 / 2 : ℝ) ≤ bestConstant (visibleMasses binaryAction) := by
  let S : Set ℝ := {a | 0 ≤ a ∧
    ∀ x : Tape, a * fsDim false x ≤
      dimension false (visibleMasses binaryAction) x}
  have hmem : (1 / 2 : ℝ) ∈ S := by
    change 0 ≤ (1 / 2 : ℝ) ∧
      ∀ x : Tape, (1 / 2 : ℝ) * fsDim false x ≤
        dimension false (visibleMasses binaryAction) x
    refine ⟨by norm_num, ?_⟩
    intro x
    calc
      (1 / 2 : ℝ) * fsDim false x = fsDim false x / 2 := by ring
      _ ≤ dimension false (visibleMasses binaryAction) x :=
        visible_dimension_lower binaryAction x
  have hbound : BddAbove S := by
    refine ⟨(1 / 2 : ℝ), ?_⟩
    intro a ha
    change 0 ≤ a ∧
      (∀ x : Tape, a * fsDim false x ≤
        dimension false (visibleMasses binaryAction) x) at ha
    have h := ha.2 visibleWitnessTape
    rw [visibleWitness_fsDim_eq, visibleWitness_visibleDim_eq] at h
    nlinarith
  change (1 / 2 : ℝ) ≤ sSup S
  exact le_csSup hbound hmem

/-- The witness gives the matching upper bound for the binary class. -/
theorem visible_bestConstant_upper :
    bestConstant (visibleMasses binaryAction) ≤ (1 / 2 : ℝ) := by
  let S : Set ℝ := {a | 0 ≤ a ∧
    ∀ x : Tape, a * fsDim false x ≤
      dimension false (visibleMasses binaryAction) x}
  have hnonempty : S.Nonempty := by
    refine ⟨(1 / 2 : ℝ), ?_⟩
    change 0 ≤ (1 / 2 : ℝ) ∧
      ∀ x : Tape, (1 / 2 : ℝ) * fsDim false x ≤
        dimension false (visibleMasses binaryAction) x
    refine ⟨by norm_num, ?_⟩
    intro x
    calc
      (1 / 2 : ℝ) * fsDim false x = fsDim false x / 2 := by ring
      _ ≤ dimension false (visibleMasses binaryAction) x :=
        visible_dimension_lower binaryAction x
  change sSup S ≤ (1 / 2 : ℝ)
  apply csSup_le hnonempty
  intro a ha
  change 0 ≤ a ∧
    (∀ x : Tape, a * fsDim false x ≤
      dimension false (visibleMasses binaryAction) x) at ha
  have h := ha.2 visibleWitnessTape
  rw [visibleWitness_fsDim_eq, visibleWitness_visibleDim_eq] at h
  nlinarith

/-- The half-barrier lower bound for the union of all visible actions. -/
theorem visible_union_bestConstant_lower :
    (1 / 2 : ℝ) ≤
      bestConstant (⋃ action : Bit → StackAction, visibleMasses action) := by
  let A := ⋃ action : Bit → StackAction, visibleMasses action
  let S : Set ℝ := {a | 0 ≤ a ∧
    ∀ x : Tape, a * fsDim false x ≤ dimension false A x}
  have hmem : (1 / 2 : ℝ) ∈ S := by
    change 0 ≤ (1 / 2 : ℝ) ∧
      ∀ x : Tape, (1 / 2 : ℝ) * fsDim false x ≤ dimension false A x
    refine ⟨by norm_num, ?_⟩
    intro x
    calc
      (1 / 2 : ℝ) * fsDim false x = fsDim false x / 2 := by ring
      _ ≤ dimension false A x := visible_union_dimension_lower x
  have hbound : BddAbove S := by
    refine ⟨(1 / 2 : ℝ), ?_⟩
    intro a ha
    change 0 ≤ a ∧
      (∀ x : Tape, a * fsDim false x ≤ dimension false A x) at ha
    have h := ha.2 visibleWitnessTape
    rw [visibleWitness_fsDim_eq] at h
    have hdim := visible_union_dimension_le_binary visibleWitnessTape
    rw [visibleWitness_visibleDim_eq] at hdim
    have h' : a * (1 / 3 : ℝ) ≤ (1 / 6 : ℝ) := h.trans hdim
    nlinarith
  change (1 / 2 : ℝ) ≤ sSup S
  exact le_csSup hbound hmem

/-- The binary witness gives the matching upper bound for the union. -/
theorem visible_union_bestConstant_upper :
    bestConstant (⋃ action : Bit → StackAction, visibleMasses action) ≤
      (1 / 2 : ℝ) := by
  let A := ⋃ action : Bit → StackAction, visibleMasses action
  let S : Set ℝ := {a | 0 ≤ a ∧
    ∀ x : Tape, a * fsDim false x ≤ dimension false A x}
  have hnonempty : S.Nonempty := by
    refine ⟨(1 / 2 : ℝ), ?_⟩
    change 0 ≤ (1 / 2 : ℝ) ∧
      ∀ x : Tape, (1 / 2 : ℝ) * fsDim false x ≤ dimension false A x
    refine ⟨by norm_num, ?_⟩
    intro x
    calc
      (1 / 2 : ℝ) * fsDim false x = fsDim false x / 2 := by ring
      _ ≤ dimension false A x := visible_union_dimension_lower x
  change sSup S ≤ (1 / 2 : ℝ)
  apply csSup_le hnonempty
  intro a ha
  change 0 ≤ a ∧
    (∀ x : Tape, a * fsDim false x ≤ dimension false A x) at ha
  have h := ha.2 visibleWitnessTape
  rw [visibleWitness_fsDim_eq] at h
  have hdim := visible_union_dimension_le_binary visibleWitnessTape
  rw [visibleWitness_visibleDim_eq] at hdim
  have h' : a * (1 / 3 : ℝ) ≤ (1 / 6 : ℝ) := h.trans hdim
  nlinarith

end Agafonov.Algthermo.Storage
