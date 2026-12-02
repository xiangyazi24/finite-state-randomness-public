import Agafonov.Algthermo.PushdownEntropy

/-!
# Bounded and unbounded pushdown mass classes

Proposition 4.3 of the pushdown half-barrier theorem compares the
dimensions obtained by allowing and bounding silent transitions.
For late timing the classes are literally nested. For early timing
the same inclusion is immediate when the initial stack is a single
cell and is already stable.
-/

namespace Agafonov.Algthermo.Storage

open scoped ENNReal

/-- Inclusion of mass classes reverses the order of their extended dimensions.
This is the order-theoretic step in Proposition 4.3. -/
private theorem extendedDim_le_of_mass_subset
    (x : Tape) (strong : Bool) {A B : Set Mass}
    (hBA : B ⊆ A) :
    extendedDim strong A x ≤ extendedDim strong B x := by
  unfold extendedDim
  apply sInf_le_sInf
  intro v hv
  rcases hv with ⟨s, μ, hμ, hs, hsuccess, rfl⟩
  exact ⟨s, μ, hBA hμ, hs, hsuccess, rfl⟩

/-- A finite successful parameter makes the extended dimension finite. -/
private theorem extendedDim_ne_top_of_success
    (x : Tape) (strong : Bool) (A : Set Mass)
    (h : ∃ s μ, μ ∈ A ∧ 0 ≤ s ∧ succeeds strong μ s x) :
    extendedDim strong A x ≠ ⊤ := by
  unfold extendedDim
  rcases h with ⟨s, μ, hμ, hs, hsuccess⟩
  have hmem :
      ENNReal.ofReal s ∈
        {v | ∃ s' μ', μ' ∈ A ∧ 0 ≤ s' ∧
          succeeds strong μ' s' x ∧ v = ENNReal.ofReal s'} :=
    ⟨s, μ, hμ, hs, hsuccess, rfl⟩
  have hle :
      sInf {v | ∃ s' μ', μ' ∈ A ∧ 0 ≤ s' ∧
        succeeds strong μ' s' x ∧ v = ENNReal.ofReal s'} ≤
        ENNReal.ofReal s := sInf_le hmem
  have hlt : ENNReal.ofReal s < ⊤ := by simp
  exact ne_of_lt (lt_of_le_of_lt hle hlt)

/-- A mass-class inclusion induces real dimension comparison when the
smaller class has at least one finite successful parameter. -/
private theorem pdDimension_le_of_mass_subset
    (x : Tape) (τ : Timing) (strong : Bool)
    (hsubset : pdMasses τ true ⊆ pdMasses τ false)
    (hfinite : extendedDim strong (pdMasses τ true) x ≠ ⊤) :
    pdDim τ false strong x ≤ pdDim τ true strong x := by
  unfold pdDim dimension
  exact ENNReal.toReal_mono hfinite
    (extendedDim_le_of_mass_subset x strong hsubset)

/-- A bounded late gambler is already an unbounded late gambler.
Both classes use the same initialized starting configuration. -/
theorem lateMassSubset :
    pdMasses .late true ⊆ pdMasses .late false := by
  intro μ hμ
  rcases hμ with ⟨G, hG, rfl⟩
  change G.timing = .late ∧ G.toPushdown.Initialized ∧
    (true = true → ∃ d, G.toPushdown.control.Bounded d) at hG
  rcases hG with ⟨ht, hi, _hb⟩
  refine ⟨G, ?_, rfl⟩
  change G.timing = .late ∧ G.toPushdown.Initialized ∧
    (false = true → ∃ d, G.toPushdown.control.Bounded d)
  exact ⟨ht, hi, by intro h; cases h⟩

/-- A bounded early gambler with a stable single-cell initial stack
also belongs to the unrestricted early class. -/
theorem earlyInClassOfStableStart
    (G : PushdownGambler) (hG : G.InClass .early true)
    (hstable : G.toPushdown.control.silent G.start = false) :
    G.InClass .early false := by
  have hparts :
      G.timing = .early ∧ G.start.tail = [] ∧
        ∃ d, G.toPushdown.control.Bounded d := by
    simpa [PushdownGambler.InClass] using hG
  rcases hparts with ⟨ht, htail, _hb⟩
  have hinit : G.toPushdown.Initialized := by
    refine ⟨hstable, ⟨G.start.state, G.start.top, 0, ?_⟩⟩
    have hconfig :
        (⟨G.start.state, G.start.top, ([] : List (Fin G.symbols))⟩ :
          G.toPushdown.Config) = G.start := by
      calc
        (⟨G.start.state, G.start.top, ([] : List (Fin G.symbols))⟩ :
            G.toPushdown.Config) =
            ⟨G.start.state, G.start.top, G.start.tail⟩ := by
              rw [htail]
        _ = G.start := by
              cases G.start
              rfl
    change
      (some ((⟨G.start.state, G.start.top, ([] : List (Fin G.symbols))⟩ :
        G.toPushdown.Config), (0 : ℕ)) :
        Option (G.toPushdown.Config × ℕ)) =
        some (G.start, 0)
    rw [hconfig]
  change G.timing = .early ∧ G.toPushdown.Initialized ∧
    (false = true → ∃ d, G.toPushdown.control.Bounded d)
  exact ⟨ht, hinit, by intro h; cases h⟩

/-- For stable starts the bounded early mass class is included in
the unrestricted early mass class. -/
theorem earlyMassSubsetOfStableStarts
    (hstable : ∀ G : PushdownGambler, G.InClass .early true →
      G.toPushdown.control.silent G.start = false) :
    pdMasses .early true ⊆ pdMasses .early false := by
  intro μ hμ
  rcases hμ with ⟨G, hG, rfl⟩
  exact ⟨G, earlyInClassOfStableStart G hG (hstable G hG), rfl⟩

/-- The late bounded-to-unbounded comparison under finite success. -/
theorem boundedInclusionLateOfFinite
    (x : Tape) (strong : Bool)
    (hfinite : extendedDim strong (pdMasses .late true) x ≠ ⊤) :
    pdDim .late false strong x ≤ pdDim .late true strong x :=
  pdDimension_le_of_mass_subset x .late strong lateMassSubset hfinite

/-- The bounded-to-unbounded early comparison for stable starts
under finite success. -/
theorem boundedInclusionEarlyOfStable
    (x : Tape) (strong : Bool)
    (hstable : ∀ G : PushdownGambler, G.InClass .early true →
      G.toPushdown.control.silent G.start = false)
    (hfinite : extendedDim strong (pdMasses .early true) x ≠ ⊤) :
    pdDim .early false strong x ≤ pdDim .early true strong x :=
  pdDimension_le_of_mass_subset x .early strong
    (earlyMassSubsetOfStableStarts hstable) hfinite

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.lateMassSubset
#print axioms Agafonov.Algthermo.Storage.earlyInClassOfStableStart
#print axioms Agafonov.Algthermo.Storage.earlyMassSubsetOfStableStarts
#print axioms Agafonov.Algthermo.Storage.boundedInclusionLateOfFinite
#print axioms Agafonov.Algthermo.Storage.boundedInclusionEarlyOfStable
