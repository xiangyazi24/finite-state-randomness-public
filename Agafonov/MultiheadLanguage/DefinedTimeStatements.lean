import Agafonov.MultiheadLanguage.Theorem17
import Agafonov.MultiheadLanguage.Theorem12EmitterCounter
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Marker phases and data independence at defined times

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent
multi-head automata*, Theorems 12 and 17 and Lemmas 15–16.
-/

namespace Agafonov.MultiheadLanguage

/-- A nonsensing one-way restriction on the effective table of a two-marker machine. -/
def TwoMarkerOneWay {α : Type} {h q : ℕ} (A : TwoWayMachine α h q) : Prop :=
  ∀ s v a, (∀ i j, v.coincident i j = false) →
    a ∈ A.legalActions s v → ∀ i, a.2 i ≠ .left

/-- Definition 2 restricted to actual computation times. All legal prefixes
of words of one length agree on the head coordinates. -/
def definedTimeIndependenceStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : TwoWayMachine α h q),
    TwoWayPrefixIndependent false A ↔
      ∀ w v : List α, w.length = v.length → ∀ t c d,
        TwoWayReachAt false A w t c → TwoWayReachAt false A v t d → c.pos = d.pos

/-- The schedule and pairwise formulations of Definition 2 agree at defined times. -/
theorem definedTimeIndependence_holds : definedTimeIndependenceStatement := by
  classical
  intro α h q A
  constructor
  · rintro ⟨f, hf⟩ w v hlen t c d hc hd
    funext i
    rw [hf w t c hc i, hf v t d hd i, hlen]
  · intro H
    let R (n t : ℕ) := ∃ (w : List α) (c : Config h q),
      w.length = n ∧ TwoWayReachAt false A w t c
    refine ⟨fun n t i => if hr : R n t then hr.choose_spec.choose.pos i else 0, ?_⟩
    intro w t c hc i
    have hr : R w.length t := ⟨w, c, rfl, hc⟩
    dsimp only
    rw [dif_pos hr]
    exact congrFun (H w hr.choose hr.choose_spec.choose_spec.1.symm t c _
      hc hr.choose_spec.choose_spec.2) i

/-- Theorem 12 at defined times, with a left end-marker on the source tape as well. -/
def definedTimeThreeHeadSimulationStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (h q : ℕ), 1 ≤ h →
    ∀ A : TwoWayMachine α h q,
      TwoWayDeterministic A → TwoMarkerOneWay A → TwoWayPrefixIndependent false A →
      ∃ (s : ℕ) (B : TwoWayMachine α 3 s),
        TwoWayDeterministic B ∧ TwoWayPrefixIndependent false B ∧
          twoWayLanguage false B = twoWayLanguage false A

/-- Theorem 17 with data independence checked at defined times. The
three-letter language is specified in DefinitionFive; the upper machine
uses no sensing, while the lower bound allows it. -/
def definedTimeOneWaySeparationStatement : Prop :=
  langSep ∈ RD (Fin 3) 2 false ∧
    ∀ h : ℕ, 1 ≤ h → langSep ∉ RDiPrefix (Fin 3) h true

/-- Theorem 17 with a source schedule on real prefixes. -/
theorem definedTimeOneWaySeparation_holds : definedTimeOneWaySeparationStatement :=
  ⟨langSep_mem_RD,
    langSep_not_mem_RDiPrefix_of_hybrid fun h d a hd ha u v huv =>
      sepWord_hybrid_not_mem h d a hd ha u v huv⟩

/-- Number of full factorial blocks after the transient in a marker phase (Lemma 15). -/
def phaseFullBlocks {h q : ℕ} (p : TwelvePhaseCode h q) (n : ℕ) : ℕ :=
  (p.duration.value n - p.transient) / q.factorial

/-- Counts of moves outside full factorial blocks and in one such block
for each head in a phase (Lemma 15). -/
def markerPhaseMovements {h q : ℕ} (p : TwelvePhaseCode h q) (n : ℕ) :
    (Fin h → ℕ) × (Fin h → ℕ) :=
  let v i := twelveOrbitDisplacement p.table p.state (p.transient + q.factorial) i -
    twelveOrbitDisplacement p.table p.state p.transient i
  (fun i => twelveOrbitDisplacement p.table p.state (p.duration.value n) i -
    phaseFullBlocks p n * v i, v)

/-- The first-hit partition of the canonical computation with heads
numbered in their order of arrival (Lemmas 15 and 16). -/
def CanonicalArrivalPhases {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (n : ℕ) (phases : List (TwelvePhaseCode h q)) : Prop :=
  phases.length = h ∧
    (∃ T, TwelvePartition T 0 (phases.map (fun p => p.interval n))) ∧
    ∀ i p, phases[i]? = some p →
      TwelvePhaseRealizes A a n p ∧ 0 < p.duration.value n ∧ p.period ∣ q.factorial ∧
      (∀ j : Fin h, p.right j = true ↔ j.val < i) ∧
      (∀ j : Fin h, (p.ending j).value n = n + 1 ↔ j.val ≤ i)

/-- Lemma 15 with coefficients depending only on the observed residual
and period moves up to and including the phase. -/
def positivePhaseSlopeStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : Machine α h q) (a : α),
    Deterministic A →
    ∃ coeff : List ((Fin h → ℕ) × (Fin h → ℕ)) → ℤ × ℤ × ℕ,
      ∀ n, 1 ≤ n → ∀ phases, CanonicalArrivalPhases A a n phases →
        ∀ i p, phases[i]? = some p →
          let (s, b, c) := coeff ((phases.take (i+1)).map (fun r => markerPhaseMovements r n))
          0 < s ∧ 0 < c ∧ (c : ℤ) * (phaseFullBlocks p n : ℤ) = s * (n : ℤ) + b

/-- Lemma 16 with only the previous phase movements and the target head
available at entry. The probe's requested displacement must fit the tape. -/
def rawPhaseCoordinateAdvanceStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : Machine α h q) (a : α),
    Deterministic A →
    ∃ (s : ℕ) (B : TwoWayMachine Unit 2 s)
      (entry : List ((Fin h → ℕ) × (Fin h → ℕ)) → Fin h → Fin s),
      TwoWayDeterministic B ∧
      ∀ n, 1 ≤ n → ∀ phases, CanonicalArrivalPhases A a n phases →
        ∀ i p, phases[i]? = some p → ∀ (j : Fin h) r,
          r + (p.origin j).value n ≤ n + 1 →
          ∃ d, TwelveRoutineHalts B n
            ⟨entry ((phases.take i).map (fun u => markerPhaseMovements u n)) j,
              fun k => if k = 0 then 0 else r⟩ d ∧
            d.pos 0 = 0 ∧ d.pos 1 = r + (p.origin j).value n

/-- Lemma 16 as an advance by the one-based phase-start coordinate,
for all admitted lengths, with one additional head. The room condition
makes the request meaningful on a finite tape. -/
def phaseCoordinateAdvanceStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : Machine α h q) (a : α)
    (p : TwelvePhaseCode h q) (g : TwelveGuard) (i : Fin h),
    ∃ (s : ℕ) (B : TwoWayMachine Unit 2 s), TwoWayDeterministic B ∧
      ∀ n r, 1 ≤ n → g.holds n → TwelvePhaseRealizes A a n p →
        r + (p.origin i).value n ≤ n + 1 →
        ∃ d, TwelveRoutineHalts B n
          ⟨B.start, fun j => if j = 0 then 0 else r⟩ d ∧
            d.pos 0 = 0 ∧ d.pos 1 = r + (p.origin i).value n

/-- An exact affine phase coordinate is executable with the two-head probe (Lemma 16). -/
theorem phaseCoordinateAdvance_holds : phaseCoordinateAdvanceStatement := by
  intro α h q A a p g i
  obtain ⟨s, B, hB⟩ := (twelveAffineEmitterStatement_holds (p.origin i)).1
  refine ⟨s, B, hB.1, ?_⟩
  intro n r _ _ hp hroom
  exact hB.2 n _ r (hp.2.2.2.2.2.1 i) hroom

#print axioms definedTimeIndependence_holds
#print axioms definedTimeOneWaySeparation_holds
#print axioms phaseCoordinateAdvance_holds

end Agafonov.MultiheadLanguage
