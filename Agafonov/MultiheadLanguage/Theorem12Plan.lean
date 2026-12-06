module
public import Agafonov.MultiheadLanguage.Theorem12Statement
@[expose] public section
/-! Theorem 12, JCSS 114 (2020): staged proof contracts for the corrected full-trajectory simulation. -/
namespace Agafonov.MultiheadLanguage
-- E9: finite terminal horizon; no assumption that the run terminates.
def twelveHorizonStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : Machine α h q), Deterministic A →
    ∀ w t c, PaddedReach false A w t c → (∀ d, ¬ Step false A w c d) →
      PaddedReach false A w (TwelveHorizon q h w.length) c
-- Marker phases: horizon, unit moves and full padded traces.
def twelveMarkerPhasesStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : Machine α h q) (a : α), Deterministic A → ∀ n, 1 ≤ n →
    ∃ ps : List (TwelveInterval h), ps.length ≤ 2 * h + 1 ∧
      TwelvePartition (TwelveHorizon q h n) 0 ps ∧ ∀ p ∈ ps, TwelveIntervalRealizes A a n p
-- Frozen finite map and eventual orbit (independent of the length).
def twelveOrbitStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : Machine α h q) (a : α) (right : Fin h → Bool),
    Deterministic A → ∃ F, TwelveFrozenTable A a right F ∧
      ∀ s, ∃ u p, TwelveOrbitPeriodic F s u p
-- Repaired Lemma 15 / E8: phase partition + orbit imply finite guarded certificates.
def twelveCertificateStatement : Prop :=
  ∀ (α : Type) (h q : ℕ) (A : Machine α h q) (a : α), Deterministic A →
    ∃ D : List (TwelveDescriptor h q), TwelveCertificateFamily A a D
-- Guard recognition: finite unary product of saturated and modular counters.
def twelveUnaryGuardStatement : Prop :=
  ∀ g : TwelveGuard, ∃ U : TwelveUnaryControl, ∀ n, U.test (U.state n) = true ↔ g.holds n
-- Claims 13–14: bounded high digits, physical low digit, marker-only copy.
def twelveCounterCopyStatement : Prop :=
  (∀ B, ∃ P : TwelveCounterProgram B 0, TwelveCounterCorrect P twelveUnitCommand) ∧
    ∃ (q : ℕ) (A : TwoWayMachine Unit 3 q), TwelveCopyCorrect A
-- Repaired Lemma 16 / E11: exact probe advance and signed counter commands.
def twelveAffineEmitterStatement : Prop :=
  ∀ E : TwelveAffine, (∃ (q : ℕ) (A : TwoWayMachine Unit 2 q), TwelveProbeCorrect A E) ∧
    ∀ B, ∃ P : TwelveCounterProgram B 1, TwelveCounterCorrect P E
-- Assembly: verified horizon, certificates, guard selection and all three routines.
def twelveSimulatorStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (h q : ℕ) (A : Machine α h q) (a : α),
    1 ≤ h → ∀ D : List (TwelveDescriptor h q), TwelveSimulationGoal A a D
end Agafonov.MultiheadLanguage
