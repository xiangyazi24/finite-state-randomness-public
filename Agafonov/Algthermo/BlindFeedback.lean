import Agafonov.Algthermo.AdaptiveRecurrence

/-! Local-feedback normality with trailer-blind movement and arbitrary record-window
tests. The separating toggle has its own finite phase, and a guard ending in a hold
makes the trailer available to the next pre-read wager. -/

namespace Agafonov.Algthermo
open Filter Topology Multihead
open scoped BigOperators Classical
noncomputable section

structure FeedbackRecord where
  trailer : Fin 2
  leader : Fin 2
  move : Bool
  deriving DecidableEq

abbrev FeedbackWindow (k : ℕ) := Fin k → Option FeedbackRecord
abbrev FeedbackTable (k : ℕ) := FeedbackWindow k → Fin 2 → Fin 2 → Bool

/-- Read the last k records, oldest first. Entries before time zero are padded. -/
def priorRecords (k : ℕ) (rs : List FeedbackRecord) : FeedbackWindow k :=
  fun i => if k ≤ rs.length + i.val then rs[rs.length+i.val-k]? else none

/-- No hidden movement state: the full list is retained solely to evaluate tests
of any order, while the table sees only its prescribed suffix. -/
def feedbackRun {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2) :
    ℕ → ℕ × List FeedbackRecord
  | 0 => (0, [])
  | n+1 =>
    let (p,rs) := feedbackRun F x n
    let move := F (priorRecords k rs) (x p) (x n)
    (p + move.toNat, rs ++ [⟨x p,x n,move⟩])

def SourceBlind {k : ℕ} (F : FeedbackTable k) : Prop :=
  ∀ (u v : FeedbackWindow k) (a a' b : Fin 2),
    (∀ i, (u i).map (fun r => (r.leader,r.move)) =
          (v i).map (fun r => (r.leader,r.move))) → F u a b = F v a' b

def BlindLocalNormal (x : ℕ → Fin 2) : Prop :=
  ∀ k, 0 < k → ∀ F : FeedbackTable k, SourceBlind F →
    ∀ l, 0 < l → ∀ (w : FeedbackWindow l) (a : Fin 2),
      let hit := fun n => priorRecords l (feedbackRun F x n).2 = w
      Tendsto (fun N => frequency (fun n => hit n ∧ x n = a) N - frequency hit N / 2)
        atTop (𝓝 0)

def FeedbackPositionStatement : Prop :=
  ∀ (k : ℕ) (F : FeedbackTable k) (x : ℕ → Fin 2) (n : ℕ),
    (feedbackRun F x n).1 ≤ n ∧ (feedbackRun F x n).2.length = n

/-- After each round the trailer has moved at most once per record, including
the startup rounds with a padded feedback window (blind separator, §2.1). -/
theorem feedbackPosition : FeedbackPositionStatement := by
  intro k F x n
  induction n with
  | zero => simp [feedbackRun]
  | succ n ih =>
    cases hrun : feedbackRun F x n with
    | mk p rs =>
      rw [hrun] at ih
      rw [feedbackRun, hrun]
      have hmove : (F (priorRecords k rs) (x p) (x n)).toNat ≤ 1 := by
        cases F (priorRecords k rs) (x p) (x n) <;> decide
      have hlen : rs.length = n := ih.2
      exact ⟨Nat.add_le_add ih.1 hmove, by simp [hlen]⟩

/-- On one, hold and switch phase. On zero, move just in phase zero and reset. -/
def toggleRun (x : ℕ → Fin 2) : ℕ → Bool × ℕ
  | 0 => (false,0)
  | n+1 =>
    let (phase,p) := toggleRun x n
    if x n = 1 then (!phase,p) else (false,p + (!phase).toNat)

def toggleGuard (x : ℕ → Fin 2) (n : ℕ) : Prop :=
  3 ≤ n ∧ x (n-3) = 0 ∧ x (n-2) = 0 ∧ x (n-1) = 1

def ToggleGuardStatement : Prop :=
  ∀ (x : ℕ → Fin 2) (n : ℕ), toggleGuard x n →
    (toggleRun x n).2 = (toggleRun x (n-1)).2 ∧ (toggleRun x n).2 < n

def bitSign (a : Fin 2) : ℝ := 2*(a.val : ℝ)-1

def toggleCorrelation (x : ℕ → Fin 2) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if toggleGuard x n then bitSign (x n) * bitSign (x (toggleRun x n).2) else 0

/-- A single finite control implements the toggle on every tape. Its bet is placed
from the pre-read state and is neutral outside the preceding guard. -/
def ImplementsToggle {q : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 1) (θ : ℚ) : Prop :=
  ∀ (x : ℕ → Fin 2) (n : ℕ), G.position x n 0 = (toggleRun x n).2 ∧
    ∀ b : Fin 2, G.bet (G.betState x n) b =
      (if toggleGuard x n then
        (if b = x (toggleRun x n).2 then (1+θ)/2 else (1-θ)/2) else 1/2)

/-- The copied-law construction for the restricted separator uses fixed rational
bias, cofinal stage endpoints, and the same adaptive gambler at every endpoint. -/
def BlindSeparatorStatement : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ 1/4 →
    let δ : ℚ := η / (2^20) / 52
    ∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 1),
      ImplementsToggle G (δ/2) ∧ ∃ (x : ℕ → Fin 2) (N : ℕ → ℕ),
        IsNormal x ∧ BlindLocalNormal x ∧ StrictMono N ∧ Tendsto N atTop atTop ∧
        (∀ᶠ s in atTop, (δ : ℝ) ≤ toggleCorrelation x (N s) / N s) ∧
        ExponentialGain (fun n => G.finiteNormalizedCapital (prefixList x n)) ∧ adim 2 {x} < 1


/-- The trailer of the toggle never advances faster than the leader.
This is the basic head-position invariant for the toggle witness. -/
private theorem toggleRun_position_le (x : ℕ → Fin 2) (n : ℕ) :
    (toggleRun x n).2 ≤ n := by
  induction n with
  | zero =>
      simp [toggleRun]
  | succ n ih =>
      cases hrun : toggleRun x n with
      | mk phase p =>
          have hp : p ≤ n := by
            simpa [hrun] using ih
          by_cases hx : x n = 1
          · simpa [toggleRun, hrun, hx] using Nat.le_succ_of_le hp
          · have hbit : (!phase).toNat ≤ 1 := by
              cases phase <;> decide
            have hle : p + (!phase).toNat ≤ n + 1 := by
              omega
            simpa [toggleRun, hrun, hx] using hle

/-- Reading a one makes the toggle hold its trailer for that entire
transition, independently of the current phase. -/
private theorem toggleRun_position_hold (x : ℕ → Fin 2) (n : ℕ)
    (hx : x n = 1) :
    (toggleRun x (n + 1)).2 = (toggleRun x n).2 := by
  cases hrun : toggleRun x n with
  | mk phase p =>
      simp [toggleRun, hrun, hx]

/-- The preceding word 001 ends in a hold, so the trailer letter
at the current leader step belongs to the already-read tape.
This is the toggle-guard implication in the blind-separator proof. -/
theorem toggleGuardHoldsPosition : ToggleGuardStatement := by
  intro x n hguard
  rcases hguard with ⟨hn, _, _, hlast⟩
  have hindex : n - 1 + 1 = n :=
    Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hhold :
      (toggleRun x n).2 = (toggleRun x (n - 1)).2 := by
    calc
      (toggleRun x n).2 =
          (toggleRun x (n - 1 + 1)).2 := by rw [hindex]
      _ = (toggleRun x (n - 1)).2 :=
        toggleRun_position_hold x (n - 1) hlast
  refine ⟨hhold, ?_⟩
  calc
    (toggleRun x n).2 = (toggleRun x (n - 1)).2 := hhold
    _ ≤ n - 1 := toggleRun_position_le x (n - 1)
    _ < n := by omega

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.toggleGuardHoldsPosition
#print axioms Agafonov.Algthermo.feedbackPosition
