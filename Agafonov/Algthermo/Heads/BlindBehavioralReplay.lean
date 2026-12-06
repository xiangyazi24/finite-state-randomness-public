module
public import Agafonov.Algthermo.Heads.BlindErasedWalk
public import Agafonov.Algthermo.Heads.BlindRadiusPermission
public import Agafonov.Algthermo.QuotaReplayQueue
@[expose] public section

/-!
# Behavioral entrance and radius replay for the blind stage

The restricted blind separator (§§2.3–2.4) uses a polynomial
entrance cover for its fixed-word laws. Every watched trailer
replays from its position and finite erased state. The matched
replay computes the same radius decisions as the physical tape.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

/-- A watched physical position and its erased behavioral
record, including the phase used in relative displacement. -/
abbrev BlindBehavioralEntrance (k H : ℕ) :=
  Fin (H+1) × ReplayRegister (Fin 2 × Bool) k × Bool

/-- Construct the finite entrance of a watched physical run. -/
def blindBehavioralEntranceAt {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2)
    (N H : ℕ) (hN : N ≤ H) : BlindBehavioralEntrance k H :=
  (⟨(feedbackRun F x N).1,Nat.lt_succ_of_le ((feedbackPosition k F x N).1.trans hN)⟩,
    ⟨(blindDriftStateOf F x N).1,by simp [blindDriftStateOf]⟩,(blindDriftStateOf F x N).2)

/-- One erased behavioral step updates the position from the
leader letter, with no trailer-letter query. -/
def blindBehavioralStep (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : ℕ × BlindDriftState) (b : Fin 2) : ℕ × BlindDriftState :=
  (s.1+(F s.2.1 b).toNat,blindDriftStep k F s.2 b)

/-- Physical positions and erased state agree with the restart
on the exact finite leader continuation. -/
theorem blindBehavioralWord_matches {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x : ℕ → Fin 2) (N n : ℕ) :
    (prefixList (fun i => x (N+i)) n).foldl (blindBehavioralStep k (blindDriftTable F))
      ((feedbackRun F x N).1,blindDriftStateOf F x N) =
      ((feedbackRun F x (N+n)).1,blindDriftStateOf F x (N+n)) := by
  induction n with
  | zero => simp [prefix_zero]
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',List.foldl_append,Nat.add_succ]
      change blindBehavioralStep k (blindDriftTable F)
        ((prefixList (fun i => x (N+i)) n).foldl _ _) (x (N+n)) = _
      rw [ih,blindBehavioralStep,blindDriftStateOf_succ F hF,
        blindDriftTable_actual F hF]
      rfl

/-- A finite set of watched entrances gives a polynomial cover
in the physical cap. The table orders and number of watches
determine its constant and exponent. -/
theorem blindBehavioralEntrance_card {m : ℕ} (k : Fin m → ℕ) (H : ℕ) :
    Fintype.card (∀ j, BlindBehavioralEntrance (k j) H) =
      (H+1)^m*∏ j, (Fintype.card (ReplayRegister (Fin 2 × Bool) (k j))*2) := by
  simp only [BlindBehavioralEntrance,Fintype.card_pi,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

/-- The radius test at a fixed source, as a pre-read function of
the target prefix and guessed behavioral entrances. -/
def blindBehavioralPermit {m H : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) H) (R c : ℕ) (u : List (Fin 2)) : Prop :=
  ∀ j,
    let v := u.foldl (blindBehavioralStep (k j) (blindDriftTable (F j)))
      ((e j).1.val,((e j).2.1.val,(e j).2.2))
    blindRadiusAway R v.1 c

/-- A matching physical entrance transfers the radius permit
without conditioning on how that entrance was reached. -/
theorem blindBehavioralPermit_matches {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (x : ℕ → Fin 2) (N H R i : ℕ) (hN : N ≤ H) :
    blindBehavioralPermit k F (fun j => blindBehavioralEntranceAt (F j) x N H hN) R
      (blindSlotSource x N i) (prefixList (fun t => x (N+t)) (16*i+7)) ↔
      blindRadiusPermit k F x N R i := by
  unfold blindBehavioralPermit blindRadiusPermit
  apply forall_congr'
  intro j
  change blindRadiusAway R (((prefixList (fun t => x (N+t)) (16*i+7)).foldl
    (blindBehavioralStep (k j) (blindDriftTable (F j)))
    ((feedbackRun (F j) x N).1,blindDriftStateOf (F j) x N)).1) _ ↔ _
  rw [blindBehavioralWord_matches (F j) (hF j)]
  rw [Nat.add_assoc]

end
end Agafonov.Algthermo.Heads
