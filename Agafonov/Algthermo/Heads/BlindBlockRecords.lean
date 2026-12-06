module
public import Agafonov.Algthermo.Heads.BlindBlockExposure
public import Agafonov.Algthermo.Heads.BlindPhysicalStage
public import Agafonov.Algthermo.Heads.BlindPrefixTests
public import Agafonov.Algthermo.Heads.BlindReplayRecords
@[expose] public section

/-!
# Visible records on a copied target prefix

For the restricted blind separator (§2.4), a fixed short
source interval is hidden from a record test. At a permitted
copy, an exact target replay and the source-exterior tape
rebuild all the test's trailer, leader and movement records.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- Fill a physical tape with the replayed target prefix and
the prescribed pretarget letters. Letters after the rebuilt
prefix have a default value. -/
def blindRecordReplayTape (start : ℕ) (old : ℕ → Fin 2) (w : List (Fin 2)) (p : ℕ) : Fin 2 :=
  if p < start then old p else blindWordTape w (p-start)

private theorem blindRecordReplayTape_agrees (x old : ℕ → Fin 2) (start t a b p : ℕ)
    (hold : ∀ n < start, n < a ∨ b < n → old n = x n)
    (hp : p < start+t) (hout : p < a ∨ b < p) :
    blindRecordReplayTape start old (prefixList (fun i => x (start+i)) t) p = x p := by
  unfold blindRecordReplayTape
  by_cases hs : p < start
  · rw [ite_eq_left hs,hold p hs hout]
  · rw [ite_eq_right hs]
    have hindex : p-start < t := by omega
    unfold blindWordTape
    simp only [prefixList,List.getElem?_ofFn,dite_eq_left hindex,Option.getD_some,
      Nat.add_sub_of_le (Nat.le_of_not_gt hs)]

/-- With a matching behavioral entrance, every record in a
permitted test window is reconstructed from the prior target
prefix and those pretarget cells outside the short source block. -/
theorem blindRecordReplay_matches {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (hF : ∀ h, SourceBlind (F h)) (x old : ℕ → Fin 2) (N R i a b l : ℕ) (h : Fin m)
    (hl : l < R) (hlt : l ≤ 16*i+7) (hc : a ≤ blindSlotSource x N i ∧ blindSlotSource x N i ≤ b)
    (hb : b-a ≤ R) (permit : blindRadiusPermit k F x N R i)
    (hold : ∀ n < N, n < a ∨ b < n → old n = x n) :
    let t := 16*i+7
    let w := prefixList (fun j => x (N+j)) t
    blindReplayRecords (F h) ((feedbackRun (F h) x N).1,blindDriftStateOf (F h) x N)
      (blindWordTape w) (blindRecordReplayTape N old w) l t =
      priorRecords l (feedbackRun (F h) x (N+t)).2 := by
  intro t w
  have hm : blindReplayRecords (F h) ((feedbackRun (F h) x N).1,blindDriftStateOf (F h) x N)
      (fun j => x (N+j)) (blindRecordReplayTape N old w) l t =
      priorRecords l (feedbackRun (F h) x (N+t)).2 := by
    apply blindReplayRecords_matches (F h) (hF h) x _ N l t hlt
    intro j
    let u := N+t+j.val-l
    let p := (feedbackRun (F h) x u).1
    have hj := j.isLt
    have htime : u < N+t := by unfold u; omega
    have hp : p < N+t := (feedbackPosition (k h) (F h) x u).1.trans_lt htime
    have hout := blindRadiusPermit_outside_records k F x N R i a b l h hl (by omega) hc hb permit j
    change blindRecordReplayTape N old w p = x p
    apply blindRecordReplayTape_agrees x old N t a b p hold hp
    change (feedbackRun (F h) x (N+t+j.val-l)).1 < a ∨ b < (feedbackRun (F h) x (N+t+j.val-l)).1
    dsimp only [t]
    rwa [← Nat.add_assoc]
  rw [← hm]
  funext j
  let b₀ := t+j.val-l
  have hj : b₀ < t := by have := j.isLt; unfold b₀; omega
  have hw : w.length = t := prefix_length _ _
  have he (b : ℕ) (hb : b < t) : blindWordTape w b = x (N+b) :=
    blindWordTape_eq_of_prefix w (fun b => x (N+b)) (by rw [hw]) b (by rwa [hw])
  have hp : prefixList (blindWordTape w) b₀ = prefixList (fun b => x (N+b)) b₀ := by
    unfold prefixList
    exact congrArg List.ofFn (funext (fun i => he i.val (i.isLt.trans hj)))
  change some (⟨_, blindWordTape w b₀,_⟩ : FeedbackRecord) = some (⟨_,x (N+b₀),_⟩ : FeedbackRecord)
  have heb := he b₀ hj
  dsimp only [b₀] at hp heb ⊢
  rw [hp,heb]

/-- In the physical stage, changing a source interval affects
no other pretarget coordinate. Old tape and raw transport are
fixed, with the target entrance supplied by the interface. -/
theorem blindTransportPilot_outside_source (old source source' transport : ℕ → Fin 2)
    (N a b : ℕ) (h : ∀ c, c < a ∨ b < c → source' c = source c) :
    ∀ p, p < N+a ∨ N+b < p →
      blindTransportPilot old source' transport N p = blindTransportPilot old source transport N p := by
  intro p hp
  unfold blindTransportPilot
  by_cases hN : p < N
  · simp only [ite_eq_left hN]
  · simp only [ite_eq_right hN]
    split
    · exact h (p-N) (by omega)
    · rfl

/-- At a prescribed actual transport cutoff, replacing a
source interval in the pilot does not change any pretarget tape
letter used by an outside-interval record lookup. -/
theorem blindRecordReplay_from_pilot {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (hF : ∀ h, SourceBlind (F h)) (old src changed transport target : ℕ → Fin 2)
    (N R i a b l : ℕ) (h : Fin m)
    (hsrc : ∀ c, c < a ∨ b < c → changed c = src c) (hl : l < R) (hlt : l ≤ 16*i+7)
    (hb : b-a ≤ R) :
    let pilot := blindTransportPilot old src transport N
    let T := N+N/2+blindTransportCut pilot N
    let x := blindStageVirtualTape old src transport target N
    let t := 16*i+7
    let w := prefixList (fun j => x (T+j)) t
    (N+a ≤ blindSlotSource x T i ∧ blindSlotSource x T i ≤ N+b) →
    blindRadiusPermit k F x T R i →
    blindReplayRecords (F h) ((feedbackRun (F h) x T).1,blindDriftStateOf (F h) x T)
      (blindWordTape w) (blindRecordReplayTape T (blindTransportPilot old changed transport N) w) l t =
      priorRecords l (feedbackRun (F h) x (T+t)).2 := by
  intro pilot T x t w hc hpermit
  apply blindRecordReplay_matches k F hF x _ T R i (N+a) (N+b) l h hl hlt hc (by omega) hpermit
  intro p hp hout
  have H : x p = pilot p := by
    change (if p < T then pilot p else target (p-T)) = pilot p
    exact ite_eq_left hp
  rw [H]
  exact blindTransportPilot_outside_source old src changed transport N a b hsrc p hout

end Agafonov.Algthermo.Heads
