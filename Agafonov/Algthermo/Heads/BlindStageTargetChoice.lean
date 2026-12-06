module
public import Agafonov.Algthermo.Heads.BlindFiniteTargetLaw
public import Agafonov.Algthermo.Heads.BlindBehavioralReplay
public import Agafonov.Algthermo.Heads.BlindVirtualPhysical
@[expose] public section

/-!
# Physical guarded writes at a prescribed blind entrance

The restricted separator (§2.3) uses the same radius request
in its actual target writer, finite target likelihood and
occupation estimates. Fixing a guessed entrance turns the
radius decision into a function of the target prefix.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- The target's prescribed radius test uses its relative source
address and the fixed entering behavioral records. -/
def blindPrescribedTargetPermit {m H : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) H) (R N : ℕ) (w : List (Fin 2)) (c : ℕ) : Prop :=
  blindBehavioralPermit k F e R (N+c) w

/-- The finite qualification test evaluates the actual
virtual candidate, then its radius test and source flanks. -/
def blindFiniteTargetPermit {L : ℕ} (src : Fin L → Fin 2) (m : ℕ)
    (permit : List (Fin 2) → ℕ → Prop) (w : List (Fin 2)) (i : ℕ) : Bool :=
  if i = w.length then
    (blindFiniteTargetAddress L m w).any (fun c => decide (permit w c.val ∧ blindFiniteQualified src c))
  else false

private theorem blindTargetChoice_eq_finite {L : ℕ} (src : Fin L → Fin 2) (m : ℕ)
    (permit : List (Fin 2) → ℕ → Prop) (w : List (Fin 2)) :
    blindTargetChoice (blindFiniteSource src) m (blindFiniteTargetPermit src m permit) w =
      blindFiniteTargetChoice m permit src w := by
  unfold blindTargetChoice blindFiniteTargetPermit blindFiniteTargetChoice blindFiniteTargetAddress
  rw [ite_eq_left rfl]
  cases blindTargetSourceAt (blindWordTape w) m w.length with
  | none => simp
  | some c =>
    by_cases hc : 2 ≤ c ∧ c+2 < L
    · have hL : c < L := by omega
      simp only [Option.bind_some,dite_eq_left hc]
      change (if decide (permit w c ∧ blindFiniteQualified src ⟨c,hL⟩) then
        (some c).map (blindFiniteSource src) else none) = _
      by_cases hs : permit w c ∧ blindFiniteQualified src ⟨c,hL⟩ <;>
        simp [hs,blindFiniteSource,hL]
    · simp only [Option.bind_some,dite_eq_right hc]
      rfl

/-- A physical raw-bit and copy-coin writer at a prescribed
entrance has the finite guarded law on every target prefix. -/
theorem blindPrescribedTarget_causalWord {l m H : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) H) (R N slots : ℕ) (src : Fin l → Fin 2)
    (input : ℕ → Bool × Fin 2) (n : ℕ) :
    let permit := blindPrescribedTargetPermit k F e R N
    let raw := fun i => (input i).2
    let allow := fun w i => blindFiniteTargetPermit src slots permit w i && (input i).1
    prefixList (blindTargetWrite raw (blindFiniteSource src) slots allow) n =
      causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots permit src)) input n := by
  intro permit raw allow
  have H := blindTargetWrite_causalWord (blindFiniteSource src) slots
    (blindFiniteTargetPermit src slots permit) input n
  have he : blindTargetChoice (blindFiniteSource src) slots (blindFiniteTargetPermit src slots permit) =
      blindFiniteTargetChoice slots permit src := funext (blindTargetChoice_eq_finite src slots permit)
  change prefixList (blindTargetWrite raw (blindFiniteSource src) slots allow) n = _ at H
  rw [H,he]

/-- When the guessed entrance matches the actual entrance,
the pre-read finite permit passes exactly at the qualified
physical guarded slots that pass the radius veto. -/
theorem blindPrescribedTarget_permit_matches {l m H : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (x : ℕ → Fin 2) (N start R slots : ℕ)
    (hstart : toggleRun x start = (false,N+2)) (hH : start ≤ H) (hlen : 16*slots+5 ≤ l)
    (src : Fin l → Fin 2) (hsrc : ∀ i : Fin l, x (N+i.val) = src i) (i : Fin slots) :
    let e := fun j => blindBehavioralEntranceAt (F j) x start H hH
    let t := 16*i.val+7
    let v := fun j => x (start+j)
    let w := prefixList v t
    blindFiniteTargetPermit src slots (blindPrescribedTargetPermit k F e R N) w t = true ↔
      blindSlotRetained x start i.val ∧ blindRadiusPermit k F x start R i.val := by
  intro e t v w
  let c := blindVirtualCenter v i.val
  have hw : w.length = t := prefix_length v t
  have hc₀ : 2 ≤ c := Nat.le_add_right _ _
  obtain ⟨haddr,hc,hret⟩ := blindVirtualPhysical_slot x N l start slots hstart hlen i
  change blindSlotSource x start i.val = N+c at haddr
  change c+2 < l at hc
  let a : Fin l := ⟨c,by omega⟩
  have hvt (s : ℕ) (hs : s < t) : blindWordTape w s = v s :=
    blindWordTape_eq_of_prefix w v (by rw [hw]) s (by rwa [hw])
  have hrequest : blindTargetSourceAt (blindWordTape w) slots w.length =
      if blindSlotGuard v 0 i.val then some c else none := by
    rw [hw,blindTargetSourceAt_prefix_eq (blindWordTape w) v slots t hvt]
    have hmod : t%16 = 7 := by unfold t; omega
    have hdiv : t/16 = i.val := by unfold t; omega
    simp only [blindTargetSourceAt,hmod,hdiv,i.isLt,true_and,c]
  have haddress : blindFiniteTargetAddress l slots w = if blindSlotGuard v 0 i.val then some a else none := by
    unfold blindFiniteTargetAddress
    rw [hrequest]
    by_cases h : blindSlotGuard v 0 i.val <;> simp [h,hc,hc₀,a]
  have hf : blindFiniteQualified src a ↔ blindFlankQualified (fun j => x (N+j)) c = true := by
    unfold blindFiniteQualified
    change blindFlankQualified (blindFiniteSource src) c = true ↔ _
    rw [blindFlankQualified_iff _ _ hc₀,blindFlankQualified_iff _ _ hc₀]
    have H' (j : ℕ) (hj : j < l) : blindFiniteSource src j = x (N+j) := by
      simp only [blindFiniteSource,dite_eq_left hj]
      exact (hsrc ⟨j,hj⟩).symm
    rw [H' (c-2) (by omega),H' (c-1) (by omega),H' (c+1) (by omega),H' (c+2) hc]
  have hrad : blindPrescribedTargetPermit k F e R N w a.val ↔ blindRadiusPermit k F x start R i.val := by
    unfold blindPrescribedTargetPermit
    change blindBehavioralPermit k F e R (N+c) w ↔ _
    rw [← haddr]
    exact blindBehavioralPermit_matches k F hF x start H R i.val hH
  unfold blindFiniteTargetPermit
  rw [ite_eq_left hw.symm,haddress,hret]
  simp only [blindVirtualRetained,blindVirtualGuards,Finset.mem_filter,Finset.mem_univ,true_and]
  change _ ↔ (blindSlotGuard v 0 i.val ∧ blindFlankQualified (fun j => x (N+j)) c = true) ∧
    blindRadiusPermit k F x start R i.val
  by_cases hg : blindSlotGuard v 0 i.val
  · rw [ite_eq_left hg]
    change decide (blindPrescribedTargetPermit k F e R N w a.val ∧ blindFiniteQualified src a) = true ↔ _
    simp only [decide_eq_true_eq,hf,hrad,hg,true_and,and_comm]
  · simp [hg]

end
end Agafonov.Algthermo.Heads
