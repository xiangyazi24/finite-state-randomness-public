module
public import Agafonov.Algthermo.Heads.BlindStageTargetChoice
public import Agafonov.Algthermo.Heads.BlindWrittenGeometry
@[expose] public section

/-!
# One causal guarded writer for the physical blind stage

The restricted separator (§2.3) first computes the transport
cut and behavioral entrances on the pilot. The resulting
writer leaves this pilot prefix unchanged and reads a fresh
raw bit and a copy coin at each target step.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- The transport stop is bounded on every sample. -/
theorem blindTransportCut_le (x : ℕ → Fin 2) (N : ℕ) : blindTransportCut x N ≤ 4*N := by
  unfold blindTransportCut
  split
  next h => exact (Nat.find_spec h).1
  next => exact le_rfl

/-- A finite source certificate for the radius writer: the
candidate and its four flank reads lie below the source cap. -/
def blindPhysicalTargetAllow {m H : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) H) (L N R : ℕ) (coin : ℕ → Bool)
    (w : List (Fin 2)) (t c : ℕ) : Bool :=
  decide (c+2 < L ∧ blindPrescribedTargetPermit k F e R N w c) && coin t

/-- Outside the target phase use the pilot, and inside it
write through the qualified raw-bit and copy-coin rule. -/
def blindPhysicalWrittenTape {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (old source transport : ℕ → Fin 2) (input : ℕ → Bool × Fin 2) (N R : ℕ) : ℕ → Fin 2 :=
  let pilot := blindTransportPilot old source transport N
  let start := N+N/2+blindTransportCut pilot N
  have hstart : start ≤ 6*N := by
    have h := blindTransportCut_le pilot N
    dsimp [start]
    omega
  let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hstart
  let m₀ := (N/2-5)/16
  let raw := fun i => (input i).2
  let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
  let target := blindTargetWrite raw source m₀ (blindQualifiedTargetPermit raw source m₀ allow)
  blindStageVirtualTape old source transport target N

/-- The pilot supplies exactly the behavioral records of the
actual copied tape at the target entrance. -/
theorem blindBehavioralEntrance_prefix_eq {k : ℕ} (F : FeedbackTable k) (x y : ℕ → Fin 2)
    (N H : ℕ) (hN : N ≤ H) (h : ∀ i < N, x i = y i) :
    blindBehavioralEntranceAt F x N H hN = blindBehavioralEntranceAt F y N H hN := by
  have hr := blindFeedback_prefix_eq F x y N h
  have ht := blindStage_toggle_eq x y N h
  unfold blindBehavioralEntranceAt blindDriftStateOf
  simp only [hr,ht]

/-- After fixing the source vector and the entrance, the
physical writer emits the finite causal target word. -/
theorem blindQualifiedTarget_eq_causal {m H L : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) H) (N R slots n : ℕ)
    (src : ℕ → Fin 2) (input : ℕ → Bool × Fin 2) :
    let finite : Fin L → Fin 2 := fun i => src i.val
    let raw := fun i => (input i).2
    let allow := blindPhysicalTargetAllow k F e L N R (fun i => (input i).1)
    prefixList (blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)) n =
      causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots
        (blindPrescribedTargetPermit k F e R N) finite)) input n := by
  intro finite raw allow
  let permit := blindPrescribedTargetPermit k F e R N
  let fp := blindFiniteTargetPermit finite slots permit
  let u := blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)
  let v := blindTargetWrite raw (blindFiniteSource finite) slots (fun w i => fp w i && (input i).1)
  have hprefix (t : ℕ) : prefixList u t = prefixList v t := by
    induction t with
    | zero => simp [prefix_zero]
    | succ t ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',AdaptiveMultiheadGambler.prefixList_snoc',ih]
      apply congrArg (fun b => prefixList v t++[b])
      have hq : blindTargetSourceAt (blindWordTape (prefixList v t)) slots t =
          blindTargetSourceAt raw slots t := by
        rw [blindTargetSourceAt_prefix_eq (blindWordTape (prefixList v t)) v slots t
          (fun i hi => blindWordTape_eq_of_prefix _ _ (by rw [prefix_length]) i (by rwa [prefix_length]))]
        exact blindTargetSourceAt_written raw (blindFiniteSource finite) slots t
          (fun w i => fp w i && (input i).1)
      have hlen : (prefixList v t).length = t := prefix_length _ _
      have hu : u t = if blindQualifiedTargetPermit raw src slots allow (prefixList v t) t then
          (blindTargetSourceAt raw slots t).elim (raw t) src else raw t := by
        unfold u blindTargetWrite
        rw [← blindTargetWrite_prefix,ih]
      have hv : v t = if (fp (prefixList v t) t && (input t).1) then
          (blindTargetSourceAt raw slots t).elim (raw t) (blindFiniteSource finite) else raw t := by
        unfold v blindTargetWrite
        rw [← blindTargetWrite_prefix]
        rfl
      rw [hu,hv]
      unfold fp blindFiniteTargetPermit blindFiniteTargetAddress blindQualifiedTargetPermit
      rw [ite_eq_left hlen.symm,hlen,hq]
      cases hc : blindTargetSourceAt raw slots t with
      | none => rfl
      | some c =>
        have hmin : 2 ≤ c := by
          obtain ⟨i,_,_,_,rfl⟩ := blindTargetSourceAt_some raw slots t c hc
          unfold blindVirtualCenter blindSlotSource
          omega
        change (if blindFlankQualified src c && allow (prefixList v t) t c then _ else _) = _
        by_cases hL : c+2 < L
        · have hfin : c < L := by omega
          let cf : Fin L := ⟨c,hfin⟩
          have hs (i : ℕ) (hi : i < L) : blindFiniteSource finite i = src i := by
            simp only [blindFiniteSource,dite_eq_left hi,finite]
          have hf : blindFiniteQualified finite cf ↔ blindFlankQualified src c = true := by
            unfold blindFiniteQualified
            change blindFlankQualified (blindFiniteSource finite) c = true ↔ _
            rw [blindFlankQualified_iff _ _ hmin,blindFlankQualified_iff _ _ hmin,
              hs (c-2) (by omega),hs (c-1) (by omega),hs (c+1) (by omega),hs (c+2) hL]
          have hf' : blindFiniteQualified finite ⟨c,hfin⟩ ↔ blindFlankQualified src c = true := hf
          by_cases hq : blindFlankQualified src c = true <;>
            by_cases hp : permit (prefixList v t) c <;>
              simp [allow,blindPhysicalTargetAllow,hmin,hL,hs c hfin,hf',hq,hp,permit]
        · simp [allow,blindPhysicalTargetAllow,hL,hmin]
  rw [show prefixList (blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)) n =
    prefixList v n from hprefix n]
  exact blindPrescribedTarget_causalWord k F e R N slots finite input n

end
end Agafonov.Algthermo.Heads
