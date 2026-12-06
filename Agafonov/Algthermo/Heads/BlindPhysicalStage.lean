module
public import Agafonov.Algthermo.Heads.BlindVirtualPhysical
public import Agafonov.Algthermo.Heads.ToggleFairSpeed
@[expose] public section

/-!
# Capped source, transport and target concatenation

The physical stage of the restricted blind separator (§2.2)
uses three separate streams. Transport depends only on the
old prefix, source and transport streams. The virtual target
starts in the prescribed toggle phase and does not influence
the transport cut.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- The old tape, source corridor and infinite fair-transport
continuation before the second stop is computed. -/
def blindTransportPilot (old source transport : ℕ → Fin 2) (N : ℕ) (i : ℕ) : Fin 2 :=
  if i < N then old i else if i < N+N/2 then source (i-N) else transport (i-(N+N/2))

/-- The first admissible hit within the transport cap. Failure
uses the cap, which defines a total finite experiment. -/
def blindTransportCut (x : ℕ → Fin 2) (N : ℕ) : ℕ :=
  if h : ∃ t, t ≤ 4*N ∧ N+2 ≤ (toggleRun x (N+N/2+t)).2 then Nat.find h else 4*N

/-- A capped virtual stage uses the pilot up to the stop and
the untouched independent target stream after the stop. -/
def blindStageVirtualTape (old source transport target : ℕ → Fin 2) (N : ℕ) (i : ℕ) : Fin 2 :=
  let pilot := blindTransportPilot old source transport N
  let start := N+N/2+blindTransportCut pilot N
  if i < start then pilot i else target (i-start)

/-- Toggle states at a cutoff are determined by the letters
strictly before it. -/
theorem blindStage_toggle_eq (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ i < n, x i = y i) :
    toggleRun x n = toggleRun y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [toggleRun,toggleRun,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self _)]

/-- On a successful capped pilot, the cut is exact and the
virtual target starts in phase zero at the first source center. -/
theorem blindStageVirtual_entrance (old source transport target : ℕ → Fin 2) (N : ℕ)
    (hbefore : (toggleRun (blindTransportPilot old source transport N) (N+N/2)).2 < N+2)
    (hcap : N+2 ≤ (toggleRun (blindTransportPilot old source transport N) (N+N/2+4*N)).2) :
    let pilot := blindTransportPilot old source transport N
    let t := blindTransportCut pilot N
    let start := N+N/2+t
    t ≤ 4*N ∧ toggleRun (blindStageVirtualTape old source transport target N) start = (false,N+2) := by
  intro pilot t start
  have hex : ∃ t, t ≤ 4*N ∧ N+2 ≤ (toggleRun pilot (N+N/2+t)).2 := ⟨4*N,le_rfl,hcap⟩
  have ht : t = Nat.find hex := by rw [show t = blindTransportCut pilot N from rfl,blindTransportCut,dite_eq_left hex]
  obtain ⟨r,hr,hrcap,he,hprev⟩ := blindTransport_first_hit pilot (N+N/2) (4*N) (N+2) hbefore hcap
  have hrEq : r = t := by
    apply le_antisymm
    · by_contra! h
      have H := hprev t h
      have ht' := (Nat.find_spec hex).2
      rw [← ht] at ht'
      exact H.not_ge ht'
    · rw [ht]
      exact Nat.find_min' hex ⟨hrcap,he.ge⟩
  have heq : toggleRun (blindStageVirtualTape old source transport target N) start = toggleRun pilot start :=
    blindStage_toggle_eq _ _ _ (fun i hi => by
      change (if i < start then pilot i else target (i-start)) = pilot i
      exact ite_eq_left hi)
  rw [heq,show start = N+N/2+t from rfl,← hrEq]
  exact ⟨hrcap,blindTransport_first_hit_phase pilot _ r _ hr he hprev⟩

/-- The virtual target and the written corridor recover their
separate source streams at every nonnegative relative address
within their respective windows. -/
theorem blindStageVirtual_streams (old source transport target : ℕ → Fin 2)
    (N : ℕ) :
    let pilot := blindTransportPilot old source transport N
    let start := N+N/2+blindTransportCut pilot N
    let x := blindStageVirtualTape old source transport target N
    (∀ i < N/2, x (N+i) = source i) ∧ (∀ i, x (start+i) = target i) := by
  intro pilot start x
  constructor
  · intro i hi
    have hcut : N+i < start := by dsimp [start]; omega
    change (if N+i < start then pilot (N+i) else target (N+i-start)) = source i
    rw [ite_eq_left hcut]
    change (if N+i < N then old (N+i) else
      if N+i < N+N/2 then source (N+i-N) else transport (N+i-(N+N/2))) = source i
    rw [ite_eq_right (by omega),ite_eq_left (Nat.add_lt_add_left hi N),Nat.add_sub_cancel_left]
  · intro i
    change (if start+i < start then pilot (start+i) else target (start+i-start)) = target i
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]

/-- On a successful transport the physical raw candidates are
exactly those of the independent virtual target and source streams. -/
theorem blindStageVirtual_retained (old source transport target : ℕ → Fin 2)
    (N m : ℕ) (hL : 16*m+5 ≤ N/2)
    (hbefore : (toggleRun (blindTransportPilot old source transport N) (N+N/2)).2 < N+2)
    (hcap : N+2 ≤ (toggleRun (blindTransportPilot old source transport N) (N+N/2+4*N)).2) :
    let pilot := blindTransportPilot old source transport N
    let start := N+N/2+blindTransportCut pilot N
    let x := blindStageVirtualTape old source transport target N
    ∀ i : Fin m, blindSlotRetained x start i.val ↔ i ∈ blindVirtualRetained target source m := by
  intro pilot start x i
  obtain ⟨_,hstate⟩ := blindStageVirtual_entrance old source transport target N hbefore hcap
  obtain ⟨hsource,htarget⟩ := blindStageVirtual_streams old source transport target N
  change ∀ j < N/2, x (N+j) = source j at hsource
  have hV : (fun j => x (start+j)) = target := funext htarget
  obtain ⟨_,hc,hret⟩ := blindVirtualPhysical_slot x N (N/2) start m hstate hL i
  rw [hV] at hc hret
  let c := blindVirtualCenter target i.val
  have hc₀ : 2 ≤ c := by unfold c blindVirtualCenter; omega
  have hE : blindFlankQualified (fun j => x (N+j)) c = true ↔ blindFlankQualified source c = true := by
    rw [blindFlankQualified_iff _ c hc₀,blindFlankQualified_iff _ c hc₀]
    have hc' : c+2 < N/2 := hc
    rw [hsource (c-2) (by omega),hsource (c-1) (by omega),
      hsource (c+1) (by omega),hsource (c+2) hc']
  rw [hret]
  simp only [blindVirtualRetained,Finset.mem_filter]
  change (i ∈ blindVirtualGuards target m ∧
    blindFlankQualified (fun j => x (N+j)) c = true) ↔
    (i ∈ blindVirtualGuards target m ∧ blindFlankQualified source c = true)
  rw [hE]

end
end Agafonov.Algthermo.Heads
