import Agafonov.Holzer.CollapseForward
import Agafonov.Holzer.LemmaTwelveSchedule

/-!
# Synchronized nonuniform replay

Holzer (2002), Theorem 10 and Corollary 11. The existing typed
program compiler for Lemma 12 can implement a scheduled scan.
Here a local table has a motion vector independent of both its
control and its observation. Completed deterministic executions
of such a list have the synchronized trajectory convention.
-/

namespace Agafonov.Holzer

/-- A table whose movement is prescribed independently of control and
input (Holzer, Theorem 10 and Corollary 11). -/
def CollapseMotion {σ : Type} {k : ℕ} (δ : BpTable σ k) : Prop :=
  ∃ m : BpMotion k, ∀ s v a, a ∈ δ s v → a.2 = m

/-- A stationary update has data-independent motion (Corollary 11). -/
theorem collapseStationary_motion {σ : Type} {k : ℕ}
    (f : σ → HolzerView Bool k → List σ) :
    CollapseMotion (bpStationary f) := by
  refine ⟨bpStay k,?_⟩
  intro s v a ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
  rfl

/-- A control-only update is stationary (Corollary 11). -/
theorem collapseUpdate_motion {σ : Type} {k : ℕ} (f : σ → σ) :
    CollapseMotion (bpUpdate (k := k) f) :=
  collapseStationary_motion _

/-- A walk between two prescribed tuples of addresses is independent
of finite control, including the padding stays (Corollary 11). -/
theorem collapseWalk_motion {σ : Type} {k n : ℕ}
    (p r : BpPositions k n) :
    ∀ δ ∈ bpWalk (σ := σ) (fun _ => some (p,r)), CollapseMotion δ := by
  intro δ hδ
  change δ ∈ (List.range (n+1)).map (bpWalkTable (fun _ : σ => some (p,r))) at hδ
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hδ
  refine ⟨fun i => bpTravelDir (p i).val (r i).val t,?_⟩
  intro s v a ha
  change a ∈ [(s,fun i => bpTravelDir (p i).val (r i).val t)] at ha
  have he := List.mem_singleton.mp ha
  exact congrArg Prod.snd he

private theorem collapse_exec_positions {σ : Type} {k : ℕ}
    (w v : List Bool) (P : List (BpTable σ k))
    (hm : ∀ δ ∈ P, CollapseMotion δ)
    (c e : BpConfiguration σ k w.length)
    (d f : BpConfiguration σ k v.length)
    (hs : ∀ i, (c.2 i).val = (d.2 i).val)
    (he : BpExec w P c e) (hf : BpExec v P d f) :
    ∀ i, (e.2 i).val = (f.2 i).val := by
  induction P generalizing c d with
  | nil =>
      change e = c at he
      change f = d at hf
      subst e
      subst f
      exact hs
  | cons δ P ih =>
      obtain ⟨u,⟨m,hmem,hpos⟩,hu⟩ := he
      obtain ⟨z,⟨l,hmem',hpos'⟩,hz⟩ := hf
      obtain ⟨a,ha⟩ := hm δ List.mem_cons_self
      have hm' : m = a := ha _ _ _ hmem
      have hl' : l = a := ha _ _ _ hmem'
      subst m
      subst l
      apply ih (fun η hη => hm η (List.mem_cons_of_mem _ hη)) u z ?_ hu hz
      intro i
      have hp := hpos i
      have hq := hpos' i
      have h := hs i
      omega

private theorem collapse_run_bound {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q) (w : List Bool)
    (t : ℕ) (c : HolzerConfig k q w.length)
    (hc : HolzerRun (HolzerNonuniformExecution M) w t c) :
    t ≤ (M.program w.length).length := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
      obtain ⟨_,_,_,δ,hδ,_⟩ := hc
      change (M.program w.length)[t]? = some δ at hδ
      obtain ⟨ht,_⟩ := List.getElem?_eq_some_iff.mp hδ
      exact ht

private theorem collapse_run_prefix_exists {k q : ℕ}
    (E : HolzerExecution Bool k q) (w : List Bool) (T : ℕ)
    (h : ∃ c, HolzerRun E w T c) :
    ∀ t ≤ T, ∃ c, HolzerRun E w t c := by
  induction T with
  | zero =>
      intro t ht
      have he : t = 0 := by omega
      subst t
      exact h
  | succ T ih =>
      intro t ht
      by_cases he : t = T+1
      · subst t
        exact h
      · obtain ⟨_c,d,hd,_⟩ := h
        exact ih ⟨d,hd⟩ t (by omega)

private theorem collapse_replay_bound {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d)
    (w : List Bool) (t : ℕ) (c : HolzerConfig k (Fintype.card σ) w.length)
    (hc : HolzerRun (HolzerNonuniformExecution (bpMachine P s F hp)) w t c) :
    t ≤ (P w.length).length := by
  have h := collapse_run_bound (bpMachine P s F hp) w t c hc
  change t ≤ ((P w.length).map bpInstruction).length at h
  rwa [List.length_map] at h

private theorem collapse_replay_unique {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d)
    (hd : ∀ n δ, δ ∈ P n → BpFunctional δ)
    (w : List Bool) (t : ℕ)
    (c d : HolzerConfig k (Fintype.card σ) w.length)
    (hc : HolzerRun (HolzerNonuniformExecution (bpMachine P s F hp)) w t c)
    (he : HolzerRun (HolzerNonuniformExecution (bpMachine P s F hp)) w t d) :
    c = d := by
  have ht := collapse_replay_bound P s F hp w t c hc
  obtain ⟨u,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) c
  obtain ⟨v,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) d
  have hu := (bpMachine_prefix P s F hp w t ht u).mp hc
  have hv := (bpMachine_prefix P s F hp w t ht v).mp he
  exact congrArg bpConfig (bpExec_unique w _ (fun δ hδ =>
    hd w.length δ (List.mem_of_mem_take hδ)) hu hv)

/-- Holzer, Theorem 10 and Corollary 11: deterministic scheduled
tables with a completed execution on every word satisfy U, including
the full-program exhaustion requirement. This uses the existing
Lemma 12 compiler, not an additional machine semantics. -/
theorem collapseReplay_synchronized {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d)
    (hd : ∀ n δ, δ ∈ P n → BpFunctional δ)
    (hm : ∀ n δ, δ ∈ P n → CollapseMotion δ)
    (hfull : ∀ w : List Bool, ∃ d,
      BpExec w (P w.length) (s,bpInitialPos k w.length) d) :
    HolzerNuU (bpMachine P s F hp) := by
  let M := bpMachine P s F hp
  let E := HolzerNonuniformExecution M
  have hbound (w : List Bool) (t : ℕ)
      (c : HolzerConfig k (Fintype.card σ) w.length)
      (hc : HolzerRun E w t c) : t ≤ (P w.length).length :=
    collapse_replay_bound P s F hp w t c hc
  have hrun (w : List Bool) :
      ∃ c, HolzerRun E w (P w.length).length c := by
    obtain ⟨d,hd'⟩ := hfull w
    refine ⟨bpConfig d,(bpMachine_prefix P s F hp w _ le_rfl d).mpr ?_⟩
    rw [List.take_length]
    exact hd'
  have hblocked (w : List Bool) (t : ℕ)
      (c : HolzerConfig k (Fintype.card σ) w.length)
      (hc : HolzerRun E w t c) :
      HolzerBlocked E w t c ↔ t = (P w.length).length := by
    constructor
    · intro hb
      have ht := hbound w t c hc
      by_cases he : t = (P w.length).length
      · exact he
      · obtain ⟨d,r,hr,hs⟩ := collapse_run_prefix_exists E w
          (P w.length).length (hrun w) (t+1) (by omega)
        have hcr := collapse_replay_unique P s F hp hd w t c r hc hr
        subst r
        exact (hb d hs).elim
    · intro he
      subst t
      apply HolzerNoInstruction_blocked
      change ((P w.length).map bpInstruction)[(P w.length).length]? = none
      exact List.getElem?_eq_none (by simp)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro w v hlen t c d hc hd'
    have ht := hbound w t c hc
    have ht' := hbound v t d hd'
    obtain ⟨u,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) c
    obtain ⟨z,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) d
    have hu := (bpMachine_prefix P s F hp w t ht u).mp hc
    have hz := (bpMachine_prefix P s F hp v t ht' z).mp hd'
    have he : (P v.length).take t = (P w.length).take t :=
      congrArg (fun n => (P n).take t) hlen.symm
    rw [he] at hz
    funext i
    exact collapse_exec_positions w v _ (fun δ hδ =>
      hm w.length δ (List.mem_of_mem_take hδ))
      _ u _ z (fun _ => rfl) hu hz i
  · intro n
    refine ⟨(P n).length,?_⟩
    intro w hw
    subst n
    exact ⟨hrun w,fun t c hc => ⟨hbound w t c hc,(hblocked w t c hc)⟩⟩
  · intro w t c hc
    change t = ((P w.length).map bpInstruction).length
    rw [List.length_map]
    exact (hblocked w t c hc.1).mp hc.2

end Agafonov.Holzer

#print axioms Agafonov.Holzer.collapseStationary_motion
#print axioms Agafonov.Holzer.collapseUpdate_motion
#print axioms Agafonov.Holzer.collapseWalk_motion
#print axioms Agafonov.Holzer.collapseReplay_synchronized
