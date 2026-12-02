import Agafonov.Holzer.HolzerGenRouting
import Agafonov.Holzer.LemmaTwelveSchedule

/-!
Holzer (2002), Lemma 12, alphabet-general scheduled execution.
The numerical travel path and its signed-displacement lemmas, the
configuration encoding, and the initial position are imported from the
binary schedule. The letter-parametric instruction compiler preserves
exact list exhaustion.
-/

namespace Agafonov.Holzer

variable {α : Type}

theorem holzerGenExec_prefix_eq {σ : Type} {k : ℕ} (w : List α)
    (P Q : List (HolzerGenTable α σ k)) (c e d : BpConfiguration σ k w.length)
    (h : ∀ r, HolzerGenExec w P c r ↔ r = e) :
    HolzerGenExec w (P ++ Q) c d ↔ HolzerGenExec w Q e d := by
  rw [holzerGenExec_append]
  constructor
  · rintro ⟨r, hr, hd⟩
    have he := (h r).mp hr
    subst r
    exact hd
  · intro hd
    exact ⟨e, (h e).mpr rfl, hd⟩

def holzerGenStationary {σ : Type} {k : ℕ}
    (f : σ → HolzerView α k → List σ) : HolzerGenTable α σ k :=
  fun s v => (f s v).map (fun r => (r,bpStay k))

theorem holzerGenStationary_functional {σ : Type} {k : ℕ}
    (f : σ → HolzerView α k → List σ)
    (h : ∀ s v a b, a ∈ f s v → b ∈ f s v → a = b) :
    HolzerGenFunctional (holzerGenStationary f) := by
  intro s v a b ha hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
  rw [h s v u z hu hz]

theorem holzerGenStationary_step {σ : Type} {k : ℕ} (w : List α)
    (f : σ → HolzerView α k → List σ)
    (c d : BpConfiguration σ k w.length) :
    HolzerGenStep w (holzerGenStationary f) c d ↔
      d.1 ∈ f c.1 (fun i => HolzerRead w (c.2 i)) ∧ d.2 = c.2 := by
  constructor
  · rintro ⟨m, hm, hp⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
    have hs : r = d.1 := congrArg Prod.fst he
    have hmove : bpStay k = m := congrArg Prod.snd he
    subst r
    subst m
    refine ⟨hr, ?_⟩
    funext i
    apply Fin.ext
    have hi := hp i
    simp [bpStay, HolzerOffset] at hi
    omega
  · rintro ⟨hs, hp⟩
    refine ⟨bpStay k, List.mem_map.mpr ⟨d.1, hs, rfl⟩, ?_⟩
    intro i
    rw [hp]
    simp [bpStay, HolzerOffset]

def holzerGenUpdate {σ : Type} {k : ℕ} (f : σ → σ) : HolzerGenTable α σ k :=
  holzerGenStationary (fun s _ => [f s])

theorem holzerGenUpdate_functional {σ : Type} {k : ℕ} (f : σ → σ) :
    HolzerGenFunctional (holzerGenUpdate (α := α) (k := k) f) := by
  apply holzerGenStationary_functional
  intro _ _ a b ha hb
  exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

theorem holzerGenUpdate_correct {σ : Type} {k : ℕ} (w : List α)
    (f : σ → σ) (c d : BpConfiguration σ k w.length) :
    HolzerGenExec w [holzerGenUpdate f] c d ↔ d = (f c.1,c.2) := by
  rw [holzerGenExec_single, holzerGenUpdate, holzerGenStationary_step]
  constructor
  · rintro ⟨hs, hp⟩
    exact Prod.ext (List.mem_singleton.mp hs) hp
  · rintro rfl
    exact ⟨List.mem_singleton.mpr rfl, rfl⟩

def holzerGenWalkTable {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) (t : ℕ) :
    HolzerGenTable α σ k :=
  holzerGenSingle (fun s _ => (s, fun i => match f s with
    | none => .stay
    | some (p,q) => bpTravelDir (p i).val (q i).val t))

def holzerGenWalk {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) :
    List (HolzerGenTable α σ k) :=
  (List.range (n+1)).map (holzerGenWalkTable f)

theorem holzerGenWalk_length {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) :
    (holzerGenWalk (α := α) f).length = n+1 := by simp [holzerGenWalk]

theorem holzerGenWalk_functional {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) :
    ∀ δ ∈ holzerGenWalk (α := α) f, HolzerGenFunctional δ := by
  intro δ h
  change δ ∈ (List.range (n+1)).map (holzerGenWalkTable f) at h
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  exact holzerGenSingle_functional _

theorem holzerGenWalk_none {σ : Type} {k : ℕ} (w : List α)
    (f : σ → Option (BpPositions k w.length × BpPositions k w.length))
    (s : σ) (p : BpPositions k w.length) (h : f s = none)
    (d : BpConfiguration σ k w.length) :
    HolzerGenExec w (holzerGenWalk f) (s,p) d ↔ d = (s,p) := by
  have he : HolzerGenExec w (holzerGenWalk f) (s,p) (s,p) := by
    unfold holzerGenWalk
    apply holzerGenExec_range w (holzerGenWalkTable f) (fun _ => (s,p))
    intro t _
    apply holzerGenStep_single
    · rfl
    · intro i
      simp [h, HolzerOffset]
  constructor
  · intro hd
    exact holzerGenExec_unique w _ (holzerGenWalk_functional f) hd he
  · rintro rfl
    exact he

theorem holzerGenWalk_some {σ : Type} {k : ℕ} (w : List α)
    (f : σ → Option (BpPositions k w.length × BpPositions k w.length))
    (s : σ) (p q : BpPositions k w.length) (h : f s = some (p,q))
    (d : BpConfiguration σ k w.length) :
    HolzerGenExec w (holzerGenWalk f) (s,p) d ↔ d = (s,q) := by
  let c : ℕ → BpConfiguration σ k w.length :=
    fun t => (s, fun i => bpTravelCell (p i) (q i) t)
  have hs : c 0 = (s,p) := Prod.ext rfl (funext (fun i => bpTravel_zero _ _))
  have ht : c (w.length+1) = (s,q) :=
    Prod.ext rfl (funext (fun i => bpTravel_end _ _))
  have hr := holzerGenExec_range w (holzerGenWalkTable f) c (w.length+1) (by
    intro t _
    apply holzerGenStep_single
    · rfl
    · intro i
      dsimp only [c]
      rw [h]
      exact bpTravel_step (p i) (q i) t)
  rw [hs, ht] at hr
  constructor
  · intro hd
    exact holzerGenExec_unique w _ (holzerGenWalk_functional f) hd hr
  · rintro rfl
    exact hr

noncomputable def holzerGenMachine {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (HolzerGenTable α σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d) :
    HolzerNonuniformMachine α k (Fintype.card σ) := by
  classical
  exact {
    start := bpCode σ s
    final := Finset.univ.filter (fun r => F ((bpCode σ).symm r))
    program := fun n => (P n).map holzerGenInstruction
    polynomial := by
      obtain ⟨C,d,hC,hb⟩ := hp
      exact ⟨C,d,hC,fun n => by simpa only [List.length_map] using hb n⟩ }

theorem holzerGenMachine_det {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (HolzerGenTable α σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d)
    (hd : ∀ n δ, δ ∈ P n → HolzerGenFunctional δ) :
    HolzerNuDeterministic (holzerGenMachine P s F hp) := by
  intro n δ h
  change δ ∈ (P n).map holzerGenInstruction at h
  obtain ⟨η, hη, rfl⟩ := List.mem_map.mp h
  exact holzerGenInstruction_det η (hd n η hη)

private theorem holzerGenMachine_slot {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (HolzerGenTable α σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d)
    (w : List α) (t : ℕ) (ht : t < (P w.length).length) :
    (HolzerNonuniformExecution (holzerGenMachine P s F hp)).instructionAt w.length t =
      some (holzerGenInstruction ((P w.length)[t])) := by
  change ((P w.length).map holzerGenInstruction)[t]? = _
  rw [List.getElem?_map, getElem?_pos (P w.length) t ht]
  rfl

private theorem holzerGenStep_timed {σ : Type} [Fintype σ] {k : ℕ}
    (E : HolzerExecution α k (Fintype.card σ)) (w : List α) (t : ℕ)
    (δ : HolzerGenTable α σ k) (h : E.instructionAt w.length t = some (holzerGenInstruction δ))
    (c d : BpConfiguration σ k w.length) :
    HolzerStep E w t (bpConfig c) (bpConfig d) ↔ HolzerGenStep w δ c d := by
  rw [holzerGenStep_instruction]
  constructor
  · rintro ⟨a,η,hη,ha⟩
    have he := Option.some.inj (hη.symm.trans h)
    subst η
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,holzerGenInstruction δ,h,ha⟩

theorem holzerGenMachine_prefix {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (HolzerGenTable α σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d)
    (w : List α) (t : ℕ) (ht : t ≤ (P w.length).length)
    (d : BpConfiguration σ k w.length) :
    HolzerRun (HolzerNonuniformExecution (holzerGenMachine P s F hp)) w t (bpConfig d) ↔
      HolzerGenExec w ((P w.length).take t) (s,bpInitialPos k w.length) d := by
  induction t generalizing d with
  | zero =>
      change bpConfig d = bpConfig (s,bpInitialPos k w.length) ↔
        d = (s,bpInitialPos k w.length)
      exact ⟨fun he => bpConfig_injective (σ := σ) (k := k) (n := w.length) he,
        congrArg bpConfig⟩
  | succ t ih =>
      have hlt : t < (P w.length).length := by omega
      rw [List.take_succ_eq_append_getElem hlt, holzerGenExec_append]
      constructor
      · rintro ⟨r, hr, hs⟩
        obtain ⟨c,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) r
        exact ⟨c,(ih (d := c) (by omega)).mp hr,
          (holzerGenExec_single w _ _ _).mpr
            ((holzerGenStep_timed _ w t _ (holzerGenMachine_slot P s F hp w t hlt) c d).mp hs)⟩
      · rintro ⟨c, hc, hs⟩
        exact ⟨bpConfig c,(ih (d := c) (by omega)).mpr hc,
          (holzerGenStep_timed _ w t _ (holzerGenMachine_slot P s F hp w t hlt) c d).mpr
            ((holzerGenExec_single w _ _ _).mp hs)⟩

theorem holzerGenMachine_accepts {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (HolzerGenTable α σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C*(n+1)^d)
    (w : List α) :
    HolzerNonuniformAccepts (holzerGenMachine P s F hp) w ↔
      ∃ d, HolzerGenExec w (P w.length) (s,bpInitialPos k w.length) d ∧ F d.1 := by
  classical
  have hlen : ((holzerGenMachine P s F hp).program w.length).length = (P w.length).length := by
    change ((P w.length).map holzerGenInstruction).length = _
    simp
  unfold HolzerNonuniformAccepts
  rw [hlen]
  have hprefix (d : BpConfiguration σ k w.length) :=
    holzerGenMachine_prefix P s F hp w (P w.length).length le_rfl d
  have haccept (d : BpConfiguration σ k w.length) :
      (bpConfig d).state ∈ (holzerGenMachine P s F hp).final ↔ F d.1 := by
    change bpCode σ d.1 ∈ Finset.univ.filter
      (fun r => F ((bpCode σ).symm r)) ↔ F d.1
    simp
  constructor
  · rintro ⟨c,hc,hf⟩
    obtain ⟨d,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) c
    refine ⟨d,?_,(haccept d).mp hf⟩
    have he := (hprefix d).mp hc
    rwa [List.take_length] at he
  · rintro ⟨d,hd,hf⟩
    refine ⟨bpConfig d, (hprefix d).mpr ?_, (haccept d).mpr hf⟩
    rwa [List.take_length]

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGenExec_prefix_eq
#print axioms Agafonov.Holzer.holzerGenStationary_functional
#print axioms Agafonov.Holzer.holzerGenStationary_step
#print axioms Agafonov.Holzer.holzerGenUpdate_functional
#print axioms Agafonov.Holzer.holzerGenUpdate_correct
#print axioms Agafonov.Holzer.holzerGenWalk_length
#print axioms Agafonov.Holzer.holzerGenWalk_functional
#print axioms Agafonov.Holzer.holzerGenWalk_none
#print axioms Agafonov.Holzer.holzerGenWalk_some
#print axioms Agafonov.Holzer.holzerGenMachine_det
#print axioms Agafonov.Holzer.holzerGenMachine_prefix
#print axioms Agafonov.Holzer.holzerGenMachine_accepts
