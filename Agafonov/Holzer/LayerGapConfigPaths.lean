module
public import Agafonov.Holzer.LayerGapConfigSlots
public import Agafonov.Holzer.HeadsTrackCore
@[expose] public section
/-!
# Configuration paths for layered accessibility
Holzer (2002), Lemma 7. Read all heads, traverse the finite action
comb, then commit. The absorbing accepting slot records a strictly
earlier blocked-final prefix, not an entry into a final state.
-/
namespace Agafonov.Holzer
noncomputable section
/-- A path through a prescribed list of literal micro-instructions. -/
def LayerGapSlotPath {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) :
    List (LayerGapConfigPhase k q) → LayerGapConfigSlot k q n →
      LayerGapConfigSlot k q n → Prop
  | [], s, z => z = s
  | p :: ps, s, z =>
      ∃ u, u ∈ layerGapActualSuccessors M det x p s ∧
        LayerGapSlotPath M det x ps u z
/-- Concatenation is relational composition (Holzer, Lemma 7). -/
theorem layerGapSlotPath_append {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (ps qs : List (LayerGapConfigPhase k q))
    (s z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x (ps ++ qs) s z ↔
      ∃ u, LayerGapSlotPath M det x ps s u ∧
        LayerGapSlotPath M det x qs u z := by
  induction ps generalizing s with
  | nil =>
      constructor
      · intro h
        exact ⟨s,rfl,h⟩
      · rintro ⟨u,hu,h⟩
        change u = s at hu
        subst u
        exact h
  | cons p ps ih =>
      constructor
      · rintro ⟨u,hu,h⟩
        obtain ⟨v,hv,hz⟩ := (ih u).mp h
        exact ⟨v,⟨u,hu,hv⟩,hz⟩
      · rintro ⟨v,⟨u,hu,hv⟩,hz⟩
        exact ⟨u,hu,(ih u).mpr ⟨v,hv,hz⟩⟩
private theorem gapPath_single {k q n : ℕ}
    {M : HolzerMachine Bool k q} {det : Bool} {x : Fin n → Bool}
    {p : LayerGapConfigPhase k q} {ps : List (LayerGapConfigPhase k q)}
    {s u z : LayerGapConfigSlot k q n}
    (h : layerGapActualSuccessors M det x p s = [u]) :
    LayerGapSlotPath M det x (p :: ps) s z ↔
      LayerGapSlotPath M det x ps u z := by
  change (∃ v, v ∈ layerGapActualSuccessors M det x p s ∧
    LayerGapSlotPath M det x ps v z) ↔ _
  rw [h]
  constructor
  · rintro ⟨v,hv,hp⟩
    have he : v = u := List.mem_singleton.mp hv
    subst v
    exact hp
  · intro hp
    exact ⟨u,by simp,hp⟩
private theorem gapPath_pair {k q n : ℕ}
    {M : HolzerMachine Bool k q} {det : Bool} {x : Fin n → Bool}
    {p : LayerGapConfigPhase k q} {ps : List (LayerGapConfigPhase k q)}
    {s u v z : LayerGapConfigSlot k q n}
    (h : layerGapActualSuccessors M det x p s = [u,v]) :
    LayerGapSlotPath M det x (p :: ps) s z ↔
      LayerGapSlotPath M det x ps u z ∨
      LayerGapSlotPath M det x ps v z := by
  change (∃ a, a ∈ layerGapActualSuccessors M det x p s ∧
    LayerGapSlotPath M det x ps a z) ↔ _
  rw [h]
  constructor
  · rintro ⟨a,ha,hp⟩
    have he : a = u ∨ a = v := by simpa using ha
    rcases he with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (hp | hp)
    · exact ⟨u,by simp,hp⟩
    · exact ⟨v,by simp,hp⟩
private theorem gapPath_one {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (p : LayerGapConfigPhase k q) (s z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x [p] s z ↔
      z ∈ layerGapActualSuccessors M det x p s := by
  constructor
  · rintro ⟨u,hu,hz⟩
    change z = u at hz
    subst z
    exact hu
  · intro hz
    exact ⟨z,hz,rfl⟩
private theorem gapRead_cons_buffer {k q n : ℕ} (x : Fin n → Bool)
    (c : HolzerConfig k q n) (v : Fin k → Fin 2)
    (i : Fin k) (is : List (Fin k)) :
    (fun j => if j ∈ is then layerGapReadDigit x c j
      else Function.update v i (layerGapReadDigit x c i) j) =
    (fun j => if j ∈ i :: is then layerGapReadDigit x c j else v j) := by
  funext j
  by_cases hj : j ∈ is
  · simp [hj]
  · by_cases he : j = i
    · subst j
      simp [hj]
    · simp [hj,he]
private theorem gapRead_single {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (i : Fin k) :
    layerGapActualSuccessors M det x (.read i) (layerGapPending c v) =
      [layerGapPending c (Function.update v i (layerGapReadDigit x c i))] := by
  simp [layerGapActualSuccessors,layerGapSuccessors,layerGapPending,
    layerGapPhaseQuery,layerGapReadDigit,layerGapReadBit]
  rfl
/-- Reads overwrite exactly the listed buffer coordinates (Lemma 7). -/
theorem layerGapReadPath_iff {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (c : HolzerConfig k q n) (is : List (Fin k))
    (v : Fin k → Fin 2) (z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x (is.map LayerGapConfigPhase.read)
        (layerGapPending c v) z ↔
      z = layerGapPending c
        (fun j => if j ∈ is then layerGapReadDigit x c j else v j) := by
  induction is generalizing v with
  | nil => simp [LayerGapSlotPath]
  | cons i is ih =>
      rw [List.map_cons,gapPath_single (gapRead_single M det x c v i),
        ih,gapRead_cons_buffer]
private theorem gapChoice_selected {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (as : List (HolzerAction k q)) (c : HolzerConfig k q n)
    (z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x (as.map LayerGapConfigPhase.choose)
        (layerGapSelected c) z ↔ z = layerGapSelected c := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      have h : layerGapActualSuccessors M det x (.choose a)
          (layerGapSelected c) = [layerGapSelected c] := by
        simp [layerGapActualSuccessors,layerGapSuccessors,layerGapSelected]
      rw [List.map_cons,gapPath_single h,ih]
private theorem gapChoice_skip {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (c : HolzerConfig k q n) (v : Fin k → Fin 2) (a : HolzerAction k q)
    (ha : ¬ HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a) :
    layerGapActualSuccessors M det x (.choose a) (layerGapPending c v) =
      [layerGapPending c v] := by
  simp [layerGapActualSuccessors,layerGapSuccessors,layerGapPending,ha]
private theorem gapChoice_take {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (c : HolzerConfig k q n) (v : Fin k → Fin 2) (a : HolzerAction k q)
    (hd : det = true)
    (ha : HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a) :
    layerGapActualSuccessors M det x (.choose a) (layerGapPending c v) =
      [layerGapSelected (layerGapMoveConfig c a)] := by
  simp [layerGapActualSuccessors,layerGapSuccessors,layerGapPending,ha,hd]
private theorem gapChoice_branch {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (c : HolzerConfig k q n) (v : Fin k → Fin 2) (a : HolzerAction k q)
    (hd : det = false)
    (ha : HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a) :
    layerGapActualSuccessors M det x (.choose a) (layerGapPending c v) =
      [layerGapPending c v,layerGapSelected (layerGapMoveConfig c a)] := by
  simp [layerGapActualSuccessors,layerGapSuccessors,layerGapPending,ha,hd]
/-- The comb selects precisely an enabled action; an unselected
pending slot persists only on the permitted skip branch (Lemma 7). -/
theorem layerGapChoicePath_iff {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (hdet : det = true → HolzerDeterministic M.instruction)
    (c : HolzerConfig k q n) (v : Fin k → Fin 2)
    (as : List (HolzerAction k q)) (z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x (as.map LayerGapConfigPhase.choose)
        (layerGapPending c v) z ↔
      (z = layerGapPending c v ∧
        (det = false ∨ ∀ a ∈ as,
          ¬ HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a)) ∨
      ∃ a ∈ as, HolzerEnabled M.instruction c.state
        (layerGapBufferedView c v) a ∧ z = layerGapSelected (layerGapMoveConfig c a) := by
  induction as with
  | nil => simp [LayerGapSlotPath]
  | cons a as ih =>
      by_cases ha : HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a
      · by_cases hd : det = true
        · rw [List.map_cons,gapPath_single (gapChoice_take M det x c v a hd ha),
            gapChoice_selected]
          constructor
          · intro hz
            exact Or.inr ⟨a,by simp,ha,hz⟩
          · rintro (⟨_,hf | hn⟩ | ⟨b,_,hb,hz⟩)
            · cases hd.symm.trans hf
            · exact (hn a (by simp) ha).elim
            · have he := hdet hd c.state (layerGapBufferedView c v) a b ha hb
              subst b
              exact hz
        · have hf : det = false := by cases det <;> simp_all
          rw [List.map_cons,gapPath_pair (gapChoice_branch M det x c v a hf ha),
            ih,gapChoice_selected]
          constructor
          · rintro ((⟨hz,_⟩ | ⟨b,hb,he,hz⟩) | hz)
            · exact Or.inl ⟨hz,Or.inl hf⟩
            · exact Or.inr ⟨b,List.mem_cons.mpr (Or.inr hb),he,hz⟩
            · exact Or.inr ⟨a,by simp,ha,hz⟩
          · rintro (⟨hz,_⟩ | ⟨b,hb,he,hz⟩)
            · exact Or.inl (Or.inl ⟨hz,Or.inl hf⟩)
            · rcases List.mem_cons.mp hb with rfl | hb
              · exact Or.inr hz
              · exact Or.inl (Or.inr ⟨b,hb,he,hz⟩)
      · rw [List.map_cons,gapPath_single (gapChoice_skip M det x c v a ha),ih]
        constructor
        · rintro (⟨hz,hf | hn⟩ | ⟨b,hb,he,hz⟩)
          · exact Or.inl ⟨hz,Or.inl hf⟩
          · refine Or.inl ⟨hz,Or.inr ?_⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact ha
            · exact hn b hb
          · exact Or.inr ⟨b,List.mem_cons.mpr (Or.inr hb),he,hz⟩
        · rintro (⟨hz,hf | hn⟩ | ⟨b,hb,he,hz⟩)
          · exact Or.inl ⟨hz,Or.inl hf⟩
          · exact Or.inl ⟨hz,Or.inr (fun b hb =>
              hn b (List.mem_cons.mpr (Or.inr hb)))⟩
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact (ha he).elim
            · exact Or.inr ⟨b,hb,he,hz⟩
private theorem gapFinish_selected {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (c : HolzerConfig k q n) (z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x [.finish] (layerGapSelected c) z ↔
      z = layerGapLive c := by
  rw [gapPath_one]
  simp [layerGapActualSuccessors,layerGapSuccessors,layerGapSelected]
private theorem gapFinish_pending {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (c : HolzerConfig k q n) (v : Fin k → Fin 2) (z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x [.finish] (layerGapPending c v) z ↔
      (¬ ∃ a, HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a) ∧
        c.state ∈ M.final ∧ z = layerGapAcceptSlot := by
  classical
  rw [gapPath_one]
  by_cases h : (¬ ∃ a, HolzerEnabled M.instruction c.state
      (layerGapBufferedView c v) a) ∧ c.state ∈ M.final
  · have hs : layerGapActualSuccessors M det x (.finish : LayerGapConfigPhase k q)
        (layerGapPending c v) = [layerGapAcceptSlot] := by
      simp [layerGapActualSuccessors,layerGapSuccessors,layerGapPending,h]
    rw [hs]
    constructor
    · intro hz
      exact ⟨h.1,h.2,List.mem_singleton.mp hz⟩
    · rintro ⟨_,_,rfl⟩
      simp
  · have hs : layerGapActualSuccessors M det x (.finish : LayerGapConfigPhase k q)
        (layerGapPending c v) = [] := by
      simp [layerGapActualSuccessors,layerGapSuccessors,layerGapPending]
      intro hall hf
      exact h ⟨fun ⟨a,ha⟩ => hall a.1 a.2 ha,hf⟩
    rw [hs]
    constructor
    · intro hz
      exact (List.not_mem_nil hz).elim
    · rintro ⟨ha,hf,_⟩
      exact (h ⟨ha,hf⟩).elim
/-- A complete macro from a live configuration either performs one
genuine source transition or registers a blocked-final configuration.
Skipping all enabled actions in nondeterministic mode cannot accept.
(Holzer, Lemma 7.) -/
theorem layerGapMacroLive_iff {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool)
    (hdet : det = true → HolzerDeterministic M.instruction)
    (c : HolzerConfig k q w.length) (z : LayerGapConfigSlot k q w.length) :
    LayerGapSlotPath M det (HolzerBPInput w) (layerGapMacroPhases k q)
        (layerGapLive c) z ↔
      (∃ d, HolzerStep (HolzerUniformExecution M) w 0 c d ∧ z = layerGapLive d) ∨
      (HolzerBlocked (HolzerUniformExecution M) w 0 c ∧
        c.state ∈ M.final ∧ z = layerGapAcceptSlot) := by
  let x := HolzerBPInput w
  let v := layerGapReadDigit x c
  have hr (s : LayerGapConfigSlot k q w.length) :
      LayerGapSlotPath M det x ((List.finRange k).map LayerGapConfigPhase.read)
        (layerGapLive c) s ↔ s = layerGapPending c v := by
    unfold layerGapLive
    rw [layerGapReadPath_iff]
    have he : (fun j : Fin k => if j ∈ List.finRange k
        then layerGapReadDigit x c j else 0) = v := by
      funext j
      have hj : j ∈ List.finRange k := by simp
      exact ite_eq_left hj
    rw [he]
  have hv : layerGapBufferedView c v = HolzerObserve w c :=
    layerGapBufferedView_observe w c
  simp only [layerGapMacroPhases,layerGapSlotPath_append]
  constructor
  · rintro ⟨s,hs,y,hy,hz⟩
    have he := (hr s).mp hs
    subst s
    rcases (layerGapChoicePath_iff M det x hdet c v _ y).mp hy with
      ⟨rfl,_⟩ | ⟨a,_,ha,rfl⟩
    · obtain ⟨hb,hf,hz'⟩ := (gapFinish_pending M det x c v z).mp hz
      rw [hv] at hb
      exact Or.inr ⟨(Logspace.heads_uniform_blocked M w 0 c).mpr hb,hf,hz'⟩
    · have hl := (layerGapLocalStep_iff M w c (layerGapMoveConfig c a) a).mpr
          ⟨ha,rfl⟩
      exact Or.inl ⟨_,(Logspace.heads_uniform_step M w 0 c _).mpr ⟨a,hl⟩,
        (gapFinish_selected M det x _ z).mp hz⟩
  · rintro (⟨d,hd,hz⟩ | ⟨hb,hf,hz⟩)
    · obtain ⟨a,ha⟩ := (Logspace.heads_uniform_step M w 0 c d).mp hd
      obtain ⟨he,hd'⟩ := (layerGapLocalStep_iff M w c d a).mp ha
      subst d
      refine ⟨_,(hr _).mpr rfl,_,(layerGapChoicePath_iff M det x hdet c v _ _).mpr
        (Or.inr ⟨a,layerGapAllActions_mem a,he,rfl⟩),?_⟩
      exact (gapFinish_selected M det x _ z).mpr hz
    · have he := (Logspace.heads_uniform_blocked M w 0 c).mp hb
      rw [← hv] at he
      refine ⟨_,(hr _).mpr rfl,_,(layerGapChoicePath_iff M det x hdet c v _ _).mpr
        (Or.inl ⟨rfl,Or.inr ?_⟩),?_⟩
      · intro a _ ha
        exact he ⟨a,ha⟩
      · exact (gapFinish_pending M det x c v z).mpr ⟨he,hf,hz⟩
private theorem gapSticky_phase {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (p : LayerGapConfigPhase k q) (hp : p ≠ .init) :
    layerGapActualSuccessors M det x p layerGapAcceptSlot = [layerGapAcceptSlot] := by
  cases p with
  | init => exact (hp rfl).elim
  | read _ => rfl
  | choose _ => rfl
  | finish => rfl
private theorem gapSticky_path {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (ps : List (LayerGapConfigPhase k q)) (z : LayerGapConfigSlot k q n)
    (hp : ∀ p ∈ ps, p ≠ .init) :
    LayerGapSlotPath M det x ps layerGapAcceptSlot z ↔ z = layerGapAcceptSlot := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rw [gapPath_single (gapSticky_phase M det x p (hp p (by simp)))]
      exact ih (fun a ha => hp a (List.mem_cons.mpr (Or.inr ha)))
/-- Accept is absorbing on every complete macro (Lemma 7). -/
theorem layerGapMacroAccept_iff {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (z : LayerGapConfigSlot k q n) :
    LayerGapSlotPath M det x (layerGapMacroPhases k q) layerGapAcceptSlot z ↔
      z = layerGapAcceptSlot := by
  apply gapSticky_path
  intro p hp
  simp only [layerGapMacroPhases,List.mem_append,List.mem_map,List.mem_singleton] at hp
  rcases hp with ⟨i,_,rfl⟩ | ⟨a,_,rfl⟩ | rfl <;> intro h <;> cases h
/-- At boundary t the live slots are exactly the length-t source
prefixes; the accepting slot records a blocked-final prefix of
strictly smaller length. There are no other reachable slots.
(Holzer, Lemma 7.) -/
theorem layerGapRounds_iff {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool)
    (hdet : det = true → HolzerDeterministic M.instruction)
    (t : ℕ) (z : LayerGapConfigSlot k q w.length) :
    LayerGapSlotPath M det (HolzerBPInput w) (layerGapRounds k q t)
        (layerGapLive (HolzerInitial M.start)) z ↔
      (∃ c, HolzerRun (HolzerUniformExecution M) w t c ∧ z = layerGapLive c) ∨
      (z = layerGapAcceptSlot ∧ ∃ u < t, ∃ c,
        HolzerRun (HolzerUniformExecution M) w u c ∧
        HolzerBlocked (HolzerUniformExecution M) w u c ∧ c.state ∈ M.final) := by
  induction t generalizing z with
  | zero => simp [layerGapRounds,LayerGapSlotPath,HolzerRun,HolzerUniformExecution]
  | succ t ih =>
      rw [layerGapRounds,layerGapSlotPath_append]
      constructor
      · rintro ⟨s,hs,hz⟩
        rcases (ih s).mp hs with ⟨c,hc,rfl⟩ | ⟨rfl,u,hu,c,hc,hb,hf⟩
        · rcases (layerGapMacroLive_iff M det w hdet c z).mp hz with
            ⟨d,hd,he⟩ | ⟨hb,hf,he⟩
          · exact Or.inl ⟨d,⟨c,hc,(Logspace.heads_uniform_retime M w 0 t c d).mp hd⟩,he⟩
          · have hb' := (Logspace.heads_uniform_blocked M w t c).mpr
                ((Logspace.heads_uniform_blocked M w 0 c).mp hb)
            exact Or.inr ⟨he,t,by omega,c,hc,hb',hf⟩
        · exact Or.inr ⟨(layerGapMacroAccept_iff M det (HolzerBPInput w) z).mp hz,
            u,by omega,c,hc,hb,hf⟩
      · rintro (⟨d,hr,hz⟩ | ⟨hz,u,hu,c,hc,hb,hf⟩)
        · obtain ⟨c,hc,hd⟩ := hr
          exact ⟨layerGapLive c,(ih _).mpr (Or.inl ⟨c,hc,rfl⟩),
            (layerGapMacroLive_iff M det w hdet c z).mpr
              (Or.inl ⟨d,(Logspace.heads_uniform_retime M w t 0 c d).mp hd,hz⟩)⟩
        · by_cases hut : u < t
          · exact ⟨layerGapAcceptSlot,(ih _).mpr (Or.inr ⟨rfl,u,hut,c,hc,hb,hf⟩),
              (layerGapMacroAccept_iff M det (HolzerBPInput w) z).mpr hz⟩
          · have he : u = t := by omega
            subst u
            have hb' := (Logspace.heads_uniform_blocked M w 0 c).mpr
              ((Logspace.heads_uniform_blocked M w t c).mp hb)
            exact ⟨layerGapLive c,(ih _).mpr (Or.inl ⟨c,hc,rfl⟩),
              (layerGapMacroLive_iff M det w hdet c z).mpr (Or.inr ⟨hb',hf,hz⟩)⟩
/-- The initial relay precedes every macro boundary. Row zero at the
source of initialization does not itself provide acceptance (Lemma 7). -/
theorem layerGapBoundary_iff {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool)
    (hdet : det = true → HolzerDeterministic M.instruction)
    (t : ℕ) (z : LayerGapConfigSlot k q w.length) :
    LayerGapSlotPath M det (HolzerBPInput w) (.init :: layerGapRounds k q t)
        layerGapAcceptSlot z ↔
      (∃ c, HolzerRun (HolzerUniformExecution M) w t c ∧ z = layerGapLive c) ∨
      (z = layerGapAcceptSlot ∧ ∃ u < t, ∃ c,
        HolzerRun (HolzerUniformExecution M) w u c ∧
        HolzerBlocked (HolzerUniformExecution M) w u c ∧ c.state ∈ M.final) := by
  have hi : layerGapActualSuccessors M det (HolzerBPInput w)
      (.init : LayerGapConfigPhase k q) layerGapAcceptSlot =
        [layerGapLive (HolzerInitial M.start)] := rfl
  rw [gapPath_single hi]
  exact layerGapRounds_iff M det w hdet t z
/-- The configuration count suffices for existential blocked-final
acceptance, by the shortest-prefix theorem. No assumption about the
duration of all runs, or one-way motion, is needed (Lemma 7). -/
theorem layerGapConfigPath_accept {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool)
    (hdet : det = true → HolzerDeterministic M.instruction) :
    LayerGapSlotPath M det (HolzerBPInput w) (layerGapConfigPhases k q w.length)
        layerGapAcceptSlot layerGapAcceptSlot ↔ HolzerUniformAccepts M w := by
  rw [layerGapConfigPhases,layerGapBoundary_iff M det w hdet]
  constructor
  · rintro (⟨c,_,he⟩ | ⟨_,u,_,c,hc,hb,hf⟩)
    · change Sum.inl (0 : Fin 1) = Sum.inr (c,(fun _ : Fin k => (0 : Fin 2)),(0 : Fin 2)) at he
      cases he
    · exact ⟨u,c,⟨hc,hb⟩,hf⟩
  · intro h
    obtain ⟨t,ht,c,hc,hb,hf⟩ := Logspace.heads_accepts_short M w h
    exact Or.inr ⟨rfl,t,ht,c,hc,hb,hf⟩
/-- Number of tokens in a nonterminal layer of width b (Lemma 7). -/
def layerGapLayerSize (b : ℕ) : ℕ := 1+b*(b+1)
def layerGapConfigTokenCount (k q n : ℕ) : ℕ :=
  layerGapConfigDepth k q n * layerGapLayerSize (layerGapConfigWidth k q n) +
    (layerGapConfigWidth k q n+2)
/-- The phase attached to a numerical nonterminal-layer index. -/
def layerGapConfigPhaseAt (k q n : ℕ) (i : Fin (layerGapConfigDepth k q n)) :
    LayerGapConfigPhase k q :=
  (layerGapConfigPhases k q n)[i.val]'(by rw [layerGapConfigPhases_length]; exact i.isLt)
/-- The numerical layout of a token, before inspecting any input. -/
inductive LayerGapConfigTokenKind (d b : ℕ) where
  | header (l : Fin d)
  | cell (l : Fin d) (r j : Fin b)
  | close (l : Fin d) (r : Fin b)
  | last
  | tag (r : Fin b)
  | endMark
  | outside
/-- Divide by the layer stride and then the row stride (Lemma 7). -/
def layerGapConfigKind (d b z : ℕ) : LayerGapConfigTokenKind d b :=
  if z < d*layerGapLayerSize b then
    if hl : z / layerGapLayerSize b < d then
      if z % layerGapLayerSize b = 0 then .header ⟨_,hl⟩
      else if hr : (z % layerGapLayerSize b-1)/(b+1) < b then
        if hj : (z % layerGapLayerSize b-1)%(b+1) < b then
          .cell ⟨_,hl⟩ ⟨_,hr⟩ ⟨_,hj⟩
        else .close ⟨_,hl⟩ ⟨_,hr⟩
      else .outside
    else .outside
  else if z-d*layerGapLayerSize b = 0 then .last
    else if hr : z-d*layerGapLayerSize b-1 < b then .tag ⟨_,hr⟩
    else if z-d*layerGapLayerSize b = b+1 then .endMark
    else .outside
/-- Closed arithmetic addresses for all six kinds of valid tokens. -/
def layerGapConfigKindOffset {d b : ℕ} : LayerGapConfigTokenKind d b → ℕ
  | .header l => l.val*layerGapLayerSize b
  | .cell l r j => l.val*layerGapLayerSize b+(1+r.val*(b+1)+j.val)
  | .close l r => l.val*layerGapLayerSize b+(1+r.val*(b+1)+b)
  | .last => d*layerGapLayerSize b
  | .tag r => d*layerGapLayerSize b+(1+r.val)
  | .endMark => d*layerGapLayerSize b+(1+b)
  | .outside => d*layerGapLayerSize b+(b+2)
/-- The arithmetic decoder reconstructs every in-range token address.
Outside has offset equal to the token count and cannot occur in range.
Holzer, Lemma 7. -/
theorem layerGapConfigIndexStatement (d b z : ℕ)
    (hz : z < d*layerGapLayerSize b+(b+2)) :
    layerGapConfigKindOffset (layerGapConfigKind d b z) = z := by
  have hL : 0 < layerGapLayerSize b := by unfold layerGapLayerSize; omega
  by_cases h : z < d*layerGapLayerSize b
  · have hl : z / layerGapLayerSize b < d := (Nat.div_lt_iff_lt_mul hL).mpr h
    have hm : z % layerGapLayerSize b < 1+b*(b+1) := Nat.mod_lt z hL
    have hd : (z / layerGapLayerSize b)*layerGapLayerSize b+z % layerGapLayerSize b=z := by
      rw [Nat.mul_comm (z / layerGapLayerSize b) (layerGapLayerSize b)]
      exact Nat.div_add_mod z (layerGapLayerSize b)
    by_cases he : z % layerGapLayerSize b = 0
    · simp only [layerGapConfigKind,ite_eq_left h,dite_eq_left hl,ite_eq_left he,layerGapConfigKindOffset]
      omega
    · have ha : z % layerGapLayerSize b-1 < b*(b+1) := by omega
      have hr : (z % layerGapLayerSize b-1)/(b+1)<b :=
        (Nat.div_lt_iff_lt_mul (by omega : 0<b+1)).mpr ha
      have hc := Nat.mod_lt (z % layerGapLayerSize b-1) (by omega : 0<b+1)
      have hh : ((z % layerGapLayerSize b-1)/(b+1))*(b+1)+
          (z % layerGapLayerSize b-1)%(b+1)=z % layerGapLayerSize b-1 := by
        rw [Nat.mul_comm ((z % layerGapLayerSize b-1)/(b+1)) (b+1)]
        exact Nat.div_add_mod (z % layerGapLayerSize b-1) (b+1)
      by_cases hj : (z % layerGapLayerSize b-1)%(b+1)<b
      · simp only [layerGapConfigKind,ite_eq_left h,dite_eq_left hl,ite_eq_right he,dite_eq_left hr,
          dite_eq_left hj,layerGapConfigKindOffset]
        omega
      · simp only [layerGapConfigKind,ite_eq_left h,dite_eq_left hl,ite_eq_right he,dite_eq_left hr,
          dite_eq_right hj,layerGapConfigKindOffset]
        omega
  · by_cases he : z-d*layerGapLayerSize b=0
    · simp only [layerGapConfigKind,ite_eq_right h,ite_eq_left he,layerGapConfigKindOffset]
      omega
    · by_cases hr : z-d*layerGapLayerSize b-1<b
      · simp only [layerGapConfigKind,ite_eq_right h,ite_eq_right he,dite_eq_left hr,layerGapConfigKindOffset]
        omega
      · have hend : z-d*layerGapLayerSize b=b+1 := by omega
        simp only [layerGapConfigKind,ite_eq_right h,ite_eq_right he,dite_eq_right hr,ite_eq_left hend,
          layerGapConfigKindOffset]
        omega
private theorem gapRounds_lookup (k q t j : ℕ) (hj : j < t*layerGapMacroLength k q) :
    (layerGapRounds k q t)[j]? =
      (layerGapMacroPhases k q)[j % layerGapMacroLength k q]? := by
  induction t generalizing j with
  | zero => simp at hj
  | succ t ih =>
      by_cases h : j < t*layerGapMacroLength k q
      · have hl : j < (layerGapRounds k q t).length := by
          rw [layerGapRounds_length]
          exact h
        rw [layerGapRounds,List.getElem?_append_left hl]
        exact ih j h
      · have hl : (layerGapRounds k q t).length ≤ j := by
          rw [layerGapRounds_length]
          omega
        have hs : j-t*layerGapMacroLength k q < layerGapMacroLength k q := by
          rw [Nat.succ_mul] at hj
          omega
        have he : t*layerGapMacroLength k q+(j-t*layerGapMacroLength k q)=j := by omega
        have hm : j % layerGapMacroLength k q = j-t*layerGapMacroLength k q := by
          calc
            _ = (t*layerGapMacroLength k q+(j-t*layerGapMacroLength k q)) %
                layerGapMacroLength k q := congrArg (fun a => a % layerGapMacroLength k q) he.symm
            _ = _ := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hs]
        rw [layerGapRounds,List.getElem?_append_right hl,layerGapRounds_length,hm]
/-- Layer zero initializes. Other phases are indexed by remainder
within the fixed macro schedule (Holzer, Lemma 7). -/
theorem layerGapConfigPhaseAtStatement (k q n : ℕ)
    (i : Fin (layerGapConfigDepth k q n)) :
    (i.val=0 → layerGapConfigPhaseAt k q n i = .init) ∧
      (0<i.val → some (layerGapConfigPhaseAt k q n i) =
        (layerGapMacroPhases k q)[(i.val-1)%layerGapMacroLength k q]?) := by
  have hi : i.val < (layerGapConfigPhases k q n).length := by
    rw [layerGapConfigPhases_length]
    exact i.isLt
  have he : (layerGapConfigPhases k q n)[i.val]? = some (layerGapConfigPhaseAt k q n i) := by
    rw [List.getElem?_eq_getElem hi]
    rfl
  constructor
  · intro hz
    rw [hz,layerGapConfigPhases] at he
    exact (Option.some.inj he).symm
  · intro hp
    have hval : i.val=i.val-1+1 := by omega
    have hb : i.val-1 < layerGapConfigCount k q n*layerGapMacroLength k q := by
      have hh := i.isLt
      unfold layerGapConfigDepth at hh
      omega
    have hr := gapRounds_lookup k q (layerGapConfigCount k q n) (i.val-1) hb
    rw [layerGapConfigPhases,hval,List.getElem?_cons_succ] at he
    exact he.symm.trans hr
/-- A terminal tag depends only on the numerical slot, not on input bits. -/
def layerGapConfigTag (k q n : ℕ) (r : Fin (layerGapConfigWidth k q n)) :
    LayerGapToken := by
  classical
  exact layerGapTag (decide ((layerGapSlotEquiv k q n).symm r = layerGapAcceptSlot))
/-- Only the third bit of an indicator token can vary with the input. -/
def layerGapIndicatorBitLiteral {n : ℕ} (a : HolzerGapLiteral n) (u : Fin 3) :
    HolzerGapLiteral n := if u.val = 2 then a else .const false
/-- The bits of a fixed token are constants (Lemma 7). -/
def layerGapConstantBitLiteral (n : ℕ) (t : LayerGapToken) (u : Fin 3) :
    HolzerGapLiteral n := .const (((layerGapCode t)[u.val]?).getD false)
/-- Interpret a length-only token address as a Boolean literal. -/
def layerGapConfigKindLiteral {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (n : ℕ) (u : Fin 3) :
    LayerGapConfigTokenKind (layerGapConfigDepth k q n) (layerGapConfigWidth k q n) →
      HolzerGapLiteral n
  | .header _ => layerGapConstantBitLiteral n .layer u
  | .cell l r j => layerGapIndicatorBitLiteral
      (layerGapConfigEdgeLiteral M det (layerGapConfigPhaseAt k q n l) r j) u
  | .close _ _ => layerGapConstantBitLiteral n .row u
  | .last => layerGapConstantBitLiteral n .last u
  | .tag r => layerGapConstantBitLiteral n (layerGapConfigTag k q n r) u
  | .endMark => layerGapConstantBitLiteral n .endMark u
  | .outside => .const false
end
end Agafonov.Holzer
