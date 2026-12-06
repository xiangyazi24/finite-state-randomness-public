module
public import Agafonov.Holzer.Machine
@[expose] public section

/-!
# Relabelling the input alphabet of a uniform machine

Holzer (2002), §2. A machine over β is run on words over α through a letter
map f : α → β. The relabelled machine sees only markers and the image of each
letter, so its runs on w are exactly the runs of the original machine on
w.map f. The unary head hierarchy uses this to run a Boolean machine on
unary words.
-/

namespace Agafonov.Holzer

variable {α β : Type} {k q : ℕ}

/-- Relabel one tape symbol. -/
def holzerMapSym (f : α → β) : HolzerTapeSym α → HolzerTapeSym β
  | .left => .left
  | .letter a => .letter (f a)
  | .right => .right

theorem holzerMapSym_eq_left (f : α → β) (s : HolzerTapeSym α) :
    holzerMapSym f s = .left ↔ s = .left := by
  cases s <;> simp [holzerMapSym]

theorem holzerMapSym_eq_right (f : α → β) (s : HolzerTapeSym α) :
    holzerMapSym f s = .right ↔ s = .right := by
  cases s <;> simp [holzerMapSym]

theorem holzerLegal_map (f : α → β) (v : HolzerView α k)
    (m : Fin k → HolzerDir) :
    HolzerLegal (fun i => holzerMapSym f (v i)) m ↔ HolzerLegal v m := by
  unfold HolzerLegal
  simp only [holzerMapSym_eq_left, holzerMapSym_eq_right]

/-- The machine that reads each letter through `f`. -/
def holzerComap (f : α → β) (M : HolzerMachine β k q) :
    HolzerMachine α k q where
  start := M.start
  final := M.final
  instruction := fun s v => M.instruction s (fun i => holzerMapSym f (v i))

theorem holzerComap_det (f : α → β) (M : HolzerMachine β k q)
    (h : HolzerDeterministic M.instruction) :
    HolzerDeterministic (holzerComap f M).instruction := by
  intro s v a b ha hb
  exact h s (fun i => holzerMapSym f (v i)) a b
    ⟨ha.1, (holzerLegal_map f v a.2).mpr ha.2⟩
    ⟨hb.1, (holzerLegal_map f v b.2).mpr hb.2⟩

/-- The same cell on the relabelled word. -/
def holzerMapPos (f : α → β) (w : List α) (p : Fin (w.length + 2)) :
    Fin ((w.map f).length + 2) :=
  ⟨p.val, by
    have := p.isLt
    rw [List.length_map]
    exact this⟩

theorem holzerRead_map (f : α → β) (w : List α) (p : Fin (w.length + 2)) :
    HolzerRead (w.map f) (holzerMapPos f w p) = holzerMapSym f (HolzerRead w p) := by
  unfold HolzerRead holzerMapPos
  by_cases h0 : p.val = 0
  · simp [h0, holzerMapSym]
  · by_cases h1 : p.val = w.length + 1
    · simp [h1, holzerMapSym]
    · simp [h0, h1, holzerMapSym, List.getElem_map]

/-- The same configuration on the relabelled word. -/
def holzerCfgMap (f : α → β) (w : List α) (c : HolzerConfig k q w.length) :
    HolzerConfig k q (w.map f).length :=
  ⟨c.state, fun i => holzerMapPos f w (c.pos i)⟩

/-- Pull a configuration back from the relabelled word. -/
def holzerCfgUnmap (f : α → β) (w : List α)
    (c : HolzerConfig k q (w.map f).length) : HolzerConfig k q w.length :=
  ⟨c.state, fun i => ⟨(c.pos i).val, by
    have := (c.pos i).isLt
    simpa only [List.length_map] using this⟩⟩

theorem holzerCfgMap_unmap (f : α → β) (w : List α)
    (c : HolzerConfig k q (w.map f).length) :
    holzerCfgMap f w (holzerCfgUnmap f w c) = c := rfl

theorem holzerComap_step (f : α → β) (M : HolzerMachine β k q) (w : List α)
    (c d : HolzerConfig k q w.length) (a : HolzerAction k q) :
    HolzerLocalStep (holzerComap f M).instruction w c a d ↔
      HolzerLocalStep M.instruction (w.map f) (holzerCfgMap f w c) a
        (holzerCfgMap f w d) := by
  have ho : HolzerObserve (w.map f) (holzerCfgMap f w c) =
      fun i => holzerMapSym f (HolzerObserve w c i) := by
    funext i
    exact holzerRead_map f w (c.pos i)
  unfold HolzerLocalStep HolzerEnabled
  rw [ho]
  constructor
  · rintro ⟨⟨hm, hl⟩, hs, hp⟩
    exact ⟨⟨hm, (holzerLegal_map f _ a.2).mpr hl⟩, hs, hp⟩
  · rintro ⟨⟨hm, hl⟩, hs, hp⟩
    exact ⟨⟨hm, (holzerLegal_map f _ a.2).mp hl⟩, hs, hp⟩

theorem holzerUStep_iff (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c d : HolzerConfig k q w.length) :
    HolzerStep (HolzerUniformExecution M) w t c d ↔
      ∃ a, HolzerLocalStep M.instruction w c a d := by
  constructor
  · rintro ⟨a, δ, hδ, ha⟩
    change some M.instruction = some δ at hδ
    have he := Option.some.inj hδ
    subst δ
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, M.instruction, rfl, ha⟩

theorem holzerComap_run (f : α → β) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (c : HolzerConfig k q w.length) :
    HolzerRun (HolzerUniformExecution (holzerComap f M)) w t c ↔
      HolzerRun (HolzerUniformExecution M) (w.map f) t (holzerCfgMap f w c) := by
  induction t generalizing c with
  | zero =>
    change c = HolzerInitial M.start ↔ holzerCfgMap f w c = HolzerInitial M.start
    constructor
    · rintro rfl
      rfl
    · intro h
      obtain ⟨s, pos⟩ := c
      have h1 := congrArg HolzerConfig.state h
      have h2 := congrArg HolzerConfig.pos h
      change s = M.start at h1
      subst h1
      simp only [HolzerInitial]
      congr 1
      funext i
      apply Fin.ext
      have h3 := congrArg Fin.val (congrFun h2 i)
      exact h3
  | succ t ih =>
    constructor
    · rintro ⟨d, hd, hs⟩
      refine ⟨holzerCfgMap f w d, (ih d).mp hd, ?_⟩
      obtain ⟨a, ha⟩ := (holzerUStep_iff _ w t d c).mp hs
      exact (holzerUStep_iff M (w.map f) t _ _).mpr
        ⟨a, (holzerComap_step f M w d c a).mp ha⟩
    · rintro ⟨d', hd', hs'⟩
      have hd'' : HolzerRun (HolzerUniformExecution M) (w.map f) t
          (holzerCfgMap f w (holzerCfgUnmap f w d')) := by
        rw [holzerCfgMap_unmap]
        exact hd'
      refine ⟨holzerCfgUnmap f w d', (ih _).mpr hd'', ?_⟩
      obtain ⟨a, ha⟩ := (holzerUStep_iff M (w.map f) t _ _).mp hs'
      rw [← holzerCfgMap_unmap f w d'] at ha
      exact (holzerUStep_iff _ w t _ _).mpr
        ⟨a, (holzerComap_step f M w _ c a).mpr ha⟩

theorem holzerComap_blocked (f : α → β) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (c : HolzerConfig k q w.length) :
    HolzerBlocked (HolzerUniformExecution (holzerComap f M)) w t c ↔
      HolzerBlocked (HolzerUniformExecution M) (w.map f) t (holzerCfgMap f w c) := by
  constructor
  · intro h d' hs'
    obtain ⟨a, ha⟩ := (holzerUStep_iff M (w.map f) t _ _).mp hs'
    rw [← holzerCfgMap_unmap f w d'] at ha
    exact h (holzerCfgUnmap f w d') ((holzerUStep_iff _ w t _ _).mpr
      ⟨a, (holzerComap_step f M w _ _ a).mpr ha⟩)
  · intro h d hs
    obtain ⟨a, ha⟩ := (holzerUStep_iff _ w t _ _).mp hs
    exact h (holzerCfgMap f w d) ((holzerUStep_iff M (w.map f) t _ _).mpr
      ⟨a, (holzerComap_step f M w _ _ a).mp ha⟩)

/-- Acceptance of a word by the relabelled machine is acceptance of the image word. -/
theorem holzerComap_accepts (f : α → β) (M : HolzerMachine β k q)
    (w : List α) :
    HolzerUniformAccepts (holzerComap f M) w ↔
      HolzerUniformAccepts M (w.map f) := by
  constructor
  · rintro ⟨t, c, ⟨hr, hb⟩, hf⟩
    exact ⟨t, holzerCfgMap f w c,
      ⟨(holzerComap_run f M w t c).mp hr, (holzerComap_blocked f M w t c).mp hb⟩, hf⟩
  · rintro ⟨t, c', ⟨hr, hb⟩, hf⟩
    have hr' : HolzerRun (HolzerUniformExecution M) (w.map f) t
        (holzerCfgMap f w (holzerCfgUnmap f w c')) := by
      rw [holzerCfgMap_unmap]
      exact hr
    have hb' : HolzerBlocked (HolzerUniformExecution M) (w.map f) t
        (holzerCfgMap f w (holzerCfgUnmap f w c')) := by
      rw [holzerCfgMap_unmap]
      exact hb
    exact ⟨t, holzerCfgUnmap f w c',
      ⟨(holzerComap_run f M w t _).mpr hr', (holzerComap_blocked f M w t _).mpr hb'⟩, hf⟩

end Agafonov.Holzer
