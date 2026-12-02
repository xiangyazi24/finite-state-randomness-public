import Agafonov.Holzer.Trajectory
import Agafonov.Holzer.LemmaTwo

/-!
# Unary witnesses and strict data-independent hierarchies

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Corollary 18.
Relabeling ordinary input symbols and adjoining stationary heads
preserve runs, blocked endpoints and positional independence.
Determinism on a unary alphabet implies independence of padded
positions, without asserting a common finite halting time.
-/

namespace Agafonov.Holzer

private theorem config_extensional {k q n : ℕ} {c d : HolzerConfig k q n}
    (hs : c.state = d.state)
    (hp : ∀ i, (c.pos i).val = (d.pos i).val) : c = d := by
  have he : c.pos = d.pos := funext fun i => Fin.ext (hp i)
  cases c with
  | mk s p =>
    cases d with
    | mk r v =>
      change s = r at hs
      change p = v at he
      cases hs
      cases he
      rfl

private def headIn {k l : ℕ} (h : k ≤ l) (i : Fin k) : Fin l :=
  ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private def symbolMap {α β : Type} (f : α → β) : HolzerTapeSym α → HolzerTapeSym β
  | .left => .left
  | .right => .right
  | .letter a => .letter (f a)

private theorem indexed_letter_eq {α : Type} (w : List α) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (he : i = j) :
    w[i] = w[j] := by
  subst j
  rfl

private theorem read_map {α β : Type} (f : α → β) (w : List α)
    (p : Fin ((w.map f).length+2)) (r : Fin (w.length+2))
    (he : p.val = r.val) :
    HolzerRead (w.map f) p = symbolMap f (HolzerRead w r) := by
  by_cases hl : r.val = 0
  · have hp : p.val = 0 := he.trans hl
    simp [HolzerRead, hl, hp, symbolMap]
  · have hp : p.val ≠ 0 := fun hz => hl (he.symm.trans hz)
    have hlen : (w.map f).length = w.length := by
      simp only [List.length_map]
    have hend : (w.map f).length + 1 = w.length + 1 :=
      congrArg (fun n : ℕ => n + 1) hlen
    by_cases hr : r.val = w.length+1
    · have hpr : p.val = (w.map f).length+1 :=
        (he.trans hr).trans hend.symm
      unfold HolzerRead
      rw [dif_neg hp, dif_pos hpr, dif_neg hl, dif_pos hr]
      rfl
    · have hpr : p.val ≠ (w.map f).length+1 := by
        intro hz
        exact hr (he.symm.trans (hz.trans hend))
      have hbound := r.isLt
      have hpi : p.val - 1 < w.length := by omega
      have hri : r.val - 1 < w.length := by omega
      have hget : w[p.val - 1]'hpi = w[r.val - 1]'hri :=
        indexed_letter_eq w hpi hri (congrArg (fun n : ℕ => n - 1) he)
      unfold HolzerRead
      rw [dif_neg hp, dif_neg hpr, dif_neg hl, dif_neg hr, List.getElem_map]
      exact congrArg (fun a : α => HolzerTapeSym.letter (f a)) hget

private def extendAction {k l q : ℕ} (_h : k ≤ l)
    (a : HolzerAction k q) : HolzerAction l q :=
  (a.1, fun j => if hj : j.val < k then a.2 ⟨j.val,hj⟩ else .stay)

private theorem extendAction_in {k l q : ℕ} (h : k ≤ l)
    (a : HolzerAction k q) (i : Fin k) :
    (extendAction h a).2 (headIn h i) = a.2 i := by
  simp only [extendAction,headIn,dif_pos i.isLt]

private theorem extendAction_out {k l q : ℕ} (h : k ≤ l)
    (a : HolzerAction k q) (j : Fin l) (hj : ¬ j.val < k) :
    (extendAction h a).2 j = .stay := by
  simp only [extendAction,dif_neg hj]

private def restrictView {α β : Type} {k l : ℕ}
    (f : α → β) (h : k ≤ l) (v : HolzerView α l) : HolzerView β k :=
  fun i => symbolMap f (v (headIn h i))

private theorem extendAction_legal {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (v : HolzerView α l)
    (a : HolzerAction k q) (ha : HolzerLegal (restrictView f h v) a.2) :
    HolzerLegal v (extendAction h a).2 := by
  intro j
  by_cases hj : j.val < k
  · let i : Fin k := ⟨j.val,hj⟩
    have hi : headIn h i = j := Fin.ext rfl
    have hm : (extendAction h a).2 j = a.2 i := by
      rw [← hi,extendAction_in]
    rw [hm]
    constructor
    · intro hv
      apply (ha i).1
      change symbolMap f (v (headIn h i)) = .left
      rw [hi,hv]
      rfl
    · intro hv
      apply (ha i).2
      change symbolMap f (v (headIn h i)) = .right
      rw [hi,hv]
      rfl
  · rw [extendAction_out h a j hj]
    constructor
    · intro _ he
      cases he
    · intro _ he
      cases he

/-- The instruction queries only the represented heads. Filtering the
effective actions before extending them preserves legal determinism. -/
private noncomputable def extendInstruction {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (δ : HolzerInstruction β k q) :
    HolzerInstruction α l q := by
  classical
  exact fun s v =>
    ((δ s (restrictView f h v)).filter
      (fun a => HolzerLegal (restrictView f h v) a.2)).image (extendAction h)

private theorem extendInstruction_enabled {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (δ : HolzerInstruction β k q)
    (s : Fin q) (v : HolzerView α l) (b : HolzerAction l q) :
    HolzerEnabled (extendInstruction f h δ) s v b ↔
      ∃ a, HolzerEnabled δ s (restrictView f h v) a ∧ extendAction h a = b := by
  classical
  constructor
  · intro hb
    have hm := hb.1
    unfold extendInstruction at hm
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
    exact ⟨a,Finset.mem_filter.mp ha,he⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨?_,extendAction_legal f h v a ha.2⟩
    unfold extendInstruction
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ha,rfl⟩

private noncomputable def extendMachine {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) :
    HolzerMachine α l q :=
  ⟨M.start,M.final,extendInstruction f h M.instruction⟩

private theorem extendMachine_det {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q)
    (hd : HolzerDeterministic M.instruction) :
    HolzerDeterministic (extendMachine f h M).instruction := by
  intro s v a b ha hb
  obtain ⟨a',ha',rfl⟩ := (extendInstruction_enabled f h M.instruction s v a).mp ha
  obtain ⟨b',hb',rfl⟩ := (extendInstruction_enabled f h M.instruction s v b).mp hb
  exact congrArg (extendAction h) (hd s (restrictView f h v) a' b' ha' hb')

private def extendConfig {α β : Type} {k l q : ℕ}
    (f : α → β) (_h : k ≤ l) (w : List α)
    (c : HolzerConfig k q (w.map f).length) : HolzerConfig l q w.length :=
  ⟨c.state,fun j =>
    if hj : j.val < k then
      ⟨(c.pos ⟨j.val,hj⟩).val,by
        have hb := (c.pos ⟨j.val,hj⟩).isLt
        have hlen : (w.map f).length = w.length := by
          simp only [List.length_map]
        exact lt_of_lt_of_le hb (congrArg (fun n : ℕ => n + 2) hlen).le⟩
    else ⟨1,by omega⟩⟩

private theorem extendConfig_in {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (w : List α)
    (c : HolzerConfig k q (w.map f).length) (i : Fin k) :
    ((extendConfig f h w c).pos (headIn h i)).val = (c.pos i).val := by
  simp only [extendConfig,headIn,dif_pos i.isLt]

private theorem extendConfig_out {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (w : List α)
    (c : HolzerConfig k q (w.map f).length) (j : Fin l) (hj : ¬ j.val < k) :
    ((extendConfig f h w c).pos j).val = 1 := by
  simp only [extendConfig,dif_neg hj]

private theorem extendConfig_initial {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (w : List α) (s : Fin q) :
    extendConfig f h w (HolzerInitial s) = HolzerInitial s := by
  apply config_extensional
  · rfl
  · intro j
    change ((extendConfig f h w (HolzerInitial s)).pos j).val = 1
    by_cases hj : j.val < k
    · let i : Fin k := ⟨j.val,hj⟩
      have he : headIn h i = j := Fin.ext rfl
      calc
        ((extendConfig f h w (HolzerInitial s)).pos j).val =
            ((extendConfig f h w (HolzerInitial s)).pos (headIn h i)).val :=
          congrArg (fun z : Fin l => ((extendConfig f h w (HolzerInitial s)).pos z).val)
            he.symm
        _ = 1 := extendConfig_in f h w (HolzerInitial s) i
    · exact extendConfig_out f h w (HolzerInitial s) j hj

private theorem extendObserve {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (w : List α)
    (c : HolzerConfig k q (w.map f).length) :
    restrictView f h (HolzerObserve w (extendConfig f h w c)) =
      HolzerObserve (w.map f) c := by
  funext i
  exact (read_map f w (c.pos i) ((extendConfig f h w c).pos (headIn h i))
    (extendConfig_in f h w c i).symm).symm

/-- Every source step extends to a step with the same state and
stationary surplus heads. -/
private theorem extendStep {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (c d : HolzerConfig k q (w.map f).length)
    (hs : HolzerStep (HolzerUniformExecution M) (w.map f) t c d) :
    HolzerStep (HolzerUniformExecution (extendMachine f h M)) w t
      (extendConfig f h w c) (extendConfig f h w d) := by
  obtain ⟨a,δ,hδ,ha,hstate,hmove⟩ := hs
  change some M.instruction = some δ at hδ
  have he := Option.some.inj hδ
  subst δ
  refine ⟨extendAction h a, (extendMachine f h M).instruction,rfl,?_,hstate,?_⟩
  · apply (extendInstruction_enabled f h M.instruction c.state
      (HolzerObserve w (extendConfig f h w c)) (extendAction h a)).mpr
    refine ⟨a,?_,rfl⟩
    rw [extendObserve]
    exact ha
  · intro j
    by_cases hj : j.val < k
    · let i : Fin k := ⟨j.val,hj⟩
      have hi : headIn h i = j := Fin.ext rfl
      rw [← hi,extendConfig_in,extendConfig_in,extendAction_in]
      exact hmove i
    · rw [extendConfig_out f h w d j hj,extendConfig_out f h w c j hj,
        extendAction_out h a j hj]
      rfl

/-- Conversely, a step from a represented configuration has a source
step and a represented endpoint. Legality supplies the bounded endpoint. -/
private theorem extendStep_reflect {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (c : HolzerConfig k q (w.map f).length)
    (z : HolzerConfig l q w.length)
    (hs : HolzerStep (HolzerUniformExecution (extendMachine f h M)) w t
      (extendConfig f h w c) z) :
    ∃ d, HolzerStep (HolzerUniformExecution M) (w.map f) t c d ∧
      z = extendConfig f h w d := by
  obtain ⟨b,δ,hδ,hb,hstate,hmove⟩ := hs
  change some (extendMachine f h M).instruction = some δ at hδ
  have he := Option.some.inj hδ
  subst δ
  obtain ⟨a,ha,he⟩ := (extendInstruction_enabled f h M.instruction c.state
    (HolzerObserve w (extendConfig f h w c)) b).mp hb
  rw [extendObserve] at ha
  obtain ⟨d,hd⟩ := HolzerLocalStep_exists M.instruction (w.map f) c a ha
  refine ⟨d,⟨a,M.instruction,rfl,hd⟩,?_⟩
  apply config_extensional
  · change z.state = d.state
    rw [hstate,← he]
    exact hd.2.1.symm
  · intro j
    have hz := hmove j
    rw [← he] at hz
    by_cases hj : j.val < k
    · let i : Fin k := ⟨j.val,hj⟩
      have hi : headIn h i = j := Fin.ext rfl
      rw [← hi] at hz ⊢
      rw [extendConfig_in,extendAction_in] at hz
      rw [extendConfig_in]
      have ht := hd.2.2 i
      simp only [Int.ofNat_eq_natCast] at hz ht
      omega
    · rw [extendConfig_out f h w d j hj]
      rw [extendConfig_out f h w c j hj,extendAction_out h a j hj] at hz
      simp only [HolzerOffset,Int.ofNat_eq_natCast] at hz
      omega

private theorem extendRun {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (c : HolzerConfig k q (w.map f).length)
    (hc : HolzerRun (HolzerUniformExecution M) (w.map f) t c) :
    HolzerRun (HolzerUniformExecution (extendMachine f h M)) w t
      (extendConfig f h w c) := by
  induction t generalizing c with
  | zero =>
      change c = HolzerInitial M.start at hc
      subst c
      exact extendConfig_initial f h w M.start
  | succ t ih =>
      obtain ⟨d,hd,hs⟩ := hc
      exact ⟨extendConfig f h w d,ih d hd,extendStep f h M w t d c hs⟩

private theorem extendRun_reflect {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (z : HolzerConfig l q w.length)
    (hz : HolzerRun (HolzerUniformExecution (extendMachine f h M)) w t z) :
    ∃ c, HolzerRun (HolzerUniformExecution M) (w.map f) t c ∧
      z = extendConfig f h w c := by
  induction t generalizing z with
  | zero =>
      exact ⟨HolzerInitial M.start,rfl,
        hz.trans (extendConfig_initial f h w M.start).symm⟩
  | succ t ih =>
      obtain ⟨v,hv,hs⟩ := hz
      obtain ⟨c,hc,he⟩ := ih v hv
      subst v
      obtain ⟨d,hd,he⟩ := extendStep_reflect f h M w t c z hs
      exact ⟨d,⟨c,hc,hd⟩,he⟩

private theorem extendBlocked {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (c : HolzerConfig k q (w.map f).length) :
    HolzerBlocked (HolzerUniformExecution (extendMachine f h M)) w t
      (extendConfig f h w c) ↔ HolzerBlocked (HolzerUniformExecution M) (w.map f) t c := by
  constructor
  · intro hb d hs
    exact hb _ (extendStep f h M w t c d hs)
  · intro hb z hs
    obtain ⟨d,hd,_⟩ := extendStep_reflect f h M w t c z hs
    exact hb d hd

private theorem extendAccepts {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) (w : List α) :
    HolzerUniformAccepts (extendMachine f h M) w ↔ HolzerUniformAccepts M (w.map f) := by
  constructor
  · rintro ⟨t,z,⟨hr,hb⟩,hf⟩
    obtain ⟨c,hc,he⟩ := extendRun_reflect f h M w t z hr
    subst z
    exact ⟨t,c,⟨hc,(extendBlocked f h M w t c).mp hb⟩,hf⟩
  · rintro ⟨t,c,⟨hr,hb⟩,hf⟩
    exact ⟨t,extendConfig f h w c,
      ⟨extendRun f h M w t c hr,(extendBlocked f h M w t c).mpr hb⟩,hf⟩

private theorem extendPadded_reflect {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q) (w : List α)
    (t : ℕ) (z : HolzerConfig l q w.length)
    (hz : HolzerPaddedReach (HolzerUniformExecution (extendMachine f h M)) w t z) :
    ∃ c, HolzerPaddedReach (HolzerUniformExecution M) (w.map f) t c ∧
      z = extendConfig f h w c := by
  rcases hz with hr | ⟨s,hst,hr,hb⟩
  · obtain ⟨c,hc,he⟩ := extendRun_reflect f h M w t z hr
    exact ⟨c,Or.inl hc,he⟩
  · obtain ⟨c,hc,he⟩ := extendRun_reflect f h M w s z hr
    subst z
    exact ⟨c,Or.inr ⟨s,hst,hc,(extendBlocked f h M w s c).mp hb⟩,rfl⟩

private theorem extendPositions_eq {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (w v : List α)
    (c : HolzerConfig k q (w.map f).length) (d : HolzerConfig k q (v.map f).length)
    (hp : HolzerPositions c = HolzerPositions d) :
    HolzerPositions (extendConfig f h w c) = HolzerPositions (extendConfig f h v d) := by
  funext j
  change ((extendConfig f h w c).pos j).val = ((extendConfig f h v d).pos j).val
  by_cases hj : j.val < k
  · let i : Fin k := ⟨j.val,hj⟩
    have hi : headIn h i = j := Fin.ext rfl
    rw [← hi,extendConfig_in,extendConfig_in]
    exact congrFun hp i
  · rw [extendConfig_out f h w c j hj,extendConfig_out f h v d j hj]

private theorem extendP {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q)
    (hp : HolzerP (HolzerUniformExecution M)) :
    HolzerP (HolzerUniformExecution (extendMachine f h M)) := by
  intro w v hl t z z' hz hz'
  obtain ⟨c,hc,he⟩ := extendRun_reflect f h M w t z hz
  obtain ⟨d,hd,he'⟩ := extendRun_reflect f h M v t z' hz'
  subst z
  subst z'
  exact extendPositions_eq f h w v c d
    (hp (w.map f) (v.map f) (by simpa only [List.length_map] using hl) t c d hc hd)

private theorem extendF {α β : Type} {k l q : ℕ}
    (f : α → β) (h : k ≤ l) (M : HolzerMachine β k q)
    (hp : HolzerF (HolzerUniformExecution M)) :
    HolzerF (HolzerUniformExecution (extendMachine f h M)) := by
  intro w v hl t z z' hz hz'
  obtain ⟨c,hc,he⟩ := extendPadded_reflect f h M w t z hz
  obtain ⟨d,hd,he'⟩ := extendPadded_reflect f h M v t z' hz'
  subst z
  subst z'
  exact extendPositions_eq f h w v c d
    (hp (w.map f) (v.map f) (by simpa only [List.length_map] using hl) t c d hc hd)

private theorem uniformStep_unique {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hd : HolzerDeterministic M.instruction)
    (w : List α) (t : ℕ) (c d e : HolzerConfig k q w.length)
    (hs : HolzerStep (HolzerUniformExecution M) w t c d)
    (ht : HolzerStep (HolzerUniformExecution M) w t c e) : d = e := by
  obtain ⟨a,δ,hδ,ha,hds,hdp⟩ := hs
  obtain ⟨b,η,hη,hb,hes,hep⟩ := ht
  change some M.instruction = some δ at hδ
  change some M.instruction = some η at hη
  have heδ := Option.some.inj hδ
  have heη := Option.some.inj hη
  subst δ
  subst η
  have he := hd c.state (HolzerObserve w c) a b ha hb
  subst b
  apply config_extensional (hds.trans hes.symm)
  intro i
  have h := hdp i
  have h' := hep i
  simp only [Int.ofNat_eq_natCast] at h h'
  omega

private theorem uniformRun_unique {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hd : HolzerDeterministic M.instruction)
    (w : List α) (t : ℕ) (c d : HolzerConfig k q w.length)
    (hc : HolzerRun (HolzerUniformExecution M) w t c)
    (hD : HolzerRun (HolzerUniformExecution M) w t d) : c = d := by
  induction t generalizing c d with
  | zero => exact hc.trans hD.symm
  | succ t ih =>
      obtain ⟨u,hu,hs⟩ := hc
      obtain ⟨v,hv,ht⟩ := hD
      have he := ih u v hu hv
      subst v
      exact uniformStep_unique M hd w t u c d hs ht

private theorem blocked_bounds_run {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hd : HolzerDeterministic M.instruction)
    (w : List α) (s : ℕ) (c : HolzerConfig k q w.length)
    (hc : HolzerMaximalFinite (HolzerUniformExecution M) w s c)
    (t : ℕ) (d : HolzerConfig k q w.length)
    (hr : HolzerRun (HolzerUniformExecution M) w t d) : t ≤ s := by
  induction t generalizing d with
  | zero => exact Nat.zero_le _
  | succ t ih =>
      obtain ⟨e,he,hs⟩ := hr
      have hle := ih e he
      by_cases ht : t = s
      · subst t
        have heq := uniformRun_unique M hd w s e c he hc.1
        subst e
        exact (hc.2 d hs).elim
      · omega

private theorem uniformPadded_unique {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hd : HolzerDeterministic M.instruction)
    (w : List α) (t : ℕ) (c d : HolzerConfig k q w.length)
    (hc : HolzerPaddedReach (HolzerUniformExecution M) w t c)
    (hD : HolzerPaddedReach (HolzerUniformExecution M) w t d) : c = d := by
  rcases hc with hc | ⟨s,hst,hs⟩
  · rcases hD with hD | ⟨r,hrt,hr⟩
    · exact uniformRun_unique M hd w t c d hc hD
    · have htr := blocked_bounds_run M hd w r d hr t c hc
      have he : r = t := by omega
      subst r
      exact uniformRun_unique M hd w t c d hc hr.1
  · rcases hD with hD | ⟨r,_hrt,hr⟩
    · have hts := blocked_bounds_run M hd w s c hs t d hD
      have he : s = t := by omega
      subst s
      exact uniformRun_unique M hd w t c d hs.1 hD
    · have hsr := blocked_bounds_run M hd w r d hr s c hs.1
      have hrs := blocked_bounds_run M hd w s c hs r d hr.1
      have he : s = r := by omega
      subst r
      exact uniformRun_unique M hd w s c d hs.1 hr.1

/-- On a unary alphabet there is exactly one word of each length,
and deterministic padded trajectories are unique. This proves F
even when the computation never halts. -/
theorem unary_deterministic_full {α : Type} [Subsingleton α] {k q : ℕ}
    (M : HolzerMachine α k q) (hd : HolzerDeterministic M.instruction) :
    HolzerF (HolzerUniformExecution M) := by
  intro w v hl t c d hc hD
  have he : w = v := List.ext_getElem hl (fun _ _ _ => Subsingleton.elim _ _)
  subst v
  exact congrArg HolzerPositions (uniformPadded_unique M hd w t c d hc hD)

/-- Stationary head padding gives the required non-strict inclusions
for the two trajectory conventions of Corollary 18. -/
theorem holzerDi_head_mono (α : Type) (k l : ℕ) (hkl : k ≤ l) (mode : HolzerTrajectory)
    (hm : mode = .definedTime ∨ mode = .full) :
    HolzerUniformDiClass α k true false mode ⊆ HolzerUniformDiClass α l true false mode := by
  intro L hL
  obtain ⟨hf,hn,hk,q,M,hd,_,hdi,hl⟩ := hL
  let D := extendMachine (id : α → α) hkl M
  have hlang : HolzerUniformLanguage D = HolzerUniformLanguage M := by
    apply Set.ext
    intro w
    change HolzerUniformAccepts D w ↔ HolzerUniformAccepts M w
    have he := extendAccepts (id : α → α) hkl M w
    rw [List.map_id] at he
    exact he
  have hmode : HolzerUniformDI mode D := by
    rcases hm with rfl | rfl
    · exact extendP id hkl M hdi
    · exact extendF id hkl M hdi
  exact ⟨hf,hn,lt_of_lt_of_le hk hkl,q,D,
    (fun _ => extendMachine_det id hkl M (hd rfl)),
    (fun he => by cases he),hmode,hlang.trans hl⟩

/-- A unary separation witness lifts to every nonempty finite alphabet.
Restriction to one letter would otherwise recognize the unary witness
with too few heads. -/
theorem unary_separation_lift (α : Type) [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) (U : Set (List (Fin 1)))
    (hlarge : U ∈ HolzerUniformClass (Fin 1) (k+1) true false)
    (hsmall : U ∉ HolzerUniformClass (Fin 1) k true false)
    (mode : HolzerTrajectory) (hm : mode = .definedTime ∨ mode = .full) :
    ∃ L, L ∈ HolzerUniformDiClass α (k+1) true false mode ∧
      L ∉ HolzerUniformClass α k true false := by
  classical
  let f : α → Fin 1 := fun _ => 0
  let g : Fin 1 → α := fun _ => Classical.choice (inferInstance : Nonempty α)
  let L : Set (List α) := {w | w.map f ∈ U}
  obtain ⟨_,_,_,q,M,hd,_,hl⟩ := hlarge
  let D := extendMachine f (le_rfl : k+1 ≤ k+1) M
  have hF := unary_deterministic_full M (hd rfl)
  have hdi : HolzerUniformDI mode D := by
    rcases hm with rfl | rfl
    · exact extendP f le_rfl M (HolzerF_implies_P hF)
    · exact extendF f le_rfl M hF
  have hlang : HolzerUniformLanguage D = L := by
    apply Set.ext
    intro w
    change HolzerUniformAccepts D w ↔ w.map f ∈ U
    rw [← hl]
    exact extendAccepts f le_rfl M w
  refine ⟨L,⟨inferInstance,inferInstance,by omega,q,D,
    (fun _ => extendMachine_det f le_rfl M (hd rfl)),
    (fun he => by cases he),hdi,hlang⟩,?_⟩
  intro hrec
  obtain ⟨_,_,_,r,A,ha,_,hA⟩ := hrec
  let R := extendMachine g (le_rfl : k ≤ k) A
  have hR : HolzerUniformLanguage R = U := by
    apply Set.ext
    intro w
    change HolzerUniformAccepts R w ↔ w ∈ U
    calc
      HolzerUniformAccepts R w ↔ HolzerUniformAccepts A (w.map g) :=
        extendAccepts g le_rfl A w
      _ ↔ (w.map g).map f ∈ U := by
        change w.map g ∈ HolzerUniformLanguage A ↔ _
        rw [hA]
        rfl
      _ ↔ w ∈ U := by
        have hw : (w.map g).map f = w := by
          apply List.ext_getElem
          · simp
          · intro _ _ _
            exact Subsingleton.elim _ _
        rw [hw]
  exact hsmall ⟨inferInstance,inferInstance,hk,r,R,
    (fun _ => extendMachine_det g le_rfl A (ha rfl)),(fun he => by cases he),hR⟩

/-- Corollary 18: the unary hierarchy supplier yields strict uniform
two-way deterministic data-independent hierarchies for P and F,
on every finite nonempty alphabet. -/
theorem HolzerCorollaryEighteenStatement_holds : HolzerCorollaryEighteenStatement := by
  intro H α hfin hne k hk
  letI : Fintype α := hfin
  letI : Nonempty α := hne
  obtain ⟨U,hU,hnot⟩ := H k hk
  have lift (mode : HolzerTrajectory) (hm : mode = .definedTime ∨ mode = .full) :
      HolzerProperInclusion (HolzerUniformDiClass α k true false mode)
        (HolzerUniformDiClass α (k+1) true false mode) := by
    refine ⟨holzerDi_head_mono α k (k+1) (Nat.le_succ k) mode hm, ?_⟩
    obtain ⟨L, hL, hn⟩ := unary_separation_lift α k hk U hU hnot mode hm
    refine ⟨L, hL, ?_⟩
    rintro ⟨hf, hne', hpos, q, M, hd, hw, _, hl⟩
    exact hn ⟨hf, hne', hpos, q, M, hd, hw, hl⟩
  exact ⟨lift .definedTime (Or.inl rfl), lift .full (Or.inr rfl)⟩

end Agafonov.Holzer

#print axioms Agafonov.Holzer.unary_deterministic_full
#print axioms Agafonov.Holzer.holzerDi_head_mono
#print axioms Agafonov.Holzer.HolzerCorollaryEighteenStatement_holds

#print axioms Agafonov.Holzer.unary_separation_lift
