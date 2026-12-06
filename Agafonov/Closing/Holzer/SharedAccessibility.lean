module
public import Agafonov.Holzer.GenPackLayers
public import Agafonov.Holzer.HolzerGenLemmaTwelveHolds
public import Agafonov.Holzer.LogtimeAccessibility
public import Agafonov.Holzer.LayerGapLanguageEq
@[expose] public section

/-!
# Linear-width programs for serialized accessibility

Holzer (2002), Lemma 14 on the shared encoding of Lemma 7. Each
time layer carries the finite control and one of the two offsets.
The action layers simulate the existing bit walk on all inputs.
-/

namespace Agafonov.Closing.Holzer

open Agafonov.Holzer Relation

noncomputable section

/-! ## The clock of the two-head walk -/

def afterCheck : LayerGapPhase → ℕ
  | .terminalTarget _ | .done => 1
  | _ => 0

/-- The step count in excess of the number of consumed bits
(Holzer, Lemma 14). -/
def clockShift : LayerGapControl → ℕ
  | .first p | .second p _ | .third p _ _ => afterCheck p

/-- The controller depends on at most one observed head, including
for its stationary end check (Holzer, Lemma 14). -/
def observedHead : LayerGapControl → Option Bool
  | .first p => (layerGapCheckHead p).or (layerGapReadHead p)
  | .second p _ | .third p _ _ => layerGapReadHead p

private theorem readBy_agree {σ : Type} {v w : Bool → HolzerTapeSym Bool} (i : Option Bool)
    (f : Bool → List σ) (h : ∀ b, i = some b → v b = w b) :
    layerGapReadBy v i f = layerGapReadBy w i f := by
  cases i with
  | none => rfl
  | some i => simp only [layerGapReadBy, h i rfl]

/-- Agreement at the designated head suffices for agreement of
the whole step table (Holzer, Lemma 14). -/
theorem actions_view_agree (det : Bool) (q : LayerGapControl)
    {v w : Bool → HolzerTapeSym Bool}
    (h : ∀ b, observedHead q = some b → v b = w b) :
    layerGapActions det q v = layerGapActions det q w := by
  cases q with
  | first p =>
    cases hc : layerGapCheckHead p with
    | none =>
      rw [layerGapActions, layerGapActions, hc]
      exact readBy_agree _ _ (fun b hb => h b (by simpa [observedHead, hc] using hb))
    | some i =>
      rw [layerGapActions, layerGapActions, hc]
      have hv : v i = w i := h i (by simp [observedHead, hc])
      dsimp only
      rw [hv]
  | second p a => exact readBy_agree _ _ h
  | third p a b => exact readBy_agree _ _ h

private theorem option_length {α : Type} (o : Option α) : o.toList.length ≤ 2 := by
  cases o <;> simp

private theorem token_actions_length (det : Bool) (p : LayerGapPhase) (t : LayerGapToken) :
    (layerGapTokenNext det p t).length ≤ 2 := by
  unfold layerGapTokenNext
  split
  · exact option_length _
  · split
    · rfl
    · exact option_length _

private theorem read_actions_length {σ : Type} (v : Bool → HolzerTapeSym Bool)
    (i : Option Bool) (f : Bool → List σ) (hf : ∀ b, (f b).length ≤ 2) :
    (layerGapReadBy v i f).length ≤ 2 := by
  cases i with
  | none => simp [layerGapReadBy]
  | some i =>
    cases hv : v i <;> simp [layerGapReadBy, hv, hf]

/-- Every entry has at most two possible operations
(Holzer, Lemma 14). -/
theorem actions_length_le_two (det : Bool) (q : LayerGapControl)
    (v : Bool → HolzerTapeSym Bool) : (layerGapActions det q v).length ≤ 2 := by
  cases q with
  | first p =>
    cases hc : layerGapCheckHead p with
    | none =>
      rw [layerGapActions, hc]
      exact read_actions_length _ _ _ (fun _ => by simp)
    | some i =>
      by_cases hv : v i = .right <;> simp [layerGapActions, hc, hv]
  | second p a => exact read_actions_length _ _ _ (fun _ => by simp)
  | third p a b =>
    exact read_actions_length _ _ _ (fun c => by
      simpa using token_actions_length det p (layerGapDecode a b c))

private theorem read_action {σ : Type} (v : Bool → HolzerTapeSym Bool)
    (i : Option Bool) (f : Bool → List σ) (s : σ) (o : Option Bool)
    (h : (s, o) ∈ layerGapReadBy v i f) :
    o = i ∧ ∃ b a, i = some b ∧ v b = .letter a ∧ s ∈ f a := by
  cases i with
  | none => simp [layerGapReadBy] at h
  | some b =>
    cases hv : v b with
    | left => simp [layerGapReadBy, hv] at h
    | right => simp [layerGapReadBy, hv] at h
    | letter a =>
      rw [layerGapReadBy, hv] at h
      obtain ⟨u, hu, he⟩ := List.mem_map.mp h
      cases he
      exact ⟨rfl, b, a, rfl, hv, hu⟩

private theorem single_shift (det : Bool) (p : LayerGapPhase) (t : LayerGapToken)
    (r : LayerGapPhase) (h : layerGapNextSingle det p t = some r) :
    afterCheck r = afterCheck p := by
  cases p with
  | skip i terminal | seek i terminal | terminalValidate i terminal =>
    cases terminal <;> cases t <;> simp [layerGapNextSingle] at h <;> subst r <;> rfl
  | _ =>
    cases t <;> simp only [layerGapNextSingle, Option.some.injEq, reduceCtorEq] at h <;>
      first
      | (subst r; rfl)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl)
      | (split at h
         · simp at h
           subst r
           rfl
         · simp at h)

private theorem token_shift (det : Bool) (p : LayerGapPhase) (t : LayerGapToken)
    (r : LayerGapPhase) (h : r ∈ layerGapTokenNext det p t) :
    afterCheck r = afterCheck p := by
  unfold layerGapTokenNext at h
  split at h
  · exact single_shift det p t r (by simpa using h)
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
    · exact single_shift det p t r (by simpa using h)

/-- Taking a consuming step preserves the clock shift. Taking a
stationary step increases it by one (Holzer, Lemma 14). -/
theorem actions_clock (det : Bool) (q r : LayerGapControl) (o : Option Bool)
    (v : Bool → HolzerTapeSym Bool) (h : (r, o) ∈ layerGapActions det q v) :
    clockShift r = clockShift q + if o.isNone then 1 else 0 := by
  cases q with
  | first p =>
    cases hc : layerGapCheckHead p with
    | none =>
      rw [layerGapActions, hc] at h
      obtain ⟨he, b, a, hi, _, hr⟩ := read_action _ _ _ _ _ h
      rw [hi] at he
      obtain rfl := List.mem_singleton.mp hr
      simp [clockShift, he]
    | some i =>
      by_cases hv : v i = .right
      · simp only [layerGapActions, hc, ite_eq_left hv] at h
        have hp : p = .endCheck i := by
          cases p <;> simp [layerGapCheckHead] at hc ⊢
          exact hc
        subst p
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h).symm
        rfl
      · simp [layerGapActions, hc, hv] at h
  | second p a =>
    obtain ⟨he, b, c, hi, _, hr⟩ := read_action _ _ _ _ _ h
    rw [hi] at he
    obtain rfl := List.mem_singleton.mp hr
    simp [clockShift, he]
  | third p a b =>
    obtain ⟨he, i, c, hi, _, hr⟩ := read_action _ _ _ _ _ h
    rw [hi] at he
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr
    simpa [clockShift, he] using token_shift det p (layerGapDecode a b c) p' hp'

/-- Any consuming operation reads the designated head at an
ordinary bit (Holzer, Lemma 14). -/
theorem actions_consuming (det : Bool) (q r : LayerGapControl) (i : Bool)
    (v : Bool → HolzerTapeSym Bool) (h : (r, some i) ∈ layerGapActions det q v) :
    ∃ a, v i = .letter a := by
  have read {f : Bool → List LayerGapControl} {o : Option Bool}
      (hh : (r, some i) ∈ layerGapReadBy v o f) : ∃ a, v i = .letter a := by
    obtain ⟨he, j, a, hj, ha, _⟩ := read_action _ _ _ _ _ hh
    rw [← he] at hj
    obtain rfl := Option.some.inj hj
    exact ⟨a, ha⟩
  cases q with
  | first p =>
    cases hc : layerGapCheckHead p with
    | none => rw [layerGapActions, hc] at h; exact read h
    | some b =>
      by_cases hv : v b = .right
      · simp only [layerGapActions, hc, ite_eq_left hv] at h
        have he := List.mem_singleton.mp h
        cases (congrArg Prod.snd he)
      · simp [layerGapActions, hc, hv] at h
  | second p a => exact read h
  | third p a b => exact read h

/-- The clock correction is at most one step (Holzer, Lemma 14). -/
theorem clockShift_le_one (q : LayerGapControl) : clockShift q ≤ 1 := by
  cases q with
  | first p | second p _ | third p _ _ => cases p <;> simp [clockShift, afterCheck]


/-! ## One-coordinate steps -/

/-- The word offsets reconstructed from the stored false-head offset
(Holzer, Lemma 14). -/
def offsets (t : ℕ) (s : LayerGapControl) (p : ℕ) : Bool → ℕ
  | false => p
  | true => t - (clockShift s + p)

/-- Both suffixes have valid offsets and account for the given time
(Holzer, Lemma 14). -/
def SuffixClock (w : List Bool) (t : ℕ) (s : LayerGapControl)
    (p : Fin (w.length + 1)) (u : LayerGapTape) : Prop :=
  ∃ j ≤ w.length, t = clockShift s + p.val + j ∧
    ∀ b, u b = w.drop (if b then j else p.val)

/-- Only one offset and finite state are stored, with two absorbing
outcomes (Holzer, Lemma 14). -/
abbrev WalkSlot (n : ℕ) := Bool ⊕ (LayerGapControl × Fin (n + 1))

/-- Temporary storage for the symbol read in one program layer
(Holzer, Lemma 14). -/
abbrev ReadSlot (n : ℕ) := WalkSlot n × Option Bool

/-- The final controller is represented by the accepting outcome
(Holzer, Lemma 14). -/
def walkSlot {n : ℕ} (s : LayerGapControl) (p : Fin (n + 1)) : WalkSlot n :=
  if s = .first .done then .inl true else .inr (s, p)

def nextOffset {n : ℕ} (p : Fin (n + 1)) (o : Option Bool) : Fin (n + 1) :=
  if o = some false then ⟨min (p.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ else p

/-- The update of the stored offset for a real controller action
(Holzer, Lemma 14). -/
def walkAction {n : ℕ} (p : Fin (n + 1)) (a : LayerGapControl × Option Bool) : WalkSlot n :=
  walkSlot a.1 (nextOffset p a.2)

private theorem suffixClock_drop (w : List Bool) {t : ℕ} {s : LayerGapControl}
    {p : Fin (w.length + 1)} {u : LayerGapTape} (h : SuffixClock w t s p u) (b : Bool) :
    u b = w.drop (offsets t s p.val b) := by
  obtain ⟨j, _, ht, hu⟩ := h
  cases b with
  | false => exact hu false
  | true =>
    have he : t - (clockShift s + p.val) = j := by omega
    rw [offsets, he]
    exact hu true

private theorem nonempty_drop_lt {w : List Bool} {i : ℕ} (h : w.drop i ≠ []) :
    i < w.length := by
  by_contra h'
  exact h (List.drop_eq_nil_of_le (by omega))

/-- The original suffix step updates the reconstructed clock
coordinates and the stored offset (Holzer, Lemma 14). -/
theorem suffixClock_step (det : Bool) (w : List Bool) {t : ℕ}
    {s r : LayerGapControl} {p : Fin (w.length + 1)} {u : LayerGapTape} {o : Option Bool}
    (hc : SuffixClock w t s p u) (ha : (r, o) ∈ layerGapActions det s (layerGapView u)) :
    (∀ b, o = some b → u b ≠ []) ∧ SuffixClock w (t + 1) r (nextOffset p o) (layerGapApply o u) := by
  have hn (b : Bool) (he : o = some b) : u b ≠ [] := by
    have hh := actions_consuming det s r b (layerGapView u) (he ▸ ha)
    obtain ⟨a, h⟩ := hh
    intro hf
    simp [layerGapView, hf] at h
  refine ⟨hn, ?_⟩
  have hs := actions_clock det s r o (layerGapView u) ha
  obtain ⟨j, hj, ht, hu⟩ := hc
  cases o with
  | none =>
    refine ⟨j, hj, ?_, ?_⟩
    · simp only [nextOffset, reduceCtorEq, ite_false, Option.isNone, ite_true] at hs ⊢
      omega
    · exact hu
  | some b =>
    cases b with
    | false =>
      have hp : p.val < w.length := nonempty_drop_lt (by
        have hh := hn false rfl
        rw [hu false] at hh
        exact hh)
      have hm : min (p.val + 1) w.length = p.val + 1 := Nat.min_eq_left hp
      refine ⟨j, hj, ?_, ?_⟩
      · change t + 1 = clockShift r + min (p.val + 1) w.length + j
        change clockShift r = clockShift s + 0 at hs
        rw [hm]
        omega
      · intro z
        cases z <;> simp [layerGapApply, nextOffset, hm, hu, List.tail_drop]
    | true =>
      have hj' : j < w.length := nonempty_drop_lt (by
        have hh := hn true rfl
        rw [hu true] at hh
        exact hh)
      refine ⟨j + 1, hj', ?_, ?_⟩
      · change t + 1 = clockShift r + p.val + (j + 1)
        change clockShift r = clockShift s + 0 at hs
        omega
      · intro z
        cases z <;> simp [layerGapApply, nextOffset, hu, List.tail_drop]

/-- The clock of a genuine configuration is bounded by twice the
word length plus the stationary check (Holzer, Lemma 14). -/
theorem suffixClock_bound (w : List Bool) {t : ℕ} {s : LayerGapControl}
    {p : Fin (w.length + 1)} {u : LayerGapTape} (h : SuffixClock w t s p u) :
    t ≤ 2 * w.length + 1 := by
  obtain ⟨j, hj, ht, _⟩ := h
  have hp := p.isLt
  have hs := clockShift_le_one s
  omega

def sample {n : ℕ} (t : ℕ) : HolzerPackLayer Bool n (ReadSlot n)
  | (.inl b, _) => .relay (.inl b, none)
  | (.inr (s, p), _) =>
    let k := offsets t s p.val ((observedHead s).getD false)
    if h : k < n then .query ⟨k, h⟩ (fun a => (.inr (s, p), some a))
    else .relay (.inr (s, p), none)

def readSymbol : Option Bool → HolzerTapeSym Bool
  | none => .right
  | some b => .letter b

def actionNode {n : ℕ} (det : Bool) (p : Fin (n + 1)) :
    List (LayerGapControl × Option Bool) → HolzerPackLayerNode Bool n (ReadSlot n)
  | [] => .relay (.inl false, none)
  | [z] => .relay (walkAction p z, none)
  | z₁ :: z₂ :: _ =>
    if det then .relay (walkAction p z₁, none)
    else .split (walkAction p z₁, none) (walkAction p z₂, none)

def walkExecute {n : ℕ} (det : Bool) : HolzerPackLayer Bool n (ReadSlot n)
  | (.inl b, _) => .relay (.inl b, none)
  | (.inr (s, p), a) => actionNode det p (layerGapActions det s (fun _ => readSymbol a))

/-- One scheduled action consists of reading a bit and dispatching
the finite transition table (Holzer, Lemma 14). -/
def walkLayers {n : ℕ} (det : Bool) (t : ℕ) : List (HolzerPackLayer Bool n (ReadSlot n)) :=
  [sample t, walkExecute det]

/-- The deterministic walk uses only query and relay nodes
(Holzer, Lemma 14). -/
theorem walkLayers_det {n : ℕ} (t : ℕ) (f : HolzerPackLayer Bool n (ReadSlot n))
    (hf : f ∈ walkLayers true t) (r : ReadSlot n) : holzerPackLayerDet (f r) := by
  simp only [walkLayers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases r with ⟨r, a⟩
  rcases hf with rfl | rfl
  · cases r with
    | inl b => trivial
    | inr q =>
      rcases q with ⟨s, p⟩
      unfold sample
      dsimp only
      split <;> trivial
  · cases r with
    | inl b => trivial
    | inr q =>
      rcases q with ⟨s, p⟩
      change holzerPackLayerDet (actionNode true p (layerGapActions true s (fun _ => readSymbol a)))
      generalize layerGapActions true s (fun _ => readSymbol a) = as
      cases as with
      | nil => trivial
      | cons z zs => cases zs <;> trivial

private theorem observed_of_drop (w : List Bool) (i : ℕ) :
    readSymbol (w[i]?) = layerGapView (fun _ => w.drop i) false := by
  unfold layerGapView
  have h : (w.drop i).head? = w[i]? := by simp [List.head?_drop]
  cases hd : w.drop i with
  | nil => rw [hd] at h; rw [← h]; rfl
  | cons a as => rw [hd] at h; rw [← h]; rfl

private theorem sample_step (w : List Bool) (t : ℕ)
    (s : LayerGapControl) (p : Fin (w.length + 1)) (a : Option Bool)
    (r : ReadSlot w.length) :
    holzerPackLayerStep (HolzerGenBPInput w) (sample t (.inr (s, p), a)) r ↔
      r = (.inr (s, p), w[offsets t s p.val ((observedHead s).getD false)]?) := by
  unfold sample
  dsimp only
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none_iff.mpr (by omega)]
    rfl

private theorem action_table (w : List Bool) (det : Bool) (t : ℕ)
    (s : LayerGapControl) (p : Fin (w.length + 1)) (u : LayerGapTape)
    (h : SuffixClock w t s p u) :
    layerGapActions det s (fun _ =>
      readSymbol (w[offsets t s p.val ((observedHead s).getD false)]?)) =
      layerGapActions det s (layerGapView u) := by
  apply actions_view_agree
  intro b hb
  simp only [hb, Option.getD_some]
  rw [observed_of_drop]
  unfold layerGapView
  rw [suffixClock_drop w h b]

private theorem actionNode_step {n : ℕ} (x : Fin n → Bool) (det : Bool)
    (p : Fin (n + 1)) (as : List (LayerGapControl × Option Bool)) (r : ReadSlot n)
    (hl : as.length ≤ 2) (huniq : det = true → LayerGapUnique as) :
    holzerPackLayerStep x (actionNode det p as) r ↔
      (as = [] ∧ r = (.inl false, none)) ∨ ∃ z ∈ as, r = (walkAction p z, none) := by
  cases as with
  | nil => simp [actionNode, holzerPackLayerStep]
  | cons z zs =>
    cases zs with
    | nil => simp [actionNode, holzerPackLayerStep]
    | cons y ys =>
      have he : ys = [] := by
        apply List.eq_nil_of_length_eq_zero
        change ys.length + 1 + 1 ≤ 2 at hl
        omega
      subst ys
      cases det with
      | false =>
        simp [actionNode, holzerPackLayerStep, or_and_right, exists_or]
      | true =>
        have hzy := huniq rfl z (List.mem_cons_self ..) y
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst y
        simp [actionNode, holzerPackLayerStep]

private theorem execute_step (w : List Bool) (det : Bool)
    (s : LayerGapControl) (p : Fin (w.length + 1)) (a : Option Bool)
    (r : ReadSlot w.length) :
    holzerPackLayerStep (HolzerGenBPInput w) (walkExecute det (.inr (s, p), a)) r ↔
      (layerGapActions det s (fun _ => readSymbol a) = [] ∧ r = (.inl false, none)) ∨
      ∃ z ∈ layerGapActions det s (fun _ => readSymbol a), r = (walkAction p z, none) := by
  apply actionNode_step _ _ _ _ _ (actions_length_le_two det s _)
  rintro rfl
  exact layerGap_actions_det _ _

/-- The two-layer macro implements exactly the current actions on
the reconstructed suffixes, with rejection added for deadlock
(Holzer, Lemma 14). -/
theorem walkLayers_step (w : List Bool) (det : Bool) (t : ℕ)
    (s : LayerGapControl) (p : Fin (w.length + 1)) (u : LayerGapTape)
    (h : SuffixClock w t s p u) (r : ReadSlot w.length) :
    holzerPackPath (HolzerGenBPInput w) (walkLayers det t) (.inr (s, p), none) r ↔
      (layerGapActions det s (layerGapView u) = [] ∧ r = (.inl false, none)) ∨
      ∃ z ∈ layerGapActions det s (layerGapView u), r = (walkAction p z, none) := by
  change (∃ a, holzerPackLayerStep (HolzerGenBPInput w) (sample t (.inr (s, p), none)) a ∧
    holzerPackPath (HolzerGenBPInput w) [walkExecute det] a r) ↔ _
  simp only [sample_step, holzerPackPath_one, exists_eq_left]
  rw [execute_step, action_table w det t s p u h]

/-- Both outcomes are absorbing for the padding layers
(Holzer, Lemma 14). -/
theorem walkLayers_absorb {n : ℕ} (x : Fin n → Bool) (det b : Bool) (t : ℕ)
    (r : ReadSlot n) :
    holzerPackPath x (walkLayers det t) (.inl b, none) r ↔ r = (.inl b, none) := by
  change (∃ a, a = (.inl b, none) ∧ holzerPackPath x [walkExecute det] a r) ↔ _
  simp [holzerPackPath_one, walkExecute, holzerPackLayerStep]


/-! ## The accepting program family -/

private def schedule (n : ℕ) (det : Bool) : ℕ → List (HolzerPackLayer Bool n (ReadSlot n))
  | 0 => []
  | t + 1 => schedule n det t ++ walkLayers det t

private def initialSlot (n : ℕ) : ReadSlot n := (.inr (.first .initFirst, 0), none)

private def acceptingSlot (n : ℕ) : ReadSlot n := (.inl true, none)

private def program (n : ℕ) (det : Bool) : HolzerGenProgram Bool n :=
  holzerPackNumberProgram (schedule n det (2*n + 1)) (initialSlot n) (· = acceptingSlot n)

private abbrev APath (w : List Bool) (det : Bool) (s : LayerGapControl) (u : LayerGapTape) :=
    ReflTransGen (LayerGapStreamStep (layerGapActions det)) (.first .initFirst, fun _ => w) (s, u)

private theorem initial_clock (w : List Bool) :
    SuffixClock w 0 (.first .initFirst) 0 (fun _ => w) := by
  exact ⟨0, Nat.zero_le _, rfl, by intro b; cases b <;> rfl⟩

private theorem append_path (w : List Bool) (det : Bool) (t : ℕ)
    (r : ReadSlot w.length) :
    holzerPackPath (HolzerGenBPInput w) (schedule w.length det (t+1)) (initialSlot w.length) r ↔
      ∃ a, holzerPackPath (HolzerGenBPInput w) (schedule w.length det t) (initialSlot w.length) a ∧
        holzerPackPath (HolzerGenBPInput w) (walkLayers det t) a r :=
  holzerPackPath_append _ _ _ _ _

private def SoundSlot (w : List Bool) (det : Bool) (t : ℕ) : ReadSlot w.length → Prop
  | (.inl false, none) => True
  | (.inl true, none) => w ∈ layerGapOperationalLanguage det
  | (.inr (s, p), none) => ∃ u, SuffixClock w t s p u ∧ APath w det s u
  | (_, some _) => False

private theorem walk_sound (w : List Bool) (det : Bool) (t : ℕ)
    (r : ReadSlot w.length)
    (hr : holzerPackPath (HolzerGenBPInput w) (schedule w.length det t) (initialSlot w.length) r) :
    SoundSlot w det t r := by
  induction t generalizing r with
  | zero =>
    change r = initialSlot w.length at hr
    subst r
    exact ⟨fun _ => w, initial_clock w, .refl⟩
  | succ t ih =>
    obtain ⟨⟨a, obs⟩, ha, hw⟩ := (append_path w det t r).mp hr
    have hprev := ih _ ha
    cases obs with
    | some obs =>
      cases a with
      | inl b => cases b <;> exact hprev.elim
      | inr q => obtain ⟨_, _⟩ := q; exact hprev.elim
    | none =>
      cases a with
      | inl b =>
        obtain rfl := (walkLayers_absorb _ det b t r).mp hw
        cases b <;> exact hprev
      | inr q =>
        obtain ⟨s, p⟩ := q
        obtain ⟨u, hc, hp⟩ := hprev
        rcases (walkLayers_step w det t s p u hc r).mp hw with ⟨_, rfl⟩ | ⟨⟨s', op⟩, hm, rfl⟩
        · trivial
        · obtain ⟨hn, hnew⟩ := suffixClock_step det w hc hm
          have hpath : APath w det s' (layerGapApply op u) := hp.tail ⟨op, hm, hn, rfl⟩
          by_cases hf : s' = .first .done
          · subst s'
            exact ⟨_, hpath⟩
          · have he : walkAction p (s', op) = .inr (s', nextOffset p op) := ite_eq_right hf
            rw [he]
            exact ⟨_, hnew, hpath⟩

private theorem walk_complete (w : List Bool) (det : Bool)
    {s : LayerGapControl} {u : LayerGapTape} (hu : APath w det s u) :
    ∃ (t : ℕ) (p : Fin (w.length + 1)), SuffixClock w t s p u ∧
      holzerPackPath (HolzerGenBPInput w) (schedule w.length det t)
        (initialSlot w.length) (walkSlot s p, none) := by
  let C := fun (z : LayerGapStreamConfig LayerGapControl) =>
    ∃ (t : ℕ) (p : Fin (w.length + 1)), SuffixClock w t z.1 p z.2 ∧
      holzerPackPath (HolzerGenBPInput w) (schedule w.length det t)
        (initialSlot w.length) (walkSlot z.1 p, none)
  have reach (z : LayerGapStreamConfig LayerGapControl)
      (hz : ReflTransGen (LayerGapStreamStep (layerGapActions det))
        (.first .initFirst, fun _ => w) z) : C z := by
    induction hz with
    | refl =>
      exact ⟨0, 0, initial_clock w, rfl⟩
    | @tail a b _ hs ih =>
      rcases a with ⟨q, v⟩
      rcases b with ⟨q', v'⟩
      obtain ⟨t, p, hc, hp⟩ := ih
      obtain ⟨o, hm, _, rfl⟩ := hs
      obtain ⟨_, hnew⟩ := suffixClock_step det w hc hm
      have hq : q ≠ .first .done := by
        rintro rfl
        rw [layerGap_actions_done] at hm
        exact List.not_mem_nil hm
      refine ⟨t+1, _, hnew, (append_path w det t _).mpr ?_⟩
      have hp' : holzerPackPath (HolzerGenBPInput w) (schedule w.length det t)
          (initialSlot w.length) (.inr (q, p), none) := by
        simpa [walkSlot, hq] using hp
      exact ⟨_, hp', (walkLayers_step w det t q p v hc _).mpr
        (Or.inr ⟨(q', o), hm, rfl⟩)⟩
  exact reach (s, u) hu

private theorem accepting_pad (w : List Bool) (det : Bool) (t k : ℕ)
    (h : holzerPackPath (HolzerGenBPInput w) (schedule w.length det t)
      (initialSlot w.length) (acceptingSlot w.length)) :
    holzerPackPath (HolzerGenBPInput w) (schedule w.length det (t+k))
      (initialSlot w.length) (acceptingSlot w.length) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact (append_path w det (t+k) _).mpr ⟨_, ih, (walkLayers_absorb _ _ _ _ _).mpr rfl⟩

private theorem program_accepts (w : List Bool) (det : Bool) :
    HolzerGenBPAccepts (program w.length det) (HolzerGenBPInput w) ↔
      w ∈ layerGapOperationalLanguage det := by
  rw [program, holzerPackNumberProgram_accepts]
  constructor
  · rintro ⟨_, h, rfl⟩
    exact walk_sound w det _ _ h
  · rintro ⟨u, hu⟩
    obtain ⟨t, p, hclock, hw⟩ := walk_complete w det hu
    have ht := suffixClock_bound w hclock
    have hw' : holzerPackPath (HolzerGenBPInput w) (schedule w.length det t)
        (initialSlot w.length) (acceptingSlot w.length) := by
      simpa [walkSlot, acceptingSlot] using hw
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
    rw [hk]
    exact ⟨_, accepting_pad w det t k hw', rfl⟩

private theorem schedule_length (n : ℕ) (det : Bool) (t : ℕ) :
    (schedule n det t).length = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [schedule, walkLayers, ih, Nat.mul_succ]

private theorem schedule_det {n t : ℕ} (f : HolzerPackLayer Bool n (ReadSlot n))
    (h : f ∈ schedule n true t) (r : ReadSlot n) :
    holzerPackLayerDet (f r) := by
  induction t with
  | zero => exact (List.not_mem_nil h).elim
  | succ t ih =>
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · exact walkLayers_det _ _ h r

private theorem number_width {α S : Type} [Fintype S] {n : ℕ}
    (fs : List (HolzerPackLayer α n S)) (s : S) (F : S → Prop) :
    (holzerPackNumberProgram fs s F).width = Fintype.card S := rfl

private theorem read_width (S : Type) [Fintype S] (n : ℕ) :
    Fintype.card ((Bool ⊕ (S × Fin (n + 1))) × Option Bool) ≤
      (3 * (2 + Fintype.card S)) * (n + 2) := by
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_option, Fintype.card_fin]
  change (2 + Fintype.card S * (n+1)) * 3 ≤ _
  have h : 2 + Fintype.card S * (n+1) ≤ (2 + Fintype.card S) * (n+2) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ ((2 + Fintype.card S) * (n+2)) * 3 := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

private theorem program_width (n : ℕ) (det : Bool) :
    (program n det).width ≤ (3 * (2 + Fintype.card LayerGapControl)) * (n + 2) := by
  rw [program, number_width]
  exact read_width LayerGapControl n

/-- The shared accessibility walk has a program of linear width and
linear depth (Holzer, Lemma 14). -/
theorem layeredAccessibility_linearWidth (det : Bool) :
    HolzerLayerGap det ∈ HolzerGenBPClass Bool 1 det := by
  refine ⟨inferInstance, inferInstance, Nat.one_pos, fun n => program n det,
    3 * (2 + Fintype.card LayerGapControl), 4, 1,
    Nat.mul_pos (by decide) (Nat.add_pos_left (by decide) _), by decide, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_one]
      exact program_width n det
    · change (schedule n det (2*n+1)).length ≤ _
      rw [schedule_length, pow_one]
      omega
    · rintro rfl
      exact holzerPackNumberProgram_det _ _ _ (fun f hf r => schedule_det f hf r)
  · intro w
    rw [layerGap_graph_operational, program_accepts]


end

end Agafonov.Closing.Holzer

namespace Agafonov.Holzer

/-- Holzer, Lemma 14, on the shared variable-row encodings of Lemma 7. -/
theorem HolzerSharedAccessibilityLemmaFourteen_holds : HolzerSharedAccessibilityLemmaFourteenStatement := by
  intro det
  rw [HolzerGenLemmaTwelveStatement_holds Bool 1 Nat.one_pos det]
  exact Closing.Holzer.layeredAccessibility_linearWidth det


end Agafonov.Holzer
