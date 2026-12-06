module
public import Agafonov.Holzer.LogtimeAccessibility
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# An input-length ruler on the Buss tapes

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7. The query tape
starts with a single one. A successful probe writes one zero at its
blank suffix and one mark on the ruler tape. A missing probe exits.
The output-address tape stays at its origin, and a mirror tape marks
the origin of the query tape.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

abbrev RulerCell := Option (Bool ⊕ Fin 1)
abbrev RulerActions := Fin 4 → RulerCell × Move

def rulerInitialActions (seen : Fin 4 → RulerCell) : RulerActions :=
  fun i =>
    if i = 0 then (some (.inl true), .right)
    else if i = 3 then (some (.inr 0), .right)
    else (seen i, .stay)

def rulerExtendActions (seen : Fin 4 → RulerCell) : RulerActions :=
  fun i =>
    if i = 0 then (some (.inl false), .right)
    else if i = 2 then (some (.inr 0), .right)
    else if i = 3 then (seen i, .right)
    else (seen i, .stay)

def rulerExitActions (seen : Fin 4 → RulerCell) : RulerActions :=
  fun i => (seen i, .stay)

def rulerTable (phase : Fin 3) (seen : Fin 4 → RulerCell)
    (response : Option (Option Bool)) : Option (Fin 3 × RulerActions) :=
  if phase = 0 then some (1, rulerInitialActions seen)
  else if phase = 1 then
    match response with
    | some (some _) => some (1, rulerExtendActions seen)
    | some none => some (2, rulerExitActions seen)
    | none => none
  else none

/-- The three phases are initialize, probe, and exit. Exactly one
local action extends the ruler after a successful random access. -/
abbrev bussLengthRuler : HolzerLogtimeMachine where
  control := 3
  alphabet := 1
  tapes := 2
  start := fun _ => 0
  accept := fun s => decide (s = 2)
  query := fun s => decide (s = 1)
  next := rulerTable

/-- After e extensions, the query tape contains a one and e zeros. -/
def bussRulerIndexTape (e p : ℕ) : Option (Bool ⊕ Fin 1) :=
  if p = 0 then some (.inl true) else if p ≤ e then some (.inl false) else none

/-- The ruler stores e nonbit marks, followed by blanks. -/
def bussRulerCountTape (e p : ℕ) : Option (Bool ⊕ Fin 1) :=
  if p < e then some (.inr 0) else none

/-- The mirror places a nonbit mark at the origin. -/
def bussRulerMirrorTape (p : ℕ) : Option (Bool ⊕ Fin 1) :=
  if p = 0 then some (.inr 0) else none

/-- Description of the probe and exit configurations. The index and
mirror heads are immediately after the last index bit, the ruler
head is immediately after the last ruler mark, and the output tape
has its original contents and head position. -/
def bussRulerConfig (address : List Bool) (phase : Fin 3) (e : ℕ) :
    HolzerLogtimeConfig bussLengthRuler :=
  ⟨phase,
    fun i => if i = 1 then 0 else if i = 2 then e else e + 1,
    fun i =>
      if i = 0 then bussRulerIndexTape e
      else if i = 1 then fun p => address[p]?.map Sum.inl
      else if i = 2 then bussRulerCountTape e
      else bussRulerMirrorTape⟩

private def rulerBit (b : Bool) : RulerCell := some (.inl b)

private def rulerIsBit (c : RulerCell) : Bool :=
  match c with
  | some (.inl _) => true
  | _ => false

private def rulerFoldCell (r : ℕ) (c : RulerCell) : ℕ :=
  match c with
  | some (.inl b) => 2 * r + b.toNat
  | _ => r

private theorem rulerIndexTape_lookup (e p : ℕ) :
    bussRulerIndexTape e p = ((true :: List.replicate e false)[p]?).map Sum.inl := by
  cases p with
  | zero => rfl
  | succ p =>
      rw [List.getElem?_cons_succ, List.getElem?_replicate]
      by_cases hp : p < e
      · have hl : p + 1 ≤ e := Nat.succ_le_of_lt hp
        simp only [bussRulerIndexTape, Nat.succ_ne_zero, ite_false, ite_eq_left hp, ite_eq_left hl,
          Option.map_some]
      · have hl : ¬ p + 1 ≤ e := by omega
        simp only [bussRulerIndexTape, Nat.succ_ne_zero, ite_false, ite_eq_right hp, ite_eq_right hl,
          Option.map_none]

private theorem rulerTakeBits (bits : List Bool) (m : ℕ) (hm : bits.length ≤ m) :
    List.takeWhile rulerIsBit
      ((List.range m).map (fun j => bits[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))) =
      bits.map rulerBit := by
  induction bits generalizing m with
  | nil =>
      cases m with
      | zero => rfl
      | succ m =>
          rewrite [List.range_succ_eq_map, List.map_cons]
          rfl
  | cons b bs ih =>
      cases m with
      | zero =>
          simp only [List.length_cons] at hm
          omega
      | succ m =>
          have ht : bs.length ≤ m := by
            simp only [List.length_cons] at hm
            omega
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          change rulerBit b ::
              List.takeWhile rulerIsBit
                ((List.range m).map (fun j => bs[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))) =
              rulerBit b :: bs.map rulerBit
          rw [ih m ht]

private theorem rulerFoldZeros (e : ℕ) :
    ∀ r, ((List.replicate e false).map rulerBit).foldl rulerFoldCell r = r * 2 ^ e := by
  induction e with
  | zero => intro r; simp
  | succ e ih =>
      intro r
      rw [List.replicate_succ, List.map_cons, List.foldl_cons]
      change ((List.replicate e false).map rulerBit).foldl rulerFoldCell (2 * r) =
        r * 2 ^ (e + 1)
      rw [ih, pow_succ]
      ac_rfl

/-- The random-access decoder reads the intended power of two.
A horizon of e suffices because all e+1 bits are already in range. -/
theorem bussRulerIndexTape_address (e t : ℕ) (he : e ≤ t) :
    holzerLogtimeAddress t (bussRulerIndexTape e) = 2 ^ e := by
  have hlen : (true :: List.replicate e false).length ≤ t + 1 := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have hcell : bussRulerIndexTape e = fun j =>
      (true :: List.replicate e false)[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1) :=
    funext (rulerIndexTape_lookup e)
  let scanned : List RulerCell := (List.range (t + 1)).map
    (fun j => (true :: List.replicate e false)[j]?.map Sum.inl)
  trans (scanned.takeWhile rulerIsBit).foldl rulerFoldCell 0
  · rw [holzerLogtimeAddress, hcell]
    refine congrArg₂ (fun (fold : ℕ → RulerCell → ℕ) (keep : RulerCell → Bool) =>
      (scanned.takeWhile keep).foldl fold 0) ?_ ?_
    · funext n x
      cases x with
      | none => rfl
      | some cell => cases cell <;> rfl
    · funext x
      cases x with
      | none => rfl
      | some cell => cases cell <;> rfl
  change (List.takeWhile rulerIsBit ((List.range (t + 1)).map
    (fun j => (true :: List.replicate e false)[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1)))).foldl
      rulerFoldCell 0 = 2 ^ e
  rw [rulerTakeBits _ _ hlen, List.map_cons, List.foldl_cons]
  change ((List.replicate e false).map rulerBit).foldl rulerFoldCell 1 = 2 ^ e
  rw [rulerFoldZeros, Nat.one_mul]

private theorem rulerIndexTape_extend (e : ℕ) :
    Function.update (bussRulerIndexTape e) (e + 1) (some (.inl false)) =
      bussRulerIndexTape (e + 1) := by
  funext p
  by_cases hp : p = e + 1
  · subst p
    simp only [Function.update_self, bussRulerIndexTape, Nat.succ_ne_zero, ite_false, le_refl,
      ite_true]
  · rw [Function.update_of_ne hp]
    have hle : p ≤ e + 1 ↔ p ≤ e := by omega
    simp only [bussRulerIndexTape, hle]

private theorem rulerCountTape_extend (e : ℕ) :
    Function.update (bussRulerCountTape e) e (some (.inr 0)) = bussRulerCountTape (e + 1) := by
  funext p
  by_cases hp : p = e
  · subst p
    simp only [Function.update_self, bussRulerCountTape, Nat.lt_succ_self, ite_true]
  · rw [Function.update_of_ne hp]
    have hlt : p < e + 1 ↔ p < e := by omega
    simp only [bussRulerCountTape, hlt]

private def rulerSeen (c : HolzerLogtimeConfig bussLengthRuler) : Fin 4 → RulerCell :=
  fun i => c.cells i (c.head i)

private def rulerAdvance (c : HolzerLogtimeConfig bussLengthRuler)
    (phase : Fin 3) (a : RulerActions) : HolzerLogtimeConfig bussLengthRuler :=
  ⟨phase, fun i => (a i).2.apply (c.head i),
    fun i => Function.update (c.cells i) (c.head i) (a i).1⟩

private theorem rulerConfig_eq {c d : HolzerLogtimeConfig bussLengthRuler}
    (hs : c.state = d.state) (hh : c.head = d.head) (hc : c.cells = d.cells) : c = d := by
  cases c
  cases d
  cases hs
  cases hh
  cases hc
  rfl

private theorem rulerRun_succ {w address : List Bool} {candidate : Option Bool} {t : ℕ}
    {c : HolzerLogtimeConfig bussLengthRuler} {s : Fin 3} {a : RulerActions}
    (hr : holzerLogtimeRun bussLengthRuler w address candidate t = some c)
    (ha : holzerLogtimeAction bussLengthRuler w t c = some (s, a)) :
    holzerLogtimeRun bussLengthRuler w address candidate (t + 1) =
      some (rulerAdvance c s a) := by
  rewrite [holzerLogtimeRun, hr, Option.bind_some, ha]
  rfl

private theorem rulerAdvance_initial (address : List Bool) (candidate : Option Bool) :
    rulerAdvance (holzerLogtimeInitial bussLengthRuler address candidate) 1
        (rulerInitialActions (rulerSeen (holzerLogtimeInitial bussLengthRuler address candidate))) =
      bussRulerConfig address 1 0 := by
  refine rulerConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    · funext p
      by_cases hp : p = 0
      · subst p
        rfl
      · change Function.update (fun _ : ℕ => (none : RulerCell)) 0 (some (.inl true)) p =
          bussRulerIndexTape 0 p
        have hle : ¬ p ≤ 0 := by omega
        simp only [Function.update_of_ne hp, bussRulerIndexTape, ite_eq_right hp,
          ite_eq_right hle]
    · change Function.update (fun p => address[p]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))
        0 (address[0]?.map Sum.inl) = (fun p => address[p]?.map Sum.inl)
      exact Function.update_eq_self _ _
    · funext p
      change Function.update (fun _ : ℕ => (none : RulerCell)) 0 none p =
        bussRulerCountTape 0 p
      simp [Function.update_eq_self, bussRulerCountTape]
    · funext p
      change Function.update (fun _ : ℕ => (none : RulerCell)) 0 (some (.inr 0)) p =
        bussRulerMirrorTape p
      by_cases hp : p = 0
      · subst p
        rfl
      · simp only [Function.update_of_ne hp, bussRulerMirrorTape, ite_eq_right hp]

private theorem rulerAdvance_extend (address : List Bool) (e : ℕ) :
    rulerAdvance (bussRulerConfig address 1 e) 1
        (rulerExtendActions (rulerSeen (bussRulerConfig address 1 e))) =
      bussRulerConfig address 1 (e + 1) := by
  refine rulerConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    · exact rulerIndexTape_extend e
    · change Function.update (fun p => address[p]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))
        0 (address[0]?.map Sum.inl) = (fun p => address[p]?.map Sum.inl)
      exact Function.update_eq_self _ _
    · exact rulerCountTape_extend e
    · change Function.update bussRulerMirrorTape (e + 1) (bussRulerMirrorTape (e + 1)) =
        bussRulerMirrorTape
      exact Function.update_eq_self _ _

private theorem rulerAdvance_exit (address : List Bool) (e : ℕ) :
    rulerAdvance (bussRulerConfig address 1 e) 2
        (rulerExitActions (rulerSeen (bussRulerConfig address 1 e))) =
      bussRulerConfig address 2 e := by
  refine rulerConfig_eq ?_ ?_ ?_
  · rfl
  · rfl
  · funext i
    change Function.update ((bussRulerConfig address 1 e).cells i)
      ((bussRulerConfig address 1 e).head i)
      ((bussRulerConfig address 1 e).cells i ((bussRulerConfig address 1 e).head i)) =
        (bussRulerConfig address 1 e).cells i
    exact Function.update_eq_self _ _

private theorem rulerProbe_action (w address : List Bool) (e : ℕ) :
    holzerLogtimeAction bussLengthRuler w (e + 1) (bussRulerConfig address 1 e) =
      match w[2 ^ e]? with
      | some _ => some (1, rulerExtendActions (rulerSeen (bussRulerConfig address 1 e)))
      | none => some (2, rulerExitActions (rulerSeen (bussRulerConfig address 1 e))) := by
  change rulerTable 1 (rulerSeen (bussRulerConfig address 1 e))
    (some w[holzerLogtimeAddress (e + 1) (bussRulerIndexTape e)]?) = _
  rw [bussRulerIndexTape_address e (e + 1) (Nat.le_succ e)]
  cases w[2 ^ e]? <;> rfl

/-- At time e+1 the machine probes 2^e whenever every previous
power-of-two probe was in the input. This includes e=0. -/
theorem bussLengthRuler_probe_run (w address : List Bool) (candidate : Option Bool) :
    ∀ e : ℕ, (∀ i < e, 2 ^ i < w.length) →
      holzerLogtimeRun bussLengthRuler w address candidate (e + 1) =
        some (bussRulerConfig address 1 e) := by
  intro e
  induction e with
  | zero =>
      intro _
      have hr : holzerLogtimeRun bussLengthRuler w address candidate 0 =
          some (holzerLogtimeInitial bussLengthRuler address candidate) := rfl
      have ha : holzerLogtimeAction bussLengthRuler w 0
          (holzerLogtimeInitial bussLengthRuler address candidate) =
          some (1, rulerInitialActions (rulerSeen
            (holzerLogtimeInitial bussLengthRuler address candidate))) := rfl
      rw [rulerRun_succ hr ha, rulerAdvance_initial]
  | succ e ih =>
      intro h
      have hr := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self e)))
      have hp := h e (Nat.lt_succ_self e)
      have ha := rulerProbe_action w address e
      rw [getElem?_pos w (2 ^ e) hp] at ha
      rw [rulerRun_succ hr ha, rulerAdvance_extend]

theorem bussRulerExponent_exists (n : ℕ) : ∃ e : ℕ, n ≤ 2 ^ e := by
  refine ⟨Nat.log 2 (n + 2) + 1, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n + 2)
  omega

/-- The exponent of the first missing positive power-of-two probe. -/
noncomputable def bussRulerExponent (n : ℕ) : ℕ :=
  Nat.find (bussRulerExponent_exists n)

/-- The ruler exponent is the first power of two outside the input. -/
theorem bussRulerExponent_spec (n : ℕ) :
    n ≤ 2 ^ bussRulerExponent n ∧ ∀ i < bussRulerExponent n, 2 ^ i < n := by
  refine ⟨Nat.find_spec (bussRulerExponent_exists n), ?_⟩
  intro i hi
  exact Nat.lt_of_not_ge (Nat.find_min (bussRulerExponent_exists n) hi)

/-- The first probe is absent exactly for inputs of length at most one. -/
theorem bussRulerExponent_eq_zero (n : ℕ) : bussRulerExponent n = 0 ↔ n ≤ 1 := by
  constructor
  · intro h
    have hn := (bussRulerExponent_spec n).1
    rw [h, pow_zero] at hn
    exact hn
  · intro hn
    have he : bussRulerExponent n ≤ 0 :=
      Nat.find_min' (bussRulerExponent_exists n) (by simpa only [pow_zero] using hn)
    exact Nat.eq_zero_of_le_zero he

/-- A local initialization and a local exit are the only steps
besides the successful probes. -/
theorem bussRulerExponent_time (n : ℕ) :
    bussRulerExponent n + 2 ≤ 2 * (Nat.log 2 (n + 2) + 1) := by
  have hbound : bussRulerExponent n ≤ Nat.log 2 (n + 2) + 1 := by
    apply Nat.find_min' (bussRulerExponent_exists n)
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n + 2)
    omega
  have hpos : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
  omega

/-- The first missing probe takes one transition from the probe phase
to the exit phase. No address tape or ruler cell changes on that step. -/
theorem bussLengthRuler_exit_run (w address : List Bool) (candidate : Option Bool) :
    holzerLogtimeRun bussLengthRuler w address candidate (bussRulerExponent w.length + 2) =
      some (bussRulerConfig address 2 (bussRulerExponent w.length)) := by
  let e := bussRulerExponent w.length
  have hs : w.length ≤ 2 ^ e ∧ (∀ i < e, 2 ^ i < w.length) :=
    bussRulerExponent_spec w.length
  have hr := bussLengthRuler_probe_run w address candidate e hs.2
  have ha := rulerProbe_action w address e
  have hm : w[2 ^ e]? = none := List.getElem?_eq_none_iff.mpr hs.1
  rw [hm] at ha
  change holzerLogtimeRun bussLengthRuler w address candidate ((e + 1) + 1) =
    some (bussRulerConfig address 2 e)
  rw [rulerRun_succ hr ha, rulerAdvance_exit]

/-- The exact exit configuration is reached within the logarithmic
bound and has no following local instruction. -/
theorem bussLengthRuler_halts (w address : List Bool) (candidate : Option Bool) :
    let e := bussRulerExponent w.length
    let c := bussRulerConfig address 2 e
    e + 2 ≤ 2 * (Nat.log 2 (w.length + 2) + 1) ∧
      holzerLogtimeRun bussLengthRuler w address candidate (e + 2) = some c ∧
      holzerLogtimeAction bussLengthRuler w (e + 2) c = none :=
  ⟨bussRulerExponent_time w.length, bussLengthRuler_exit_run w address candidate, rfl⟩

/-- The exit records the first missing power on tape zero and the
corresponding exponent on tape two. Tape one still presents the original
output query, and tape three permits rewind to the index origin. -/
theorem bussLengthRuler_exit_tapes (w address : List Bool) :
    let e := bussRulerExponent w.length
    let c := bussRulerConfig address 2 e
    c.head 0 = e + 1 ∧ c.head 1 = 0 ∧ c.head 2 = e ∧ c.head 3 = e + 1 ∧
    c.cells 0 = bussRulerIndexTape e ∧
    c.cells 1 = (fun p => address[p]?.map Sum.inl) ∧
    c.cells 2 = bussRulerCountTape e ∧ c.cells 3 = bussRulerMirrorTape ∧
    holzerLogtimeAddress (e + 2) (c.cells 0) = 2 ^ e := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact bussRulerIndexTape_address _ _ (by omega)


end Agafonov.Closing.Holzer2
