module
public import Agafonov.YaoRivest.ConsequenceTagGrammar
public import Agafonov.YaoRivest.ClosureRegular
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases
public import Init.Data.List.Nat.TakeDrop
@[expose] public section

/-!
# Two-head tagged-field comparison

Yao and Rivest, k+1 heads are better than k, JACM 25 (1978),
Theorem 4. Each head independently guesses a field beginning.
The heads then compare equal binary tags, pass the cent
separators together and look for a differing value letter or
a binary letter opposite a field end. The control sees only
the two pre-move letters; no coincidence test is used.
-/

namespace Agafonov.MultiheadLanguage

/-- The seven control phases of the comparison branch. -/
inductive UpperTagPhase
  | seekLeft | skipLeft | seekRight | skipRight | tags | values | accept
  deriving DecidableEq

instance : Fintype UpperTagPhase where
  elems := {.seekLeft, .skipLeft, .seekRight, .skipRight, .tags, .values, .accept}
  complete x := by cases x <;> simp

/-- A binary observation, as opposed to either separator or the endmarker. -/
def upperTagBit : Option yrSigmaFour → Prop :=
  fun x => ∃ a : Fin 2, x = some (yrBinaryLetter a)

/-- The two possible ends of a value. -/
def upperTagEnd (x : Option yrSigmaFour) : Prop :=
  x = none ∨ x = some yrFieldSep

/-- A mismatch is a pair of unequal bits or a bit opposite a field end.
In particular star opposite endmarker is not a mismatch. -/
def upperTagMismatch (x y : Option yrSigmaFour) : Prop :=
  (upperTagBit x ∧ upperTagEnd y) ∨
  (upperTagEnd x ∧ upperTagBit y) ∨
  (upperTagBit x ∧ upperTagBit y ∧ x ≠ y)

/-- The exact local transition table, with the two movement flags. -/
inductive UpperTagAction (x y : Option yrSigmaFour) :
    UpperTagPhase → UpperTagPhase → Bool → Bool → Prop
  | chooseLeft : UpperTagAction x y .seekLeft .seekRight false false
  | enterLeft : UpperTagAction x y .seekLeft .skipLeft false false
  | scanLeft {a : yrSigmaFour} (hx : x = some a) (ha : a ≠ yrFieldSep) :
      UpperTagAction x y .skipLeft .skipLeft true false
  | starLeft (hx : x = some yrFieldSep) :
      UpperTagAction x y .skipLeft .seekLeft true false
  | chooseRight : UpperTagAction x y .seekRight .tags false false
  | enterRight : UpperTagAction x y .seekRight .skipRight false false
  | scanRight {a : yrSigmaFour} (hy : y = some a) (ha : a ≠ yrFieldSep) :
      UpperTagAction x y .skipRight .skipRight false true
  | starRight (hy : y = some yrFieldSep) :
      UpperTagAction x y .skipRight .seekRight false true
  | tagBit {a : Fin 2} (hx : x = some (yrBinaryLetter a))
      (hy : y = some (yrBinaryLetter a)) :
      UpperTagAction x y .tags .tags true true
  | tagCent (hx : x = some yrTagSep) (hy : y = some yrTagSep) :
      UpperTagAction x y .tags .values true true
  | valueBit {a : Fin 2} (hx : x = some (yrBinaryLetter a))
      (hy : y = some (yrBinaryLetter a)) :
      UpperTagAction x y .values .values true true
  | mismatch (h : upperTagMismatch x y) :
      UpperTagAction x y .values .accept false false

/-- D9: the comparison control has no access to absolute positions,
the input length, the field index, or coincidence sensing. -/
def upperTagControl : C1Control yrSigmaFour UpperTagPhase 2 where
  start := .seekLeft
  halt s := if s = .accept then some true else none
  action s v t m := UpperTagAction (v.letters 0) (v.letters 1) s t (m 0) (m 1)

/-- A finite accepting computation described by its two unread suffixes.
These inductive constructors are a proof device; the finite table is
upperTagControl, whose states are just UpperTagPhase. -/
inductive UpperTagRun : UpperTagPhase → List yrSigmaFour → List yrSigmaFour → Prop
  | accept (x y) : UpperTagRun .accept x y
  | chooseLeft {x y} (h : UpperTagRun .seekRight x y) : UpperTagRun .seekLeft x y
  | enterLeft {x y} (h : UpperTagRun .skipLeft x y) : UpperTagRun .seekLeft x y
  | scanLeft {a x y} (ha : a ≠ yrFieldSep) (h : UpperTagRun .skipLeft x y) :
      UpperTagRun .skipLeft (a::x) y
  | starLeft {x y} (h : UpperTagRun .seekLeft x y) :
      UpperTagRun .skipLeft (yrFieldSep::x) y
  | chooseRight {x y} (h : UpperTagRun .tags x y) : UpperTagRun .seekRight x y
  | enterRight {x y} (h : UpperTagRun .skipRight x y) : UpperTagRun .seekRight x y
  | scanRight {a x y} (ha : a ≠ yrFieldSep) (h : UpperTagRun .skipRight x y) :
      UpperTagRun .skipRight x (a::y)
  | starRight {x y} (h : UpperTagRun .seekRight x y) :
      UpperTagRun .skipRight x (yrFieldSep::y)
  | tagBit {a x y} (h : UpperTagRun .tags x y) :
      UpperTagRun .tags (yrBinaryLetter a::x) (yrBinaryLetter a::y)
  | tagCent {x y} (h : UpperTagRun .values x y) :
      UpperTagRun .tags (yrTagSep::x) (yrTagSep::y)
  | valueBit {a x y} (h : UpperTagRun .values x y) :
      UpperTagRun .values (yrBinaryLetter a::x) (yrBinaryLetter a::y)
  | mismatch {x y} (h : upperTagMismatch x.head? y.head?) :
      UpperTagRun .values x y

private theorem tag_head_get (w : List yrSigmaFour) (p : ℕ) :
    (w.drop p).head? = w[p]? := List.head?_drop

private theorem tag_halt_active (s : UpperTagPhase) (h : s ≠ .accept) :
    upperTagControl.halt s = none := by
  simp [upperTagControl,h]

private theorem tag_action_active {x y : Option yrSigmaFour}
    {s t : UpperTagPhase} {l r : Bool} (h : UpperTagAction x y s t l r) :
    s ≠ .accept := by
  cases h <;> decide

private theorem tag_action_moves {x y : Option yrSigmaFour}
    {s t : UpperTagPhase} {l r : Bool} (h : UpperTagAction x y s t l r) :
    (l = true → x ≠ none) ∧ (r = true → y ≠ none) := by
  cases h <;> simp_all

private def tagMask (l r : Bool) : Fin 2 → Bool :=
  fun i => if i = 0 then l else r

private theorem tag_mask_left (l r : Bool) : tagMask l r 0 = l := by
  simp [tagMask]

private theorem tag_mask_right (l r : Bool) : tagMask l r 1 = r := by
  simp [tagMask]

private theorem tag_drop_move (w : List yrSigmaFour) (p : ℕ) (b : Bool) :
    w.drop (p+b.toNat) = (if b then (w.drop p).tail else w.drop p) := by
  cases b
  · rfl
  · exact List.drop_add_one_eq_tail_drop

private theorem tag_head_bound (w : List yrSigmaFour) (p : ℕ)
    (h : (w.drop p).head? ≠ none) : p < w.length := by
  by_contra hn
  have hz : w.drop p = [] := List.drop_eq_nil_of_le (by omega)
  exact h (by rw [hz]; rfl)

private theorem tag_step_build (w : List yrSigmaFour) (p : Fin 2 → ℕ)
    (hp : ∀ i, p i ≤ w.length) {s t : UpperTagPhase} {l r : Bool}
    (h : UpperTagAction (w.drop (p 0)).head? (w.drop (p 1)).head? s t l r) :
    C1Step upperTagControl false w (s,p) (t,c1Moved p (tagMask l r)) := by
  refine ⟨tag_halt_active s (tag_action_active h),tagMask l r,?_,fun _ => rfl,?_⟩
  · change UpperTagAction w[p 0]? w[p 1]? s t (tagMask l r 0) (tagMask l r 1)
    rw [tag_mask_left,tag_mask_right]
    simpa only [tag_head_get] using h
  · intro i
    obtain ⟨hl,hr⟩ := tag_action_moves h
    fin_cases i
    · change p 0 + (tagMask l r 0).toNat ≤ w.length
      rw [tag_mask_left]
      cases l
      · exact hp 0
      · have ht := tag_head_bound w (p 0) (hl rfl)
        change p 0+1 ≤ w.length
        omega
    · change p 1 + (tagMask l r 1).toNat ≤ w.length
      rw [tag_mask_right]
      cases r
      · exact hp 1
      · have ht := tag_head_bound w (p 1) (hr rfl)
        change p 1+1 ≤ w.length
        omega

private theorem tag_action_suffix {s t : UpperTagPhase}
    {x y : List yrSigmaFour} {l r : Bool}
    (h : UpperTagAction x.head? y.head? s t l r)
    (hnext : UpperTagRun t (if l then x.tail else x) (if r then y.tail else y)) :
    UpperTagRun s x y := by
  cases h with
  | chooseLeft => exact .chooseLeft hnext
  | enterLeft => exact .enterLeft hnext
  | scanLeft hx ha =>
      obtain ⟨z,hz⟩ := List.head?_eq_some_iff.mp hx
      subst x
      exact .scanLeft ha hnext
  | starLeft hx =>
      obtain ⟨z,hz⟩ := List.head?_eq_some_iff.mp hx
      subst x
      exact .starLeft hnext
  | chooseRight => exact .chooseRight hnext
  | enterRight => exact .enterRight hnext
  | scanRight hy ha =>
      obtain ⟨z,hz⟩ := List.head?_eq_some_iff.mp hy
      subst y
      exact .scanRight ha hnext
  | starRight hy =>
      obtain ⟨z,hz⟩ := List.head?_eq_some_iff.mp hy
      subst y
      exact .starRight hnext
  | tagBit hx hy =>
      obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp hx
      obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp hy
      subst x
      subst y
      exact .tagBit hnext
  | tagCent hx hy =>
      obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp hx
      obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp hy
      subst x
      subst y
      exact .tagCent hnext
  | valueBit hx hy =>
      obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp hx
      obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp hy
      subst x
      subst y
      exact .valueBit hnext
  | mismatch hm => exact .mismatch hm

private theorem tag_step_suffix (w : List yrSigmaFour)
    (c d : C1Configuration UpperTagPhase 2)
    (hs : C1Step upperTagControl false w c d)
    (hr : UpperTagRun d.1 (w.drop (d.2 0)) (w.drop (d.2 1))) :
    UpperTagRun c.1 (w.drop (c.2 0)) (w.drop (c.2 1)) := by
  obtain ⟨_,m,ha,hm,_⟩ := hs
  change UpperTagAction w[c.2 0]? w[c.2 1]? c.1 d.1 (m 0) (m 1) at ha
  have ha' : UpperTagAction (w.drop (c.2 0)).head? (w.drop (c.2 1)).head?
      c.1 d.1 (m 0) (m 1) := by
    simpa only [tag_head_get] using ha
  rw [hm 0,hm 1,tag_drop_move,tag_drop_move] at hr
  exact tag_action_suffix ha' hr

private theorem tag_reach_suffix (w : List yrSigmaFour)
    (c d : C1Configuration UpperTagPhase 2)
    (hr : C1Reach upperTagControl false w c d)
    (ha : d.1 = .accept) :
    UpperTagRun c.1 (w.drop (c.2 0)) (w.drop (c.2 1)) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
      rw [ha]
      exact .accept _ _
  | head hs _ ih => exact tag_step_suffix w _ _ hs ih

private theorem tag_step_then (w : List yrSigmaFour) (p : Fin 2 → ℕ)
    (hp : ∀ i, p i ≤ w.length) {s t : UpperTagPhase} {l r : Bool}
    {x y : List yrSigmaFour}
    (h : UpperTagAction (w.drop (p 0)).head? (w.drop (p 1)).head? s t l r)
    (hx : w.drop (p 0+(l.toNat)) = x) (hy : w.drop (p 1+(r.toNat)) = y)
    (ih : ∀ (q : Fin 2 → ℕ), (∀ i, q i ≤ w.length) →
      w.drop (q 0) = x → w.drop (q 1) = y →
      ∃ d : C1Configuration UpperTagPhase 2,
        C1Reach upperTagControl false w (t,q) d ∧ d.1 = .accept) :
    ∃ d : C1Configuration UpperTagPhase 2,
      C1Reach upperTagControl false w (s,p) d ∧ d.1 = .accept := by
  let q := c1Moved p (tagMask l r)
  have hs : C1Step upperTagControl false w (s,p) (t,q) :=
    tag_step_build w p hp h
  have hq : ∀ i, q i ≤ w.length := by
    obtain ⟨_,_,_,_,hb⟩ := hs
    exact hb
  have hx' : w.drop (q 0) = x := by
    change w.drop (p 0+(tagMask l r 0).toNat) = x
    rw [tag_mask_left]
    exact hx
  have hy' : w.drop (q 1) = y := by
    change w.drop (p 1+(tagMask l r 1).toNat) = y
    rw [tag_mask_right]
    exact hy
  obtain ⟨d,hd,ha⟩ := ih q hq hx' hy'
  exact ⟨d,Relation.ReflTransGen.head hs hd,ha⟩

private theorem tag_run_realize {s : UpperTagPhase} {x y : List yrSigmaFour}
    (h : UpperTagRun s x y) (w : List yrSigmaFour) (p : Fin 2 → ℕ)
    (hp : ∀ i, p i ≤ w.length) (hx : w.drop (p 0) = x) (hy : w.drop (p 1) = y) :
    ∃ d : C1Configuration UpperTagPhase 2,
      C1Reach upperTagControl false w (s,p) d ∧ d.1 = .accept := by
  induction h generalizing p with
  | accept x y =>
      exact ⟨(.accept,p),Relation.ReflTransGen.refl,rfl⟩
  | chooseLeft _ ih =>
      exact tag_step_then w p hp .chooseLeft hx hy ih
  | enterLeft _ ih =>
      exact tag_step_then w p hp .enterLeft hx hy ih
  | scanLeft ha _ ih =>
      have hhead := congrArg List.head? hx
      have htail := congrArg List.tail hx
      rw [← List.drop_add_one_eq_tail_drop] at htail
      exact tag_step_then w p hp (.scanLeft hhead ha) htail hy ih
  | starLeft _ ih =>
      have hhead := congrArg List.head? hx
      have htail := congrArg List.tail hx
      rw [← List.drop_add_one_eq_tail_drop] at htail
      exact tag_step_then w p hp (.starLeft hhead) htail hy ih
  | chooseRight _ ih =>
      exact tag_step_then w p hp .chooseRight hx hy ih
  | enterRight _ ih =>
      exact tag_step_then w p hp .enterRight hx hy ih
  | scanRight ha _ ih =>
      have hhead := congrArg List.head? hy
      have htail := congrArg List.tail hy
      rw [← List.drop_add_one_eq_tail_drop] at htail
      exact tag_step_then w p hp (.scanRight hhead ha) hx htail ih
  | starRight _ ih =>
      have hhead := congrArg List.head? hy
      have htail := congrArg List.tail hy
      rw [← List.drop_add_one_eq_tail_drop] at htail
      exact tag_step_then w p hp (.starRight hhead) hx htail ih
  | tagBit _ ih =>
      have hleft := congrArg List.head? hx
      have hright := congrArg List.head? hy
      have htail := congrArg List.tail hx
      have htail' := congrArg List.tail hy
      rw [← List.drop_add_one_eq_tail_drop] at htail htail'
      exact tag_step_then w p hp (.tagBit hleft hright) htail htail' ih
  | tagCent _ ih =>
      have hleft := congrArg List.head? hx
      have hright := congrArg List.head? hy
      have htail := congrArg List.tail hx
      have htail' := congrArg List.tail hy
      rw [← List.drop_add_one_eq_tail_drop] at htail htail'
      exact tag_step_then w p hp (.tagCent hleft hright) htail htail' ih
  | valueBit _ ih =>
      have hleft := congrArg List.head? hx
      have hright := congrArg List.head? hy
      have htail := congrArg List.tail hx
      have htail' := congrArg List.tail hy
      rw [← List.drop_add_one_eq_tail_drop] at htail htail'
      exact tag_step_then w p hp (.valueBit hleft hright) htail htail' ih
  | mismatch hm =>
      rw [← hx,← hy] at hm
      exact tag_step_then w p hp (.mismatch hm) hx hy
        (fun q _ _ _ => ⟨(.accept,q),Relation.ReflTransGen.refl,rfl⟩)

/-- D9: suffix computations are exactly the finite accepting computations
of the enumerated two-head machine. -/
theorem upper_tag_run_iff (w : List yrSigmaFour) :
    w ∈ language false (c1Machine upperTagControl) ↔ UpperTagRun .seekLeft w w := by
  change Accepts false (c1Machine upperTagControl) w ↔ _
  rw [c1_accepts_iff]
  constructor
  · rintro ⟨d,hd,ha⟩
    have hs : d.1 = .accept := by
      by_contra hn
      rw [tag_halt_active _ hn] at ha
      cases ha
    exact tag_reach_suffix w (c1Start upperTagControl) d hd hs
  · intro h
    obtain ⟨d,hd,ha⟩ := tag_run_realize h w (fun _ => 0)
      (fun _ => Nat.zero_le _) rfl rfl
    refine ⟨d,hd,?_⟩
    simp [upperTagControl,ha]

end Agafonov.MultiheadLanguage
