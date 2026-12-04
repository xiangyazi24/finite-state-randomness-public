import Agafonov.Algthermo.MirrorMacroReduction
import Agafonov.Algthermo.FiniteTurnControl
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-!
# Real-time reversal-macro gambling

A finite phase and buffer encode a partially read macro. Stack cells
are full macros, together with a permanent bottom. A matching macro
pops the top; a different macro is pushed. The finite control also
determines whether the observed part still matches the reversed top.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical
noncomputable section

abbrev MirrorMacroBlock (k : ℕ) := Fin k → Bit
abbrev MirrorMacroState (k : ℕ) := Fin k × MirrorMacroBlock k
abbrev MirrorMacroSymbol (k : ℕ) := Option (MirrorMacroBlock k)

/-- Reversal in the fixed macro alphabet. -/
def macroWordReverse {k : ℕ} (v : MirrorMacroBlock k) : MirrorMacroBlock k :=
  fun i => v (Fin.rev i)

theorem macroWordReverse_involutive (k : ℕ) :
    Function.Involutive (macroWordReverse (k:=k)) := by
  intro v
  funext i
  unfold macroWordReverse
  rw [Fin.rev_rev]

/-- The next predicted letter exists just while all earlier letters
of this macro agree with the reversed top. -/
def mirrorMacroPrediction {k : ℕ}
    (q : MirrorMacroState k) (a : MirrorMacroSymbol k) : Option Bit :=
  match a with
  | none => none
  | some v =>
      if ∀ i : Fin k, i.val < q.1.val → q.2 i = macroWordReverse v i then
        some (macroWordReverse v q.1)
      else none

/-- An in-progress macro preserves the top. At a completed macro
the full buffer is pushed unless it reverses the top. -/
def mirrorMacroTransition {k : ℕ} (hk : 0 < k)
    (q : MirrorMacroState k) (a : MirrorMacroSymbol k) (b : Bit) :
    MirrorMacroState k × List (MirrorMacroSymbol k) :=
  let v := Function.update q.2 q.1 b
  if h : q.1.val+1 < k then
    ((⟨q.1.val+1,h⟩,v),[a])
  else
    ((⟨0,hk⟩,fun _ => 0),
      if a = some (macroWordReverse v) then [] else [some v,a])

/-- The weight on zero, with equal weights when no prediction is
available. -/
def mirrorWagerZero (ε : ℚ) : Option Bit → ℚ
  | none => 1/2
  | some a => if a=0 then 1-ε else ε

/-- The complementary weight on one makes a normalized binary law. -/
def mirrorWagerWeight (ε : ℚ) (a : Option Bit) (b : Bit) : ℚ :=
  if b=0 then mirrorWagerZero ε a else 1-mirrorWagerZero ε a

private theorem mirrorWagerZero_bounds (ε : ℚ)
    (he : 0<ε) (hle : ε≤1/2) (a : Option Bit) :
    0 < mirrorWagerZero ε a ∧ mirrorWagerZero ε a < 1 := by
  have heone : ε<1 := hle.trans_lt (by norm_num)
  cases a with
  | none => norm_num [mirrorWagerZero]
  | some a =>
      by_cases ha : a = 0
      · simp only [mirrorWagerZero, if_pos ha]
        exact ⟨sub_pos.mpr heone, sub_lt_self _ he⟩
      · simp only [mirrorWagerZero, if_neg ha]
        exact ⟨he,heone⟩

/-- Every individual read wager is strictly positive. -/
theorem mirrorWagerWeight_pos (ε : ℚ) (he : 0<ε) (hle : ε≤1/2)
    (a : Option Bit) (b : Bit) : 0 < mirrorWagerWeight ε a b := by
  have H := mirrorWagerZero_bounds ε he hle a
  unfold mirrorWagerWeight
  split
  · exact H.1
  · exact sub_pos.mpr H.2

/-- Binary rational wagers sum exactly to one. -/
theorem mirrorWagerWeight_sum (ε : ℚ) (a : Option Bit) :
    ∑ b, mirrorWagerWeight ε a b = 1 := by
  rw [Fin.sum_univ_two]
  unfold mirrorWagerWeight
  rw [if_pos rfl, if_neg (show (1 : Bit) ≠ 0 by decide)]
  ring

def mirrorMacroWager (ε : ℚ) (he : 0<ε) (hle : ε≤1/2) (a : Option Bit) : Wager where
  weight := mirrorWagerWeight ε a
  nonneg b := (mirrorWagerWeight_pos ε he hle a b).le
  total := mirrorWagerWeight_sum ε a

private def mirrorStateCode (k : ℕ) :
    MirrorMacroState k ≃ Fin (Fintype.card (MirrorMacroState k)) :=
  Fintype.equivFin _

private def mirrorSymbolCode (k : ℕ) :
    MirrorMacroSymbol k ≃ Fin (Fintype.card (MirrorMacroSymbol k)) :=
  Fintype.equivFin _

/-- A genuine pushdown gambler with no silent transitions. An
arbitrary initial phase permits a finite alignment segment before
the first complete macro; the initial buffer is filled with zeros. -/
def mirrorMacroGambler (k : ℕ) (hk : 0<k) (phase : Fin k)
    (ε : ℚ) (he : 0<ε) (hle : ε≤1/2) (τ : Timing) : PushdownGambler where
  states := Fintype.card (MirrorMacroState k)
  symbols := Fintype.card (MirrorMacroSymbol k)
  start := ⟨mirrorStateCode k (phase,fun _ => 0),mirrorSymbolCode k none,[]⟩
  table q a e :=
    match e with
    | none => none
    | some b =>
        let z := mirrorMacroTransition hk
          ((mirrorStateCode k).symm q) ((mirrorSymbolCode k).symm a) b
        some (mirrorStateCode k z.1,z.2.map (mirrorSymbolCode k))
  exclusive := by
    intro q a h
    simp at h
  timing := τ
  start_late := by
    intro _
    rfl
  bet q a := mirrorMacroWager ε he hle
    (mirrorMacroPrediction ((mirrorStateCode k).symm q) ((mirrorSymbolCode k).symm a))

/-- A defined table entry acts by matching the replacement word
followed by the old stack tail. -/
private theorem mirrorAdvance_of_table (M : Pushdown) (c : M.Config)
    (b : Bit) (q : Fin M.states) (l : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (q,l)) :
    M.control.advance c (some b) =
      (match l ++ c.tail with
      | [] => none
      | y :: ys => some (StackConfig.mk q y ys)) := by
  exact congrArg
    (fun entry : Option (Fin M.states × List (Fin M.symbols)) => do
      let (q', replacement) ← entry
      match replacement ++ c.tail with
      | [] => none
      | y :: ys => some (StackConfig.mk q' y ys)) ht

/-- A replacement followed by the old tail that is nonempty gives
the corresponding successor configuration. -/
private theorem mirrorAdvance_of_nonempty_table (M : Pushdown) (c : M.Config)
    (b : Bit) (q : Fin M.states) (l : List (Fin M.symbols))
    (x : Fin M.symbols) (xs : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (q,l))
    (hs : List.append l c.tail = x :: xs) :
    M.control.advance c (some b) = some (StackConfig.mk q x xs) := by
  exact (mirrorAdvance_of_table M c b q l ht).trans
    (congrArg (fun stack : List (Fin M.symbols) =>
      match stack with
      | [] => none
      | y :: ys => some (StackConfig.mk q y ys)) hs)

section

variable (k : ℕ) (hk : 0<k) (phase : Fin k)
variable (ε : ℚ) (he : 0<ε) (hle : ε≤1/2) (τ : Timing)

local notation "bottom" => mirrorSymbolCode k none

/-- No configuration enables a silent step. -/
theorem mirrorMacroGambler_noSilent (c : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.Config) :
    (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.silent c = false := rfl

private theorem macroReplacement_bottom {Γ : Type} (e : MirrorMacroSymbol k ≃ Γ)
    (q : MirrorMacroState k) (a : MirrorMacroSymbol k) (b : Bit) (l : List Γ)
    (hbottom : e none ∈ e a :: l) :
    e none ∈ (mirrorMacroTransition hk q a b).2.map e ++ l := by
  by_cases hphase : q.1.val+1 < k
  · rw [mirrorMacroTransition, dif_pos hphase]
    exact hbottom
  · rw [mirrorMacroTransition, dif_neg hphase]
    by_cases hpop : a = some (macroWordReverse (Function.update q.2 q.1 b))
    · rw [if_pos hpop]
      change e none ∈ l
      have hne : e none ≠ e a := by
        intro H
        have H' := e.injective H
        rw [← H'] at hpop
        cases hpop
      exact (List.mem_cons.mp hbottom).resolve_left hne
    · rw [if_neg hpop]
      change e none ∈ e (some (Function.update q.2 q.1 b)) :: e a :: l
      exact List.mem_cons_of_mem _ hbottom

/-- Every read from a stack containing its bottom is defined and
preserves the presence of the bottom. -/
theorem mirrorMacroGambler_read (c : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.Config) (b : Bit)
    (hc : bottom ∈ c.top::c.tail) :
    ∃ d : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.Config,
      (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.advance c (some b)=some d ∧
        bottom ∈ d.top::d.tail := by
  let e : MirrorMacroSymbol k ≃ Fin (mirrorMacroGambler k hk phase ε he hle τ).symbols :=
    mirrorSymbolCode k
  let q := (mirrorStateCode k).symm c.state
  let a := e.symm c.top
  let z := mirrorMacroTransition hk q a b
  have hstart : e none ∈ e a::c.tail := by
    change e none ∈ e (e.symm c.top)::c.tail
    rw [e.apply_symm_apply]
    exact hc
  have H := macroReplacement_bottom k hk e q a b c.tail hstart
  change e none ∈ List.append (z.2.map e) c.tail at H
  cases hz : List.append (z.2.map e) c.tail with
  | nil => rw [hz] at H; simp at H
  | cons x xs =>
      refine ⟨⟨mirrorStateCode k z.1,x,xs⟩,?_,?_⟩
      · have htable :
            (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.table
              c.state c.top (some b) =
                some (mirrorStateCode k z.1, z.2.map e) := by
          rfl
        exact mirrorAdvance_of_nonempty_table
          (mirrorMacroGambler k hk phase ε he hle τ).toPushdown c b
          (mirrorStateCode k z.1) (z.2.map e) x xs htable hz
      · rw [hz] at H
        exact H

/-- The read trace exists through every available input position,
including the snapshot after the last read. -/
theorem mirrorMacroGambler_trace (w : Word) (n : ℕ) (hn : n≤w.length) :
    ∃ c : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.Config,
      (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.trace w n=some (c,n) ∧ bottom ∈ c.top::c.tail := by
  induction n with
  | zero =>
      exact ⟨(mirrorMacroGambler k hk phase ε he hle τ).start,rfl,List.mem_cons_self⟩
  | succ n ih =>
      obtain ⟨c,hc,hbottom⟩ := ih (by omega)
      have hlt : n<w.length := by omega
      obtain ⟨d,hd,hbot⟩ := mirrorMacroGambler_read k hk phase ε he hle τ
        c (w[n]'hlt) hbottom
      refine ⟨d,?_,hbot⟩
      have hs := mirrorMacroGambler_noSilent k hk phase ε he hle τ c
      simp [Control.trace,hc,hs,getElem?_pos w n hlt,hd]

private theorem mirrorClock_rank {C : Type} (M : Control C)
    (hs : ∀ c, M.silent c=false) (w : Word) :
    ∀ t c r, M.trace w t=some (c,r) → r=t := by
  intro t
  induction t with
  | zero =>
      intro c r h
      change some (M.initial,0)=some (c,r) at h
      exact (congrArg Prod.snd (Option.some.inj h)).symm
  | succ t ih =>
      intro c r h
      obtain ⟨d,u,hu⟩ := Control.trace_exists_before M w (Nat.le_succ t) h
      have H := ih d u hu
      rcases Control.trace_adjacent_cases M w t d c u r hu h with hsil | hread
      · have hfalse := hsil.1
        rw [hs d] at hfalse
        cases hfalse
      · obtain ⟨_,_,_,_,hr⟩ := hread
        omega

/-- Every available read rank has its actual real-time snapshot in
both timing conventions. -/
theorem mirrorMacroGambler_snapshot (w : Word) (r : ℕ) (hr : r≤w.length) :
    ∃ c : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.Config,
      (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.snapshot τ w r=some c := by
  obtain ⟨c,hc,_⟩ := mirrorMacroGambler_trace k hk phase ε he hle τ w r hr
  have hs := mirrorMacroGambler_noSilent k hk phase ε he hle τ
  refine ⟨c,Control.snapshot_eq_first_candidate (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control τ w r r c hc
    (fun _ => hs c) ?_⟩
  intro t ht
  obtain ⟨d,hd,_⟩ := ht
  exact (mirrorClock_rank (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control hs w t d r hd).le

/-- Both timing conventions define the entire finite word. -/
theorem mirrorMacroGambler_defined (w : Word) :
    (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.Defined τ w := by
  intro r hr
  obtain ⟨c,hc⟩ := mirrorMacroGambler_snapshot k hk phase ε he hle τ w r hr
  exact congrArg Option.isSome hc

/-- The same finite table is legal in all four timing and bounded
classes, with silent bound zero and a stable one-cell start. -/
theorem mirrorMacroGambler_inClass (bounded : Bool) : (mirrorMacroGambler k hk phase ε he hle τ).InClass τ bounded := by
  have hs := mirrorMacroGambler_noSilent k hk phase ε he hle τ
  have hinit : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.Initialized :=
    ⟨hs (mirrorMacroGambler k hk phase ε he hle τ).start,⟨(mirrorMacroGambler k hk phase ε he hle τ).start.state,(mirrorMacroGambler k hk phase ε he hle τ).start.top,0,rfl⟩⟩
  unfold PushdownGambler.InClass
  refine ⟨rfl,?_,?_⟩
  · split
    · rfl
    · exact hinit
  · intro _
    refine ⟨0,?_⟩
    intro w t n c d r hc hd
    have H := mirrorClock_rank (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control hs w t c r hc
    have H' := mirrorClock_rank (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control hs w (t+n) d r hd
    omega

/-- The genuine pushdown word mass is positive on every finite
word, including words ending in the middle of a macro. -/
theorem mirrorMacroGambler_mass_pos (w : Word) : 0<(mirrorMacroGambler k hk phase ε he hle τ).wordMass w := by
  unfold PushdownGambler.wordMass mass
  have hd : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.Defined (mirrorMacroGambler k hk phase ε he hle τ).timing w :=
    mirrorMacroGambler_defined k hk phase ε he hle τ w
  rw [if_pos hd]
  apply Finset.prod_pos
  intro r _
  obtain ⟨c,hc⟩ := mirrorMacroGambler_snapshot k hk phase ε he hle τ w r.val r.isLt.le
  have hs : (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.snapshot (mirrorMacroGambler k hk phase ε he hle τ).timing w r.val=some c := hc
  rw [hs]
  change 0 < (mirrorWagerWeight ε
    (mirrorMacroPrediction ((mirrorStateCode k).symm c.state)
      ((mirrorSymbolCode k).symm c.top)) (w.get r) : ℝ)
  exact_mod_cast mirrorWagerWeight_pos ε he hle
    (mirrorMacroPrediction ((mirrorStateCode k).symm c.state)
      ((mirrorSymbolCode k).symm c.top)) (w.get r)

/-- The constructed mass is a member of the requested class. -/
theorem mirrorMacroGambler_mass_mem (bounded : Bool) :
    (mirrorMacroGambler k hk phase ε he hle τ).wordMass ∈ pdMasses τ bounded :=
  ⟨(mirrorMacroGambler k hk phase ε he hle τ),mirrorMacroGambler_inClass k hk phase ε he hle τ bounded,rfl⟩

/-- The abstract reduction applies to the exact fixed-length macro
alphabet used by the finite table. -/
theorem fixedLengthMacroFold_reflection (l s : List (MirrorMacroBlock k)) (p : ℕ)
    (hs : reducedMirrorStack macroWordReverse s) :
    (l++reflectedMacros macroWordReverse l).foldl
      (mirrorMacroRead macroWordReverse) (s,p) = (s,p+l.length) :=
  mirrorMacroFold_reflection macroWordReverse (macroWordReverse_involutive k) l s p hs

end

/-- A canonical state before the i-th read of a complete aligned macro. -/
def alignedMacroState {k : ℕ} (v : MirrorMacroBlock k) (i : Fin k) :
    MirrorMacroState k :=
  (i, fun j => if j.val < i.val then v j else 0)

theorem alignedMacroState_update_next {k : ℕ} (v : MirrorMacroBlock k) (i : Fin k)
    (h : i.val+1 < k) :
    Function.update (alignedMacroState v i).2 i (v i) =
      (alignedMacroState v (⟨i.val+1,h⟩ : Fin k)).2 := by
  classical
  funext j
  by_cases e : j = i
  · subst j
    simp [alignedMacroState]
  · have hn : j.val ≠ i.val := fun h => e (Fin.ext h)
    have hh : (j.val < i.val+1) ↔ (j.val < i.val) := by omega
    simp only [alignedMacroState, Function.update_of_ne e, hh]

theorem alignedMacroState_update_last {k : ℕ} (v : MirrorMacroBlock k) (i : Fin k)
    (h : ¬ i.val+1 < k) :
    Function.update (alignedMacroState v i).2 i (v i) = v := by
  classical
  funext j
  by_cases e : j = i
  · subst j
    simp
  · have hn : j.val ≠ i.val := fun h => e (Fin.ext h)
    have hh : j.val < i.val := by omega
    simp only [alignedMacroState, Function.update_of_ne e, if_pos hh]

theorem alignedMacroTransition_next {k : ℕ} (hk : 0<k)
    (v : MirrorMacroBlock k) (i : Fin k) (a : MirrorMacroSymbol k)
    (h : i.val+1 < k) :
    mirrorMacroTransition hk (alignedMacroState v i) a (v i) =
      (alignedMacroState v ⟨i.val+1,h⟩,[a]) := by
  have hh : (alignedMacroState v i).1.val+1 < k := h
  rw [mirrorMacroTransition, dif_pos hh]
  change (((⟨i.val+1,h⟩ : Fin k) , Function.update (alignedMacroState v i).2 i (v i)),[a]) = _
  rw [alignedMacroState_update_next v i h]
  rfl

theorem alignedMacroTransition_last {k : ℕ} (hk : 0<k)
    (v : MirrorMacroBlock k) (i : Fin k) (a : MirrorMacroSymbol k)
    (h : ¬ i.val+1 < k) :
    mirrorMacroTransition hk (alignedMacroState v i) a (v i) =
      ((⟨0,hk⟩,fun _ => 0),if a=some (macroWordReverse v) then [] else [some v,a]) := by
  have hh : ¬ (alignedMacroState v i).1.val+1 < k := h
  rw [mirrorMacroTransition,dif_neg hh]
  exact congrArg (fun b => (((⟨0,hk⟩ : Fin k),fun _ : Fin k => (0 : Bit)),
    if a=some (macroWordReverse b) then [] else [some b,a]))
    (alignedMacroState_update_last v i h)

theorem alignedMacroPrediction {k : ℕ} (v : MirrorMacroBlock k)
    (i : Fin k) (a : MirrorMacroSymbol k) :
    mirrorMacroPrediction (alignedMacroState v i) a =
      (match a with
      | none => none
      | some u => if ∀ j : Fin k, j.val < i.val → v j = macroWordReverse u j
                  then some (macroWordReverse u i) else none) := by
  classical
  cases a with
  | none => rfl
  | some u =>
    have h : (∀ j : Fin k, j.val < i.val →
      (alignedMacroState v i).2 j = macroWordReverse u j) ↔
        (∀ j : Fin k, j.val < i.val → v j = macroWordReverse u j) := by
      constructor <;> intro H j hj <;> simpa only [alignedMacroState,if_pos hj] using H j hj
    change (if ∀ j : Fin k, j.val < i.val → (alignedMacroState v i).2 j = macroWordReverse u j
      then some (macroWordReverse u i) else none) =
      (if ∀ j : Fin k, j.val < i.val → v j = macroWordReverse u j
      then some (macroWordReverse u i) else none)
    by_cases H : ∀ j : Fin k, j.val < i.val → v j = macroWordReverse u j
    · rw [if_pos (h.mpr H),if_pos H]
    · rw [if_neg (fun H' => H (h.mp H')),if_neg H]


section
variable (k : ℕ) (hk : 0<k) (phase : Fin k)
variable (ε : ℚ) (he : 0<ε) (hle : ε≤1/2) (τ : Timing)

private abbrev bridgeG := mirrorMacroGambler k hk phase ε he hle τ

/-- Real configuration encoding of a finite state and the entire live
macro stack, with the permanent bottom kept out of the abstract stack. -/
def mirrorEncodedConfig (q : MirrorMacroState k) (s : List (MirrorMacroBlock k)) :
    (bridgeG k hk phase ε he hle τ).toPushdown.Config :=
  match s with
  | [] => ⟨mirrorStateCode k q,mirrorSymbolCode k none,[]⟩
  | u::us => ⟨mirrorStateCode k q,mirrorSymbolCode k (some u),
      us.map (fun v => mirrorSymbolCode k (some v)) ++ [mirrorSymbolCode k none]⟩

theorem mirrorEncodedConfig_wager (q : MirrorMacroState k) (s : List (MirrorMacroBlock k))
    (b : Bit) :
    let c := mirrorEncodedConfig k hk phase ε he hle τ q s
    ((bridgeG k hk phase ε he hle τ).bet c.state c.top).weight b =
      mirrorWagerWeight ε (mirrorMacroPrediction q s.head?) b := by
  cases s <;> simp [mirrorEncodedConfig, bridgeG, mirrorMacroGambler, mirrorMacroWager]

theorem mirrorEncodedConfig_advance (v : MirrorMacroBlock k) (i : Fin k)
    (s : List (MirrorMacroBlock k)) :
    let G := bridgeG k hk phase ε he hle τ
    let c := mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v i) s
    G.toPushdown.control.advance c (some (v i)) =
      if h : i.val+1 < k then
        some (mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v ⟨i.val+1,h⟩) s)
      else some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0)
        (mirrorMacroStep macroWordReverse v s).1) := by
  classical
  let E := mirrorEncodedConfig k hk phase ε he hle τ
  let M := (bridgeG k hk phase ε he hle τ).toPushdown
  let q := alignedMacroState v i
  have tab : M.table (E q s).state (E q s).top (some (v i)) =
      some (mirrorStateCode k (mirrorMacroTransition hk q s.head? (v i)).1,
        (mirrorMacroTransition hk q s.head? (v i)).2.map (mirrorSymbolCode k)) := by
    cases s <;> simp [M,E,mirrorEncodedConfig,bridgeG, mirrorMacroGambler]
  change M.control.advance (E q s) (some (v i)) = _
  rw [mirrorAdvance_of_table _ _ _ _ _ tab]
  by_cases hn : i.val+1 < k
  · rw [dif_pos hn, show mirrorMacroTransition hk q s.head? (v i) = _ from
        alignedMacroTransition_next hk v i s.head? hn]
    cases s <;> rfl
  · rw [dif_neg hn, show mirrorMacroTransition hk q s.head? (v i) = _ from
        alignedMacroTransition_last hk v i s.head? hn]
    cases s with
    | nil => simp [E,mirrorEncodedConfig,mirrorMacroStep]; rfl
    | cons u us =>
      by_cases h : u = macroWordReverse v
      · simp only [List.head?_cons,Option.some.injEq,if_pos h,mirrorMacroStep,
          List.tail_cons]
        cases us <;> rfl
      · simp only [List.head?_cons,Option.some.injEq,if_neg h,mirrorMacroStep]
        rfl

/-- Transport a particular literal trace state to the actual betting snapshot,
not just to an existentially equivalent run. -/
theorem mirrorMacroGambler_snapshot_of_trace (w : Word) (n : ℕ)
    (c : (bridgeG k hk phase ε he hle τ).toPushdown.Config)
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n=some (c,n)) :
    (bridgeG k hk phase ε he hle τ).toPushdown.control.snapshot τ w n=some c := by
  let M := (bridgeG k hk phase ε he hle τ).toPushdown.control
  have hs : ∀ d, M.silent d=false := mirrorMacroGambler_noSilent k hk phase ε he hle τ
  refine Control.snapshot_eq_first_candidate M τ w n n c hc (fun _ => hs c) ?_
  intro t ht
  obtain ⟨d,hd,_⟩ := ht
  exact (mirrorClock_rank M hs w t d n hd).le

/-- Advance the actual whole-word trace through one aligned macro read. -/
theorem mirrorMacroGambler_trace_aligned_succ (w : Word) (n : ℕ)
    (v : MirrorMacroBlock k) (i : Fin k) (s : List (MirrorMacroBlock k))
    (hb : w[n]? = some (v i))
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v i) s,n)) :
    (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+1) =
      some ((if h : i.val+1 < k then
        mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v ⟨i.val+1,h⟩) s
      else mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0)
        (mirrorMacroStep macroWordReverse v s).1),n+1) := by
  let c := mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v i) s
  have hs := mirrorMacroGambler_noSilent k hk phase ε he hle τ c
  have hd := mirrorEncodedConfig_advance k hk phase ε he hle τ v i s
  by_cases h : i.val+1 < k
  · rw [dif_pos h] at hd ⊢
    simp [Control.trace,hc,hs,hb,hd,c]
  · rw [dif_neg h] at hd ⊢
    simp [Control.trace,hc,hs,hb,hd,c]


theorem mirrorMacroGambler_trace_aligned_block (w : Word) (n : ℕ)
    (v : MirrorMacroBlock k) (s : List (MirrorMacroBlock k))
    (hb : ∀ i : Fin k, w[n+i.val]? = some (v i))
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s,n)) :
    (∀ i : Fin k, (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+i.val) =
      some (mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v i) s,n+i.val)) ∧
    (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+k) =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0)
        (mirrorMacroStep macroWordReverse v s).1,n+k) := by
  have inside : ∀ t : ℕ, ∀ ht : t<k,
      (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+t) =
        some (mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v ⟨t,ht⟩) s,n+t) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simpa [alignedMacroState] using hc
    | succ t ih =>
      intro ht
      have hj : t<k := by omega
      have H := mirrorMacroGambler_trace_aligned_succ k hk phase ε he hle τ w (n+t)
        v ⟨t,hj⟩ s (hb ⟨t,hj⟩) (ih hj)
      rw [dif_pos ht] at H
      exact H
  refine ⟨fun i => inside i.val i.isLt,?_⟩
  let t := k-1
  have ht : t<k := by omega
  have hf : ¬ t+1 < k := by omega
  have heq : n+t+1=n+k := by omega
  have H := mirrorMacroGambler_trace_aligned_succ k hk phase ε he hle τ w (n+t)
    v ⟨t,ht⟩ s (hb ⟨t,ht⟩) (inside t ht)
  rw [dif_neg hf,heq] at H
  exact H


/-- The literal snapshot factor in the product defining word mass, for a read
inside a known aligned macro. -/
theorem mirrorMacroGambler_aligned_mass_factor (w : Word) (n : ℕ)
    (v : MirrorMacroBlock k) (s : List (MirrorMacroBlock k))
    (hb : ∀ i : Fin k, w[n+i.val]? = some (v i))
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s,n))
    (i : Fin k) (hr : n+i.val < w.length) :
    let G := bridgeG k hk phase ε he hle τ
    (((G.toPushdown.control.snapshot τ w (n+i.val)).map
      (fun c => ((G.bet c.state c.top).weight (w.get ⟨n+i.val,hr⟩) : ℝ))).getD 0) =
    (mirrorWagerWeight ε (mirrorMacroPrediction (alignedMacroState v i) s.head?) (v i) : ℝ) := by
  let G := bridgeG k hk phase ε he hle τ
  let c := mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v i) s
  have H := (mirrorMacroGambler_trace_aligned_block k hk phase ε he hle τ w n v s hb hc).1 i
  have S : G.toPushdown.control.snapshot τ w (n+i.val) = some c :=
    mirrorMacroGambler_snapshot_of_trace k hk phase ε he hle τ w (n+i.val) c H
  have B : w.get ⟨n+i.val,hr⟩ = v i := by
    have hi := hb i
    rw [List.getElem?_eq_getElem hr] at hi
    exact Option.some.inj hi
  change (((G.toPushdown.control.snapshot τ w (n+i.val)).map
    (fun c => ((G.bet c.state c.top).weight (w.get ⟨n+i.val,hr⟩) : ℝ))).getD 0) = _
  rw [S,B]
  change ((G.bet c.state c.top).weight (v i) : ℝ) = _
  exact_mod_cast mirrorEncodedConfig_wager k hk phase ε he hle τ (alignedMacroState v i) s (v i)


theorem mirrorMacroGambler_trace_aligned_macros (w : Word) (l : List (MirrorMacroBlock k))
    (n : ℕ) (s : List (MirrorMacroBlock k))
    (hb : ∀ (j : Fin l.length) (i : Fin k), w[n+j.val*k+i.val]? = some (l.get j i))
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s,n)) :
    (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+l.length*k) =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0)
        (l.foldl (fun st v => (mirrorMacroStep macroWordReverse v st).1) s),n+l.length*k) := by
  induction l generalizing n s with
  | nil => simpa using hc
  | cons v l ih =>
    have head : ∀ i : Fin k, w[n+i.val]? = some (v i) := by
      intro i
      simpa using hb ⟨0,by simp⟩ i
    have tail : ∀ (j : Fin l.length) (i : Fin k),
        w[n+k+j.val*k+i.val]? = some (l.get j i) := by
      intro j i
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        hb ⟨j.val+1,by simp [j.isLt]⟩ i
    have hc' := (mirrorMacroGambler_trace_aligned_block k hk phase ε he hle τ w n v s head hc).2
    have hz : n+(v::l).length*k=n+k+l.length*k := by
      simp only [List.length_cons,Nat.succ_mul]
      omega
    rw [hz]
    exact ih (n+k) (mirrorMacroStep macroWordReverse v s).1 tail hc'

theorem mirrorMacroGambler_trace_reflected_stage (w : Word) (l : List (MirrorMacroBlock k))
    (n : ℕ) (s : List (MirrorMacroBlock k))
    (hs : reducedMirrorStack macroWordReverse s)
    (hb : ∀ (j : Fin (l++reflectedMacros macroWordReverse l).length) (i : Fin k),
      w[n+j.val*k+i.val]? = some ((l++reflectedMacros macroWordReverse l).get j i))
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s,n)) :
    (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w
        (n+(l++reflectedMacros macroWordReverse l).length*k) =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s,
        n+(l++reflectedMacros macroWordReverse l).length*k) := by
  have dropCounter (a : List (MirrorMacroBlock k)) (st : List (MirrorMacroBlock k)) (p : ℕ) :
      (a.foldl (mirrorMacroRead macroWordReverse) (st,p)).1 =
        a.foldl (fun st v => (mirrorMacroStep macroWordReverse v st).1) st := by
    induction a generalizing st p with
    | nil => rfl
    | cons v a ih =>
      simp only [List.foldl_cons]
      simpa [mirrorMacroRead] using ih (mirrorMacroStep macroWordReverse v st).1
        (mirrorMacroRead macroWordReverse (st,p) v).2
  have H := congrArg Prod.fst (fixedLengthMacroFold_reflection k l s 0 hs)
  rw [dropCounter] at H
  change (l++reflectedMacros macroWordReverse l).foldl
    (fun st v => (mirrorMacroStep macroWordReverse v st).1) s = s at H
  have T := mirrorMacroGambler_trace_aligned_macros k hk phase ε he hle τ w
    (l++reflectedMacros macroWordReverse l) n s hb hc
  rw [H] at T
  exact T

/-- An aligned macro can be entered partway through, including at the padded
initial phase. The traversal still performs the exact abstract stack action. -/
theorem mirrorMacroGambler_trace_macro_suffix (w : Word) (n : ℕ)
    (v : MirrorMacroBlock k) (p : Fin k) (s : List (MirrorMacroBlock k))
    (hb : ∀ (t : ℕ) (ht : p.val+t<k), w[n+t]? = some (v ⟨p.val+t,ht⟩))
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig k hk phase ε he hle τ (alignedMacroState v p) s,n)) :
    (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+(k-p.val)) =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0)
        (mirrorMacroStep macroWordReverse v s).1,n+(k-p.val)) := by
  have inside : ∀ t : ℕ, ∀ ht : p.val+t<k,
      (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+t) =
        some (mirrorEncodedConfig k hk phase ε he hle τ
          (alignedMacroState v ⟨p.val+t,ht⟩) s,n+t) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hp : (⟨p.val+0,ht⟩ : Fin k) = p := Fin.ext rfl
      rw [hp]
      exact hc
    | succ t ih =>
      intro ht
      have hj : p.val+t<k := by omega
      have T := mirrorMacroGambler_trace_aligned_succ k hk phase ε he hle τ w (n+t)
        v ⟨p.val+t,hj⟩ s (hb t hj) (ih hj)
      have hstep : p.val+t+1<k := by omega
      rw [dif_pos hstep] at T
      exact T
  let t := k-p.val-1
  have hp := p.isLt
  have ht : p.val+t<k := by omega
  have hf : ¬ p.val+t+1<k := by omega
  have heq : n+t+1=n+(k-p.val) := by omega
  have T := mirrorMacroGambler_trace_aligned_succ k hk phase ε he hle τ w (n+t)
    v ⟨p.val+t,ht⟩ s (hb t ht) (inside t ht)
  rw [dif_neg hf,heq] at T
  exact T

private theorem mirrorFoldStack_reduced (l s : List (MirrorMacroBlock k))
    (hs : reducedMirrorStack macroWordReverse s) :
    reducedMirrorStack macroWordReverse
      (l.foldl (fun st v => (mirrorMacroStep macroWordReverse v st).1) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons v l ih => exact ih _ (mirrorMacroStep_reduced macroWordReverse v s hs)

/-- Any full-length raw segment can be decoded into consecutive macros, and its
real trace takes an aligned reduced state to another aligned reduced state. -/
theorem mirrorMacroGambler_trace_raw_macros (w : Word) (n q : ℕ)
    (s : List (MirrorMacroBlock k)) (hn : n+q*k≤w.length)
    (hs : reducedMirrorStack macroWordReverse s)
    (hc : (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s,n)) :
    ∃ s', reducedMirrorStack macroWordReverse s' ∧
      (bridgeG k hk phase ε he hle τ).toPushdown.control.trace w (n+q*k) =
        some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s',n+q*k) := by
  let l : List (MirrorMacroBlock k) :=
    List.ofFn (fun j : Fin q => fun i : Fin k => w[n+j.val*k+i.val]?.getD 0)
  have hl : l.length=q := by simp [l]
  have hb (j : Fin l.length) (i : Fin k) :
      w[n+j.val*k+i.val]? = some (l.get j i) := by
    have hj : j.val+1≤q := by have := j.isLt; omega
    have hh := Nat.mul_le_mul_right k hj
    rw [Nat.succ_mul] at hh
    have hi := i.isLt
    have hlt : n+j.val*k+i.val<w.length := by omega
    have heq : l.get j i = w[n+j.val*k+i.val]?.getD 0 := by simp [l]
    rw [heq, List.getElem?_eq_getElem hlt]
    rfl
  have T := mirrorMacroGambler_trace_aligned_macros k hk phase ε he hle τ w l n s hb hc
  refine ⟨_,mirrorFoldStack_reduced k l s hs,?_⟩
  simpa only [hl] using T


end

/-- Choose one finite initial phase for an entire horizon, independently of the
word and of its continuation. At that horizon the real trace is aligned and
the stack is a genuine reduced macro stack. -/
theorem mirrorMacroGambler_aligned_start (k : ℕ) (hk : 0<k)
    (ε : ℚ) (he : 0<ε) (hle : ε≤1/2) (τ : Timing) (H : ℕ) :
    ∃ phase : Fin k, ∀ w : Word, H≤w.length →
      ∃ s : List (MirrorMacroBlock k), reducedMirrorStack macroWordReverse s ∧
        (mirrorMacroGambler k hk phase ε he hle τ).toPushdown.control.trace w H =
          some (mirrorEncodedConfig k hk phase ε he hle τ (⟨0,hk⟩,fun _ => 0) s,H) := by
  let r := H%k
  let q := H/k
  have hr : r<k := Nat.mod_lt H hk
  have hH : r+q*k=H := by
    simpa only [r,q,Nat.mul_comm] using Nat.mod_add_div H k
  by_cases hz : r=0
  · let phase : Fin k := ⟨0,hk⟩
    refine ⟨phase,?_⟩
    intro w hw
    have hlen : 0+q*k≤w.length := by omega
    have T := mirrorMacroGambler_trace_raw_macros k hk phase ε he hle τ
      w 0 q [] hlen (by trivial) rfl
    have hq : 0+q*k=H := by omega
    simpa only [hq] using T
  · let p : Fin k := ⟨k-r,by omega⟩
    refine ⟨p,?_⟩
    intro w hw
    let v : MirrorMacroBlock k :=
      fun i => if i.val<p.val then 0 else w[i.val-p.val]?.getD 0
    have hp : k-p.val=r := by change k-(k-r)=r; omega
    have hzero : alignedMacroState v p=(p,fun _ => 0) := by
      apply Prod.ext
      · rfl
      · funext j
        by_cases hj : j.val<p.val
        · simp only [alignedMacroState,v,if_pos hj]
        · simp only [alignedMacroState,if_neg hj]
    have hb (t : ℕ) (ht : p.val+t<k) : w[0+t]? = some (v ⟨p.val+t,ht⟩) := by
      have hu : ¬ p.val+t < p.val := by omega
      have hv : p.val+t-p.val=t := by omega
      have ht' : t<w.length := by omega
      simp only [Nat.zero_add,v,if_neg hu,hv,List.getElem?_eq_getElem ht',Option.getD_some]
    have hc : (mirrorMacroGambler k hk p ε he hle τ).toPushdown.control.trace w 0 =
        some (mirrorEncodedConfig k hk p ε he hle τ (alignedMacroState v p) [],0) := by
      rw [hzero]
      rfl
    have T := mirrorMacroGambler_trace_macro_suffix k hk p ε he hle τ w 0 v p [] hb hc
    have T' := mirrorMacroGambler_trace_raw_macros k hk p ε he hle τ w r q
      (mirrorMacroStep macroWordReverse v []).1 (by omega)
      (mirrorMacroStep_reduced macroWordReverse v [] (by trivial))
      (by simpa only [Nat.zero_add,hp] using T)
    simpa only [hH] using T'


end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.macroWordReverse_involutive
#print axioms Agafonov.Algthermo.Storage.mirrorWagerWeight_pos
#print axioms Agafonov.Algthermo.Storage.mirrorWagerWeight_sum
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_noSilent
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_read
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_trace
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_snapshot
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_defined
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_inClass
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_mass_pos
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_mass_mem
#print axioms Agafonov.Algthermo.Storage.fixedLengthMacroFold_reflection

#print axioms Agafonov.Algthermo.Storage.alignedMacroState_update_next
#print axioms Agafonov.Algthermo.Storage.alignedMacroState_update_last
#print axioms Agafonov.Algthermo.Storage.alignedMacroTransition_next
#print axioms Agafonov.Algthermo.Storage.alignedMacroTransition_last
#print axioms Agafonov.Algthermo.Storage.alignedMacroPrediction
#print axioms Agafonov.Algthermo.Storage.mirrorEncodedConfig_wager
#print axioms Agafonov.Algthermo.Storage.mirrorEncodedConfig_advance
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_snapshot_of_trace
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_trace_aligned_succ
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_trace_aligned_block
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_aligned_mass_factor
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_trace_aligned_macros
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_trace_reflected_stage

#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_trace_macro_suffix
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_trace_raw_macros
#print axioms Agafonov.Algthermo.Storage.mirrorMacroGambler_aligned_start
