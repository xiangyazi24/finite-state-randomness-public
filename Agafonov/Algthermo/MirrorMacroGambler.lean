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
