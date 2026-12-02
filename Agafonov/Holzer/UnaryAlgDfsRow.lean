import Agafonov.Holzer.UnaryAlgLookSpec
import Agafonov.Holzer.UnaryDiagDfsNumber
import Mathlib.Tactic.Ring

/-!
# Register instructions for a row of the numbered reverse-search table

This module implements the numbered reverse search used in Holzer’s Theorem 17.

The lookup uses the source code in `rE0` and its state count in `rQ`.
The numbered state and view index are read from registers 70 and 71.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

local notation "upd" => Function.update

variable {n : ℕ}

/-- The bound on the source lookup is independent of the slot contents. -/
theorem sourceLookup_uniform (n B : ℕ) :
    ∃ cmd : RMCmd (Rn n) n, ∀ W M (a : LkG n) (sl : Fin n → ℕ),
      RMInv B W M (⟨a.1, sl⟩ : RMState (Rn n) n) → LkH n W a →
      RMExec B W M cmd ⟨a.1, sl⟩ ⟨lkF a, sl⟩ := by
  let g : LkG n × (Fin n → ℕ) → LkG n := Prod.fst
  let S : ℕ → ℕ → LkG n × (Fin n → ℕ) → (Fin n → ℕ) → Prop :=
    fun _ _ a sl => sl = a.2
  obtain ⟨cmd, hcmd⟩ := lookup_chain n B g S
  refine ⟨cmd, fun W M a sl hs ha => ?_⟩
  have ha' : LkH n W a (sl = sl) := { ha with hX := rfl }
  obtain ⟨t, ht, hr⟩ := hcmd W M (a, sl) ⟨a.1, sl⟩ hs ⟨rfl, ha'⟩
  have ht' : t = ⟨lkF a, sl⟩ := RMState.ext' ht.1 ht.2.hX
  rw [← ht']
  exact hr

/-- Result registers encode either an undefined row or its destination and moves. -/
def RowResult (n : ℕ) (action : Option (ℕ × (Fin (n + 1) → Fin 3)))
    (ρ : Fin (Rn n) → ℕ) : Prop :=
  match action with
  | none => ρ (rDef n) = 0
  | some (s, m) => ρ (rDef n) = 1 ∧ ρ (rDst n) = s ∧
      ∀ h : Fin (n + 1), ρ (rMv n h.val) = (m h).val

theorem sourceLookup_row {a : LkG n} {e s : ℕ} {v : Fin (n + 1) → Fin 3}
    (he : a.1 (rE0 n) = e) (hq : a.1 (rQ n) = codeQ e) (hs : a.1 (rS n) = s)
    (hv : a.1 (rV n) = viewIdx v) (hqpos : 0 < codeQ e) :
    RowResult n (codeAct (n + 1) e s v) (lkF a) := by
  rcases lkF_spec a e s v he hq hs hv hqpos with ⟨hact, hdef⟩ |
    ⟨s', m, hact, hdef, hdst, hm⟩
  · rw [hact]
    exact hdef
  · rw [hact]
    exact ⟨hdef, hdst, hm⟩

/-- Scratch registers written by the existing source-row lookup. -/
def LookupWrites (n : ℕ) (r : Fin (Rn n)) : Prop :=
  r = rPos n ∨ r = rLt n ∨ r = rX n ∨ r = rC n ∨ r = rDef n ∨
    r = rP2 n ∨ r = rDst n ∨ ∃ h < n + 1, r = rMv n h

theorem lookup_preserves {a : LkG n} {r : Fin (Rn n)} (hr : ¬ LookupWrites n r) :
    lkF a r = a.1 r := by
  have hp : r ≠ rPos n := fun h => hr (Or.inl h)
  have hl : r ≠ rLt n := fun h => hr (Or.inr (Or.inl h))
  have hx : r ≠ rX n := fun h => hr (Or.inr (Or.inr (Or.inl h)))
  have hc : r ≠ rC n := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hd : r ≠ rDef n := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h2 : r ≠ rP2 n := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have ht : r ≠ rDst n := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have hm (h : ℕ) (hh : h < n + 1) : r ≠ rMv n h := fun he =>
    hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hh, he⟩)))))))
  have hG : ∀ m, m ≤ n + 1 → lkG m a r = a.1 r := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [lkG_zero]
        simp only [lk8, lk7, lk6, lk5, lk4, lk3, lk2, lk1, Function.update_of_ne hp,
          Function.update_of_ne hl, Function.update_of_ne hx, Function.update_of_ne hc,
          Function.update_of_ne hd, Function.update_of_ne h2, Function.update_of_ne ht]
    | succ m ih =>
        intro h
        rw [lkG_succ]
        simp only [mvStep, Function.update_of_ne hx, Function.update_of_ne (hm m (by omega))]
        exact ih (by omega)
  exact hG (n + 1) le_rfl

private theorem lookup_writes_plain {r : Fin (Rn n)} (hr : LookupWrites n r) :
    (envR n).Plain r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h, hh, rfl⟩
  · exact plain_ge (by omega) (by omega)
  · exact plain_ge (by omega) (by omega)
  · exact plain_ge (by omega) (by omega)
  · exact plain_ge (by omega) (by omega)
  · exact plain_lt (by omega)
  · exact plain_ge (by omega) (by omega)
  · exact plain_lt (by omega)
  · exact plain_ge (by omega) (by omega)

private theorem lookup_clean {a : LkG n} (ha : Ex.Clean (envR n) 0 a.1) :
    Ex.Clean (envR n) 0 (lkF a) := by
  refine ⟨?_, ?_, fun i hi hiD => ?_⟩
  · rw [lookup_preserves (fun h => (lookup_writes_plain h).2.1 rfl)]
    exact ha.1
  · rw [lookup_preserves (fun h => (lookup_writes_plain h).2.2 rfl)]
    exact ha.2.1
  · rw [lookup_preserves (fun h => (lookup_writes_plain h).1 i hiD rfl)]
    exact ha.2.2 i hi hiD

/-! A straight-line calculus composes arithmetic with the existing bounded row lookups. -/

/-- A register calculation between two queries of the input code. -/
inductive RowCalc (n : ℕ) where
  | skip
  | seq (left right : RowCalc n)
  | set (dst : Fin (Rn n)) (expr : Ex (Rn n))
  | ifZ (test : Fin (Rn n)) (yes no : RowCalc n)
  | lookup
  | shift

namespace RowCalc

/-- The quotient calculation used for a source final bit. -/
def shiftRegs (ρ : Fin (Rn n) → ℕ) : Fin (Rn n) → ℕ :=
  upd (upd ρ (rX n) (ρ (rE0 n) / 2 ^ ρ (rPos n))) (rC n) 0

/-- Register semantics of row calculations. -/
def eval (Z : ℕ) : RowCalc n → (Fin (Rn n) → ℕ) → (Fin (Rn n) → ℕ)
  | .skip, ρ => ρ
  | .seq c d, ρ => eval Z d (eval Z c ρ)
  | .set dst e, ρ => upd ρ dst (Ex.eval ρ e)
  | .ifZ test yes no, ρ => if ρ test = 0 then eval Z yes ρ else eval Z no ρ
  | .lookup, ρ => lkF (ρ, Z)
  | .shift, ρ => shiftRegs ρ

/-- The bounds needed by each operation along the executed branch. -/
def Safe (W Z : ℕ) : RowCalc n → (Fin (Rn n) → ℕ) → Prop
  | .skip, _ => True
  | .seq c d, ρ => Safe W Z c ρ ∧ Safe W Z d (eval Z c ρ)
  | .set dst e, ρ => (envR n).Plain dst ∧ (envR n).RegsOk e ∧
      Ex.dep e ≤ (envR n).D ∧ Ex.ok W ρ e
  | .ifZ test yes no, ρ => if ρ test = 0 then Safe W Z yes ρ else Safe W Z no ρ
  | .lookup, ρ => LkH n W (ρ, Z)
  | .shift, _ => 2 ≤ W

/-- Convert the calculation to a register command once a source lookup command is supplied. -/
def compile (lookupCmd : RMCmd (Rn n) n) : RowCalc n → RMCmd (Rn n) n
  | .skip => .skip
  | .seq c d => .seq (compile lookupCmd c) (compile lookupCmd d)
  | .set dst e => assign (envR n) dst e
  | .ifZ test yes no => .ifZ test (compile lookupCmd yes) (compile lookupCmd no)
  | .lookup => lookupCmd
  | .shift => shrCmd (envR n) (rE0 n) (rPos n) (rX n) (rC n)

/-- Registers a row calculation may change. -/
def Writes (r : Fin (Rn n)) : RowCalc n → Prop
  | .skip => False
  | .seq c d => Writes r c ∨ Writes r d
  | .set dst _ => r = dst
  | .ifZ _ yes no => Writes r yes ∨ Writes r no
  | .lookup => LookupWrites n r
  | .shift => r = rX n ∨ r = rC n

theorem eval_preserves (Z : ℕ) (c : RowCalc n) (ρ : Fin (Rn n) → ℕ)
    {r : Fin (Rn n)} (hr : ¬ Writes r c) : eval Z c ρ r = ρ r := by
  induction c generalizing ρ with
  | skip => rfl
  | seq c d hc hd =>
      exact (hd _ (fun hd' => hr (Or.inr hd'))).trans
        (hc _ (fun hc' => hr (Or.inl hc')))
  | set dst e => exact Function.update_of_ne hr _ _
  | ifZ test yes no hy hn =>
      by_cases hz : ρ test = 0
      · rw [eval, if_pos hz]
        exact hy _ (fun h => hr (Or.inl h))
      · rw [eval, if_neg hz]
        exact hn _ (fun h => hr (Or.inr h))
  | lookup => exact lookup_preserves hr
  | shift =>
      have hx : r ≠ rX n := fun h => hr (Or.inl h)
      have hc : r ≠ rC n := fun h => hr (Or.inr h)
      simp only [eval, shiftRegs, Function.update_of_ne hx, Function.update_of_ne hc]

theorem eval_clean {W Z : ℕ} (c : RowCalc n) (ρ : Fin (Rn n) → ℕ)
    (hc : Ex.Clean (envR n) 0 ρ) (hs : Safe W Z c ρ) :
    Ex.Clean (envR n) 0 (eval Z c ρ) := by
  induction c generalizing ρ with
  | skip => exact hc
  | seq c d hc' hd => exact hd _ (hc' _ hc hs.1) hs.2
  | set dst e => exact clean_updP hc hs.1 _
  | ifZ test yes no hy hn =>
      by_cases hz : ρ test = 0
      · rw [eval, if_pos hz]
        exact hy _ hc (by simpa only [Safe, if_pos hz] using hs)
      · rw [eval, if_neg hz]
        exact hn _ hc (by simpa only [Safe, if_neg hz] using hs)
  | lookup => exact lookup_clean (a := (ρ, Z)) hc
  | shift =>
      exact clean_updP (clean_updP hc (plain_ge (by omega) (by omega)) _)
        (plain_ge (by omega) (by omega)) _

theorem compile_exec {B : ℕ} {lookupCmd : RMCmd (Rn n) n}
    (hlookup : ∀ W M (a : LkG n) (sl : Fin n → ℕ),
      RMInv B W M (⟨a.1, sl⟩ : RMState (Rn n) n) → LkH n W a →
      RMExec B W M lookupCmd ⟨a.1, sl⟩ ⟨lkF a, sl⟩)
    {W M Z : ℕ} (c : RowCalc n) (ρ : Fin (Rn n) → ℕ) (sl : Fin n → ℕ)
    (hi : RMInv B W M (⟨ρ, sl⟩ : RMState (Rn n) n))
    (hc : Ex.Clean (envR n) 0 ρ) (hs : Safe W Z c ρ) :
    RMExec B W M (compile lookupCmd c) ⟨ρ, sl⟩ ⟨eval Z c ρ, sl⟩ := by
  induction c generalizing ρ with
  | skip => exact RMExec.skip _
  | seq c d hc' hd =>
      have hr := hc' ρ hi hc hs.1
      exact RMExec.seq hr (hd _ (rm_exec_inv hr hi) (eval_clean c ρ hc hs.1) hs.2)
  | set dst e =>
      exact (assign_run (B := B) (W := W) (M := M) (S := n) (envR n) dst e ρ
        hs.2.1 hs.2.2.2 hc hs.2.2.1 hs.1.1) sl
  | ifZ test yes no hy hn =>
      by_cases hz : ρ test = 0
      · rw [eval, if_pos hz]
        exact RMExec.ifZ_z hz (hy _ hi hc (by simpa only [Safe, if_pos hz] using hs))
      · rw [eval, if_neg hz]
        exact RMExec.ifZ_nz (Nat.pos_of_ne_zero hz)
          (hn _ hi hc (by simpa only [Safe, if_neg hz] using hs))
  | lookup => exact hlookup W M (ρ, Z) sl hi hs
  | shift =>
      exact shr_run (B := B) (W := W) (M := M) (S := n) (envR n) (rE0 n) (rPos n)
        (rX n) (rC n) (plain_lt (by omega)) (plain_ge (by omega) (by omega))
        (plain_ge (by omega) (by omega)) (plain_ge (by omega) (by omega))
        (rg_ne (by omega) (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
        (rg_ne (by omega) (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
        (rg_ne (by omega) (by omega) (by omega)) (by change 4 ≤ 12; omega)
        ρ hc (hi.1 _) (hi.1 _) hs sl

/-- Traverse fixed indices at command construction time. -/
def forRange (f : ℕ → RowCalc n) : ℕ → RowCalc n
  | 0 => .skip
  | j + 1 => .seq (forRange f j) (f j)

end RowCalc

/-- Input register for the numbered search state. -/
abbrev rDfsState (n : ℕ) : Fin (Rn n) := rg n 70

/-- Input register for the numbered view. -/
abbrev rDfsView (n : ℕ) : Fin (Rn n) := rg n 71

namespace DfsRows

abbrev vertex (n : ℕ) : Fin (Rn n) := rg n 72
abbrev port (n : ℕ) : Fin (Rn n) := rg n 73
abbrev ports (n : ℕ) : Fin (Rn n) := rg n 74
abbrev scanBase (n : ℕ) : Fin (Rn n) := rg n 75
abbrev probeBase (n : ℕ) : Fin (Rn n) := rg n 76
abbrev offset (n : ℕ) : Fin (Rn n) := rg n 77
abbrev illegal (n : ℕ) : Fin (Rn n) := rg n 78
abbrev test (n : ℕ) : Fin (Rn n) := rg n 79

abbrev viewCount (n : ℕ) : ℕ := 3 ^ (n + 1)

def trit (h : ℕ) (v : Ex (Rn n)) : Ex (Rn n) :=
  .mod (.div v (.const (3 ^ h))) (.const 3)

def branchEq (a b : Ex (Rn n)) (yes no : RowCalc n) : RowCalc n :=
  .seq (.set (test n) (Ex.neq a b)) (.ifZ (test n) yes no)

def branchLt (a b : Ex (Rn n)) (yes no : RowCalc n) : RowCalc n :=
  .seq (.set (test n) (.sub b a)) (.ifZ (test n) no yes)

/-- A row with no outgoing action sets just the defined flag. -/
def absentRow : RowCalc n := .set (rDef n) (.const 0)

def emitRow (dst : Ex (Rn n)) (moves : RowCalc n) : RowCalc n :=
  .seq (.set (rDef n) (.const 1)) (.seq (.set (rDst n) dst) moves)

def setMoves (value : ℕ → Ex (Rn n)) : RowCalc n :=
  RowCalc.forRange (fun h => .set (rMv n h) (value h)) (n + 1)

def constMoves (d : ℕ) : RowCalc n := setMoves (fun _ => .const d)
def reversedMoves : RowCalc n := setMoves (fun h => .sub (.const 2) (.reg (rMv n h)))
def sweepMoves : RowCalc n := setMoves (fun h => .sub (.const 1) (trit h (.reg (rV n))))

def atBoundary (v m : Ex (Rn n)) : Ex (Rn n) :=
  .add (.mul (.sub (.const 1) v) (.sub (.const 1) m))
    (.mul (.sub v (.const 1)) (.sub m (.const 1)))

def checkMoves (v : Fin (Rn n)) (m : ℕ → Ex (Rn n)) : RowCalc n :=
  .seq (.set (illegal n) (.const 0)) <|
    RowCalc.forRange (fun h => .set (illegal n)
      (.add (.reg (illegal n)) (atBoundary (trit h (.reg v)) (m h)))) (n + 1)

def ordinaryMoves (h : ℕ) : Ex (Rn n) := .reg (rMv n h)
def reverseMove (h : ℕ) : Ex (Rn n) := .sub (.const 2) (ordinaryMoves h)

def tryDrain : RowCalc n :=
  .seq (.set (rPos n) (.add (.add (.reg (rQ n)) (.const 2)) (.reg (rS n)))) <|
  .seq .shift <|
  .seq (.set (test n) (.mod (.reg (rX n)) (.const 2))) <|
    .ifZ (test n) (emitRow (.reg (rQ n)) (constMoves 1)) absentRow

/-- Query the drained source with its final bits complemented. -/
def drainedRow : RowCalc n :=
  branchLt (.reg (rS n)) (.reg (rQ n))
    (.seq .lookup <| .ifZ (rDef n) tryDrain
      (.seq (checkMoves (rV n) ordinaryMoves) (.ifZ (illegal n) .skip tryDrain)))
    (.ifZ (rV n) absentRow (emitRow (.reg (rQ n)) sweepMoves))

def scanIndex (s j : Ex (Rn n)) : Ex (Rn n) :=
  .add (.reg (scanBase n)) (.add (.mul s (.add (.reg (ports n)) (.const 1))) j)

def probeIndex (s j : Ex (Rn n)) : Ex (Rn n) :=
  .add (.reg (probeBase n)) (.add (.mul s (.reg (ports n))) j)

def scanFirst : RowCalc n := emitRow (scanIndex (.reg (vertex n)) (.const 0))
  (constMoves 1)

def scanNext (moves : RowCalc n) : RowCalc n :=
  emitRow (scanIndex (.reg (vertex n)) (.add (.reg (port n)) (.const 1))) moves

def readPort : RowCalc n :=
  .seq (.set (rS n) (.div (.reg (port n)) (.const (viewCount n))))
    (.set (rV n) (.mod (.reg (port n)) (.const (viewCount n))))

def scanPort : RowCalc n :=
  .seq readPort <| .seq drainedRow <|
    .ifZ (rDef n) (scanNext (constMoves 1)) <|
      branchEq (.reg (rDst n)) (.reg (vertex n))
        (.seq (checkMoves (rDfsView n) reverseMove) <|
          .ifZ (illegal n) (emitRow (probeIndex (.reg (vertex n)) (.reg (port n))) reversedMoves)
            (scanNext (constMoves 1)))
        (scanNext (constMoves 1))

def scanEnd : RowCalc n :=
  .seq (.set (rS n) (.reg (vertex n))) <|
  .seq (.set (rV n) (.reg (rDfsView n))) <|
  .seq drainedRow <|
    .ifZ (rDef n) (emitRow (.const 2) (constMoves 1)) <|
      emitRow (scanIndex (.reg (rDst n))
        (.add (.add (.mul (.reg (vertex n)) (.const (viewCount n))) (.reg (rDfsView n))) (.const 1))) .skip

def probePort : RowCalc n :=
  .seq readPort <|
    branchEq (.reg (rV n)) (.reg (rDfsView n))
      (emitRow (.add (.const 3) (.reg (rS n))) (constMoves 1))
      (.seq drainedRow (.ifZ (rDef n) absentRow (scanNext .skip)))

def splitRow (base : Fin (Rn n)) (divisor : Ex (Rn n)) : RowCalc n :=
  .seq (.set (offset n) (.sub (.reg (rDfsState n)) (.reg base))) <|
  .seq (.set (vertex n) (.div (.reg (offset n)) divisor)) <|
    .set (port n) (.mod (.reg (offset n)) divisor)

def enterRow : RowCalc n :=
  .seq (.set (vertex n) (.sub (.reg (rDfsState n)) (.const 3))) <|
    .ifZ (vertex n)
      (.seq (checkMoves (rDfsView n) (fun _ => .const 0)) <|
        .ifZ (illegal n)
          (emitRow (.add (.add (.const 3) (.add (.reg (rQ n)) (.const 1))) (.reg (vertex n)))
            (constMoves 0)) scanFirst)
      scanFirst

def testLeftRow : RowCalc n :=
  .seq (.set (vertex n) (.sub (.reg (rDfsState n)) (.add (.const 3) (.add (.reg (rQ n)) (.const 1))))) <|
    .ifZ (rDfsView n) (emitRow (.const 1) (constMoves 1))
      (emitRow (scanIndex (.reg (vertex n)) (.const 0)) (constMoves 2))

def phaseBounds : RowCalc n :=
  let Q : Ex (Rn n) := .add (.reg (rQ n)) (.const 1)
  .seq (.set (ports n) (.mul Q (.const (viewCount n)))) <|
  .seq (.set (scanBase n) (.add (.add (.const 3) Q) Q)) <|
    .set (probeBase n) (.add (.reg (scanBase n)) (.mul Q (.add (.reg (ports n)) (.const 1))))

/-- Uniform calculation of one numbered reverse-search action. -/
def dfsRow : RowCalc n :=
  .seq phaseBounds <|
    branchLt (.reg (rDfsState n)) (.const 3)
      (.ifZ (rDfsState n) (emitRow (.add (.const 3) (.reg (rQ n))) (constMoves 0)) absentRow)
      (branchLt (.reg (rDfsState n)) (.add (.const 3) (.add (.reg (rQ n)) (.const 1))) enterRow <|
        branchLt (.reg (rDfsState n)) (.reg (scanBase n)) testLeftRow <|
          branchLt (.reg (rDfsState n)) (.reg (probeBase n))
            (.seq (splitRow (scanBase n) (.add (.reg (ports n)) (.const 1)))
              (branchLt (.reg (port n)) (.reg (ports n)) scanPort scanEnd))
            (.seq (splitRow (probeBase n) (.reg (ports n))) probePort))

end DfsRows

open DfsRows

/-- The row calculation used by the streaming table encoder. -/
abbrev dfsRow {n : ℕ} : RowCalc n := DfsRows.dfsRow

/-- The query writes the source-row interface, move trits, and registers 72 through 79. -/
def DfsRowWrites (n : ℕ) (r : Fin (Rn n)) : Prop :=
  r = rS n ∨ r = rV n ∨ LookupWrites n r ∨ 72 ≤ r.val ∧ r.val < 80

namespace RowCalc

/-- Every register assignment of the calculation stays in the given set. -/
def Within (allowed : Fin (Rn n) → Prop) : RowCalc n → Prop
  | .skip => True
  | .seq c d => Within allowed c ∧ Within allowed d
  | .set dst _ => allowed dst
  | .ifZ _ yes no => Within allowed yes ∧ Within allowed no
  | .lookup => ∀ r, LookupWrites n r → allowed r
  | .shift => allowed (rX n) ∧ allowed (rC n)

theorem Within.writes {allowed : Fin (Rn n) → Prop} {c : RowCalc n} (hc : Within allowed c)
    {r : Fin (Rn n)} (hr : Writes r c) : allowed r := by
  induction c with
  | skip => exact hr.elim
  | seq c d ihc ihd => exact hr.elim (ihc hc.1) (ihd hc.2)
  | set dst e => exact (show r = dst from hr).symm ▸ hc
  | ifZ flag yes no ihy ihn => exact hr.elim (ihy hc.1) (ihn hc.2)
  | lookup => exact hc r hr
  | shift =>
      change r = rX n ∨ r = rC n at hr
      rcases hr with rfl | rfl
      · exact hc.1
      · exact hc.2

theorem within_forRange {allowed : Fin (Rn n) → Prop} (f : ℕ → RowCalc n) (j : ℕ)
    (h : ∀ i < j, Within allowed (f i)) : Within allowed (forRange f j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
      exact ⟨ih (fun i hi => h i (by omega)), h j (Nat.lt_succ_self _)⟩

end RowCalc

private theorem writes_rDef : DfsRowWrites n (rDef n) := by simp [DfsRowWrites, LookupWrites]
private theorem writes_rDst : DfsRowWrites n (rDst n) := by simp [DfsRowWrites, LookupWrites]
private theorem writes_rPos : DfsRowWrites n (rPos n) := by simp [DfsRowWrites, LookupWrites]
private theorem writes_rX : DfsRowWrites n (rX n) := by simp [DfsRowWrites, LookupWrites]
private theorem writes_rC : DfsRowWrites n (rC n) := by simp [DfsRowWrites, LookupWrites]
private theorem writes_rS : DfsRowWrites n (rS n) := Or.inl rfl
private theorem writes_rV : DfsRowWrites n (rV n) := Or.inr (Or.inl rfl)
private theorem writes_scratch (i : ℕ) (hi : 72 ≤ i) (hlt : i < 80) :
    DfsRowWrites n (rg n i) :=
  Or.inr (Or.inr (Or.inr (by rw [rg_val (by omega)]; exact ⟨hi, hlt⟩)))

private theorem within_setMoves (m : ℕ → Ex (Rn n)) :
    RowCalc.Within (DfsRowWrites n) (setMoves m) := by
  apply RowCalc.within_forRange
  intro i hi
  exact Or.inr (Or.inr (Or.inl (by unfold LookupWrites; exact Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))))))))

private theorem within_checkMoves (v : Fin (Rn n)) (m : ℕ → Ex (Rn n)) :
    RowCalc.Within (DfsRowWrites n) (checkMoves v m) :=
  ⟨writes_scratch 78 (by omega) (by omega),
    RowCalc.within_forRange _ _ (fun _ _ => writes_scratch 78 (by omega) (by omega))⟩

private theorem within_branchEq {a b : Ex (Rn n)} {y z : RowCalc n}
    (hy : RowCalc.Within (DfsRowWrites n) y) (hz : RowCalc.Within (DfsRowWrites n) z) :
    RowCalc.Within (DfsRowWrites n) (branchEq a b y z) :=
  ⟨writes_scratch 79 (by omega) (by omega), hy, hz⟩

private theorem within_branchLt {a b : Ex (Rn n)} {y z : RowCalc n}
    (hy : RowCalc.Within (DfsRowWrites n) y) (hz : RowCalc.Within (DfsRowWrites n) z) :
    RowCalc.Within (DfsRowWrites n) (branchLt a b y z) :=
  ⟨writes_scratch 79 (by omega) (by omega), hz, hy⟩

private theorem within_emit {a : Ex (Rn n)} {moves : RowCalc n}
    (hm : RowCalc.Within (DfsRowWrites n) moves) :
    RowCalc.Within (DfsRowWrites n) (emitRow a moves) := ⟨writes_rDef, writes_rDst, hm⟩

private theorem within_drained : RowCalc.Within (DfsRowWrites n) drainedRow := by
  have hnone : RowCalc.Within (DfsRowWrites n) absentRow := writes_rDef
  have htry : RowCalc.Within (DfsRowWrites n) tryDrain :=
    ⟨writes_rPos, ⟨writes_rX, writes_rC⟩, writes_scratch 79 (by omega) (by omega),
      within_emit (within_setMoves _), hnone⟩
  exact within_branchLt
    ⟨fun _ h => Or.inr (Or.inr (Or.inl h)), htry, within_checkMoves _ _, trivial, htry⟩
    ⟨hnone, within_emit (within_setMoves _)⟩

theorem dfsRow_within (n : ℕ) : RowCalc.Within (DfsRowWrites n) (dfsRow (n := n)) := by
  have hnone : RowCalc.Within (DfsRowWrites n) absentRow := writes_rDef
  have hfirst : RowCalc.Within (DfsRowWrites n) scanFirst := within_emit (within_setMoves _)
  have hnext (m : RowCalc n) (hm : RowCalc.Within (DfsRowWrites n) m) :
      RowCalc.Within (DfsRowWrites n) (scanNext m) := within_emit hm
  have hstay := hnext (constMoves 1) (within_setMoves _)
  have hport : RowCalc.Within (DfsRowWrites n) readPort := ⟨writes_rS, writes_rV⟩
  have hscan : RowCalc.Within (DfsRowWrites n) scanPort :=
    ⟨hport, within_drained, hstay,
      within_branchEq ⟨within_checkMoves _ _, within_emit (within_setMoves _), hstay⟩ hstay⟩
  have hend : RowCalc.Within (DfsRowWrites n) scanEnd :=
    ⟨writes_rS, writes_rV, within_drained, within_emit (within_setMoves _), within_emit trivial⟩
  have hprobe : RowCalc.Within (DfsRowWrites n) probePort :=
    ⟨hport, within_branchEq (within_emit (within_setMoves _)) ⟨within_drained, hnone, hnext _ trivial⟩⟩
  have hsplit (b : Fin (Rn n)) (d : Ex (Rn n)) :
      RowCalc.Within (DfsRowWrites n) (splitRow b d) :=
    ⟨writes_scratch 77 (by omega) (by omega), writes_scratch 72 (by omega) (by omega),
      writes_scratch 73 (by omega) (by omega)⟩
  have henter : RowCalc.Within (DfsRowWrites n) enterRow :=
    ⟨writes_scratch 72 (by omega) (by omega),
      ⟨within_checkMoves _ _, within_emit (within_setMoves _), hfirst⟩, hfirst⟩
  have htest : RowCalc.Within (DfsRowWrites n) testLeftRow :=
    ⟨writes_scratch 72 (by omega) (by omega), within_emit (within_setMoves _), within_emit (within_setMoves _)⟩
  exact ⟨⟨writes_scratch 74 (by omega) (by omega), writes_scratch 75 (by omega) (by omega),
      writes_scratch 76 (by omega) (by omega)⟩,
    within_branchLt ⟨within_emit (within_setMoves _), hnone⟩
      (within_branchLt henter (within_branchLt htest
        (within_branchLt ⟨hsplit _ _, within_branchLt hscan hend⟩ ⟨hsplit _ _, hprobe⟩)))⟩

theorem dfsRow_preserves (Z : ℕ) (ρ : Fin (Rn n) → ℕ) {r : Fin (Rn n)}
    (hr : ¬ DfsRowWrites n r) : RowCalc.eval Z dfsRow ρ r = ρ r :=
  RowCalc.eval_preserves Z dfsRow ρ (fun h => hr ((dfsRow_within n).writes h))

/-- The same command realizes the row calculation on every capped state on which its
arithmetic and source lookups are bounded. -/
theorem dfsRow_exec (n B : ℕ) : ∃ cmd : RMCmd (Rn n) n,
    ∀ W M Z (ρ : Fin (Rn n) → ℕ) (sl : Fin n → ℕ),
    RMInv B W M (⟨ρ, sl⟩ : RMState (Rn n) n) → Ex.Clean (envR n) 0 ρ →
    RowCalc.Safe W Z dfsRow ρ →
    RMExec B W M cmd ⟨ρ, sl⟩ ⟨RowCalc.eval Z dfsRow ρ, sl⟩ := by
  obtain ⟨lookupCmd, hlookup⟩ := sourceLookup_uniform n B
  exact ⟨RowCalc.compile lookupCmd dfsRow, fun _ _ _ ρ sl hi hc hs =>
    RowCalc.compile_exec hlookup dfsRow ρ sl hi hc hs⟩


#print axioms Agafonov.Holzer.Alg.sourceLookup_uniform
#print axioms Agafonov.Holzer.Alg.sourceLookup_row
#print axioms Agafonov.Holzer.Alg.lookup_preserves
#print axioms Agafonov.Holzer.Alg.RowCalc.eval_preserves
#print axioms Agafonov.Holzer.Alg.RowCalc.eval_clean
#print axioms Agafonov.Holzer.Alg.RowCalc.compile_exec
#print axioms Agafonov.Holzer.Alg.RowCalc.Within.writes
#print axioms Agafonov.Holzer.Alg.RowCalc.within_forRange
#print axioms Agafonov.Holzer.Alg.dfsRow_within
#print axioms Agafonov.Holzer.Alg.dfsRow_preserves
#print axioms Agafonov.Holzer.Alg.dfsRow_exec

end Agafonov.Holzer.Alg
