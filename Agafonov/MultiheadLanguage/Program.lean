module
public import Agafonov.MultiheadLanguage.Model
@[expose] public section

/-!
# Head programs over the alphabet `{0, 1, *}`

A *head program* is a straight-line list of commands for `k` heads that scan the input word
once from left to right. It is the specification layer for the deterministic upper bounds of
Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978), Theorem 1 (Section 2, the
scan of `L_b`), and of the later head-hierarchy results on the same model.

A command moves the heads only to the right and sees only the letters under the heads:

* `skipField i`: the head `i` advances over binary letters, then over the separator `*`
  that follows them; it fails on the endmarker.
* `compare i j`: the heads `i` and `j` advance in lockstep while they see the same binary
  letter; they succeed exactly when both then see a field end (a separator or the endmarker),
  and stay on it.
* `atEnd i`: succeeds when the head `i` is on the endmarker.

The semantics is given as relations on head-position vectors, so that existence statements
about programs are stated without any fuel.
-/

namespace Agafonov.MultiheadLanguage

/-- A command of a head program for `k` heads. -/
inductive Instr (k : ℕ) where
  | skipField (i : Fin k)
  | compare (i j : Fin k)
  | atEnd (i : Fin k)

/-- A letter that is a binary digit (not the separator). -/
def IsBit (x : Sigma3) : Prop := x ≠ sep

/-- A cell is a field end: the separator or the endmarker. -/
def IsFieldEnd (c : Option Sigma3) : Prop := c = none ∨ c = some sep

/-- Skipping one field from the cell `p` ends at the cell `q`. -/
def SkipRel (w : List Sigma3) (p q : ℕ) : Prop :=
  ∃ n : ℕ, (∀ t < n, ∃ x, w[p + t]? = some x ∧ IsBit x) ∧ w[p + n]? = some sep ∧ q = p + n + 1

/-- Comparing the fields starting at `p` and `p'` in lockstep ends at the cells `q` and `q'`. -/
def CompareRel (w : List Sigma3) (p p' q q' : ℕ) : Prop :=
  ∃ n : ℕ, (∀ t < n, ∃ x, w[p + t]? = some x ∧ IsBit x ∧ w[p' + t]? = some x) ∧
    IsFieldEnd w[p + n]? ∧ IsFieldEnd w[p' + n]? ∧ q = p + n ∧ q' = p' + n

/-- One command, as a relation on head positions. -/
def ExecInstr {k : ℕ} (w : List Sigma3) : Instr k → (Fin k → ℕ) → (Fin k → ℕ) → Prop
  | .skipField i, s, t =>
      SkipRel w (s i) (t i) ∧ ∀ h, h ≠ i → t h = s h
  | .compare i j, s, t =>
      i ≠ j ∧ CompareRel w (s i) (s j) (t i) (t j) ∧ ∀ h, h ≠ i → h ≠ j → t h = s h
  | .atEnd i, s, t => w[s i]? = none ∧ t = s

/-- The execution of a program: the commands in order. -/
def ExecProg {k : ℕ} (w : List Sigma3) : List (Instr k) → (Fin k → ℕ) → (Fin k → ℕ) → Prop
  | [], s, t => t = s
  | c :: P, s, t => ∃ u, ExecInstr w c s u ∧ ExecProg w P u t

/-- The program accepts the word: it executes from the all-zero head positions. -/
def ProgAccepts {k : ℕ} (P : List (Instr k)) (w : List Sigma3) : Prop :=
  ∃ t, ExecProg w P (fun _ => 0) t

end Agafonov.MultiheadLanguage
