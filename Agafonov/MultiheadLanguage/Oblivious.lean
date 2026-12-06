module
public import Agafonov.MultiheadLanguage.DataIndependent
@[expose] public section

/-!
# Oblivious control

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), Definition 2 (data independence): a sufficient condition
used for the constructions of Theorems 7 and 8.

A deterministic machine is *oblivious* when its states project onto a finite control `Fin c`
such that the halting status, the set of heads that move, and the next control depend only on
the control and on which heads stand on the endmarker, never on the letters read; letters
may only influence the part of the state that the projection forgets (a failure bit, say).
The machine must also be total: in a non-halting state every view offers an action, and
the heads that the control moves are never on the endmarker.

`obliviousStatement` says that an oblivious deterministic machine without coincidence sensing
is data independent. The positions of a run are then a function of the input length and the
time alone, because the control and the endmarker pattern are determined by the positions.
-/

namespace Agafonov.MultiheadLanguage

/-- Which heads stand on the endmarker in a view. -/
def endPattern {α : Type} {k : ℕ} (v : View α k) : Fin k → Bool :=
  fun i => (v.letters i).isNone

/-- A machine with an oblivious control projection `ctl` onto `Fin c`: `fin` marks the final
controls, `nxt` the next control and `mv` the heads that move, as functions of the control
and of the endmarker pattern. -/
def Oblivious {α : Type} {k q : ℕ} (A : Machine α k q) : Prop :=
  ∃ (c : ℕ) (ctl : Fin q → Fin c) (fin : Fin c → Bool)
    (nxt : Fin c → (Fin k → Bool) → Fin c) (mv : Fin c → (Fin k → Bool) → (Fin k → Bool)),
    (∀ s, (A.halt s).isNone = !fin (ctl s)) ∧
    (∀ s (v : View α k) (a : Action q k), A.halt s = none → a ∈ A.delta s v →
      ctl a.1 = nxt (ctl s) (endPattern v) ∧ a.2 = mv (ctl s) (endPattern v)) ∧
    (∀ s (v : View α k), A.halt s = none → (A.delta s v).Nonempty) ∧
    (∀ s (v : View α k) i, A.halt s = none → mv (ctl s) (endPattern v) i = true →
      endPattern v i = false)

/-- An oblivious deterministic machine without sensing is data independent. -/
def obliviousStatement : Prop :=
  ∀ (α : Type) (k q : ℕ) (A : Machine α k q),
    Deterministic A → Oblivious A → DataIndependent false A

end Agafonov.MultiheadLanguage
