module
public import Agafonov.Holzer.UnaryRMExpr
@[expose] public section

/-!
# Straight-line assignment programs (Theorem 17, register layer)

`asgCmd E l` runs the assignments `d := e` of the list `l` one after another;
`asg_run` shows that it computes `asgRun l x` provided every expression is within the
caps (`asgOk`), reads only plain registers and every target is plain.
-/

namespace Agafonov.Holzer

variable {R S B W M : ℕ}

local notation "upd" => Function.update

/-- The register vector after performing the assignments of `l` in order. -/
def asgRun : List (Fin R × Ex R) → (Fin R → ℕ) → (Fin R → ℕ)
  | [], x => x
  | (d, e) :: l, x => asgRun l (upd x d (Ex.eval x e))

/-- All expressions along the run stay within the caps. -/
def asgOk (W : ℕ) : List (Fin R × Ex R) → (Fin R → ℕ) → Prop
  | [], _ => True
  | (d, e) :: l, x => Ex.ok W x e ∧ asgOk W l (upd x d (Ex.eval x e))

def asgCmd (E : Env R) : List (Fin R × Ex R) → RMCmd R S
  | [] => .skip
  | (d, e) :: l => .seq (assign E d e) (asgCmd E l)

/-- Syntactic side conditions of an assignment list. -/
def AsgGood (E : Env R) (l : List (Fin R × Ex R)) : Prop :=
  ∀ p ∈ l, E.RegsOk p.2 ∧ Ex.dep p.2 ≤ E.D ∧ (∀ i, i < E.D → E.tmp i ≠ p.1) ∧
    p.1 ≠ E.z1 ∧ p.1 ≠ E.z2

theorem asg_run (E : Env R) : ∀ (l : List (Fin R × Ex R)) (x : Fin R → ℕ),
    AsgGood E l → Ex.Clean E 0 x → asgOk W l x →
    registerRun B W M (asgCmd E l : RMCmd R S) x (asgRun l x)
  | [], x, _, _, _ => registerRun.skip x
  | (d, e) :: l, x, hg, hc, hk => by
    have h1 := hg (d, e) (by simp)
    have hg' : AsgGood E l := fun p hp => hg p (by simp [hp])
    have m1 := assign_run (B := B) (W := W) (M := M) (S := S) E d e x h1.1 hk.1 hc h1.2.1
      h1.2.2.1
    have hc' : Ex.Clean E 0 (upd x d (Ex.eval x e)) :=
      Clean.upd_other hc h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 _
    exact registerRun.seq m1 (asg_run E l _ hg' hc' hk.2)

theorem asgRun_cons (d : Fin R) (e : Ex R) (l : List (Fin R × Ex R)) (x : Fin R → ℕ) :
    asgRun ((d, e) :: l) x = asgRun l (upd x d (Ex.eval x e)) := rfl

theorem asgRun_nil (x : Fin R → ℕ) : asgRun ([] : List (Fin R × Ex R)) x = x := rfl

end Agafonov.Holzer
