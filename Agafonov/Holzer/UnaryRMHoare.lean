module
public import Agafonov.Holzer.UnaryRMCompile
@[expose] public section

/-!
# Program-logic layer over `RMExec`

* `exec_while` : state-level while rule with a result function `G`.
* `registerRun` : big-step relation for register-only commands, independent of the slot values.
-/

namespace Agafonov.Holzer

variable {R S B W M : ℕ}

theorem RMState.ext' {s t : RMState R S} (h1 : s.reg = t.reg) (h2 : s.slot = t.slot) : s = t := by
  cases s; cases t; simp only at h1 h2; subst h1; subst h2; rfl

theorem exec_while {r : Fin R} {c : RMCmd R S} (Inv : RMState R S → Prop)
    (G : RMState R S → RMState R S) (μ : RMState R S → ℕ)
    (hdone : ∀ s, Inv s → s.reg r = 0 → G s = s)
    (hstep : ∀ s, Inv s → 0 < s.reg r →
      ∃ s1, RMExec B W M c s s1 ∧ Inv s1 ∧ μ s1 < μ s ∧ G s1 = G s) :
    ∀ s, Inv s → RMExec B W M (.whileNZ r c) s (G s) := by
  intro s
  induction h : μ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hs
    by_cases hz : s.reg r = 0
    · rw [hdone s hs hz]
      exact RMExec.whileNZ_done hz
    · obtain ⟨s1, hc, hI, hlt, hG⟩ := hstep s hs (Nat.pos_of_ne_zero hz)
      have := ih (μ s1) (h ▸ hlt) s1 rfl hI
      rw [hG] at this
      exact RMExec.whileNZ_step (Nat.pos_of_ne_zero hz) hc this

/-- Big-step relation for register-only commands: independent of the slots. -/
def registerRun (B W M : ℕ) {R S : ℕ} (c : RMCmd R S) (x y : Fin R → ℕ) : Prop :=
  ∀ slot : Fin S → ℕ, RMExec B W M c ⟨x, slot⟩ ⟨y, slot⟩

namespace registerRun

theorem skip (x : Fin R → ℕ) : registerRun B W M (.skip : RMCmd R S) x x :=
  fun _ => RMExec.skip _

theorem seq {c d : RMCmd R S} {x y z : Fin R → ℕ}
    (h1 : registerRun B W M c x y) (h2 : registerRun B W M d y z) : registerRun B W M (.seq c d) x z :=
  fun sl => RMExec.seq (h1 sl) (h2 sl)

theorem inc {r : Fin R} {x : Fin R → ℕ} (h : x r < W) :
    registerRun B W M (.inc r : RMCmd R S) x (Function.update x r (x r + 1)) :=
  fun sl => RMExec.inc (s := ⟨x, sl⟩) h

theorem dec (r : Fin R) (x : Fin R → ℕ) :
    registerRun B W M (.dec r : RMCmd R S) x (Function.update x r (x r - 1)) :=
  fun sl => RMExec.dec r ⟨x, sl⟩

theorem ifZ_z {r : Fin R} {c d : RMCmd R S} {x y : Fin R → ℕ} (hz : x r = 0)
    (h : registerRun B W M c x y) : registerRun B W M (.ifZ r c d) x y :=
  fun sl => RMExec.ifZ_z (s := ⟨x, sl⟩) hz (h sl)

theorem ifZ_nz {r : Fin R} {c d : RMCmd R S} {x y : Fin R → ℕ} (hp : 0 < x r)
    (h : registerRun B W M d x y) : registerRun B W M (.ifZ r c d) x y :=
  fun sl => RMExec.ifZ_nz (s := ⟨x, sl⟩) hp (h sl)

theorem while_done {r : Fin R} {c : RMCmd R S} {x : Fin R → ℕ} (hz : x r = 0) :
    registerRun B W M (.whileNZ r c) x x :=
  fun sl => RMExec.whileNZ_done (s := ⟨x, sl⟩) hz

theorem while_step {r : Fin R} {c : RMCmd R S} {x y z : Fin R → ℕ} (hp : 0 < x r)
    (h1 : registerRun B W M c x y) (h2 : registerRun B W M (.whileNZ r c) y z) :
    registerRun B W M (.whileNZ r c) x z :=
  fun sl => RMExec.whileNZ_step (s := ⟨x, sl⟩) hp (h1 sl) (h2 sl)

/-- While rule with a result function `G` invariant along iterations. -/
theorem while_rec {r : Fin R} {c : RMCmd R S} (Inv : (Fin R → ℕ) → Prop)
    (G : (Fin R → ℕ) → (Fin R → ℕ)) (μ : (Fin R → ℕ) → ℕ)
    (hdone : ∀ x, Inv x → x r = 0 → G x = x)
    (hstep : ∀ x, Inv x → 0 < x r →
      ∃ x1, registerRun B W M c x x1 ∧ Inv x1 ∧ μ x1 < μ x ∧ G x1 = G x) :
    ∀ x, Inv x → registerRun B W M (.whileNZ r c) x (G x) := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    by_cases hz : x r = 0
    · rw [hdone x hx hz]
      exact while_done hz
    · obtain ⟨x1, hc, hI, hlt, hG⟩ := hstep x hx (Nat.pos_of_ne_zero hz)
      have := ih (μ x1) (h ▸ hlt) x1 rfl hI
      rw [hG] at this
      exact while_step (Nat.pos_of_ne_zero hz) hc this

theorem exec {c : RMCmd R S} {x y : Fin R → ℕ} (h : registerRun B W M c x y) (slot : Fin S → ℕ) :
    RMExec B W M c ⟨x, slot⟩ ⟨y, slot⟩ := h slot

end registerRun

end Agafonov.Holzer
