module
public import Agafonov.Holzer.HeadProgramNumbering
public import Agafonov.Holzer.HeadProgramPaths
public import Agafonov.Holzer.UnaryTransport
public import Agafonov.Holzer.Trajectory
@[expose] public section

/-!
# Structured head programs as unary machines

Holzer (2002), Theorem 17. A deterministic structured program over Boolean
words compiles to a deterministic Boolean machine. Relabelling every unary
letter to `true` gives a deterministic unary machine that accepts a unary word
exactly when the program returns `true` on the corresponding all-`true` word.
-/

namespace Agafonov.Holzer

/-- The all-true word of the same length as a unary word. -/
def unaryToBool (w : List (Fin 1)) : List Bool := w.map fun _ => true

theorem unaryToBool_length (w : List (Fin 1)) : (unaryToBool w).length = w.length :=
  List.length_map _

/-- A deterministic `k`-head structured program defines a unary language in
the deterministic two-way `k`-head class. -/
theorem unary_class_of_headProg {k : ℕ} (hk : 0 < k) (p : HeadProg k Bool)
    (hd : HeadDet p) :
    {w : List (Fin 1) | ∃ v, HeadExec (unaryToBool w) p
        (headOrigin k (unaryToBool w).length) true v} ∈
      HolzerUniformClass (Fin 1) k true false := by
  obtain ⟨C, hC⟩ := headCompile_holds k Bool p
  refine ⟨inferInstance, ⟨0⟩, hk, C.states,
    holzerComap (fun _ => true) (headAcceptMachine C),
    fun _ => holzerComap_det _ _ (hC.2.2.1 hd), fun h => absurd h (by decide), ?_⟩
  apply Set.ext
  intro w
  change HolzerUniformAccepts _ w ↔ _
  rw [holzerComap_accepts]
  exact headCompiledAccept_holds k p C hC (w.map fun _ => true)

end Agafonov.Holzer
