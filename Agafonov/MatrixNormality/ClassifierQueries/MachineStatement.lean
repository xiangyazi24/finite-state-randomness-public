module
public import Agafonov.MatrixNormality.ClassifierQueries.InputEncoding
public import Agafonov.Holzer.LogSpaceDefinitions
public import Agafonov.MatrixNormality.T36StationaryExact
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section

/-!
# Bit-machine contract for the algebraic classifier

This is the deterministic finite-machine space assertion for Bienvenu,
Cifuentes and Gimbert, Theorem 36 (arXiv:2604.12457v1). The bit input is
the serialized finite data of a certified algebraic matrix family.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

open Holzer.Logspace

/-- One deterministic machine uses exponential polynomial work space and
returns all three classifier bits in its terminal state. Halting and
the space bound apply to all input strings. The output is specified
on encodings of certified inputs. -/
def T36MachineEXPSPACE : Prop :=
  ∃ (M : Machine) (output : M.Q → T36CaseFlags) (p : Polynomial ℕ),
    M.Deterministic ∧
    (∀ bits, M.HaltsOn bits ∧ M.UsesSpace bits (2 ^ p.eval bits.length)) ∧
    ∀ (q m : ℕ) (I : T36InputCode q m),
      ∃ t c, M.Run (inputBits I) t c ∧ M.Terminal (inputBits I) c ∧
        output c.state = t36ExactFlags I

end Agafonov.MatrixNormality.ClassifierQueries
