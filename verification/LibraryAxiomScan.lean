import Agafonov
import Lean

/-!
# Axiom scan of the whole library

Visits every declaration defined in a module of `Agafonov` or `DoobSelection` and every
constant their types and proofs use, once each, and prints the axioms met together with the
number of declarations scanned and the number of referenced constants that are not available
in the environment. The expected output is the three standard axioms and zero missing constants.
-/

open Lean

partial def scanAxioms (env : Environment) (visited : IO.Ref NameSet) (axs : IO.Ref NameSet)
    (missing : IO.Ref Nat) (n : Name) : IO Unit := do
  if (← visited.get).contains n then return
  visited.modify (·.insert n)
  let some ci := env.find? n | missing.modify (· + 1)
  let visit (e : Expr) : IO Unit :=
    e.getUsedConstants.forM (scanAxioms env visited axs missing)
  match ci with
  | .axiomInfo _ => axs.modify (·.insert n)
  | .defnInfo v => do visit v.type; visit v.value
  | .thmInfo v => do visit v.type; visit v.value
  | .opaqueInfo v => do visit v.type; visit v.value
  | .quotInfo _ => pure ()
  | .ctorInfo v => visit v.type
  | .recInfo v => visit v.type
  | .inductInfo v => do visit v.type; v.ctors.forM (scanAxioms env visited axs missing)

#eval show CoreM Unit from do
  let env ← getEnv
  let visited ← IO.mkRef ({} : NameSet)
  let axs ← IO.mkRef ({} : NameSet)
  let missing ← IO.mkRef 0
  let mut scanned := 0
  for (name, _) in env.constants.map₁.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      let root := (env.header.moduleNames[idx.toNat]!).getRoot
      if root == `Agafonov || root == `DoobSelection then
        scanAxioms env visited axs missing name
        scanned := scanned + 1
    | none => pure ()
  IO.println s!"declarations scanned: {scanned}"
  IO.println s!"constants visited: {(← visited.get).size}"
  IO.println s!"missing constants: {← missing.get}"
  IO.println s!"axioms used: {(← axs.get).toList}"
