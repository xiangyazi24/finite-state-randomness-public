module
public import Agafonov.Algthermo.StorageRun
@[expose] public section

/-! A finite control trace can restart at an observed cut on the unread suffix. -/

namespace Agafonov.Algthermo.Storage

theorem Control.trace_restart {C : Type}
    (M : Control C) (w : Word) (s r : ℕ) (c : C)
    (hs : M.trace w s = some (c, r)) :
    ∀ t : ℕ,
      M.trace w (s + t) =
        (({M with initial := c} : Control C).trace (w.drop r) t).map
          (fun z => (z.1, r + z.2)) := by
  let M' : Control C := {M with initial := c}
  change ∀ t, M.trace w (s + t) =
    (M'.trace (w.drop r) t).map (fun z => (z.1, r + z.2))
  intro t
  induction t with
  | zero => simpa [Control.trace, M'] using hs
  | succ t ih =>
    rw [Nat.add_succ, Control.trace, Control.trace, ih]
    cases htrace : M'.trace (w.drop r) t with
    | none => rfl
    | some p =>
      obtain ⟨d, q⟩ := p
      cases hs : M.silent d
      · cases hr : w[r+q]? with
        | none => simp [M', hs, hr]
        | some a =>
          cases ha : M.advance d (some a) <;>
            simp [M', hs, hr, ha, Nat.add_assoc]
      · cases ha : M.advance d none <;> simp [M', hs, ha]

end Agafonov.Algthermo.Storage
