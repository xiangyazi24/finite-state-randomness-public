module
public import Agafonov.Algthermo.Heads.SelectorCorridor
@[expose] public section

/-!
# One-input replay with a fixed finite corridor

For the noncontact bound in *Selection-based multi-head
Kamae–Weiss* (§3.14.14), fix a prescribed corridor word.
The selector state and relative trailer address form a finite
one-input replay state up to the given horizon.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- The finite state carries the original selector state and
the trailer address, clamped at the replay horizon. -/
def corridorFiniteSelector {Q : Type} (R : SelectionRule 2 1 Q) (q : Q)
    (side : ℕ → Fin 2) (H : ℕ) : Selector (Fin 2) (Q × Fin (H+1)) where
  start := (q,0)
  keep v := R.accepts v.1
  step v a :=
    let d := R.step v.1 (fun _ => side v.2.val,a)
    (d.1,⟨min H (v.2.val+(d.2 0).toNat),Nat.lt_succ_of_le (min_le_left _ _)⟩)

/-- The fixed-corridor finite replay reads the actual leader word
and returns its selected word and both exit-state fields. -/
theorem corridorFiniteSelector_matches {Q : Type} (R : SelectionRule 2 1 Q) (q : Q)
    (side fresh : ℕ → Fin 2) (source : ℕ → Option ℕ) (H : ℕ) :
    let S := corridorFiniteSelector R q side H
    ∀ n ≤ H, let trace := corridorRun R q side fresh source n
      (S.run S.start trace.leader).1 = trace.state ∧
      (S.run S.start trace.leader).2.val = trace.tail ∧
      S.select S.start trace.leader = trace.selected := by
  intro S n hn
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    let v := corridorRun R q side fresh source n
    let a := corridorLetter R source (fresh n) v
    let d := R.step v.state (fun _ => side v.tail,a)
    have hnd : v.tail+(d.2 0).toNat ≤ H :=
      (Nat.add_le_add (corridorRun_bounds R q side fresh source n).1 (Bool.toNat_le _)).trans hn
    have ⟨h₁,h₂,hsel⟩ := ih (Nat.le_of_succ_le hn)
    change (S.run S.start v.leader).1 = v.state at h₁
    change (S.run S.start v.leader).2.val = v.tail at h₂
    change S.select S.start v.leader = v.selected at hsel
    change (S.run S.start (v.leader++[a])).1 = d.1 ∧
      (S.run S.start (v.leader++[a])).2.val = v.tail+(d.2 0).toNat ∧
      S.select S.start (v.leader++[a]) =
        if R.accepts v.state then v.selected++[a] else v.selected
    rw [Selector.select_append,Selector.run_append,hsel]
    have he : S.keep (S.run S.start v.leader) = R.accepts v.state := h₁ ▸ rfl
    have hstep₁ : (S.step (S.run S.start v.leader) a).1 = d.1 := by
      change (R.step (S.run S.start v.leader).1 (fun _ => side (S.run S.start v.leader).2.val,a)).1 = _
      rw [h₁,h₂]
    have hstep₂ : (S.step (S.run S.start v.leader) a).2.val = v.tail+(d.2 0).toNat := by
      change min H ((S.run S.start v.leader).2.val+
        ((R.step (S.run S.start v.leader).1 (fun _ => side (S.run S.start v.leader).2.val,a)).2 0).toNat) = _
      rw [h₁,h₂,show (R.step v.state (fun _ => side v.tail,a)) = d from rfl,min_eq_right hnd]
    refine ⟨hstep₁,hstep₂,?_⟩
    cases h : R.accepts v.state <;> simp [Selector.select,he,h]

/-- A fixed binary corridor of horizon H has a polynomial number
of replay states, counting each possible trailer address. -/
theorem corridorFiniteSelector_card (q H : ℕ) :
    Fintype.card (Fin q × Fin (H+1)) = q*(H+1) := by
  simp

end Agafonov.Algthermo.Heads
