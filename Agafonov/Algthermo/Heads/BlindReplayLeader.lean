module
public import Mathlib.Order.Monotone.Basic
@[expose] public section

/-!
# Target-prefix replay before releasing a source sign

The restricted blind separator (§2.4) fixes the behavioral
entrance, outside source letters and target noise for a short
source block. Its target prefix up to one guarded center uses
only source signs belonging to strictly earlier writes.
-/

namespace Agafonov.Algthermo.Heads

/-- A target writer with a prescribed candidate source at each
physical step, a pre-read permit and a separate fresh letter. -/
def blindReplayLeader (sourceAt : ℕ → Option ℕ) (permit : List (Fin 2) → ℕ → Bool)
    (fresh source : ℕ → Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n+1 =>
      let u := blindReplayLeader sourceAt permit fresh source n
      let b := if permit u n then (sourceAt n).elim (fresh n) source else fresh n
      u++[b]

/-- Two finite target replays agree when every requested
source and its pre-read permit agree up to the given cutoff. -/
theorem blindReplayLeader_prefix_congr (sourceAt : ℕ → Option ℕ)
    (P Q : List (Fin 2) → ℕ → Bool) (fresh x y : ℕ → Fin 2) (N : ℕ)
    (h : ∀ n < N, ∀ i, sourceAt n = some i → x i = y i ∧ ∀ u, P u n = Q u n) :
    blindReplayLeader sourceAt P fresh x N = blindReplayLeader sourceAt Q fresh y N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      have he := ih (fun n hn i hi => h n (Nat.lt_succ_of_lt hn) i hi)
      rw [blindReplayLeader,blindReplayLeader,he]
      let u := blindReplayLeader sourceAt Q fresh y N
      change u++[if P u N then (sourceAt N).elim (fresh N) x else fresh N] =
        u++[if Q u N then (sourceAt N).elim (fresh N) y else fresh N]
      cases ha : sourceAt N with
      | none => simp only [Option.elim_none,ite_self]
      | some i =>
        obtain ⟨hi,hp⟩ := h N (Nat.lt_succ_self N) i ha
        simp only [Option.elim_some,hi,hp u]

/-- Two finite target replays with a common permit agree until
a step that could copy a source coordinate on which they disagree. -/
theorem blindReplayLeader_prefix_eq (sourceAt : ℕ → Option ℕ)
    (permit : List (Fin 2) → ℕ → Bool) (fresh x y : ℕ → Fin 2) (N : ℕ)
    (h : ∀ n < N, ∀ i, sourceAt n = some i → x i = y i) :
    blindReplayLeader sourceAt permit fresh x N = blindReplayLeader sourceAt permit fresh y N :=
  blindReplayLeader_prefix_congr sourceAt permit permit fresh x y N (fun n hn i hi => ⟨h n hn i hi,fun _ => rfl⟩)

/-- When candidate writes are ordered by source rank, filling
the unread source suffix arbitrarily changes no target letter
strictly before the specified guarded write. -/
theorem blindReplayLeader_before_ordered_write (sourceAt : ℕ → Option ℕ)
    (permit : List (Fin 2) → ℕ → Bool) (fresh x y : ℕ → Fin 2)
    (time : ℕ → ℕ) (htime : StrictMono time)
    (hsource : ∀ n i, sourceAt n = some i → n = time i)
    (r : ℕ) (h : ∀ i < r, x i = y i) :
    blindReplayLeader sourceAt permit fresh x (time r) =
      blindReplayLeader sourceAt permit fresh y (time r) := by
  apply blindReplayLeader_prefix_eq
  intro n hn i hi
  rw [hsource n i hi] at hn
  exact h i (htime.lt_iff_lt.mp hn)

end Agafonov.Algthermo.Heads
