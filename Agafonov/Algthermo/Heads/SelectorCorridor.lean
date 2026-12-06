module
public import Agafonov.Algthermo.SelectorCycles
@[expose] public section

/-!
# Two-head selector runs inside a fresh corridor

In *Selection-based multi-head Kamae–Weiss* (§3.14.7–9), the
trailer stays in a short interval of the quiet zone of a stage.
A prescribed entrance state and a local copy rule define a
finite experiment from the corridor and the fresh leader stream.
The locality and matching statements use the full horizon.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead

/-- Control, relative trailer address and words already written
by a prescribed stage. The selected word is stored in rank order. -/
structure CorridorTrace (Q : Type) where
  /-- Current selector state. -/
  state : Q
  /-- Trailer position relative to the left endpoint. -/
  tail : ℕ
  /-- Entire word produced since the stage began. -/
  leader : List (Fin 2)
  /-- Selected letters produced since the stage began. -/
  selected : List (Fin 2)

/-- The stage writes a fresh letter unless an accepted position has
a scheduled source rank already produced inside the stage. -/
def corridorLetter {Q : Type} (R : SelectionRule 2 1 Q)
    (source : ℕ → Option ℕ) (fresh : Fin 2) (s : CorridorTrace Q) : Fin 2 :=
  if R.accepts s.state then
    match source s.selected.length with
    | none => fresh
    | some i => s.selected[i]?.getD fresh
  else fresh

/-- A single pre-read update of the prescribed stage. -/
def corridorStep {Q : Type} (R : SelectionRule 2 1 Q)
    (side : ℕ → Fin 2) (source : ℕ → Option ℕ) (fresh : Fin 2)
    (s : CorridorTrace Q) : CorridorTrace Q :=
  let a := corridorLetter R source fresh s
  let d := R.step s.state (fun _ => side s.tail,a)
  ⟨d.1,s.tail+(d.2 0).toNat,s.leader++[a],
    if R.accepts s.state then s.selected++[a] else s.selected⟩

/-- The stage recursion uses one fresh leader root at every step, with
irrelevant fresh roots ignored at copied positions. -/
def corridorRun {Q : Type} (R : SelectionRule 2 1 Q)
    (q : Q) (side fresh : ℕ → Fin 2) (source : ℕ → Option ℕ) : ℕ → CorridorTrace Q
  | 0 => ⟨q,0,[],[]⟩
  | n+1 => corridorStep R side source (fresh n) (corridorRun R q side fresh source n)

/-- The relative trailer address and written leader word are bounded
by the number of elapsed stage steps. -/
theorem corridorRun_bounds {Q : Type} (R : SelectionRule 2 1 Q)
    (q : Q) (side fresh : ℕ → Fin 2) (source : ℕ → Option ℕ) (n : ℕ) :
    (corridorRun R q side fresh source n).tail ≤ n ∧
      (corridorRun R q side fresh source n).leader.length = n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,rfl⟩
  | succ n ih =>
    rw [corridorRun]
    constructor
    · exact (Nat.add_le_add ih.1 (Bool.toNat_le _))
    · simp [corridorStep,ih.2]

/-- A prescribed stage of length `N` uses only corridor positions and
fresh leader roots strictly before `N`. The earlier physical tape can
enter through a fixed entrance interface. -/
theorem corridorRun_locality {Q : Type} (R : SelectionRule 2 1 Q) (q : Q)
    (side side' fresh fresh' : ℕ → Fin 2) (source : ℕ → Option ℕ) (N : ℕ)
    (hside : ∀ i < N, side i = side' i) (hfresh : ∀ i < N, fresh i = fresh' i) :
    corridorRun R q side fresh source N = corridorRun R q side' fresh' source N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have he := ih (fun i hi => hside i (hi.trans (Nat.lt_succ_self N)))
      (fun i hi => hfresh i (hi.trans (Nat.lt_succ_self N)))
    rw [corridorRun,corridorRun,← he,hfresh N (Nat.lt_succ_self N)]
    let z := corridorRun R q side fresh source N
    have ht : z.tail < N+1 :=
      ((corridorRun_bounds R q side fresh source N).1).trans_lt (Nat.lt_succ_self N)
    change corridorStep R side source (fresh' N) z =
      corridorStep R side' source (fresh' N) z
    unfold corridorStep
    rw [hside z.tail ht]

/-- With the given entrance configuration and matching letters,
the physical execution agrees with the prescribed corridor run at
every cutoff in its horizon. -/
theorem corridorRun_matches {Q : Type} (R : SelectionRule 2 1 Q)
    (x : ℕ → Fin 2) (q : Q) (start left N : ℕ)
    (side fresh : ℕ → Fin 2) (source : ℕ → Option ℕ)
    (hentrance : (R.run x start).1 = q ∧ (R.run x start).2 0 = left)
    (hside : ∀ i < N, x (left+i) = side i)
    (hleader : ∀ i < N, x (start+i) =
      corridorLetter R source (fresh i) (corridorRun R q side fresh source i)) :
    ∀ n ≤ N, let z := corridorRun R q side fresh source n
      (R.run x (start+n)).1 = z.state ∧ (R.run x (start+n)).2 0 = left+z.tail := by
  intro n hn
  induction n with
  | zero => simpa only [Nat.add_zero,corridorRun] using hentrance
  | succ n ih =>
    let z := corridorRun R q side fresh source n
    obtain ⟨hs,hp⟩ := ih (Nat.le_of_succ_le hn)
    change (R.run x (start+n)).1 = z.state at hs
    change (R.run x (start+n)).2 0 = left+z.tail at hp
    have ht : z.tail < N := (corridorRun_bounds R q side fresh source n).1.trans_lt
      (Nat.lt_of_succ_le hn)
    have hview : (fun i : Fin 1 => x ((R.run x (start+n)).2 i)) = fun _ : Fin 1 => side z.tail := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1),hp,hside z.tail ht]
    rw [show start+(n+1) = (start+n)+1 by omega, SelectionRule.run, corridorRun]
    dsimp only
    rw [hs,hview,hleader n (Nat.lt_of_succ_le hn)]
    change _ ∧
      (R.run x (start+n)).2 0 +
        ((R.step z.state (fun _ => side z.tail,corridorLetter R source (fresh n) z)).2 0).toNat =
          left+_
    rw [hp]
    exact ⟨rfl,Nat.add_assoc _ _ _⟩

/-- A gate with two positive linear gaps accommodates the entire
stage corridor between the previous stage and the new leader. -/
theorem corridor_inside_quiet_zone (old start left len margin : ℕ)
    (hold : old < margin) (hl : margin ≤ left)
    (hr : left+margin ≤ start) (hlen : len < margin) :
    old < left ∧ left+len+1 ≤ start ∧
      ∀ k ≤ len, old < left+k ∧ left+k < start := by
  refine ⟨by omega,by omega,?_⟩
  intro k hk
  omega

end Agafonov.Algthermo.Heads
