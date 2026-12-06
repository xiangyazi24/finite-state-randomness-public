module
public import Agafonov.Closing.Holzer3.LiveScheduleCorrectness
@[expose] public section

/-!
# Separating the two possible outcomes of a live coordinate test

For Theorem 8 of Holzer (2002), the length-only producer can answer a
promise question. On a genuine prefix, distinguish equality with a candidate
coordinate from inequality. When no prefix exists the answer is arbitrary.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

variable {k q : ℕ}

/-- A witness is a real run of length a₁ on a word of length a₀, with
a₁ below the simulation cutoff. The flag specifies whether head j is at a₂. -/
def CoordinateWitness (M : HolzerMachine Bool k q) (j : Fin k) (b : Bool)
    (a : Fin 3 → ℕ) : Prop :=
  a 1 < q*(a 0+2)^k ∧ ∃ (w : List Bool), w.length = a 0 ∧
    ∃ c : HolzerConfig k q w.length, HolzerRun (HolzerUniformExecution M) w (a 1) c ∧
      decide (HolzerPositions c j = a 2) = b

/-- Agreement on genuine runs makes the two witness sets disjoint, including
at terminal configurations. Both may be empty at an unrealized time. -/
theorem coordinateWitness_disjoint (M : HolzerMachine Bool k q)
    (hp : HolzerP (HolzerUniformExecution M)) (j : Fin k) (a : Fin 3 → ℕ) :
    CoordinateWitness M j true a → ¬ CoordinateWitness M j false a := by
  rintro ⟨_, w, hw, c, hc, he⟩ ⟨_, v, hv, d, hd, hn⟩
  have hpos := congrFun (hp w v (hw.trans hv.symm) _ c d hc hd) j
  rw [← hpos, he] at hn
  contradiction

/-- A total numerical test separates the two witness sets. Nonzero accepts;
its value on tuples outside both sets is unrestricted. -/
def SeparatesCoordinates (M : HolzerMachine Bool k q) (j : Fin k)
    (test : (Fin 3 → ℕ) → ℕ) : Prop :=
  (∀ a, CoordinateWitness M j true a → test a ≠ 0) ∧
  (∀ a, CoordinateWitness M j false a → test a = 0)

private theorem coordinateSearch_spec (M : HolzerMachine Bool k q) (j : Fin k)
    (test : (Fin 3 → ℕ) → ℕ) (hs : SeparatesCoordinates M j test)
    (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length)
    (ht : t < q*(w.length+2)^k) (hc : HolzerRun (HolzerUniformExecution M) w t c) :
    holzerIndexSearch (fun a : Fin 2 → ℕ => a 0+1) test ![w.length,t] = HolzerPositions c j := by
  classical
  let a : Fin 2 → ℕ := ![w.length,t]
  let z := HolzerPositions c j
  have htest (r : ℕ) : test (Fin.snoc a r) ≠ 0 ↔ z = r := by
    have h₀ : (Fin.snoc a r : Fin 3 → ℕ) 0 = w.length := by
      change Fin.snoc (α := fun _ => ℕ) a r (0 : Fin 2).castSucc = a 0
      rw [Fin.snoc_castSucc]
    have h₁ : (Fin.snoc a r : Fin 3 → ℕ) 1 = t := by
      change Fin.snoc (α := fun _ => ℕ) a r (1 : Fin 2).castSucc = a 1
      rw [Fin.snoc_castSucc]
    have h₂ : (Fin.snoc a r : Fin 3 → ℕ) 2 = r := by
      change Fin.snoc (α := fun _ => ℕ) a r (Fin.last 2) = r
      rw [Fin.snoc_last]
    by_cases he : z = r
    · have hw : CoordinateWitness M j true (Fin.snoc a r) := by
        rw [CoordinateWitness, h₀, h₁, h₂]
        exact ⟨ht, w, rfl, c, hc, decide_eq_true he⟩
      exact ⟨fun _ => he, fun _ => hs.1 _ hw⟩
    · have hw : CoordinateWitness M j false (Fin.snoc a r) := by
        rw [CoordinateWitness, h₀, h₁, h₂]
        exact ⟨ht, w, rfl, c, hc, decide_eq_false he⟩
      exact ⟨fun h => (h (hs.2 _ hw)).elim, fun h => (he h).elim⟩
  change holzerIndexSearch (fun y : Fin 2 → ℕ => y 0+1) test a = z
  unfold holzerIndexSearch
  split
  · rename_i hw
    exact ((htest _).mp (Nat.find_spec hw).2).symm
  · rename_i hn
    have hz : z ≤ a 0+1 := by
      have hlt := (c.pos j).isLt
      change (c.pos j).val ≤ w.length+1
      omega
    exact (hn ⟨z, hz, (htest z).mpr rfl⟩).elim

/-- An indexed separator for each head yields an indexed schedule by bounded
search. Conversely, an indexed schedule separates every live equality test. -/
theorem indexedSchedule_iff_coordinateSeparation (M : HolzerMachine Bool k q) :
    (∃ p, LiveScheduleCorrect M p ∧ ∀ j, HolzerIndexedBinary (p j)) ↔
      ∀ j, ∃ test, LIndexed 3 test ∧ SeparatesCoordinates M j test := by
  constructor
  · rintro ⟨p, hp, hi⟩ j
    let test (a : Fin 3 → ℕ) := if p j (a 0) (a 1) = a 2 then 1 else 0
    have hcoord : RegComp 3 (fun a => p j (a 0) (a 1)) :=
      RegComp.comp2 (regComp_of_lindexed (hi j)) (RegComp.coord 3 0) (RegComp.coord 3 1)
    refine ⟨test, lindexed_of_regComp (RegComp.indEq hcoord (RegComp.coord 3 2)), ?_, ?_⟩
    · rintro a ⟨ht, w, hw, c, hc, he⟩
      have hpos := hp w (a 1) c (by simpa only [hw] using ht) hc j
      have hh : p j (a 0) (a 1) = HolzerPositions c j :=
        (congrArg (fun n => p j n (a 1)) hw).symm.trans hpos
      simp [test, hh, of_decide_eq_true he]
    · rintro a ⟨ht, w, hw, c, hc, he⟩
      have hpos := hp w (a 1) c (by simpa only [hw] using ht) hc j
      have hh : p j (a 0) (a 1) = HolzerPositions c j :=
        (congrArg (fun n => p j n (a 1)) hw).symm.trans hpos
      simp [test, hh, of_decide_eq_false he]
  · intro h
    choose test hi hs using h
    let bound (a : Fin 2 → ℕ) := a 0+1
    let p (j : Fin k) (n t : ℕ) := holzerIndexSearch bound (test j) ![n,t]
    refine ⟨p, fun w t c ht hc j => coordinateSearch_spec M j (test j) (hs j) w t c ht hc, ?_⟩
    intro j
    have hsearch := RegComp.search ((RegComp.coord 2 0).add (RegComp.const 2 1))
      (regComp_of_lindexed (hi j))
    exact lindexed_of_regComp (RegComp.comp2 hsearch (RegComp.coord 2 0) (RegComp.coord 2 1))

/-- Logspace separators for the live coordinate promises suffice for the
L-uniform upper bound, with no liveness decision on times after extinction. -/
theorem coordinateSeparation_uniformNC (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hs : ∀ j, ∃ test, LIndexed 3 test ∧ SeparatesCoordinates M j test) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  obtain ⟨p, hp, hi⟩ := (indexedSchedule_iff_coordinateSeparation M).mpr hs
  exact liveSchedule_uniformNC M hd p hp hi

end Agafonov.Closing.Holzer3
