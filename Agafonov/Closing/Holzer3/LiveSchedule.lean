module
public import Agafonov.Holzer.UniformRefStream
public import Agafonov.Holzer.UniformIndexedArithmetic
@[expose] public section

/-!
# Indexed streams for live head schedules

Holzer (2002), Theorem 8. The position supplier need only agree with
actual prefixes within the configuration bound. A committed halted
flag prevents any subsequent instruction from changing the verdict.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- A schedule is correct through the finite configuration bound on
all legal prefixes, including the last configuration of a blocked run.
The positions of extinct computations need not agree with the schedule. -/
def LiveScheduleCorrect (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) : Prop :=
  ∀ (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length),
    t < q * (w.length + 2)^k →
    HolzerRun (HolzerUniformExecution M) w t c →
    ∀ j, p j w.length t = HolzerPositions c j

/-- Once the blocked flag is set, the control state and flag are latched. -/
def liveApplyMap (M : HolzerMachine Bool k q) (σ : RefState k q) :
    RefState k q :=
  if σ.1.2 = true then σ else applyMap M σ

/-- The finite map alphabet differs from the reference stream only at
the commit instruction. -/
def liveIdxMap (M : HolzerMachine Bool k q) (i : ℕ) :
    RefState k q → RefState k q :=
  if i = 4*k then liveApplyMap M else idxMap M i

/-- Numerical codes of the finite map alphabet. -/
def liveMapCode (M : HolzerMachine Bool k q) (i : ℕ) : ℕ :=
  (cwMapEncode (liftMap (liveIdxMap M i))).val

/-- Dispatch a schedule at the corresponding head slot; the commit
slot has position zero and therefore requires no input query. -/
def livePosAt (p : Fin k → ℕ → ℕ → ℕ) (n τ : ℕ) : ℕ :=
  ∑ j : Fin k, (if τ % (k+1) = j.val then 1 else 0) * p j n (τ / (k+1))

/-- The descriptor is valid even when a schedule supplies an arbitrary
out-of-range position after a block. Such positions read a marker. -/
theorem liveDescriptor_valid (M : HolzerMachine Bool k q) (n p j : ℕ) :
    (tagOf n p = 0 ∧ addrOf n p = 0 ∧
      liveMapCode M (4 * j + cat0Of n p) = liveMapCode M (4 * j + cat1Of n p) ∧
      liveMapCode M (4 * j + cat0Of n p) < refB k q ^ refB k q) ∨
    (tagOf n p = 1 ∧ addrOf n p < n ∧
      liveMapCode M (4 * j + cat0Of n p) < refB k q ^ refB k q ∧
      liveMapCode M (4 * j + cat1Of n p) < refB k q ^ refB k q) := by
  have hlt : ∀ i, liveMapCode M i < refB k q ^ refB k q :=
    fun i => (cwMapEncode (liftMap (liveIdxMap M i))).isLt
  by_cases hz : p = 0
  · left
    simp [tagOf, addrOf, cat0Of, cat1Of, zInd, hz, hlt]
  · by_cases hl : p < n+1
    · right
      refine ⟨?_, ?_, hlt _, hlt _⟩
      · simp [tagOf, zInd, lInd, hz, hl]
      · simp only [addrOf, tagOf, zInd, lInd, hz, hl, ite_true, ite_false]
        omega
    · left
      refine ⟨?_, ?_, ?_, hlt _⟩
      · simp [tagOf, zInd, lInd, hz, hl]
      · simp [addrOf, tagOf, zInd, lInd, hz, hl]
      · simp [cat0Of, cat1Of, zInd, lInd, hz, hl]

/-- One macro instruction reads all heads and commits one finite-control
transition, with a latched verdict for blocked runs. -/
def liveScheduleSpec (M : HolzerMachine Bool k q) (p : Fin k → ℕ → ℕ → ℕ) :
    CWStreamSpec where
  b := refB k q
  b_pos := Fintype.card_pos_iff.mpr ⟨((M.start, false), fun _ => 0)⟩
  start := refEquiv k q ((M.start, false), fun _ => 0)
  accepting := Finset.univ.filter (fun σ =>
    ((refEquiv k q).symm σ).1.2 = true ∧ ((refEquiv k q).symm σ).1.1 ∈ M.final)
  depth := fun n => (k+1) * (q * (n+2)^k)
  descriptor := fun n τ =>
    (tagOf n (livePosAt p n τ), addrOf n (livePosAt p n τ),
      liveMapCode M (4 * (τ % (k+1)) + cat0Of n (livePosAt p n τ)),
      liveMapCode M (4 * (τ % (k+1)) + cat1Of n (livePosAt p n τ)))
  descriptor_valid := fun n τ _ => liveDescriptor_valid M n
    (livePosAt p n τ) (τ % (k+1))

/-- Selecting a head from a fixed finite set preserves indexability. -/
theorem regComp_livePosAt (p : Fin k → ℕ → ℕ → ℕ)
    (hp : ∀ j, HolzerIndexedBinary (p j)) :
    RegComp 2 (fun y => livePosAt p (y 0) (y 1)) := by
  have hn : RegComp 2 (fun y => y 0) := RegComp.coord 2 0
  have ht : RegComp 2 (fun y => y 1 / (k+1)) :=
    RegComp.div (RegComp.coord 2 1) (RegComp.const 2 (k+1))
  have hj : RegComp 2 (fun y => y 1 % (k+1)) :=
    RegComp.mod (RegComp.coord 2 1) (RegComp.const 2 (k+1))
  have hs : ∀ j, RegComp 2 (fun y => p j (y 0) (y 1 / (k+1))) :=
    fun j => RegComp.comp2 (regComp_of_lindexed (hp j)) hn ht
  have hf : RegComp 2 (fun y => ∑ j : Fin k,
      (if y 1 % (k+1) = j.val then 1 else 0) * p j (y 0) (y 1 / (k+1))) :=
    RegComp.finsum (fun j => RegComp.mul
      (RegComp.indEq hj (RegComp.const 2 j.val)) (hs j))
  exact hf

/-- The map alphabet has fixed size, independently of input length. -/
theorem regComp_liveMapCode (M : HolzerMachine Bool k q) {r : ℕ}
    {g : (Fin r → ℕ) → ℕ} (hg : RegComp r g)
    (hb : ∀ a, g a < 4*k+4) :
    RegComp r (fun a => liveMapCode M (g a)) :=
  RegComp.table_of_lt hg (liveMapCode M) (4*k+4) hb

/-- Numerical descriptor map indices are bounded and indexable. -/
theorem regComp_liveDescIndex (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (hp : ∀ j, HolzerIndexedBinary (p j))
    {cat : ℕ → ℕ → ℕ}
    (hcat : ∀ {r : ℕ} {gn gp : (Fin r → ℕ) → ℕ}, RegComp r gn →
      RegComp r gp → RegComp r (fun a => cat (gn a) (gp a)))
    (hle : ∀ n p, cat n p ≤ 3) :
    RegComp 2 (fun y => liveMapCode M
      (4 * (y 1 % (k+1)) + cat (y 0) (livePosAt p (y 0) (y 1)))) := by
  have hj : RegComp 2 (fun y => y 1 % (k+1)) :=
    RegComp.mod (RegComp.coord 2 1) (RegComp.const 2 (k+1))
  refine regComp_liveMapCode M (RegComp.add (RegComp.mul (RegComp.const 2 4) hj)
    (hcat (RegComp.coord 2 0) (regComp_livePosAt p hp))) (fun a => ?_)
  have h₁ : a 1 % (k+1) < k+1 := Nat.mod_lt _ (by omega)
  have h₂ := hle (a 0) (livePosAt p (a 0) (a 1))
  omega

/-- Logspace-indexed schedule functions give every descriptor graph in
logspace, on the actual unary tuple language including malformed inputs. -/
theorem liveScheduleSpec_indexable (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (hp : ∀ j, HolzerIndexedBinary (p j)) :
    CWStreamIndexable (liveScheduleSpec M p) := by
  have hdepth : RegComp 1 (fun a => (k+1) * (q * (a 0 + 2)^k)) :=
    RegComp.mul (RegComp.const 1 (k+1)) (RegComp.mul (RegComp.const 1 q)
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) k))
  exact ⟨lindexed_of_regComp hdepth,
    lindexed_of_regComp (regComp_tagOf (RegComp.coord 2 0) (regComp_livePosAt p hp)),
    lindexed_of_regComp (regComp_addrOf (RegComp.coord 2 0) (regComp_livePosAt p hp)),
    lindexed_of_regComp (regComp_liveDescIndex M p hp regComp_cat0Of cat0Of_le),
    lindexed_of_regComp (regComp_liveDescIndex M p hp regComp_cat1Of cat1Of_le)⟩

end

end Agafonov.Closing.Holzer3
