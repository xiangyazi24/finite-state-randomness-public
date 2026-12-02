import Agafonov.Holzer.UnaryAlgOrbLk
import Agafonov.Holzer.UnaryAlgStage
import Agafonov.Holzer.UnaryAlgOrbitPure

/-!
# The assignment list of one orbit iteration (Theorem 17, orbit)

One iteration of the orbit loop accumulates the positive and negative displacement of every
head, advances the state register and clears the running flag once the orbit has returned to its
start.  The updates form one parallel assignment; this module gives the list and proves the
side conditions of the assignment stage.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- Running flag: `1` while the orbit has not yet returned to its start. -/
abbrev rPz (n : ℕ) : Fin (Rn n) := rg n 59
/-- The saved start state of the orbit. -/
abbrev rOS (n : ℕ) : Fin (Rn n) := rg n 60
/-- The iteration counter. -/
abbrev rCt (n : ℕ) : Fin (Rn n) := rg n 61

/-- The accumulation of the positive displacement of head `h`. -/
def dpE (n h : ℕ) : Fin (Rn n) × Ex (Rn n) :=
  (rDp n h, .add (.reg (rDp n h)) (.mul (.reg (rPz n)) (.div (.reg (rMv n h)) (.const 2))))

/-- The accumulation of the negative displacement of head `h`. -/
def dnE (n h : ℕ) : Fin (Rn n) × Ex (Rn n) :=
  (rDn n h, .add (.reg (rDn n h)) (.mul (.reg (rPz n)) (.sub (.const 1) (.reg (rMv n h)))))

/-- The new state. -/
def sE (n : ℕ) : Fin (Rn n) × Ex (Rn n) := (rS n, .reg (rDst n))

/-- The flag stays set until the new state is the start state. -/
def zE (n : ℕ) : Fin (Rn n) × Ex (Rn n) :=
  (rPz n, .mul (.reg (rPz n))
    (.sub (.const 1) (.sub (.const 1) (Ex.neq (.reg (rDst n)) (.reg (rOS n))))))

/-- One orbit iteration as a parallel assignment. -/
def orbLst (n : ℕ) : List (Fin (Rn n) × Ex (Rn n)) :=
  (List.range (n + 1)).flatMap (fun h => [dpE n h, dnE n h]) ++ [sE n, zE n]

theorem orbLst_mem {p : Fin (Rn n) × Ex (Rn n)} :
    p ∈ orbLst n ↔ (∃ h, h < n + 1 ∧ (p = dpE n h ∨ p = dnE n h)) ∨ p = sE n ∨ p = zE n := by
  simp only [orbLst, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false]

theorem asgInd_append {R : ℕ} {l1 l2 : List (Fin R × Ex R)} (h1 : AsgInd l1) (h2 : AsgInd l2)
    (hx : ∀ p ∈ l1, ∀ q ∈ l2, q.1 ≠ p.1 ∧ p.1 ∉ q.2.regs) : AsgInd (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons x l ih =>
    obtain ⟨d, e⟩ := x
    obtain ⟨ha, hb, hc⟩ := h1
    simp only [List.cons_append, AsgInd, List.mem_append]
    refine ⟨?_, ?_, ih hc (fun p hp q hq => hx p (List.mem_cons_of_mem _ hp) q hq)⟩
    · rintro q (hq | hq)
      · exact ha q hq
      · exact (hx (d, e) (by simp) q hq).1
    · rintro q (hq | hq)
      · exact hb q hq
      · exact (hx (d, e) (by simp) q hq).2

theorem asgInd_flatMap {R : ℕ} {ι : Type} {l : List ι} {f : ι → List (Fin R × Ex R)}
    (h1 : ∀ x ∈ l, AsgInd (f x))
    (hx : l.Pairwise (fun x y => ∀ p ∈ f x, ∀ q ∈ f y, q.1 ≠ p.1 ∧ p.1 ∉ q.2.regs)) :
    AsgInd (l.flatMap f) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.flatMap_cons]
    rw [List.pairwise_cons] at hx
    refine asgInd_append (h1 x (by simp)) (ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) hx.2) ?_
    intro p hp q hq
    obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.1 hq
    exact hx.1 y hy p hp q hqy

theorem rg_eq_iff {i j : ℕ} (hi : i < 80 + 8 * (n + 1)) (hj : j < 80 + 8 * (n + 1)) :
    rg n i = rg n j ↔ i = j :=
  ⟨fun h => rg_inj hi hj h, fun h => h ▸ rfl⟩

theorem orbLst_ind : AsgInd (orbLst n) := by
  unfold orbLst
  refine asgInd_append (asgInd_flatMap (fun h hh => ?_) ?_) ?_ ?_
  · rw [List.mem_range] at hh
    simp (disch := omega) only [AsgInd, dpE, dnE, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq, Ex.regs, List.mem_append, rg_eq_iff, ne_eq, not_or, not_false_eq_true, and_true, true_and, false_or, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, forall_const]
    omega
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range (fun x hx y hy hxy => ?_)
    rw [List.mem_range] at hx hy
    intro p hp q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp (disch := omega) only [dpE, dnE, Ex.regs, List.mem_cons, List.mem_append,
        rg_eq_iff, ne_eq, not_or, not_false_eq_true, and_true, true_and, false_or, List.not_mem_nil, or_false] <;> omega
  · simp (disch := omega) only [AsgInd, sE, zE, Ex.neq, Ex.regs, List.mem_cons,
      List.mem_nil_iff, or_false, forall_eq, List.mem_append, rg_eq_iff, ne_eq, not_or, not_false_eq_true, and_true, true_and, false_or,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, forall_const, true_and]
    omega
  · intro p hp q hq
    obtain ⟨h, hh, hp⟩ := List.mem_flatMap.1 hp
    rw [List.mem_range] at hh
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp (disch := omega) only [dpE, dnE, sE, zE, Ex.neq, Ex.regs, List.mem_cons,
        List.mem_append, rg_eq_iff, ne_eq, not_or, not_false_eq_true, and_true, true_and, false_or, List.not_mem_nil, or_false] <;> omega

end Agafonov.Holzer.Alg
