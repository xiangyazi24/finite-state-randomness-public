module
public import Agafonov.Holzer.UnaryRMRegLib
public import Mathlib.Computability.PartrecBasis
@[expose] public section

/-!
# Register evaluation with private work banks

The source instruction sequences for the two-counter construction in
Proposition 7.4 of the half-barrier paper preserve their callers'
registers and restore every private work register.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Holzer

noncomputable section

/-- A finite register run that is valid for all sufficiently large
capacities. The capacity does not enter the instruction code. -/
def RunsLarge {r : ℕ} (c : RMCmd r 0) (x y : Fin r → ℕ) : Prop :=
  ∃ W₀, ∀ W ≥ W₀, registerRun 1 W 0 c x y

/-- The thresholds for sequential commands can be combined by a maximum. -/
theorem RunsLarge.seq {r : ℕ} {c d : RMCmd r 0} {x y z : Fin r → ℕ}
    (h : RunsLarge c x y) (h' : RunsLarge d y z) : RunsLarge (.seq c d) x z := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨K, hK⟩ := h'
  exact ⟨max N K, fun W hW =>
    registerRun.seq (hN W ((le_max_left _ _).trans hW)) (hK W ((le_max_right _ _).trans hW))⟩

/-- A counted trajectory of a while loop is valid at a common finite capacity. -/
theorem RunsLarge.countedLoop {r : ℕ} {c : RMCmd r 0} {i : Fin r}
    (n : ℕ) (s : ℕ → Fin r → ℕ)
    (hzero : s n i = 0) (hpos : ∀ j < n, 0 < s j i)
    (hstep : ∀ j < n, RunsLarge c (s j) (s (j+1))) :
    RunsLarge (.whileNZ i c) (s 0) (s n) := by
  have hloop : ∀ m j, j+m = n → RunsLarge (.whileNZ i c) (s j) (s n) := by
    intro m
    induction m with
    | zero =>
        intro j hj
        have he : j = n := by omega
        subst j
        exact ⟨0, fun _ _ => registerRun.while_done hzero⟩
    | succ m ih =>
        intro j hj
        have hj' : j < n := by omega
        obtain ⟨N, hN⟩ := hstep j hj'
        obtain ⟨K, hK⟩ := ih (j+1) (by omega)
        exact ⟨max N K, fun W hW => registerRun.while_step (hpos j hj')
          (hN W ((le_max_left _ _).trans hW)) (hK W ((le_max_right _ _).trans hW))⟩
  exact hloop n 0 (by omega)

/-- Exact evaluation into a distinct register. Scratch starts zero
and ends zero because the output vector differs at just the destination. -/
def RegisterEvaluates {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∃ k : ℕ, ∀ (R : ℕ) (arg : Fin n → Fin R) (dst : Fin R) (work : Fin k ↪ Fin R),
    (∀ i, arg i ≠ dst) → (∀ i j, arg i ≠ work j) → (∀ j, dst ≠ work j) →
    ∃ c : RMCmd R 0, ∀ s : Fin R → ℕ, (∀ j, s (work j) = 0) →
      RunsLarge c s (Function.update s dst (f (List.Vector.ofFn (s ∘ arg))))

/-- Constants compile to bounded sequences of unit increments after clearing the output. -/
theorem registerEvaluates_const (n c : ℕ) : RegisterEvaluates (fun _ : List.Vector ℕ n => c) := by
  refine ⟨0, fun R _ dst _ _ _ _ => ⟨setC dst c, fun s _ => ⟨c, fun _ h => ?_⟩⟩⟩
  exact setC_run dst c s h

/-- Projection compiles to a register copy. -/
theorem registerEvaluates_get {n : ℕ} (i : Fin n) : RegisterEvaluates (fun v => v.get i) := by
  refine ⟨1, fun R arg dst work h₀ h₁ h₂ => ⟨copyRegister (arg i) dst (work 0), fun s hs => ?_⟩⟩
  refine ⟨s (arg i), fun W hW => ?_⟩
  simpa only [List.Vector.get_ofFn, Function.comp_apply] using
    (copyR_run (B := 1) (W := W) (M := 0) (S := 0)
      (arg i) dst (work 0) s (h₀ i) (h₁ i 0) (h₂ 0) (hs 0) hW)

/-- Successor uses a copy and one unit update of the destination. -/
theorem registerEvaluates_succ : RegisterEvaluates (fun v : List.Vector ℕ 1 => v.head+1) := by
  refine ⟨1, fun R arg dst work h₀ h₁ h₂ => ⟨.seq (copyRegister (arg 0) dst (work 0)) (.inc dst),
    fun s hs => ?_⟩⟩
  refine ⟨s (arg 0)+1, fun W hW => ?_⟩
  have hcopy := copyR_run (B := 1) (W := W) (M := 0) (S := 0)
    (arg 0) dst (work 0) s (h₀ 0) (h₁ 0 0) (h₂ 0) (hs 0) ((Nat.le_succ _).trans hW)
  have hinc : (Function.update s dst (s (arg 0))) dst < W := by
    rw [Function.update_self]
    omega
  simpa [List.Vector.head_ofFn, Function.update_idem] using registerRun.seq hcopy (registerRun.inc hinc)

end

end Agafonov.Algthermo.StorageGibbs
