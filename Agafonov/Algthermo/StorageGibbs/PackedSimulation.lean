module
public import Agafonov.Algthermo.StorageGibbs.CounterDivision
public import Agafonov.Algthermo.StorageGibbs.RegisterCommands
@[expose] public section

/-!
# Virtual register instructions in physical counter traces

The virtual instructions of Proposition 7.4 of the half-barrier paper
are simulated by finite rank-preserving blocks of counter transitions.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

variable {r : ℕ} {Q : Type} [Fintype Q]
variable (first : Bit) (entry : Q) (P : Q → RegisterInstruction r Q)

local notation "M" => CounterMachine.control (CounterGambler.toCounterMachine (packedGambler first entry P))
local notation "cfg" => packedConfiguration first entry P

/-- At a virtual instruction boundary, the first counter holds the
encoded register vector and the scratch counter is zero. -/
def packedBoundary (q : Q) (v : Fin r → ℕ) :=
  cfg (.instruction q) ((twoCounterLayout r).enc v) 0

local notation "boundary" => packedBoundary first entry P

/-- A virtual increment completes by multiplying by its register's
prime. Its first silent sweep has length at least the old encoding. -/
theorem packedIncrement_trace {q next : Q} {i : Fin r} (hP : P q = .increment i next)
    (v : Fin r → ℕ) (w : Word) (t n : ℕ)
    (ht : Control.trace M w t = some (boundary q v,n)) :
    (∃ k, Control.trace M w (t+k) = some (boundary next (Function.update v i (v i+1)),n)) ∧
    (∃ k c d, (twoCounterLayout r).enc v ≤ k ∧ Control.trace M w (t+1) = some (c,n) ∧
      Control.trace M w (t+1+k) = some (d,n)) := by
  let A := (twoCounterLayout r).enc v
  have h₁ : Control.trace M w (t+1) = some (cfg (.multiply i next) A 0,n) := by
    simpa [actionNop] using
      packedTrace_silent first entry P ht (act := actionNop (.multiply i next)) (by simp [packedAction,hP])
  have h₂ := multiplyPacked_trace first entry P i next w (t+1) n A 0 h₁
  have h₃ := transferPacked_trace first entry P none next w (t+1+A+1) n 0
    (0+(twoCounterLayout r).p i*A) h₂
  refine ⟨⟨1+A+1+(twoCounterLayout r).p i*A+1,?_⟩,
    ⟨A+1,cfg (.multiply i next) A 0,cfg (.transfer none next) 0 (0+(twoCounterLayout r).p i*A),
      Nat.le_succ _,h₁,?_⟩⟩
  · simpa [A, multiplier, packedBoundary, (twoCounterLayout r).enc_inc i v,
      Nat.add_assoc] using h₃
  · simpa [Nat.add_assoc] using h₂

private theorem packedDecrement_result {q zero pos : Q} {i : Fin r}
    (hP : P q = .decrement i zero pos) (v : Fin r → ℕ) (w : Word) (t n : ℕ)
    (ht : Control.trace M w t = some (boundary q v,n)) :
    ∃ k, Control.trace M w (t+k) = some (boundary ((P q).execute v).1 ((P q).execute v).2,n) := by
  let A := (twoCounterLayout r).enc v
  let p := (twoCounterLayout r).p i
  have hp : 0 < p := ((twoCounterLayout r).hp i).pos
  let z := remLabel i (⟨0,hp⟩ : Fin p)
  have h₁ : Control.trace M w (t+1) = some (cfg (.divide i z zero pos) A 0,n) := by
    simpa [actionNop] using packedTrace_silent first entry P ht
      (act := actionNop (.divide i z zero pos)) (by simp [packedAction,remLabel,z,hP])
  let R := remLabel i (⟨A%p,Nat.mod_lt A hp⟩ : Fin p)
  have h₂ : Control.trace M w (t+1+A) = some (cfg (.divide i R zero pos) 0 (A/p),n) :=
    dividePacked_trace first entry P i zero pos w (t+1) n A h₁
  by_cases hr : A%p = 0
  · have hv : 0 < v i := ((twoCounterLayout r).enc_mod_zero_iff i v).mp hr
    have h₃ : Control.trace M w (t+1+A+1) = some (cfg (.transfer none pos) 0 (A/p),n) := by
      simpa only [actionNop, Int.add_zero, Int.toNat_natCast] using packedTrace_silent first entry P h₂
        (act := actionNop (.transfer none pos))
        (by simp [packedAction,counterPair,signs,R,remLabel,hr])
    have h₄ := transferPacked_trace first entry P none pos w (t+1+A+1) n 0 (A/p) h₃
    refine ⟨1+A+1+A/p+1,?_⟩
    simpa [hP,RegisterInstruction.execute,hv.ne',packedBoundary,A,p,multiplier,
      packedCounter_div_of_pos v i hv,Nat.add_assoc] using h₄
  · have hv : v i = 0 := by
      by_contra he
      exact hr (((twoCounterLayout r).enc_mod_zero_iff i v).mpr (Nat.pos_of_ne_zero he))
    let op : PackedAction (PackedLabel r (packedBound r) Q) (packedBound r) :=
      ⟨.transfer (some i) zero,((A%p : ℕ) : ℤ),0,
        by rw [Int.natAbs_natCast]; exact (Nat.mod_lt A hp).le.trans (packedBound_prime i), by simp⟩
    have h₃ : Control.trace M w (t+1+A+1) = some (cfg (.transfer (some i) zero) (A%p) (A/p),n) := by
      simpa only [op, Int.natCast_zero, Int.zero_add, Int.add_zero, Int.toNat_natCast] using
        packedTrace_silent first entry P h₂ (act := op)
        (by simp [packedAction,counterPair,signs,R,remLabel,hr,op])
    have h₄ := transferPacked_trace first entry P (some i) zero w (t+1+A+1) n (A%p) (A/p) h₃
    have hrestore : A%p+(twoCounterLayout r).p i * (A/p) = A := by
      rw [Nat.add_comm]
      exact packedCounter_restore v i
    refine ⟨1+A+1+A/p+1,?_⟩
    simpa [hP,RegisterInstruction.execute,hv,packedBoundary,multiplier,hrestore,
      Nat.add_assoc] using h₄

/-- A virtual instruction other than a prediction preserves the input rank. -/
theorem packedSilentInstruction_trace (q : Q) (v : Fin r → ℕ)
    (h : ∀ b next, P q ≠ .predict b next) (w : Word) (t n : ℕ)
    (ht : Control.trace M w t = some (boundary q v,n)) :
    ∃ k, Control.trace M w (t+k) = some (boundary ((P q).execute v).1 ((P q).execute v).2,n) := by
  cases hp : P q with
  | predict b next => exact (h b next hp).elim
  | jump next =>
      refine ⟨1,?_⟩
      simpa [packedBoundary,hp,RegisterInstruction.execute,actionNop] using
        packedTrace_silent first entry P ht (act := actionNop (.instruction next))
          (by simp [packedAction,hp])
  | decrement i zero pos =>
      simpa only [hp] using packedDecrement_result first entry P hp v w t n ht
  | increment i next =>
      simpa [hp,RegisterInstruction.execute] using (packedIncrement_trace first entry P hp v w t n ht).1

end

end Agafonov.Algthermo.StorageGibbs
