module
public import Agafonov.Algthermo.StorageGibbs.CounterProgram
@[expose] public section

/-!
# Compiling finite structured register commands

The zero-test, increment and decrement fragment of the register
semantics compiles to the virtual instructions of the two-counter
simulation in Proposition 7.4 of the half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage Holzer

noncomputable section

/-- Change the branch destinations of an instruction. -/
def RegisterInstruction.map {r : ℕ} {Q S : Type} (f : Q → S) :
    RegisterInstruction r Q → RegisterInstruction r S
  | .increment i next => .increment i (f next)
  | .decrement i zero pos => .decrement i (f zero) (f pos)
  | .jump next => .jump (f next)
  | .predict b next => .predict b (f next)

/-- An instruction acts on the virtual register vector. A predictor's
read move preserves every register. -/
def RegisterInstruction.execute {r : ℕ} {Q : Type} (v : Fin r → ℕ) :
    RegisterInstruction r Q → Q × (Fin r → ℕ)
  | .increment i next => (next, Function.update v i (v i+1))
  | .decrement i zero pos =>
      if v i = 0 then (zero, v) else (pos, Function.update v i (v i-1))
  | .jump next => (next, v)
  | .predict _ next => (next, v)

/-- Branch-destination mapping commutes with execution. -/
theorem RegisterInstruction.execute_map {r : ℕ} {Q S : Type}
    (v : Fin r → ℕ) (f : Q → S) (I : RegisterInstruction r Q) :
    (I.map f).execute v = ((f (I.execute v).1), (I.execute v).2) := by
  cases I with
  | decrement i zero pos =>
      by_cases h : v i = 0 <;> simp [RegisterInstruction.execute, RegisterInstruction.map, h]
  | _ => rfl

/-- A finite code segment has one entry label and one distinguished exit. -/
structure RegisterSegment (r : ℕ) where
  Labels : Type
  finiteLabels : Fintype Labels
  entry : Labels
  code : Labels → RegisterInstruction r (Option Labels)

/-- A segment of exactly one virtual instruction. -/
def singleRegisterInstruction {r : ℕ} (I : RegisterInstruction r (Option Unit)) :
    RegisterSegment r := ⟨Unit, inferInstance, (), fun _ => I⟩

def successorLabel {r : ℕ} (A B : RegisterSegment r) :
    Option A.Labels → Option (A.Labels ⊕ B.Labels)
  | none => some (.inr B.entry)
  | some a => some (.inl a)

/-- Finite states for sequential composition share no labels. -/
def RegisterSegment.seq {r : ℕ} (A B : RegisterSegment r) : RegisterSegment r := by
  letI := A.finiteLabels
  letI := B.finiteLabels
  exact ⟨A.Labels ⊕ B.Labels, inferInstance, .inl A.entry,
    Sum.elim (fun q => (A.code q).map (successorLabel A B))
      (fun q => (B.code q).map (Option.map Sum.inr))⟩

/-- A branch tests a register via decrement, restoring a positive
register before entering its branch. -/
def RegisterSegment.ifZero {r : ℕ} (i : Fin r) (A B : RegisterSegment r) : RegisterSegment r := by
  letI := A.finiteLabels
  letI := B.finiteLabels
  refine ⟨Bool ⊕ A.Labels ⊕ B.Labels, inferInstance, .inl false, ?_⟩
  intro q
  rcases q with b | a | c
  · cases b
    · exact .decrement i (some (.inr (.inl A.entry))) (some (.inl true))
    · exact .increment i (some (.inr (.inr B.entry)))
  · exact (A.code a).map (Option.map (Sum.inr ∘ Sum.inl))
  · exact (B.code c).map (Option.map (Sum.inr ∘ Sum.inr))

/-- A loop sends its body exit back to the same test instruction. -/
def RegisterSegment.whileNonzero {r : ℕ} (i : Fin r) (A : RegisterSegment r) : RegisterSegment r := by
  letI := A.finiteLabels
  refine ⟨Bool ⊕ A.Labels, inferInstance, .inl false, ?_⟩
  intro q
  cases q with
  | inl b =>
      cases b
      · exact .decrement i none (some (.inl true))
      · exact .increment i (some (.inr A.entry))
  | inr a => exact (A.code a).map fun o => some (o.elim (.inl false) Sum.inr)

/-- With zero physical slots the structured language contains only
the virtual register commands. -/
def commandSegment {r : ℕ} : RMCmd r 0 → RegisterSegment r
  | .skip => singleRegisterInstruction (.jump none)
  | .inc i => singleRegisterInstruction (.increment i none)
  | .dec i => singleRegisterInstruction (.decrement i none none)
  | .seq a b => (commandSegment a).seq (commandSegment b)
  | .ifZ i a b => RegisterSegment.ifZero i (commandSegment a) (commandSegment b)
  | .whileNZ i a => RegisterSegment.whileNonzero i (commandSegment a)
  | .slotInc i | .slotDec i | .slotClr i | .slotFill i
  | .ifSlot i _ _ _ | .popLow i _ | .pushTop1 i => Fin.elim0 i

/-- The step relation is deterministic and stops on the segment exit. -/
def RegisterSegment.step {r : ℕ} (A : RegisterSegment r)
    (c d : Option A.Labels × (Fin r → ℕ)) : Prop :=
  ∃ q, c.1 = some q ∧ (A.code q).execute c.2 = d

/-- A run starts at the entry and reaches the distinguished exit. -/
def RegisterSegment.runs {r : ℕ} (A : RegisterSegment r) (u v : Fin r → ℕ) : Prop :=
  Relation.ReflTransGen A.step (some A.entry,u) (none,v)

private theorem transferSegmentRun {r : ℕ} {A B : RegisterSegment r}
    (f : Option A.Labels → Option B.Labels)
    (hcode : ∀ q, ∃ p, f (some q) = some p ∧ B.code p = (A.code q).map f)
    {u v : Option A.Labels × (Fin r → ℕ)} (h : Relation.ReflTransGen A.step u v) :
    Relation.ReflTransGen B.step (f u.1,u.2) (f v.1,v.2) := by
  induction h with
  | refl => exact .refl
  | tail hrun hnext ih =>
      obtain ⟨q,hq,hq'⟩ := hnext
      obtain ⟨p,hp,hcode'⟩ := hcode q
      refine ih.tail ⟨p, by rw [hq]; exact hp, ?_⟩
      rw [hcode', RegisterInstruction.execute_map, hq']

/-- A compiled sequence executes both component runs and passes its
first output register vector directly to the second. -/
theorem RegisterSegment.seq_runs {r : ℕ} (A B : RegisterSegment r)
    {u v w : Fin r → ℕ} (hA : A.runs u v) (hB : B.runs v w) :
    (A.seq B).runs u w := by
  have h₁ := transferSegmentRun (B := A.seq B) (successorLabel A B)
    (fun q => ⟨.inl q, rfl,rfl⟩) hA
  have h₂ := transferSegmentRun (B := A.seq B) (Option.map Sum.inr)
    (fun q => ⟨.inr q, rfl,rfl⟩) hB
  exact h₁.trans h₂

/-- A zero conditional preserves the tested register before entering the chosen branch. -/
theorem RegisterSegment.ifZero_runs {r : ℕ} (i : Fin r) (A B : RegisterSegment r)
    {u v : Fin r → ℕ} (h : if u i = 0 then A.runs u v else B.runs u v) :
    (RegisterSegment.ifZero i A B).runs u v := by
  by_cases hu : u i = 0
  · simp only [ite_eq_left hu] at h
    have h₁ : (RegisterSegment.ifZero i A B).step (some (.inl false),u)
        (some (.inr (.inl A.entry)),u) := by
      exact ⟨_,rfl,by simp [RegisterSegment.ifZero, RegisterInstruction.execute, hu]⟩
    exact (Relation.ReflTransGen.single h₁).trans
      (transferSegmentRun (B := RegisterSegment.ifZero i A B)
        (Option.map (Sum.inr ∘ Sum.inl)) (fun q => ⟨_,rfl,rfl⟩) h)
  · simp only [ite_eq_right hu] at h
    let u' := Function.update u i (u i-1)
    have h₁ : (RegisterSegment.ifZero i A B).step (some (.inl false),u) (some (.inl true),u') :=
      ⟨_,rfl,by simp [RegisterSegment.ifZero, RegisterInstruction.execute, hu, u']⟩
    have h₂ : (RegisterSegment.ifZero i A B).step (some (.inl true),u')
        (some (.inr (.inr B.entry)),u) := by
      refine ⟨_,rfl,?_⟩
      simp [RegisterSegment.ifZero, RegisterInstruction.execute, u',
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hu)]
    exact ((Relation.ReflTransGen.single h₁).tail h₂).trans
      (transferSegmentRun (B := RegisterSegment.ifZero i A B)
        (Option.map (Sum.inr ∘ Sum.inr)) (fun q => ⟨_,rfl,rfl⟩) h)

/-- When the loop guard is false, one test reaches the segment exit. -/
theorem RegisterSegment.whileDone_runs {r : ℕ} (i : Fin r) (A : RegisterSegment r)
    {u : Fin r → ℕ} (hu : u i = 0) : (RegisterSegment.whileNonzero i A).runs u u :=
  Relation.ReflTransGen.single ⟨_,rfl,
    by simp [RegisterSegment.whileNonzero, RegisterInstruction.execute, hu]⟩

/-- One guarded iteration restores the tested register, executes the
body and returns to the same loop guard. -/
theorem RegisterSegment.whileAgain_runs {r : ℕ} (i : Fin r) (A : RegisterSegment r)
    {u v w : Fin r → ℕ} (hu : 0 < u i) (h : A.runs u v)
    (h' : (RegisterSegment.whileNonzero i A).runs v w) :
    (RegisterSegment.whileNonzero i A).runs u w := by
  let W := RegisterSegment.whileNonzero i A
  let u' := Function.update u i (u i-1)
  have h₁ : W.step (some (.inl false),u) (some (.inl true),u') :=
    ⟨_,rfl,by simp [W, RegisterSegment.whileNonzero, RegisterInstruction.execute, u', hu.ne']⟩
  have h₂ : W.step (some (.inl true),u') (some (.inr A.entry),u) :=
    ⟨_,rfl,by simp [W, RegisterSegment.whileNonzero, RegisterInstruction.execute, u',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hu.ne')]⟩
  have h₃ := transferSegmentRun (B := W)
    (fun o => some (o.elim (.inl false) Sum.inr)) (fun q => ⟨_,rfl,rfl⟩) h
  exact (((Relation.ReflTransGen.single h₁).tail h₂).trans h₃).trans h'

/-- Every finite big-step register computation runs in its compiled
finite instruction segment. No capacity is used by the compiled code. -/
theorem commandSegment_runs {r B W D : ℕ} {c : RMCmd r 0} {s t : RMState r 0}
    (h : RMExec B W D c s t) : (commandSegment c).runs s.reg t.reg := by
  induction h with
  | skip s => exact Relation.ReflTransGen.single ⟨(),rfl,rfl⟩
  | inc _ => exact Relation.ReflTransGen.single ⟨(),rfl,rfl⟩
  | dec i s =>
      apply Relation.ReflTransGen.single
      refine ⟨(),rfl,?_⟩
      by_cases hi : s.reg i = 0 <;>
        simp [commandSegment, singleRegisterInstruction, RegisterInstruction.execute,
          RMState.setReg, hi]
  | seq _ _ h₁ h₂ => exact RegisterSegment.seq_runs _ _ h₁ h₂
  | ifZ_z hi _ ih => exact RegisterSegment.ifZero_runs _ _ _ (by simpa only [ite_eq_left hi] using ih)
  | ifZ_nz hi _ ih => exact RegisterSegment.ifZero_runs _ _ _ (by simpa only [ite_eq_right hi.ne'] using ih)
  | whileNZ_done hi => exact RegisterSegment.whileDone_runs _ _ hi
  | whileNZ_step hi _ _ h₁ h₂ => exact RegisterSegment.whileAgain_runs _ _ hi h₁ h₂
  | slotClr j | slotFill j => exact Fin.elim0 j
  | @slotInc j | @slotDec j => exact Fin.elim0 j
  | @ifSlot_0 j | @ifSlot_N j | @ifSlot_m j => exact Fin.elim0 j
  | @popLow j | @pushTop1 j => exact Fin.elim0 j

end

end Agafonov.Algthermo.StorageGibbs
