module
public import Agafonov.Holzer.UniformDescentDefs
@[expose] public section

/-!
# The constant-width stream of a uniform formula family

Holzer (2002), Theorem 8. The padded Barrington word of a logarithmic-depth
formula family, read through the random-access descriptor, is a fixed-width
instruction stream whose exhaustion acceptance is the formula value.
-/

namespace Agafonov.Holzer

noncomputable section

/-- Every instruction descriptor is a valid constant or query descriptor on five slots. -/
theorem uniformInstrDescriptor_valid {n : ℕ} (I : BarringtonInstruction n) :
    let d := uniformInstrDescriptor I
    (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2.1 = d.2.2.2 ∧ d.2.2.1 < 5 ^ 5) ∨
    (d.1 = 1 ∧ d.2.1 < n ∧ d.2.2.1 < 5 ^ 5 ∧ d.2.2.2 < 5 ^ 5) := by
  have h5 : ∀ q : BarringtonPerm, uniformPermCode q < 5 ^ 5 := uniformPermCode_lt
  cases I with
  | constant p =>
      refine Or.inl ⟨rfl, rfl, rfl, ?_⟩
      simpa only [uniformInstrDescriptor] using h5 p
  | query i z o =>
      refine Or.inr ⟨rfl, i.isLt, ?_, ?_⟩
      · simpa only [uniformInstrDescriptor] using h5 z
      · simpa only [uniformInstrDescriptor] using h5 o

/-- The stream specification of a formula family: five slots, depth the
length of the padded word, descriptors the random-access descriptors. -/
def uniformNCStreamSpec (F : (n : ℕ) → HolzerFormula n) (C : ℕ) :
    CWStreamSpec where
  b := 5
  b_pos := by norm_num
  start := 0
  accepting := {barringtonTarget 1 0}
  depth n := 8 ^ uniformBarringtonHeight C n
  descriptor := uniformStreamDescriptor F C
  descriptor_valid := by
    intro n t ht
    have hd : uniformStreamDescriptor F C n t =
        uniformInstrDescriptor (uniformBarringtonFamilyInstrAt F C n t) := by
      unfold uniformStreamDescriptor uniformFamilyDescriptor
      rw [ite_eq_left ht]
    simp only [hd]
    exact uniformInstrDescriptor_valid _

/-- The padded word length is the stream depth. -/
theorem uniformNCStream_depth (F : (n : ℕ) → HolzerFormula n) (C n : ℕ) :
    (uniformNCStreamSpec F C).depth n = (uniformBarringtonFamilyWord F C n).length := by
  rw [uniformBarringtonFamilyWord_length]
  rfl

/-- One stream instruction acts as the corresponding Barrington instruction. -/
theorem uniformNCStream_apply (F : (n : ℕ) → HolzerFormula n) (C n : ℕ)
    (x : Fin n → Bool) (t : ℕ) (ht : t < 8 ^ uniformBarringtonHeight C n)
    (s : Fin 5) :
    cwStreamApply x (cwStreamInstruction (uniformNCStreamSpec F C) n t) s =
      barringtonInstructionValue x (uniformBarringtonFamilyInstrAt F C n t) s := by
  have hd : (uniformNCStreamSpec F C).descriptor n t =
      uniformInstrDescriptor (uniformBarringtonFamilyInstrAt F C n t) := by
    change uniformStreamDescriptor F C n t = _
    unfold uniformStreamDescriptor uniformFamilyDescriptor
    rw [ite_eq_left ht]
  have hdec : ∀ p : BarringtonPerm,
      cwMapDecodeNat (uniformNCStreamSpec F C).b (uniformPermCode p) = fun i => p i :=
    fun p => cwMapDecodeNat_permCode p
  have hlt : t < (uniformNCStreamSpec F C).depth n := ht
  unfold cwStreamInstruction
  rw [ite_eq_left hlt]
  unfold cwStreamDecodeDescriptor
  generalize uniformBarringtonFamilyInstrAt F C n t = I at hd ⊢
  cases I with
  | constant p =>
      simp [hd, uniformInstrDescriptor, cwStreamApply, barringtonInstructionValue, hdec]
      rfl
  | query i z o =>
      simp [hd, uniformInstrDescriptor, cwStreamApply, barringtonInstructionValue, hdec,
        i.isLt]
      by_cases hx : x i = true <;> simp [hx] <;> rfl

/-- The stream fold over a prefix is the Barrington product of that prefix. -/
theorem uniformNCStream_fold (F : (n : ℕ) → HolzerFormula n) (C n : ℕ)
    (x : Fin n → Bool) :
    ∀ t, t ≤ 8 ^ uniformBarringtonHeight C n →
      cwStreamFoldInterval (uniformNCStreamSpec F C) x 0 t
          (uniformNCStreamSpec F C).start =
        barringtonValue x ((uniformBarringtonFamilyWord F C n).take t) 0 := by
  intro t
  induction t with
  | zero =>
      intro _
      simp [cwStreamFoldInterval, barringtonValue, uniformNCStreamSpec]
  | succ t ih =>
      intro ht
      have hlen := uniformBarringtonFamilyWord_length F C n
      have hlt : t < (uniformBarringtonFamilyWord F C n).length := by omega
      rw [List.take_succ_eq_append_getElem hlt, barringtonValue_append]
      have hv : barringtonValue x [(uniformBarringtonFamilyWord F C n)[t]'hlt] =
          barringtonInstructionValue x ((uniformBarringtonFamilyWord F C n)[t]'hlt) := by
        simp [barringtonValue]
      rw [hv, Equiv.Perm.mul_apply, ← ih (by omega)]
      rw [uniformBarringtonFamilyInstrAt_correct F C n t hlt]
      change cwStreamApply x (cwStreamInstruction (uniformNCStreamSpec F C) n (0 + t))
        (cwStreamFoldInterval (uniformNCStreamSpec F C) x 0 t
          (uniformNCStreamSpec F C).start) = _
      rw [Nat.zero_add]
      exact uniformNCStream_apply F C n x t (by omega) _

/-- Exhaustion acceptance of the stream is evaluation of the formula family,
provided the formulas fit within the fuel. -/
theorem uniformNCStream_accepts (F : (n : ℕ) → HolzerFormula n) (C : ℕ)
    (hF : ∀ n, (F n).depth ≤ uniformBarringtonHeight C n) (w : List Bool) :
    cwStreamAccepts (uniformNCStreamSpec F C) w ↔
      (F w.length).eval (HolzerBPInput w) = true := by
  rw [← uniformBarringtonFamilyProgram_accepts F C w.length (hF _) (HolzerBPInput w)]
  unfold uniformBarringtonFamilyProgram
  rw [barringtonLayered_accepts]
  unfold cwStreamAccepts
  have h := uniformNCStream_fold F C w.length (HolzerBPInput w)
    (8 ^ uniformBarringtonHeight C w.length) le_rfl
  have hl : (uniformNCStreamSpec F C).depth w.length = 8 ^ uniformBarringtonHeight C w.length :=
    rfl
  rw [hl, h, ← uniformBarringtonFamilyWord_length F C w.length, List.take_length]
  change _ ∈ ({barringtonTarget 1 0} : Finset (Fin 5)) ↔ _
  rw [Finset.mem_singleton]

end

end Agafonov.Holzer
