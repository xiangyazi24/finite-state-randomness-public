module
public import Agafonov.FSD.CircuitEvaluation
@[expose] public section

/-!
# Boolean circuit projections by inserting zero bits

The even-length projection used by Barrington, Compton, Straubing and
Thérien, *Regular Languages in NC¹*, converts divisibility of a binary
index by three to divisibility of its Hamming weight by three.
-/

namespace Agafonov.Closing.ModThree

open Agafonov.FSD

private def projectInput {m n : ℕ} (σ : Fin m → Fin n ⊕ Bool) (x : Fin n → Bool) :
    Fin m → Bool := fun i => (σ i).elim x id

private def projectGate {m n : ℕ} (σ : Fin m → Fin n ⊕ Bool) :
    BooleanGate m → BooleanGate n
  | .literal i b =>
      match σ i with
      | .inl j => .literal j b
      | .inr v => if (if b then !v else v) then .conjunction else .disjunction
  | .conjunction => .conjunction
  | .disjunction => .disjunction

private def projectCircuit {m n : ℕ} (C : BooleanCircuit m) (σ : Fin m → Fin n ⊕ Bool) :
    BooleanCircuit n where
  size := C.size
  output := C.output
  gate g := projectGate σ (C.gate g)
  wire := C.wire
  level := C.level
  wire_increases := C.wire_increases
  literal_no_wires i g a b h := by
    cases hg : C.gate g with
    | literal j e => exact C.literal_no_wires i g j e hg
    | conjunction => simp [projectGate, hg] at h
    | disjunction => simp [projectGate, hg] at h

private theorem project_evaluation {m n : ℕ} (C : BooleanCircuit m)
    (σ : Fin m → Fin n ⊕ Bool) (x : Fin n → Bool) (v : Fin C.size → Bool)
    (hv : C.Evaluation (projectInput σ x) v) :
    (projectCircuit C σ).Evaluation x v := by
  intro g
  have h := hv g
  change (match projectGate σ (C.gate g) with
    | .literal i b => v g = (if b then !(x i) else x i)
    | .conjunction => v g = true ↔ ∀ i, C.wire i g = true → v i = true
    | .disjunction => v g = true ↔ ∃ i, C.wire i g = true ∧ v i = true)
  cases hg : C.gate g with
  | conjunction =>
      simpa only [projectGate, hg] using h
  | disjunction =>
      simpa only [projectGate, hg] using h
  | literal j b =>
      simp only [hg] at h
      cases hj : σ j with
      | inl a =>
          simpa only [projectGate, hj, projectInput, Sum.elim_inl] using h
      | inr z =>
          have hw (i : Fin C.size) : C.wire i g = false := C.literal_no_wires i g j b hg
          cases b <;> cases z <;> simp [projectGate, projectInput, hj] at h ⊢ <;> simp [h, hw]

private def pad : Word → Word
  | [] => []
  | b :: w => false :: b :: pad w

private theorem pad_length (w : Word) : (pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pad, ih, Nat.mul_succ, Nat.add_assoc]

private theorem double_pow_mod_three (n : ℕ) : 2 ^ (2 * n) % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      decide

private theorem pad_binary_mod (w : Word) : binaryWordValue (pad w) % 3 = w.count true % 3 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hp : 2 ^ (pad w).length % 3 = 1 := by
        rw [pad_length]
        exact double_pow_mod_three w.length
      cases b
      · simpa [pad, binaryWordValue] using ih
      · simp only [pad, binaryWordValue, Bool.false_eq_true, ite_false,
          ite_true, zero_add, List.count_cons_self]
        rw [Nat.add_mod (2 ^ (pad w).length), hp, ih]
        omega

private theorem pad_index_mod (w : Word) : lengthLexIndex (pad w) % 3 = w.count true % 3 := by
  have hp : 2 ^ (pad w).length % 3 = 1 := by
    rw [pad_length]
    exact double_pow_mod_three w.length
  have hsub : (2 ^ (pad w).length - 1) % 3 = 0 := by omega
  rw [lengthLexIndex, Nat.add_mod, hsub, pad_binary_mod]
  simp

private def padSource : (n : ℕ) → Fin (2 * n) → Fin n ⊕ Bool
  | 0 => Fin.elim0
  | n + 1 => Fin.cons (.inr false) (Fin.cons (.inl 0)
      (fun j => (padSource n j).map Fin.succ id))

private theorem pad_ofFn {n : ℕ} (x : Fin n → Bool) :
    List.ofFn (projectInput (padSource n) x) = pad (List.ofFn x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ (f := x), pad, ← ih (fun i => x i.succ)]
      rw [List.ofFn_succ, List.ofFn_succ]
      congr 2
      change List.ofFn (fun j : Fin (2 * n) =>
        ((padSource n j).map Fin.succ id).elim x id) =
          List.ofFn (projectInput (padSource n) (fun i => x i.succ))
      congr 1
      funext j
      cases h : padSource n j <;> simp [h, projectInput]

private theorem dilute_one_third (j : ℕ) :
    dilute (1 / 3) (fun _ => true) j = true ↔ j % 3 = 0 := by
  have hr : (1 / 3 : ℚ) = Rat.divInt 1 3 := by
    norm_num [Rat.divInt_eq_div]
  have hn : (1 / 3 : ℚ).num.natAbs = 1 := by norm_num [hr, Rat.num_divInt]
  have hd : (1 / 3 : ℚ).den = 3 := by norm_num [hr, Rat.den_divInt]
  rw [dilute, hn, hd, diluteBlocks]
  by_cases h : j % 3 < 1
  · simp [show j % 3 = 0 by omega]
  · simp [h, show j % 3 ≠ 0 by omega]

/-- If the one-third dilution of the all-one stream had nonuniform
AC⁰ circuits, zero insertion would give nonuniform AC⁰ circuits for MOD3. -/
theorem modThree_of_diluted_nonuniform
    (h : NonuniformACZero (sequenceLanguage (dilute (1 / 3) (fun _ => true)))) :
    NonuniformACZero modThreeLanguage := by
  obtain ⟨F, ⟨d, c, e, hc, hb⟩, hF⟩ := h
  let G : (n : ℕ) → BooleanCircuit n := fun n => projectCircuit (F (2 * n)) (padSource n)
  refine ⟨G, ⟨d, c * 2 ^ e, e, by positivity, ?_⟩, ?_⟩
  · intro n
    have hs : (2 * n + 1) ^ e ≤ (2 * (n + 1)) ^ e := Nat.pow_le_pow_left (by omega) _
    refine ⟨?_, (hb (2 * n)).2⟩
    change (F (2 * n)).size ≤ (c * 2 ^ e) * (n + 1) ^ e
    calc
      _ ≤ c * (2 * n + 1) ^ e := (hb (2 * n)).1
      _ ≤ c * (2 * (n + 1)) ^ e := Nat.mul_le_mul_left _ hs
      _ = _ := by rw [mul_pow, Nat.mul_assoc]
  · intro n x
    obtain ⟨v, hv, hval⟩ := hF (2 * n) (projectInput (padSource n) x)
    refine ⟨v, project_evaluation _ _ _ _ hv, ?_⟩
    have hp : List.ofFn (projectInput (padSource n) x) ∈
        sequenceLanguage (dilute (1 / 3) (fun _ => true)) ↔ List.ofFn x ∈ modThreeLanguage := by
      rw [pad_ofFn]
      change dilute (1 / 3) (fun _ => true) (lengthLexIndex (pad (List.ofFn x))) = true ↔
        (List.ofFn x).count true % 3 = 0
      rw [dilute_one_third, pad_index_mod]
    exact hp.symm.trans hval

end Agafonov.Closing.ModThree
