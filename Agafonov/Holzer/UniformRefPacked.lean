module
public import Agafonov.Holzer.UniformRefBound
@[expose] public section

/-!
# Packed arithmetic form of the reference run

Holzer (2002), Theorem 8. The numerical run on the word of `n` false letters is
packed into one natural number in radix `n + 2`; one step is an arithmetic
function of `n` and the packed configuration.
-/

namespace Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- Symbol code of the cell `p` of the tape of `n` false letters. -/
def falseCode (n p : ℕ) : ℕ := if p = 0 then 0 else if p = n + 1 then 3 else 2

theorem falseCode_lt (n p : ℕ) : falseCode n p < 4 := by
  unfold falseCode
  split_ifs <;> omega

theorem getD_replicate_false (n j : ℕ) : (List.replicate n false).getD j false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

theorem symCode_refView_false (n : ℕ) (p : Fin k → ℕ) (i : Fin k) :
    symCode (refView n (List.replicate n false) p i) = falseCode n (p i) := by
  unfold refView falseCode
  by_cases h0 : p i = 0
  · simp [h0, symCode]
  · by_cases h1 : p i = n + 1
    · simp [h1, symCode]
    · simp only [ite_eq_right h0, ite_eq_right h1]
      rw [getD_replicate_false]
      rfl

/-- The digit of a packed configuration. -/
def curN (q n X h : ℕ) : ℕ := X / q / (n + 2) ^ h % (n + 2)

/-- The packed table index of a packed configuration. -/
def uN (q k n X : ℕ) : ℕ :=
  X % q + q * packDigits 4 (fun h : Fin k => falseCode n (curN q n X h.val))

/-- One arithmetic step on packed configurations. -/
def stepN (M : HolzerMachine Bool k q) (n X : ℕ) : ℕ :=
  tabS M (uN q k n X) +
    q * packDigits (n + 2) (fun h : Fin k => curN q n X h.val + tabD M h (uN q k n X) - 1)

/-- The packed initial configuration. -/
def startN (M : HolzerMachine Bool k q) (n : ℕ) : ℕ :=
  M.start.val + q * packDigits (n + 2) (fun _ : Fin k => 1)

/-- The packed iterate. -/
def iterN (M : HolzerMachine Bool k q) (n t : ℕ) : ℕ := (stepN M n)^[t] (startN M n)

/-- The packed code of a numerical configuration. -/
def codeN (q n : ℕ) (c : Fin q × (Fin k → ℕ)) : ℕ := c.1.val + q * packDigits (n + 2) c.2

theorem codeN_lt (n : ℕ) (c : Fin q × (Fin k → ℕ)) (hc : ∀ i, c.2 i ≤ n + 1) :
    codeN q n c < q * (n + 2) ^ k :=
  state_pack_lt _ _ _ c.1.isLt (packDigits_lt _ (fun h => by have := hc h; omega))

theorem curN_codeN (n : ℕ) (c : Fin q × (Fin k → ℕ)) (hc : ∀ i, c.2 i ≤ n + 1) (h : Fin k) :
    curN q n (codeN q n c) h.val = c.2 h := by
  unfold curN codeN
  rw [state_pack_div (fin_pos' c.1) _ _ c.1.isLt]
  exact packDigits_digit (by omega) _ (fun h => by have := hc h; omega) h

theorem uN_lt (hq : 0 < q) (n X : ℕ) : uN q k n X < q * 4 ^ k :=
  state_pack_lt _ _ _ (Nat.mod_lt _ hq) (packDigits_lt _ (fun _ => falseCode_lt _ _))

theorem uN_codeN (n : ℕ) (c : Fin q × (Fin k → ℕ)) (hc : ∀ i, c.2 i ≤ n + 1) :
    uN q k n (codeN q n c) = uCode q c.1 (refView n (List.replicate n false) c.2) := by
  unfold uN uCode
  have hm : codeN q n c % q = c.1.val := state_pack_mod _ _ c.1.isLt
  have hf : (fun h : Fin k => falseCode n (curN q n (codeN q n c) h.val)) =
      fun h => symCode (refView n (List.replicate n false) c.2 h) := by
    funext h
    rw [curN_codeN n c hc h, symCode_refView_false]
  rw [hm, hf]

theorem stepN_codeN (M : HolzerMachine Bool k q) (n : ℕ) (c : Fin q × (Fin k → ℕ))
    (hc : ∀ i, c.2 i ≤ n + 1) :
    stepN M n (codeN q n c) = codeN q n (refStep M n (List.replicate n false) c) := by
  have hcur := curN_codeN n c hc
  unfold stepN
  rw [uN_codeN n c hc]
  cases h : act0 M c.1 (refView n (List.replicate n false) c.2) with
  | none =>
      simp only [refStep, h, tabS_none M c.1 _ h, tabD_none M c.1 _ h, hcur, Nat.add_sub_cancel]
      rfl
  | some a =>
      simp only [refStep, h, tabS_some M c.1 _ a h, tabD_some M c.1 _ a h, hcur]
      rfl

theorem iterN_eq (M : HolzerMachine Bool k q) (n t : ℕ) :
    iterN M n t = codeN q n (refRun M n (List.replicate n false) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      unfold iterN at ih ⊢
      rw [Function.iterate_succ_apply', ih, stepN_codeN M n _ (refRun_pos_le M n _ t),
        refRun_succ]

theorem curN_iterN (M : HolzerMachine Bool k q) (n t : ℕ) (h : Fin k) :
    curN q n (iterN M n t) h.val = (refRun M n (List.replicate n false) t).2 h := by
  rw [iterN_eq]
  exact curN_codeN n _ (refRun_pos_le M n _ t) h

theorem iterN_lt (M : HolzerMachine Bool k q) (n t : ℕ) :
    iterN M n t < q * (n + 2) ^ k := by
  rw [iterN_eq]
  exact codeN_lt n _ (refRun_pos_le M n _ t)

end

end Agafonov.Holzer
