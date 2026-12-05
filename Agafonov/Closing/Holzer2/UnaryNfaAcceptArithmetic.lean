import Agafonov.Closing.Holzer2.UnaryNfaEdgeArithmetic

/-!
# Register arithmetic for the universal unary final query

Monien, *Two-way multihead automata over a one-letter alphabet*,
Lemma 1. A blocked-final test reads a single final-state bit and
searches for any legal transition. The search uses the finite action
enumeration and reserves zero for the absence of a witness.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open scoped BigOperators

noncomputable section

private def acceptMoveDigit (k index i : ℕ) : ℕ :=
  ((index % 3 ^ k) / 3 ^ i) % 3

private def acceptViewRow (k n u : ℕ) : ℕ :=
  (∑ i : Fin k, unaryViewDigitCode n (unaryVertexPosition k n u i.val) * 3 ^ i.val) +
    3 ^ k * (u / (n + 2) ^ k)

private def acceptLegalFactor (k n u index i : ℕ) : ℕ :=
  let view := unaryViewDigitCode n (unaryVertexPosition k n u i)
  let move := acceptMoveDigit k index i
  (if view = 0 then if move = 0 then 0 else 1 else 1) *
    (if view = 2 then if move = 2 then 0 else 1 else 1)

private def acceptActionBound (k : ℕ) (a : Fin 3 → ℕ) : ℕ :=
  (Nat.unpair (a 1)).1 * 3 ^ k

private def acceptActionRaw (k : ℕ) (a : Fin 4 → ℕ) : ℕ :=
  let code := Nat.unpair (a 1)
  let mask := (Nat.unpair code.2).2
  let action := a 3 - 1
  let offset := code.1 + (action + (code.1 * 3 ^ k) * acceptViewRow k (a 0) (a 2))
  (if 0 < a 3 then 1 else 0) * (mask / 2 ^ offset % 2) *
    ∏ i : Fin k, acceptLegalFactor k (a 0) (a 2) action i.val

private def acceptActionTest (k : ℕ) (a : Fin 4 → ℕ) : ℕ :=
  if acceptActionRaw k a = 1 then 1 else 0

private theorem acceptTest_ne_zero (p : Prop) [Decidable p] :
    (if p then 1 else 0 : ℕ) ≠ 0 ↔ p := by
  by_cases hp : p <;> simp [hp]

private theorem acceptTest_eq_one (p : Prop) [Decidable p] :
    (if p then 1 else 0 : ℕ) = 1 ↔ p := by
  by_cases hp : p <;> simp [hp]

/-- Numerical blocked-final indicator, on the tuple
(input length, encoded machine, source vertex). -/
def unaryNfaAcceptIndicator (k : ℕ) (a : Fin 3 → ℕ) : ℕ :=
  let code := Nat.unpair (a 1)
  let mask := (Nat.unpair code.2).2
  let state := a 2 / (a 0 + 2) ^ k
  (if 0 < code.1 then 1 else 0) * (mask / 2 ^ state % 2) *
    (if holzerIndexSearch (acceptActionBound k) (acceptActionTest k) a = 0 then 1 else 0)

private theorem regComp_acceptView {r : ℕ} {n p : (Fin r → ℕ) → ℕ}
    (hn : RegComp r n) (hp : RegComp r p) :
    RegComp r (fun a => unaryViewDigitCode (n a) (p a)) :=
  RegComp.ite (RegComp.indEq hp (RegComp.const r 0)) (RegComp.const r 0)
    (RegComp.ite (RegComp.indEq hp (RegComp.add hn (RegComp.const r 1)))
      (RegComp.const r 2) (RegComp.const r 1))

private theorem regComp_acceptActionTest (k : ℕ) : RegComp 4 (acceptActionTest k) := by
  have hn := RegComp.coord 4 0
  have hc := RegComp.coord 4 1
  have hu := RegComp.coord 4 2
  have hj := RegComp.coord 4 3
  have hq := regComp_unaryNfaUnpairLeft hc
  have hmask := regComp_unaryNfaUnpairRight (regComp_unaryNfaUnpairRight hc)
  have ha := RegComp.sub hj (RegComp.const 4 1)
  have hz := RegComp.const 4 0
  have ho := RegComp.const 4 1
  have ht := RegComp.const 4 2
  have hthree := RegComp.const 4 (3 ^ k)
  have hview (i : Fin k) := regComp_acceptView hn (regComp_unaryVertexPosition k i.val hn hu)
  have hmove (i : Fin k) := RegComp.mod
    (RegComp.div (RegComp.mod ha hthree) (RegComp.const 4 (3 ^ i.val))) (RegComp.const 4 3)
  have hrow := RegComp.add (RegComp.finsum (fun i : Fin k =>
    RegComp.mul (hview i) (RegComp.const 4 (3 ^ i.val))))
    (RegComp.mul hthree (RegComp.div hu (RegComp.powc (RegComp.add hn ht) k)))
  have hoffset := RegComp.add hq (RegComp.add ha (RegComp.mul (RegComp.mul hq hthree) hrow))
  have hlegal := regComp_finprod (fun i : Fin k => RegComp.mul
    (RegComp.ite (RegComp.indEq (hview i) hz)
      (RegComp.ite (RegComp.indEq (hmove i) hz) hz ho) ho)
    (RegComp.ite (RegComp.indEq (hview i) ht)
      (RegComp.ite (RegComp.indEq (hmove i) ht) hz ho) ho))
  have hraw : RegComp 4 (acceptActionRaw k) :=
    RegComp.mul (RegComp.mul (RegComp.indLt hz hj) (regComp_unaryNfaBit hmask hoffset)) hlegal
  exact RegComp.indEq hraw ho

/-- The blocked-final query is a genuine register computation. The
action search tests at most q times 3^k positive indices. -/
theorem regComp_unaryNfaAcceptIndicator (k : ℕ) : RegComp 3 (unaryNfaAcceptIndicator k) := by
  have hn := RegComp.coord 3 0
  have hc := RegComp.coord 3 1
  have hu := RegComp.coord 3 2
  have hq := regComp_unaryNfaUnpairLeft hc
  have hmask := regComp_unaryNfaUnpairRight (regComp_unaryNfaUnpairRight hc)
  have hs := RegComp.div hu (RegComp.powc (RegComp.add hn (RegComp.const 3 2)) k)
  have hbound : RegComp 3 (acceptActionBound k) := RegComp.mul hq (RegComp.const 3 (3 ^ k))
  have hsearch := RegComp.search hbound (regComp_acceptActionTest k)
  have hz := RegComp.const 3 0
  exact RegComp.mul
    (RegComp.mul (RegComp.indLt hz hq) (regComp_unaryNfaBit hmask hs))
    (RegComp.indEq hsearch hz)

private theorem acceptAction_number {k q : ℕ} (a : HolzerAction k q) :
    (layerGapActionEquiv k q a).val =
      headRadixValue 3 (fun i => unaryNfaMotionDigit (a.2 i)) + 3 ^ k * a.1.val := rfl

private theorem acceptAction_digit {k q : ℕ} (a : HolzerAction k q) (i : Fin k) :
    acceptMoveDigit k (layerGapActionEquiv k q a).val i.val =
      (unaryNfaMotionDigit (a.2 i)).val := by
  let v := fun i : Fin k => unaryNfaMotionDigit (a.2 i)
  have hb : 0 < (3 : ℕ) := by decide
  unfold acceptMoveDigit
  rw [acceptAction_number, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (headRadixValue_bound hb v)]
  exact headRadixValue_digit hb v i

private theorem acceptViewRow_eq {k q n : ℕ} (u : UnaryNfaVertex k q n) :
    acceptViewRow k n u.val =
      headRadixValue 3 (fun i => unaryNfaViewDigit (unaryNfaView u i)) +
        3 ^ k * (unaryNfaConfig u).state.val := by
  simp only [acceptViewRow, headRadixValue, unaryNfaConfig_state, unaryViewDigitCode_eq]

private theorem acceptLegalFactor_iff {k q n : ℕ} (u : UnaryNfaVertex k q n)
    (a : HolzerAction k q) (i : Fin k) :
    acceptLegalFactor k n u.val (layerGapActionEquiv k q a).val i.val = 1 ↔
      (unaryNfaView u i = .left → a.2 i ≠ .left) ∧
        (unaryNfaView u i = .right → a.2 i ≠ .right) := by
  unfold acceptLegalFactor
  simp only [← unaryViewDigitCode_eq u i, acceptAction_digit a i]
  cases unaryNfaView u i <;> cases a.2 i <;> simp [unaryNfaViewDigit, unaryNfaMotionDigit]

private theorem acceptActionRaw_snoc (k n code u j : ℕ) :
    acceptActionRaw k (Fin.snoc ![n, code, u] j) =
      (if 0 < j then 1 else 0) *
        ((Nat.unpair (Nat.unpair code).2).2 /
          2 ^ ((Nat.unpair code).1 + (j - 1 +
            ((Nat.unpair code).1 * 3 ^ k) * acceptViewRow k n u)) % 2) *
        ∏ i : Fin k, acceptLegalFactor k n u (j - 1) i.val := by
  have h₀ : (Fin.snoc ![n, code, u] j : Fin 4 → ℕ) 0 = n := rfl
  have h₁ : (Fin.snoc ![n, code, u] j : Fin 4 → ℕ) 1 = code := rfl
  have h₂ : (Fin.snoc ![n, code, u] j : Fin 4 → ℕ) 2 = u := rfl
  have h₃ : (Fin.snoc ![n, code, u] j : Fin 4 → ℕ) 3 = j := rfl
  simp only [acceptActionRaw, h₀, h₁, h₂, h₃]

private theorem acceptActionTest_nonzero {k n code u j : ℕ}
    (h : acceptActionTest k (Fin.snoc ![n, code, u] j) ≠ 0) : 0 < j := by
  by_cases hp : 0 < j
  · exact hp
  · have hj : j = 0 := by omega
    subst j
    have hz : acceptActionTest k (Fin.snoc ![n, code, u] 0) = 0 := by
      unfold acceptActionTest
      rw [acceptActionRaw_snoc]
      simp
    exact (h hz).elim

private theorem acceptActionTest_action (k n code : ℕ)
    (u : UnaryNfaVertex k (unaryNfaDecode k code).1 n)
    (a : HolzerAction k (unaryNfaDecode k code).1) (hq : 0 < (Nat.unpair code).1) :
    acceptActionTest k (Fin.snoc ![n, code, u.val] ((layerGapActionEquiv k
      (unaryNfaDecode k code).1 a).val + 1)) ≠ 0 ↔ unaryNfaEnabled (unaryNfaDecode k code).2 u a = true := by
  let j := (layerGapActionEquiv k (unaryNfaDecode k code).1 a).val
  have hcount := unaryNfaDecode_state_count (k := k) hq
  have hoffset :
      (Nat.unpair code).1 + (j + ((Nat.unpair code).1 * 3 ^ k) * acceptViewRow k n u.val) =
        unaryNfaTableAddress (unaryNfaConfig u).state (unaryNfaView u) a := by
    rw [← hcount, acceptViewRow_eq u]
    simp only [j, acceptAction_number, unaryNfaTableAddress]
  unfold acceptActionTest
  rw [acceptActionRaw_snoc]
  change (if ((if 0 < j + 1 then 1 else 0) * _ * _) = 1 then 1 else 0) ≠ 0 ↔ _
  rw [acceptTest_ne_zero, if_pos (Nat.zero_lt_succ j), show j + 1 - 1 = j by omega, hoffset]
  simp only [Nat.one_mul, unaryNfaNatMul_eq_one_iff, finprod_nat_one_iff,
    unaryNfaEnabled, Bool.and_eq_true_iff, decide_eq_true_iff, unaryNfaDecode_instruction_iff,
    hq, true_and]
  constructor
  · rintro ⟨hbit, hlegal⟩
    exact ⟨hbit, fun i => (acceptLegalFactor_iff u a i).mp (hlegal i)⟩
  · rintro ⟨hbit, hlegal⟩
    exact ⟨hbit, fun i => (acceptLegalFactor_iff u a i).mpr (hlegal i)⟩

private theorem acceptSearch_zero_iff (k n code u : ℕ) :
    holzerIndexSearch (acceptActionBound k) (acceptActionTest k) ![n, code, u] = 0 ↔
      ¬ ∃ j, j ≤ (Nat.unpair code).1 * 3 ^ k ∧
        acceptActionTest k (Fin.snoc ![n, code, u] j) ≠ 0 := by
  classical
  unfold holzerIndexSearch
  change (if h : ∃ j, j ≤ (Nat.unpair code).1 * 3 ^ k ∧
        acceptActionTest k (Fin.snoc ![n, code, u] j) ≠ 0 then Nat.find h else 0) = 0 ↔ _
  split
  · rename_i h
    have hp := acceptActionTest_nonzero (Nat.find_spec h).2
    exact ⟨fun hz => (Nat.ne_of_gt hp hz).elim, fun hn => (hn h).elim⟩
  · rename_i hn
    exact ⟨fun _ => hn, fun _ => rfl⟩

private theorem acceptSearch_found_iff (k n code : ℕ)
    (u : UnaryNfaVertex k (unaryNfaDecode k code).1 n) (hq : 0 < (Nat.unpair code).1) :
    (∃ j, j ≤ (Nat.unpair code).1 * 3 ^ k ∧
        acceptActionTest k (Fin.snoc ![n, code, u.val] j) ≠ 0) ↔
      ∃ a, unaryNfaEnabled (unaryNfaDecode k code).2 u a = true := by
  let q := (unaryNfaDecode k code).1
  let e := layerGapActionEquiv k q
  have hcount : q = (Nat.unpair code).1 := unaryNfaDecode_state_count hq
  constructor
  · rintro ⟨j, hj, ht⟩
    have hp := acceptActionTest_nonzero ht
    have hi : j - 1 < q * 3 ^ k := by
      rw [hcount]
      omega
    let i : Fin (q * 3 ^ k) := ⟨j - 1, hi⟩
    let a := e.symm i
    have he : (e a).val + 1 = j := by
      change (e (e.symm i)).val + 1 = j
      rw [e.apply_symm_apply]
      change j - 1 + 1 = j
      omega
    rw [← he] at ht
    exact ⟨a, (acceptActionTest_action k n code u a hq).mp ht⟩
  · rintro ⟨a, ha⟩
    refine ⟨(e a).val + 1, ?_, (acceptActionTest_action k n code u a hq).mpr ha⟩
    rw [← hcount]
    exact Nat.succ_le_of_lt (e a).isLt

private theorem acceptSearch_blocked_iff (k n code : ℕ)
    (u : UnaryNfaVertex k (unaryNfaDecode k code).1 n) (hq : 0 < (Nat.unpair code).1) :
    holzerIndexSearch (acceptActionBound k) (acceptActionTest k) ![n, code, u.val] = 0 ↔
      Bool.not ((layerGapAllActions k (unaryNfaDecode k code).1).any
        (unaryNfaEnabled (unaryNfaDecode k code).2 u)) = true := by
  have hany : (layerGapAllActions k (unaryNfaDecode k code).1).any
      (unaryNfaEnabled (unaryNfaDecode k code).2 u) = true ↔
      ∃ a, unaryNfaEnabled (unaryNfaDecode k code).2 u a = true := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩,
      fun ⟨a, ha⟩ => ⟨a, layerGapAllActions_mem a, ha⟩⟩
  rw [acceptSearch_zero_iff, acceptSearch_found_iff k n code u hq, ← hany]
  cases (layerGapAllActions k (unaryNfaDecode k code).1).any
    (unaryNfaEnabled (unaryNfaDecode k code).2 u) <;> simp

/-- At every valid decoded vertex, the numerical query agrees with
the graph's blocked-final test. The default zero-state-field encoding
also agrees because its decoded machine has no final states. -/
theorem unaryNfaAcceptIndicator_iff (k n code : ℕ)
    (u : UnaryNfaVertex k (unaryNfaDecode k code).1 n) :
    unaryNfaAcceptIndicator k ![n, code, u.val] = 1 ↔
      unaryNfaAcceptQuery (unaryNfaDecode k code).2 n u = true := by
  rw [unaryNfaAcceptQuery, Bool.and_eq_true_iff, decide_eq_true_iff,
    unaryNfaDecode_state_mem_iff]
  change ((if 0 < (Nat.unpair code).1 then 1 else 0) *
      ((Nat.unpair (Nat.unpair code).2).2 / 2 ^ (u.val / (n + 2) ^ k) % 2) *
      (if holzerIndexSearch (acceptActionBound k) (acceptActionTest k) ![n, code, u.val] = 0
        then 1 else 0)) = 1 ↔ _
  simp only [unaryNfaNatMul_eq_one_iff, acceptTest_eq_one, ← unaryNfaConfig_state u]
  exact and_congr_right (fun h => acceptSearch_blocked_iff k n code u h.1)

private theorem unaryNfaAcceptIndicator_le_one (k : ℕ) (a : Fin 3 → ℕ) :
    unaryNfaAcceptIndicator k a ≤ 1 := by
  have hb : (Nat.unpair (Nat.unpair (a 1)).2).2 /
      2 ^ (a 2 / (a 0 + 2) ^ k) % 2 ≤ 1 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  simp only [unaryNfaAcceptIndicator]
  split_ifs <;> simp_all

/-- The register-call convention reads a successful final query as
a nonzero result. -/
theorem unaryNfaAcceptIndicator_nonzero_iff (k n code : ℕ)
    (u : UnaryNfaVertex k (unaryNfaDecode k code).1 n) :
    unaryNfaAcceptIndicator k ![n, code, u.val] ≠ 0 ↔
      unaryNfaAcceptQuery (unaryNfaDecode k code).2 n u = true := by
  refine Iff.trans ?_ (unaryNfaAcceptIndicator_iff k n code u)
  have hb := unaryNfaAcceptIndicator_le_one k ![n, code, u.val]
  constructor
  · intro h
    omega
  · intro h
    rw [h]
    exact one_ne_zero


end

end Agafonov.Closing.Holzer2
