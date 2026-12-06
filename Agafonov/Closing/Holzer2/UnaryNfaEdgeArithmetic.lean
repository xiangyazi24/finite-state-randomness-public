module
public import Agafonov.Closing.Holzer2.UnaryNfaGraph
public import Agafonov.Closing.Holzer2.UnaryNfaRegisterArithmetic
@[expose] public section

/-!
# Register arithmetic for universal unary configuration edges

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 1.
A source and destination determine a unique candidate action. Its
mask address uses only fixed-radix fields and bounded shift routines.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open scoped BigOperators

/-- A marked head position is one fixed-radix field. -/
def unaryVertexPosition (k n vertex i : ℕ) : ℕ :=
  ((vertex % (n + 2) ^ k) / (n + 2) ^ i) % (n + 2)

/-- Encode a unary marked observation as a trit. -/
def unaryViewDigitCode (n p : ℕ) : ℕ :=
  if p = 0 then 0 else if p = n + 1 then 2 else 1

def moveDigit (p q : ℕ) : ℕ :=
  if q < p then 0 else if p < q then 2 else 1

def edgeAddress (k q n u v : ℕ) : ℕ :=
  let a := (∑ i : Fin k, moveDigit (unaryVertexPosition k n u i.val) (unaryVertexPosition k n v i.val) * 3 ^ i.val) +
    3 ^ k * (v / (n + 2) ^ k)
  let row := (∑ i : Fin k, unaryViewDigitCode n (unaryVertexPosition k n u i.val) * 3 ^ i.val) +
    3 ^ k * (u / (n + 2) ^ k)
  q + (a + (q * 3 ^ k) * row)

def shortMotion (k n u v : ℕ) (i : Fin k) : ℕ :=
  let p := unaryVertexPosition k n u i.val
  let q := unaryVertexPosition k n v i.val
  (if p < q + 2 then 1 else 0) * (if q < p + 2 then 1 else 0)

/-- The input tuple for the register edge test holds length, code,
source index, and destination index in that order (Monien, Lemma 1). -/
def unaryNfaEdgeIndicator (k : ℕ) (a : Fin 4 → ℕ) : ℕ :=
  let code := Nat.unpair (a 1)
  let mask := (Nat.unpair code.2).2
  let index := edgeAddress k code.1 (a 0) (a 2) (a 3)
  (if 0 < code.1 then 1 else 0) * (mask / 2 ^ index % 2) *
    ∏ i : Fin k, shortMotion k (a 0) (a 2) (a 3) i

/-- Register functions are closed under a fixed finite product. -/
theorem regComp_finprod {r n : ℕ} {f : Fin n → (Fin r → ℕ) → ℕ}
    (h : ∀ i, RegComp r (f i)) : RegComp r (fun a => ∏ i, f i a) := by
  induction n with
  | zero => simpa using RegComp.const r 1
  | succ n ih =>
    have hrec := ih (f := fun i : Fin n => f i.castSucc) (fun i => h i.castSucc)
    exact RegComp.of_eq (fun a => (Fin.prod_univ_castSucc (fun i => f i a)).symm)
      (RegComp.mul hrec (h (Fin.last n)))

/-- The coordinate digit is register computable. -/
theorem regComp_unaryVertexPosition {r : ℕ} {n v : (Fin r → ℕ) → ℕ}
    (k i : ℕ) (hn : RegComp r n) (hv : RegComp r v) :
    RegComp r (fun a => unaryVertexPosition k (n a) (v a) i) := by
  have hb := RegComp.add hn (RegComp.const r 2)
  exact RegComp.mod (RegComp.div (RegComp.mod hv (RegComp.powc hb k)) (RegComp.powc hb i)) hb

/-- The numerical edge test has a polynomially bounded register
implementation (Monien, Lemma 1). -/
theorem regComp_unaryNfaEdgeIndicator (k : ℕ) : RegComp 4 (unaryNfaEdgeIndicator k) := by
  have hn := RegComp.coord 4 0
  have he := RegComp.coord 4 1
  have hu := RegComp.coord 4 2
  have hv := RegComp.coord 4 3
  have hq := regComp_unaryNfaUnpairLeft he
  have hmask := regComp_unaryNfaUnpairRight (regComp_unaryNfaUnpairRight he)
  have hpu (i : Fin k) := regComp_unaryVertexPosition k i.val hn hu
  have hpv (i : Fin k) := regComp_unaryVertexPosition k i.val hn hv
  have hrow := RegComp.finsum (fun i : Fin k => RegComp.mul
    (RegComp.ite (RegComp.indEq (hpu i) (RegComp.const 4 0)) (RegComp.const 4 0)
      (RegComp.ite (RegComp.indEq (hpu i) (RegComp.add hn (RegComp.const 4 1)))
        (RegComp.const 4 2) (RegComp.const 4 1))) (RegComp.const 4 (3 ^ i.val)))
  have hmotion := RegComp.finsum (fun i : Fin k => RegComp.mul
    (RegComp.ite (RegComp.indLt (hpv i) (hpu i)) (RegComp.const 4 0)
      (RegComp.ite (RegComp.indLt (hpu i) (hpv i))
        (RegComp.const 4 2) (RegComp.const 4 1))) (RegComp.const 4 (3 ^ i.val)))
  have hradix := RegComp.powc (RegComp.add hn (RegComp.const 4 2)) k
  have hthree := RegComp.const 4 (3 ^ k)
  have hi := RegComp.add hq (RegComp.add
    (RegComp.add hmotion (RegComp.mul hthree (RegComp.div hv hradix)))
    (RegComp.mul (RegComp.mul hq hthree)
      (RegComp.add hrow (RegComp.mul hthree (RegComp.div hu hradix)))))
  have hshort := regComp_finprod (fun i : Fin k => RegComp.mul
    (RegComp.indLt (hpu i) (RegComp.add (hpv i) (RegComp.const 4 2)))
    (RegComp.indLt (hpv i) (RegComp.add (hpu i) (RegComp.const 4 2))))
  exact RegComp.mul (RegComp.mul (RegComp.indLt (RegComp.const 4 0) hq)
    (regComp_unaryNfaBit hmask hi)) hshort

/-- The trit computation agrees with the decoded observation. -/
theorem unaryViewDigitCode_eq {k q n : ℕ} (u : UnaryNfaVertex k q n) (i : Fin k) :
    (unaryNfaViewDigit (unaryNfaView u i)).val = unaryViewDigitCode n (unaryVertexPosition k n u.val i.val) := by
  unfold unaryVertexPosition
  rw [← unaryNfaConfig_pos u i]
  simp only [unaryNfaView, unaryViewDigitCode]
  split_ifs <;> rfl

private theorem moveDigit_eq (p v : ℕ) :
    (unaryNfaMotionDigit (unaryNfaDirection p v)).val = moveDigit p v := by
  unfold unaryNfaDirection moveDigit
  split_ifs <;> rfl

private theorem edgeAddress_eq {k q n : ℕ} (u v : UnaryNfaVertex k q n) :
    unaryNfaTableAddress (unaryNfaConfig u).state (unaryNfaView u) (unaryNfaEdgeAction u v) =
      edgeAddress k q n u.val v.val := by
  simp only [unaryNfaTableAddress, unaryNfaEdgeAction, headRadixValue, unaryNfaConfig_state,
    moveDigit_eq, unaryViewDigitCode_eq, unaryNfaConfig_pos, unaryVertexPosition, edgeAddress]

private theorem closePosition_iff (p v : ℕ) :
    (v : ℤ) = (p : ℤ) + HolzerOffset (unaryNfaDirection p v) ↔
      p < v + 2 ∧ v < p + 2 := by
  unfold unaryNfaDirection
  split_ifs <;> simp only [HolzerOffset] <;> omega

/-- Two natural factors multiply to one exactly when both are one. -/
theorem unaryNfaNatMul_eq_one_iff {a b : ℕ} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have hpos : 0 < (1 : ℕ) := by decide
    have ha := Nat.le_of_dvd hpos (show a ∣ 1 from ⟨b, h.symm⟩)
    have hb := Nat.le_of_dvd hpos (show b ∣ 1 from ⟨a, by rw [Nat.mul_comm, h]⟩)
    have ha₀ : a ≠ 0 := by
      intro hz
      simp [hz] at h
    have hb₀ : b ≠ 0 := by
      intro hz
      simp [hz] at h
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem natTest_eq_one (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

/-- A product of natural numbers is one exactly when each factor is one. -/
theorem finprod_nat_one_iff {n : ℕ} (f : Fin n → ℕ) :
    (∏ i, f i) = 1 ↔ ∀ i, f i = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, unaryNfaNatMul_eq_one_iff, ih, Fin.forall_fin_succ]

private theorem shortMotion_iff {k q n : ℕ} (u v : UnaryNfaVertex k q n) (i : Fin k) :
    shortMotion k n u.val v.val i = 1 ↔
      Int.ofNat ((unaryNfaConfig v).pos i).val = Int.ofNat ((unaryNfaConfig u).pos i).val +
        HolzerOffset ((unaryNfaEdgeAction u v).2 i) := by
  let p := ((unaryNfaConfig u).pos i).val
  let q' := ((unaryNfaConfig v).pos i).val
  change _ ↔ (q' : ℤ) = (p : ℤ) + HolzerOffset (unaryNfaDirection p q')
  have hp : unaryVertexPosition k n u.val i.val = p := (unaryNfaConfig_pos u i).symm
  have hq : unaryVertexPosition k n v.val i.val = q' := (unaryNfaConfig_pos v i).symm
  rw [closePosition_iff]
  simp only [shortMotion, hp, hq, unaryNfaNatMul_eq_one_iff, natTest_eq_one]

private theorem edgeMotion_legal {k q n : ℕ} (u v : UnaryNfaVertex k q n)
    (hm : ∀ i : Fin k, Int.ofNat ((unaryNfaConfig v).pos i).val =
      Int.ofNat ((unaryNfaConfig u).pos i).val + HolzerOffset ((unaryNfaEdgeAction u v).2 i)) :
    ∀ i : Fin k, (unaryNfaView u i = .left → (unaryNfaEdgeAction u v).2 i ≠ .left) ∧
      (unaryNfaView u i = .right → (unaryNfaEdgeAction u v).2 i ≠ .right) := by
  intro i
  let p := ((unaryNfaConfig u).pos i).val
  let q' := ((unaryNfaConfig v).pos i).val
  have hi : (q' : ℤ) = (p : ℤ) + HolzerOffset ((unaryNfaEdgeAction u v).2 i) := hm i
  have hv : q' < n + 2 := ((unaryNfaConfig v).pos i).isLt
  have hleft : unaryNfaView u i = .left ↔ p = 0 := by
    change (if p = 0 then HolzerTapeSym.left else if p = n + 1 then HolzerTapeSym.right
      else HolzerTapeSym.letter (0 : Fin 1)) = HolzerTapeSym.left ↔ p = 0
    split_ifs <;> simp_all
  have hright : unaryNfaView u i = .right ↔ p = n + 1 := by
    change (if p = 0 then HolzerTapeSym.left else if p = n + 1 then HolzerTapeSym.right
      else HolzerTapeSym.letter (0 : Fin 1)) = HolzerTapeSym.right ↔ p = n + 1
    split_ifs <;> simp_all
  constructor
  · intro hl hp
    rw [hp, HolzerOffset, hleft.mp hl] at hi
    omega
  · intro hr hp
    rw [hp, HolzerOffset, hright.mp hr] at hi
    omega

/-- A positive state count is preserved by table decoding. -/
theorem unaryNfaDecode_state_count {k code : ℕ} (h : 0 < (Nat.unpair code).1) :
    (unaryNfaDecode k code).1 = (Nat.unpair code).1 := by
  simp only [unaryNfaDecode, dite_eq_left h]

/-- The register edge indicator agrees with the actual unary graph at
all valid source and destination codes (Monien, Lemma 1). -/
theorem unaryNfaEdgeIndicator_iff (k n code : ℕ)
    (u v : UnaryNfaVertex k (unaryNfaDecode k code).1 n) :
    unaryNfaEdgeIndicator k ![n, code, u.val, v.val] = 1 ↔
      unaryNfaEdge (unaryNfaDecode k code).2 n u v = true := by
  change (if 0 < (Nat.unpair code).1 then 1 else 0) *
      ((Nat.unpair (Nat.unpair code).2).2 /
        2 ^ edgeAddress k (Nat.unpair code).1 n u.val v.val % 2) *
      (∏ i : Fin k, shortMotion k n u.val v.val i) = 1 ↔ _
  simp only [unaryNfaNatMul_eq_one_iff, natTest_eq_one, finprod_nat_one_iff, shortMotion_iff,
    unaryNfaEdge, unaryNfaEnabled, Bool.and_eq_true_iff, decide_eq_true_iff,
    unaryNfaDecode_instruction_iff]
  constructor
  · rintro ⟨⟨hq, hm⟩, hmotion⟩
    have he := (edgeAddress_eq u v).trans
      (congrArg (fun q => edgeAddress k q n u.val v.val) (unaryNfaDecode_state_count hq))
    exact ⟨⟨⟨hq, by rwa [he]⟩, edgeMotion_legal u v hmotion⟩, hmotion⟩
  · rintro ⟨⟨⟨hq, hm⟩, _⟩, hmotion⟩
    have he := (edgeAddress_eq u v).trans
      (congrArg (fun q => edgeAddress k q n u.val v.val) (unaryNfaDecode_state_count hq))
    exact ⟨⟨hq, by rwa [he] at hm⟩, hmotion⟩


end Agafonov.Closing.Holzer2
