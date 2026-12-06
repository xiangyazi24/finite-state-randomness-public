module
public import Agafonov.Holzer.UniformRegDivision
@[expose] public section

/-!
# Virtual input and callback contracts

Holzer (2002), Theorem 6 and Lemma 7. A virtual word is represented by
an ordinary finite word whose length and letters may depend on the actual
input and on a fixed tuple of preserved numeric parameters. The callback
contract records totality, determinism, framing, and exact marker semantics.
-/

namespace Agafonov.Holzer

/-- The marked symbol at an address of a finite virtual word.
Addresses outside the tape have a harmless default. -/
def uniformVirtualSymbol (v : List Bool) (i : ℕ) : HolzerTapeSym Bool :=
  if hleft : i = 0 then .left
  else if hright : i = v.length + 1 then .right
  else if hinside : i ≤ v.length then
    .letter (v[i - 1]'(by omega))
  else .left

/-- Address zero is the left marker (Holzer, §2). -/
theorem uniformVirtualSymbol_left (v : List Bool) :
    uniformVirtualSymbol v 0 = .left := by
  simp [uniformVirtualSymbol]

/-- The address immediately after the last letter is the right marker
(Holzer, §2). -/
theorem uniformVirtualSymbol_right (v : List Bool) :
    uniformVirtualSymbol v (v.length + 1) = .right := by
  simp [uniformVirtualSymbol]

/-- Every interior address reads the corresponding ordinary letter
(Holzer, §2). -/
theorem uniformVirtualSymbol_interior (v : List Bool) {i : ℕ}
    (hpos : 0 < i) (hlen : i ≤ v.length) :
    uniformVirtualSymbol v i = .letter (v[i - 1]'(by omega)) := by
  have hleft : i ≠ 0 := by omega
  have hright : i ≠ v.length + 1 := by omega
  simp [uniformVirtualSymbol, hleft, hright, hlen]

/-- A virtual word is an ordinary word selected by a fixed tuple of
numeric parameters. Its length is the length of that selected word. -/
structure UniformVirtualWord (m : ℕ) where
  bits : List Bool → (Fin m → ℕ) → List Bool

namespace UniformVirtualWord

/-- The virtual input length. -/
def length {m : ℕ} (S : UniformVirtualWord m)
    (w : List Bool) (a : Fin m → ℕ) : ℕ :=
  (S.bits w a).length

/-- The marked virtual input symbol at a numeric address. -/
def symbol {m : ℕ} (S : UniformVirtualWord m)
    (w : List Bool) (a : Fin m → ℕ) (i : ℕ) : HolzerTapeSym Bool :=
  uniformVirtualSymbol (S.bits w a) i

/-- The virtual input begins with its left marker. -/
theorem symbol_left {m : ℕ} (S : UniformVirtualWord m)
    (w : List Bool) (a : Fin m → ℕ) :
    S.symbol w a 0 = .left := by
  change uniformVirtualSymbol (S.bits w a) 0 = .left
  exact uniformVirtualSymbol_left _

/-- The virtual input ends with its right marker. -/
theorem symbol_right {m : ℕ} (S : UniformVirtualWord m)
    (w : List Bool) (a : Fin m → ℕ) :
    S.symbol w a (S.length w a + 1) = .right := by
  change uniformVirtualSymbol (S.bits w a)
    ((S.bits w a).length + 1) = .right
  exact uniformVirtualSymbol_right _

/-- Interior virtual addresses read the corresponding bit. -/
theorem symbol_interior {m : ℕ} (S : UniformVirtualWord m)
    (w : List Bool) (a : Fin m → ℕ) {i : ℕ}
    (hpos : 0 < i) (hlen : i ≤ S.length w a) :
    S.symbol w a i =
      .letter ((S.bits w a)[i - 1]'(by
        have h := hlen
        simp only [UniformVirtualWord.length] at h
        omega)) := by
  change uniformVirtualSymbol (S.bits w a) i = _
  have hlen' : i ≤ (S.bits w a).length := hlen
  exact uniformVirtualSymbol_interior _ hpos hlen'

end UniformVirtualWord

/-- A deterministic callback reads the virtual symbol selected by its
address register. It preserves the address and all parameter registers,
resets its declared spare register, and frames every head outside its
declared touched set (Holzer, Lemma 7).

The separate totality field is intentional: an exact successful-execution
iff alone does not imply that a successful execution exists. -/
structure UniformVirtualCallback (K d m : ℕ)
    (S : UniformVirtualWord m) where
  address : HeadReg K d
  spare : HeadReg K d
  parameters : UniformRegLayout K d m
  touched : Set (Fin K)
  program : HeadProg K (HolzerTapeSym Bool)
  deterministic : HeadDet program
  address_touched : ∀ j, address j ∈ touched
  spare_touched : ∀ j, spare j ∈ touched
  total : ∀ (w : List Bool) (p : HeadPos K w.length) (i : ℕ),
    headRegValue address p = i →
    i ≤ S.length w (parameters.values p) + 1 →
    headRegValue spare p = 0 →
    ∃ q, HeadExec w program p
      (S.symbol w (parameters.values p) i) q
  contract : ∀ (w : List Bool) (p : HeadPos K w.length) (i : ℕ)
      (s : HolzerTapeSym Bool) (q : HeadPos K w.length),
    headRegValue address p = i →
    i ≤ S.length w (parameters.values p) + 1 →
    headRegValue spare p = 0 →
    (HeadExec w program p s q ↔
      s = S.symbol w (parameters.values p) i ∧
      HeadFrame touched p q ∧
      headRegValue address q = i ∧
      (∀ j, headRegValue (parameters.reg j) q =
        headRegValue (parameters.reg j) p) ∧
      headRegValue spare q = 0)

/-- The callback is syntactically deterministic on all entries. -/
theorem uniformVirtualCallback_deterministic
    {K d m : ℕ} {S : UniformVirtualWord m}
    (C : UniformVirtualCallback K d m S) :
    HeadDet C.program :=
  C.deterministic

/-- The callback has a successful return on every valid address with
zero spare. -/
theorem uniformVirtualCallback_total
    {K d m : ℕ} {S : UniformVirtualWord m}
    (C : UniformVirtualCallback K d m S)
    (w : List Bool) (p : HeadPos K w.length) (i : ℕ)
    (hi : headRegValue C.address p = i)
    (hb : i ≤ S.length w (C.parameters.values p) + 1)
    (hz : headRegValue C.spare p = 0) :
    ∃ q, HeadExec w C.program p
      (S.symbol w (C.parameters.values p) i) q :=
  C.total w p i hi hb hz

/-- Exact successful callback executions, including all framing and
register-preservation conditions. -/
theorem uniformVirtualCallback_exec_iff
    {K d m : ℕ} {S : UniformVirtualWord m}
    (C : UniformVirtualCallback K d m S)
    (w : List Bool) (p : HeadPos K w.length) (i : ℕ)
    (s : HolzerTapeSym Bool) (q : HeadPos K w.length)
    (hi : headRegValue C.address p = i)
    (hb : i ≤ S.length w (C.parameters.values p) + 1)
    (hz : headRegValue C.spare p = 0) :
    HeadExec w C.program p s q ↔
      s = S.symbol w (C.parameters.values p) i ∧
      HeadFrame C.touched p q ∧
      headRegValue C.address q = i ∧
      (∀ j, headRegValue (C.parameters.reg j) q =
        headRegValue (C.parameters.reg j) p) ∧
      headRegValue C.spare q = 0 :=
  C.contract w p i s q hi hb hz


end Agafonov.Holzer
