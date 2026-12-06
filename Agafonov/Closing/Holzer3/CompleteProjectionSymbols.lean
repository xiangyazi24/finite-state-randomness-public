module
public import Agafonov.Closing.Holzer3.CompleteRegisterOperations
public import Agafonov.Holzer.UniformIndexedArithmetic
public import Agafonov.Holzer.UniformStreamCodes
@[expose] public section

/-!
# Addressing literals of a projected word

Holzer (2002), Lemma 7 and Corollary 9. A virtual marked symbol can
be obtained by one numerical address calculation, one actual tape
read, and a finite tag indicating marker, constant or signed literal.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

/-- The length-regular word defined by the indexed literal selectors. -/
def completeProjectionWord (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ) (w : List Bool) : List Bool :=
  List.ofFn (fun j : Fin (m w.length) =>
    (holzerIndexedProjectionLiterals m ell w.length j).eval (HolzerBPInput w))

/-- The projection has the specified length, independently of the actual letters. -/
@[simp] theorem completeProjectionWord_length (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ)
    (w : List Bool) : (completeProjectionWord m ell w).length = m w.length := by
  simp [completeProjectionWord]

/-- The low bit of a literal code is its sign, so dividing by two
produces the marked input address for a nonconstant literal. -/
def completeLiteralAddress (ell : ℕ → ℕ → ℕ) (n p : ℕ) : ℕ := ell n (p-1) / 2

/-- Tags 0 and 1 are the virtual markers, 2 and 3 the constant bits,
4 and 5 the positive and negative literals. -/
def completeLiteralTag (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ) (n p : ℕ) : ℕ :=
  if p=0 then 0 else if p=m n+1 then 1
  else if ell n (p-1)<2 then ell n (p-1)+2 else 4+ell n (p-1)%2

/-- Interpretation after the actual symbol has been read. -/
def completeTaggedSymbol (tag : ℕ) (a : InputSymbol) : InputSymbol :=
  match tag with
  | 0 => .leftEnd
  | 1 => .rightEnd
  | 2 => .bit false
  | 3 => .bit true
  | 4 => match a with | .bit b => .bit b | _ => .bit false
  | _ => match a with | .bit b => .bit (!b) | _ => .bit false

/-- The literal tag belongs to the fixed six-element control alphabet. -/
theorem completeLiteralTag_bound (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ) (n p : ℕ) :
    completeLiteralTag m ell n p ≤ 5 := by
  unfold completeLiteralTag
  split_ifs <;> omega

/-- Valid numerical selectors yield a marked physical address below the input right marker. -/
theorem completeLiteralAddress_bound (ell : ℕ → ℕ → ℕ)
    (hb : ∀ n p, ell n p ≤ 2*n+1) (n p : ℕ) : completeLiteralAddress ell n p ≤ n := by
  unfold completeLiteralAddress
  have h := hb n (p-1)
  omega

private theorem completeSelector_reg (ell : ℕ → ℕ → ℕ) (he : HolzerIndexedBinary ell) :
    RegComp 2 (fun a => ell (a 0) (a 1-1)) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp2 (regComp_of_lindexed he)
    (RegComp.coord 2 0) (RegComp.sub (RegComp.coord 2 1) (RegComp.const 2 1)))

/-- The physical cell address is register computable. -/
theorem completeLiteralAddress_reg (ell : ℕ → ℕ → ℕ) (he : HolzerIndexedBinary ell) :
    RegComp 2 (fun a => completeLiteralAddress ell (a 0) (a 1)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.div (completeSelector_reg ell he) (RegComp.const 2 2))

/-- The finite literal classification is register computable; indicator
arithmetic handles the branches without any inspection of the input. -/
theorem completeLiteralTag_reg (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ)
    (hm : HolzerIndexedUnary m) (he : HolzerIndexedBinary ell) :
    RegComp 2 (fun a => completeLiteralTag m ell (a 0) (a 1)) := by
  have hL := completeSelector_reg ell he
  have hM : RegComp 2 (fun a => m (a 0)) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp (regComp_of_lindexed hm)
      (fun _ : Fin 1 => RegComp.coord 2 0))
  have hleft := RegComp.indEq (RegComp.coord 2 1) (RegComp.const 2 0)
  have hright := RegComp.indEq (RegComp.coord 2 1) (RegComp.add hM (RegComp.const 2 1))
  have hsmall := RegComp.indLt hL (RegComp.const 2 2)
  have hconst := RegComp.mul hsmall hL
  have hvar := RegComp.mul (RegComp.sub (RegComp.const 2 1) hsmall)
    (RegComp.add (RegComp.const 2 2) (RegComp.mod hL (RegComp.const 2 2)))
  have htag := RegComp.add (RegComp.const 2 2) (RegComp.add hconst hvar)
  refine RegComp.of_eq (fun a => ?_) (RegComp.add hright
    (RegComp.mul (RegComp.sub (RegComp.sub (RegComp.const 2 1) hleft) hright) htag))
  by_cases hl : a 1=0
  · simp [completeLiteralTag,hl]
  · by_cases hr : a 1=m (a 0)+1
    · simp [completeLiteralTag,hr]
    · by_cases hs : ell (a 0) (a 1-1)<2
      · simp only [completeLiteralTag,ite_eq_right hl,ite_eq_right hr,ite_eq_left hs,Nat.sub_zero,
          Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
        exact Nat.add_comm _ _
      · simp [completeLiteralTag,hl,hr,hs]; omega

private theorem completeDecode_code {n c : ℕ} {l : HolzerGapLiteral n}
    (h : holzerDecodeLiteral n c = some l) : holzerLiteralCode l = c := by
  cases c with
  | zero =>
    have he : HolzerGapLiteral.const false = l := Option.some.inj h
    subst l
    rfl
  | succ c =>
    cases c with
    | zero =>
      have he : HolzerGapLiteral.const true = l := Option.some.inj h
      subst l
      rfl
    | succ c =>
      change (if hh : c/2<n then
        some (HolzerGapLiteral.literal ⟨c/2,hh⟩ (decide (c%2=0))) else none) = some l at h
      split at h
      · rename_i hh
        have he := Option.some.inj h
        subst l
        by_cases hz : c%2=0
        · simp [hz,holzerLiteralCode]; omega
        · simp [hz,holzerLiteralCode]; omega
      · cases h

private theorem completePaddedRead_bit (w : List Bool) (i : Fin w.length) :
    uniformPaddedRead w (i.val+1) = .bit (HolzerBPInput w i) := by
  have hi := i.isLt
  unfold uniformPaddedRead
  simp [HolzerRead,HolzerBPInput,headMarkInput,Nat.ne_of_lt hi]

private theorem completeVirtualRead_bit (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ)
    (w : List Bool) (j : Fin (m w.length)) :
    uniformPaddedRead (completeProjectionWord m ell w) (j.val+1) =
      .bit ((holzerIndexedProjectionLiterals m ell w.length j).eval (HolzerBPInput w)) := by
  let i : Fin (completeProjectionWord m ell w).length := ⟨j.val,by simp⟩
  change uniformPaddedRead (completeProjectionWord m ell w) (i.val+1) = _
  rw [completePaddedRead_bit]
  simp [HolzerBPInput,completeProjectionWord,i]

/-- Reading by the numeric address and applying the finite tag gives
exactly the virtual marked input symbol on every valid virtual address. -/
theorem completeLiteralSymbol_correct (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ)
    (w : List Bool) (p : ℕ) (hp : p ≤ m w.length+1)
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j) = some l) :
    completeTaggedSymbol (completeLiteralTag m ell w.length p)
      (uniformPaddedRead w (completeLiteralAddress ell w.length p)) =
      uniformPaddedRead (completeProjectionWord m ell w) p := by
  by_cases h0 : p=0
  · subst p
    simp [completeLiteralTag,completeTaggedSymbol,uniformPaddedRead,HolzerRead,headMarkInput]
  · by_cases hr : p=m w.length+1
    · rw [hr]
      simp [completeLiteralTag,completeTaggedSymbol,uniformPaddedRead,HolzerRead,headMarkInput]
    · have hi : p-1<m w.length := by omega
      let j : Fin (m w.length) := ⟨p-1,hi⟩
      obtain ⟨l,hl⟩ := hv w.length j.val j.isLt
      have hcode : ell w.length (p-1) = holzerLiteralCode l := (completeDecode_code hl).symm
      have hpj : j.val+1=p := by dsimp [j]; omega
      rw [← hpj,completeVirtualRead_bit]
      rw [holzerIndexedProjectionLiterals_exact m ell w.length j l hl]
      rw [hpj]
      simp only [completeLiteralTag,ite_eq_right h0,ite_eq_right hr,completeLiteralAddress,hcode]
      cases l with
      | const b => cases b <;> rfl
      | literal i pos =>
        cases pos with
        | false =>
          have haddr : holzerLiteralCode (.literal i false) / 2 = i.val+1 := by
            simp only [holzerLiteralCode]; omega
          have hsmall : ¬ holzerLiteralCode (.literal i false)<2 := by simp only [holzerLiteralCode]; omega
          have hpar : holzerLiteralCode (.literal i false)%2=1 := by simp only [holzerLiteralCode]; omega
          rw [ite_eq_right hsmall,hpar,haddr,completePaddedRead_bit]
          rfl
        | true =>
          have haddr : holzerLiteralCode (.literal i true) / 2 = i.val+1 := by
            simp only [holzerLiteralCode]; omega
          have hsmall : ¬ holzerLiteralCode (.literal i true)<2 := by simp only [holzerLiteralCode]; omega
          have hpar : holzerLiteralCode (.literal i true)%2=0 := by simp only [holzerLiteralCode]; omega
          rw [ite_eq_right hsmall,hpar,haddr,completePaddedRead_bit]
          rfl

/-- A fixed radix-register degree covers both arithmetic programs
on every virtual input coordinate, and leaves room for all positions. -/
theorem completeProjection_capacity (m : ℕ → ℕ) (D e : ℕ)
    (hm : ∀ n, m n ≤ D*(n+1)^e) (a b : ℕ) :
    ∃ d : ℕ, ∀ n p, p≤m n+1 →
      rCap (![n,p] : Fin 2 → ℕ) a ≤ headCap n (d+1) ∧
      rCap (![n,p] : Fin 2 → ℕ) b ≤ headCap n (d+1) ∧ m n+2≤headCap n (d+1) := by
  let E := (D+1)+e+2
  let d := E*(a+1+b+1)
  refine ⟨d,fun n p hp => ?_⟩
  have hpow : 1 ≤ (n+1)^e := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have hb (u : ℕ) (hu : u≤m n+1) : n+u+5 ≤ (n+2)^E := by
    apply stream_poly_bound (D+1) e n u (by omega)
    rw [Nat.add_mul,one_mul]
    have hmn := hm n
    omega
  have hR (u : ℕ) (hu : u≤m n+1) : rBase (![n,u] : Fin 2 → ℕ) ≤ (n+2)^E := by
    rw [rBase_pair]
    exact hb u hu
  have hC (c : ℕ) (hc : c+1 ≤ a+1+b+1) : rCap (![n,p] : Fin 2 → ℕ) c ≤ headCap n (d+1) := by
    unfold rCap headCap
    calc rBase (![n,p] : Fin 2 → ℕ) ^ (c+1) ≤ ((n+2)^E)^(c+1) :=
          Nat.pow_le_pow_left (hR p hp) _
      _ = (n+2)^(E*(c+1)) := (pow_mul _ _ _).symm
      _ ≤ (n+2)^(d+1) := Nat.pow_le_pow_right (by omega)
          (Nat.le_succ_of_le (Nat.mul_le_mul_left E hc))
  refine ⟨hC a (by omega),hC b (by omega),?_⟩
  have hbase := hb (m n+1) le_rfl
  have he : E ≤ d+1 := by
    unfold d
    have h := Nat.mul_le_mul_left E (show 1 ≤ a+1+b+1 by omega)
    simpa using Nat.le_succ_of_le h
  exact (show m n+2≤(n+2)^E by omega).trans
    (Nat.pow_le_pow_right (by omega) he)

end Agafonov.Closing.Holzer3
