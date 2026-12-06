module
public import Agafonov.Holzer.UniformRegToIndexed
public import Agafonov.Holzer.UniformRegSearch
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Register predicates with a private workspace

Immerman, *Nondeterministic Space Is Closed Under Complementation*,
Theorem 1. An adjacency test can use its own registers while
preserving all registers used by the path and counting loops.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open scoped BigOperators

/-- Select the caller's registers and two protocol registers from a
larger register file (Immerman, Theorem 1). -/
def visibleRegisterLayout {K d m M : ℕ}
    (L : UniformRegLayout K d (M + 2)) (select : Fin (m + 2) ↪ Fin (M + 2)) :
    UniformRegLayout K d (m + 2) where
  reg i := L.reg (select i)
  apart i j hij := L.apart (select i) (select j) (fun h => hij (select.injective h))

/-- Run a numerical predicate and test whether its result is nonzero
(Immerman, Theorem 1). -/
def registerPredicateCall {K d r M : ℕ} {g : (Fin r → ℕ) → ℕ}
    (L : UniformRegLayout K d (M + 2)) (P : RProg r g)
    (workspace : Fin P.m ↪ Fin M) (src : Fin r → Fin M) (dest : Fin M) :
    HeadProg K Bool :=
  headSeq ((P.call workspace src dest).compile L)
    (headBind ((RCond.zero dest).compile L) fun zero => .ret (!zero))

/-- A predicate call preserves the caller's numerical registers. Its
workspace and output are private (Immerman, Theorem 1). -/
theorem registerPredicateCall_returns {K d r m M : ℕ}
    {g : (Fin r → ℕ) → ℕ} {w : List Bool}
    (L : UniformRegLayout K d (M + 2)) (P : RProg r g)
    (workspace : Fin P.m ↪ Fin M) (src : Fin r → Fin m) (dest : Fin M)
    (visible : Fin m ↪ Fin M) (select : Fin (m + 2) ↪ Fin (M + 2))
    (hselect : ∀ i : Fin m, select (rI i) = rI (visible i))
    (hzero : select (rZ m) = rZ M)
    (hpriv : ∀ i j, visible i ≠ workspace j)
    (hdst : ∀ i, visible i ≠ dest) (hsep : ∀ j, dest ≠ workspace j)
    {p : HeadPos K w.length} {a : Fin m → ℕ}
    (hp : RInv (visibleRegisterLayout L select) p a)
    (hcap : rCap (fun i => a (src i)) P.d ≤ headCap w.length d) :
    TransferReturns w (registerPredicateCall L P workspace (fun i => visible (src i)) dest)
      p (fun bit q => RInv (visibleRegisterLayout L select) q a ∧
        (bit = true ↔ g (fun i => a (src i)) ≠ 0)) := by
  let values (i : Fin M) := headRegValue (L.reg (rI i)) p
  have hfull : RInv L p values := by
    refine ⟨fun _ => rfl, ?_⟩
    have hz := hp.2
    change headRegValue (L.reg (select (rZ m))) p = 0 at hz
    rwa [hzero] at hz
  have hvisible (i : Fin m) : values (visible i) = a i := by
    have hv := hp.1 i
    change headRegValue (L.reg (select (rI i))) p = a i at hv
    rwa [hselect] at hv
  obtain ⟨z, hz, hout, hframe, _⟩ :=
    P.call_run workspace workspace.injective (fun i => visible (src i)) dest
      (fun i j => hpriv (src i) j) hsep (headCap w.length d) (fun i => a (src i))
      hcap values (fun i => headRegValue_bound (L.reg (rI i)) p)
      (fun i => hvisible (src i))
  unfold registerPredicateCall headSeq
  refine transfer_returns_bind (transfer_of_sound L w _ p hfull (RRun.sound L w hz)) ?_
  intro _ q hq
  have hqvis : RInv (visibleRegisterLayout L select) q a := by
    constructor
    · intro i
      change headRegValue (L.reg (select (rI i))) q = a i
      rw [hselect, hq.1, hframe _ (hdst i) (fun j => (hpriv i j).symm)]
      exact hvisible i
    · change headRegValue (L.reg (select (rZ m))) q = 0
      rw [hzero]
      exact hq.2
  refine transfer_returns_bind (transfer_cond L w (.zero dest) hq) ?_
  intro zero q' ⟨rfl, h⟩
  apply transfer_returns_ret
  refine ⟨hqvis, ?_⟩
  change (zero = true ↔ z dest = 0) at h
  rw [hout] at h
  cases zero <;> simp_all

/-- A value call copies its result into the selected visible destination.
Only the destination and the private workspace can change numerically. -/
theorem registerValueCall_returns {K d r m M : ℕ}
    {g : (Fin r → ℕ) → ℕ} {w : List Bool}
    (L : UniformRegLayout K d (M + 2)) (P : RProg r g)
    (workspace : Fin P.m ↪ Fin M) (src : Fin r → Fin m) (dest : Fin m)
    (visible : Fin m ↪ Fin M) (select : Fin (m + 2) ↪ Fin (M + 2))
    (hselect : ∀ i : Fin m, select (rI i) = rI (visible i))
    (hzero : select (rZ m) = rZ M)
    (hpriv : ∀ i j, visible i ≠ workspace j)
    {p : HeadPos K w.length} {a : Fin m → ℕ}
    (hp : RInv (visibleRegisterLayout L select) p a)
    (hcap : rCap (fun i => a (src i)) P.d ≤ headCap w.length d) :
    TransferReturns w ((P.call workspace (fun i => visible (src i)) (visible dest)).compile L)
      p (fun _ q => RInv (visibleRegisterLayout L select) q
        (uniformRegWrite a dest (g (fun i => a (src i))))) := by
  let values (i : Fin M) := headRegValue (L.reg (rI i)) p
  have hfull : RInv L p values := by
    refine ⟨fun _ => rfl, ?_⟩
    have hz := hp.2
    change headRegValue (L.reg (select (rZ m))) p = 0 at hz
    rwa [hzero] at hz
  have hvisible (i : Fin m) : values (visible i) = a i := by
    have hv := hp.1 i
    change headRegValue (L.reg (select (rI i))) p = a i at hv
    rwa [hselect] at hv
  obtain ⟨z, hz, hout, hframe, _⟩ :=
    P.call_run workspace workspace.injective (fun i => visible (src i)) (visible dest)
      (fun i j => hpriv (src i) j) (hpriv dest) (headCap w.length d) (fun i => a (src i))
      hcap values (fun i => headRegValue_bound (L.reg (rI i)) p)
      (fun i => hvisible (src i))
  refine transfer_returns_weaken (transfer_of_sound L w _ p hfull (RRun.sound L w hz)) ?_
  intro _ q hq
  constructor
  · intro i
    change headRegValue (L.reg (select (rI i))) q =
      uniformRegWrite a dest (g (fun j => a (src j))) i
    rw [hselect, hq.1]
    by_cases hi : i = dest
    · subst i
      rw [uniformRegWrite_self, hout]
    · rw [uniformRegWrite_ne _ _ hi,
        hframe _ (fun h => hi (visible.injective h)) (fun j => (hpriv i j).symm)]
      exact hvisible i
  · change headRegValue (L.reg (select (rZ m))) q = 0
    rw [hzero]
    exact hq.2

/-- A bound on the arity coefficient gives the corresponding capacity
bound for a register call. -/
theorem registerCall_capacity_of_arity {r n e d s : ℕ} {g : (Fin r → ℕ) → ℕ}
    (P : RProg r g) (a : Fin r → ℕ) (ha : ∀ i, a i < (n + 2) ^ e)
    (harity : r + 3 ≤ (n + 2) ^ s) (hd : (e + s) * (P.d + 1) ≤ d) :
    rCap a P.d ≤ headCap n d := by
  have hsum : (List.ofFn a).sum + r ≤ r * (n + 2) ^ e := by
    rw [List.sum_ofFn]
    calc
      (∑ i, a i) + r = ∑ i, (a i + 1) := by rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ _i : Fin r, (n + 2) ^ e := Finset.sum_le_sum (fun i _ => ha i)
      _ = _ := by simp
  have hpow : 1 ≤ (n + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have hthree : 3 ≤ 3 * (n + 2) ^ e := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 3 hpow
  have hbase : rBase a ≤ (n + 2) ^ (e + s) := by
    calc
      rBase a = ((List.ofFn a).sum + r) + 3 := by
        unfold rBase holzerIndexNorm
        omega
      _ ≤ r * (n + 2) ^ e + 3 * (n + 2) ^ e := Nat.add_le_add hsum hthree
      _ = (r + 3) * (n + 2) ^ e := (Nat.add_mul _ _ _).symm
      _ ≤ (n + 2) ^ s * (n + 2) ^ e := Nat.mul_le_mul_right _ harity
      _ = _ := by rw [← pow_add, Nat.add_comm s e]
  unfold rCap headCap
  calc
    _ ≤ ((n + 2) ^ (e + s)) ^ (P.d + 1) := Nat.pow_le_pow_left hbase _
    _ = (n + 2) ^ ((e + s) * (P.d + 1)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hd

/-- The arity coefficient always fits in r+3 additional radix digits. -/
theorem registerCall_capacity {r n e d : ℕ} {g : (Fin r → ℕ) → ℕ}
    (P : RProg r g) (a : Fin r → ℕ) (ha : ∀ i, a i < (n + 2) ^ e)
    (hd : (e + r + 3) * (P.d + 1) ≤ d) :
    rCap a P.d ≤ headCap n d :=
  registerCall_capacity_of_arity P a ha
    (show r + 3 ≤ (n + 2) ^ (r + 3) from (Nat.lt_pow_self (by omega : 1 < n + 2)).le)
    (by simpa only [← Nat.add_assoc] using hd)

/-- Embed the caller's low registers and share the two protocol registers
at the end of the larger register file (Immerman, Theorem 1). -/
def registerPrefix {m M : ℕ} (h : m ≤ M) : Fin (m + 2) ↪ Fin (M + 2) where
  toFun i := if i.val < m then ⟨i.val, by omega⟩
    else ⟨M + (i.val - m), by have := i.isLt; omega⟩
  inj' := by
    intro i j hEq
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val hEq
    apply Fin.ext
    by_cases hi' : i.val < m <;> by_cases hj' : j.val < m <;>
      simp [hi', hj'] at he <;> omega

/-- A caller's ordinary register is in the low prefix of the larger file. -/
theorem registerPrefix_user {m M : ℕ} (h : m ≤ M) (i : Fin m) :
    registerPrefix h (rI i) = rI (i.castLE h) := by
  apply Fin.ext
  simp [registerPrefix, rI, i.isLt]

/-- Both layouts use the same zero scratch register. -/
theorem registerPrefix_zero {m M : ℕ} (h : m ≤ M) :
    registerPrefix h (rZ m) = rZ M := by
  apply Fin.ext
  simp [registerPrefix, rZ]


end Agafonov.Closing.Holzer2
