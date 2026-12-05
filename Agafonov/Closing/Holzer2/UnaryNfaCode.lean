import Agafonov.Holzer.LayerGapConfigSlots
import Agafonov.Holzer.NondeterministicHierarchy
import Mathlib.Data.Nat.Pairing

/-!
# Binary codes for nondeterministic unary head tables

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 1.
The diagonal uses a code for every nondeterministic table, including
its start state and the full set of actions available on each view.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private def unaryTapeCode : HolzerTapeSym (Fin 1) ≃ Fin 3 where
  toFun
    | .left => 0
    | .letter _ => 1
    | .right => 2
  invFun i := if i.val = 0 then .left else if i.val = 1 then .letter 0 else .right
  left_inv s := by
    cases s with
    | left => rfl
    | right => rfl
    | letter a => rw [Subsingleton.elim a (0 : Fin 1)]; rfl
  right_inv i := by fin_cases i <;> rfl

private def unaryViewCode (k : ℕ) : HolzerView (Fin 1) k ≃ Fin (3 ^ k) :=
  (Equiv.piCongrRight (fun _ : Fin k => unaryTapeCode)).trans
    (layerGapDigitsEquiv 3 k (by decide))

private abbrev UnaryTableQuery (k q : ℕ) :=
  Fin q ⊕ ((Fin q × HolzerView (Fin 1) k) × HolzerAction k q)

private def unaryTableWidth (k q : ℕ) : ℕ := q + (q * 3 ^ k) * (q * 3 ^ k)

private def unaryQueryCode (k q : ℕ) : UnaryTableQuery k q ≃ Fin (unaryTableWidth k q) :=
  let row := (Equiv.prodCongr (Equiv.refl (Fin q)) (unaryViewCode k)).trans finProdFinEquiv
  let cell := (Equiv.prodCongr row (layerGapActionEquiv k q)).trans finProdFinEquiv
  (Equiv.sumCongr (Equiv.refl _) cell).trans finSumFinEquiv

private def unaryMaskHolds {k q : ℕ} (M : HolzerMachine (Fin 1) k q) :
    UnaryTableQuery k q → Prop
  | .inl s => s ∈ M.final
  | .inr ((s, v), a) => a ∈ M.instruction s v

private def unaryTableMask {k q : ℕ} (M : HolzerMachine (Fin 1) k q) : ℕ := by
  classical
  exact headRadixValue 2 (fun i =>
    if unaryMaskHolds M ((unaryQueryCode k q).symm i) then 1 else 0)

private def unaryMaskBit {k q : ℕ} (n : ℕ) (x : UnaryTableQuery k q) : ℕ :=
  n / 2 ^ (unaryQueryCode k q x).val % 2

private theorem unaryMaskBit_correct {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (x : UnaryTableQuery k q) :
    unaryMaskBit (unaryTableMask M) x = 1 ↔ unaryMaskHolds M x := by
  classical
  unfold unaryMaskBit unaryTableMask
  rw [headRadixValue_digit (by decide : 0 < 2), Equiv.symm_apply_apply]
  by_cases h : unaryMaskHolds M x <;> simp [h]

/-- The explicit enumeration used to decode each action set. -/
@[reducible] def unaryNfaDirFintype : Fintype HolzerDir where
  elems := {.left, .stay, .right}
  complete := by
    intro m
    cases m <;> simp

local instance unaryCodeDirectionFintype : Fintype HolzerDir := unaryNfaDirFintype

private def unaryTableFromMask {k q : ℕ} (s : Fin q) (mask : ℕ) :
    HolzerMachine (Fin 1) k q :=
  ⟨s, Finset.univ.filter (fun a => unaryMaskBit (k := k) mask (.inl a) = 1),
    fun a v => Finset.univ.filter (fun m => unaryMaskBit mask (.inr ((a, v), m)) = 1)⟩

private theorem unaryTableFromMask_correct {k q : ℕ} (M : HolzerMachine (Fin 1) k q) :
    unaryTableFromMask (k := k) M.start (unaryTableMask M) = M := by
  have hfinal : (unaryTableFromMask (k := k) M.start (unaryTableMask M)).final = M.final := by
    ext a
    simpa only [unaryTableFromMask, unaryMaskHolds, Finset.mem_filter, Finset.mem_univ, true_and] using
      unaryMaskBit_correct M (.inl a)
  have htable : (unaryTableFromMask M.start (unaryTableMask M)).instruction = M.instruction := by
    funext a v
    ext m
    simpa only [unaryTableFromMask, unaryMaskHolds, Finset.mem_filter, Finset.mem_univ, true_and] using
      unaryMaskBit_correct M (.inr ((a, v), m))
  cases M
  simp only [unaryTableFromMask] at hfinal htable ⊢
  rw [hfinal, htable]

/-- Encode state count, start, and the action/final mask (Monien, Lemma 1). -/
def unaryNfaNumber {k q : ℕ} (M : HolzerMachine (Fin 1) k q) : ℕ :=
  Nat.pair q (Nat.pair M.start.val (unaryTableMask M))

/-- Decode a number as a concrete table. A zero state count decodes
as a one-state rejecting automaton (Monien, Lemma 1). -/
def unaryNfaDecode (k code : ℕ) : Σ q, HolzerMachine (Fin 1) k q :=
  let (q, data) := Nat.unpair code
  let (start, mask) := Nat.unpair data
  if h : 0 < q then ⟨q, unaryTableFromMask ⟨start % q, Nat.mod_lt _ h⟩ mask⟩
  else ⟨1, ⟨0, ∅, fun _ _ => ∅⟩⟩

/-- Every finite unary table is decoded at its assigned number
(Monien, Lemma 1). -/
theorem unaryNfaDecode_number {k q : ℕ} (M : HolzerMachine (Fin 1) k q) :
    unaryNfaDecode k (unaryNfaNumber M) = ⟨q, M⟩ := by
  have hq : 0 < q := Nat.zero_lt_of_lt M.start.isLt
  unfold unaryNfaNumber unaryNfaDecode
  generalize hp : Nat.unpair (Nat.pair q (Nat.pair M.start.val (unaryTableMask M))) = fields
  rw [Nat.unpair_pair] at hp
  subst fields
  simp only [dif_pos hq, Nat.unpair_pair]
  have hs : (⟨M.start.val % q, Nat.mod_lt _ hq⟩ : Fin q) = M.start :=
    Fin.ext (Nat.mod_eq_of_lt M.start.isLt)
  rw [hs, unaryTableFromMask_correct]

/-- The table decoded from exponent `e` is diagonalized at length
`2^e` (Monien, Lemma 1). -/
def unaryNfaDiagonal (k : ℕ) : Set (List (Fin 1)) :=
  {w | ∃ e, w.length = 2 ^ e ∧ ¬ HolzerUniformAccepts (unaryNfaDecode k e).2 w}

/-- The diagonal language differs from every unary machine with the
specified head count (Monien, Lemma 1). -/
theorem unaryNfaDiagonal_not_mem (k : ℕ) :
    unaryNfaDiagonal k ∉ HolzerUniformClass (Fin 1) k false false := by
  rintro ⟨_, _, _, q, M, _, _, hM⟩
  let e := unaryNfaNumber M
  let w := List.replicate (2 ^ e) (0 : Fin 1)
  have hw : w.length = 2 ^ e := List.length_replicate
  have hd : unaryNfaDecode k e = ⟨q, M⟩ := unaryNfaDecode_number M
  have he : w ∈ unaryNfaDiagonal k ↔ ¬ HolzerUniformAccepts M w := by
    constructor
    · rintro ⟨x, hx, ha⟩
      have heq := Nat.pow_right_injective (by decide : 2 ≤ 2) (hx.symm.trans hw)
      subst x
      rwa [hd] at ha
    · intro h
      exact ⟨e, hw, by rwa [hd]⟩
  have ha : w ∈ unaryNfaDiagonal k ↔ HolzerUniformAccepts M w := by rw [← hM]; rfl
  by_cases h : HolzerUniformAccepts M w
  · exact (he.mp (ha.mpr h)) h
  · exact h (ha.mp (he.mpr h))


end

end Agafonov.Closing.Holzer2
