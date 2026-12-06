module
public import Agafonov.Closing.Holzer2.BussComposition
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# Synchronised comparison of binary position fields

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
One pass from low to high bits checks equality, ordering, and
each of the two unit displacements, including overflow.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

/-- Value of a little-endian sequence of binary digits. -/
def bussLowValue : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bussLowValue bs

/-- Store the results accumulated in a scan and one carry for each
direction of the unit-displacement check. -/
structure BussComparison where
  equal : Bool
  less : Bool
  upMatches : Bool
  upCarry : Bool
  downMatches : Bool
  downCarry : Bool
  deriving Fintype

/-- At the start, both additions have their unit carry outstanding. -/
def bussComparisonStart : BussComparison := ⟨true, false, true, true, true, true⟩

/-- Update the tests using one pair of equal-place digits. -/
def bussComparisonStep (s : BussComparison) (p : Bool × Bool) : BussComparison :=
  let (x, y) := p
  ⟨s.equal && (x == y), if x == y then s.less else y,
    s.upMatches && ((x != s.upCarry) == y), x && s.upCarry,
    s.downMatches && ((y != s.downCarry) == x), y && s.downCarry⟩

/-- Appending adds the second field at the next more significant
place of the first. -/
theorem bussLowValue_append (a b : List Bool) :
    bussLowValue (a ++ b) = bussLowValue a + 2 ^ a.length * bussLowValue b := by
  induction a with
  | nil => simp [bussLowValue]
  | cons x xs ih =>
      simp only [List.cons_append, bussLowValue, ih, List.length_cons, pow_succ']
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- A word of binary digits fits in its declared width. -/
theorem bussLowValue_lt (xs : List Bool) : bussLowValue xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
      simp only [List.length_cons, bussLowValue, pow_succ']
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem bussComparePlusBit (x y c : Bool) :
    (((x != c) == y) = true ↔ x.toNat + c.toNat = y.toNat + 2 * (x && c).toNat) := by
  cases x <;> cases y <;> cases c <;> decide

private def compareLeft (pairs : List (Bool × Bool)) : List Bool := pairs.map Prod.fst
private def compareRight (pairs : List (Bool × Bool)) : List Bool := pairs.map Prod.snd

private theorem bussComparison_invariant (pairs : List (Bool × Bool)) :
    let s := pairs.foldl bussComparisonStep bussComparisonStart
    let x := bussLowValue (compareLeft pairs)
    let y := bussLowValue (compareRight pairs)
    (s.equal = true ↔ x = y) ∧ (s.less = true ↔ x < y) ∧
      (s.upMatches = true ↔ x + 1 = y + 2 ^ pairs.length * s.upCarry.toNat) ∧
      (s.downMatches = true ↔ y + 1 = x + 2 ^ pairs.length * s.downCarry.toNat) ∧
      (s.upCarry = true ↔ x + 1 = 2 ^ pairs.length) ∧
      (s.downCarry = true ↔ y + 1 = 2 ^ pairs.length) := by
  induction pairs using List.reverseRecOn with
  | nil => decide
  | append_singleton pairs bit ih =>
      obtain ⟨u, v⟩ := bit
      let s := pairs.foldl bussComparisonStep bussComparisonStart
      let x := bussLowValue (compareLeft pairs)
      let y := bussLowValue (compareRight pairs)
      let T := 2 ^ pairs.length
      have hx : x < T := by simpa [x, T, compareLeft] using bussLowValue_lt (compareLeft pairs)
      have hy : y < T := by simpa [y, T, compareRight] using bussLowValue_lt (compareRight pairs)
      have hT : 0 < T := Nat.two_pow_pos _
      have hr (a b : ℕ) (ha : a < T) (hb : b < T) (c d : ℕ) :
          a + T * c = b + T * d ↔ a = b ∧ c = d := by
        constructor
        · intro h
          have he : c = d := by
            by_contra hn
            rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
            · have hm := Nat.mul_le_mul_left T (show c + 1 ≤ d by omega)
              rw [Nat.mul_add, Nat.mul_one] at hm
              omega
            · have hm := Nat.mul_le_mul_left T (show d + 1 ≤ c by omega)
              rw [Nat.mul_add, Nat.mul_one] at hm
              omega
          exact ⟨by rw [he] at h; omega, he⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      have hplus (a b : ℕ) (ha : a < T) (hb : b < T) (p q c d : Bool)
          (hc : c = true ↔ a + 1 = T) :
          a + T * p.toNat + 1 = b + T * q.toNat + (2 * T) * d.toNat ↔
            a + 1 = b + T * c.toNat ∧ p.toNat + c.toNat = q.toNat + 2 * d.toNat := by
        cases p <;> cases q <;> cases c <;> cases d <;> simp at hc ⊢ <;> omega
      change (s.equal = true ↔ x = y) ∧ (s.less = true ↔ x < y) ∧
        (s.upMatches = true ↔ x + 1 = y + T * s.upCarry.toNat) ∧
        (s.downMatches = true ↔ y + 1 = x + T * s.downCarry.toNat) ∧
        (s.upCarry = true ↔ x + 1 = T) ∧ (s.downCarry = true ↔ y + 1 = T) at ih
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, compareLeft, compareRight,
        List.map_append, List.map_cons, List.map_nil, bussLowValue_append, bussLowValue,
        List.length_map, List.length_append, List.length_singleton, pow_succ',
        Nat.mul_zero, Nat.add_zero]
      change ((bussComparisonStep s (u, v)).equal = true ↔ x + T * u.toNat = y + T * v.toNat) ∧
        ((bussComparisonStep s (u, v)).less = true ↔ x + T * u.toNat < y + T * v.toNat) ∧
        ((bussComparisonStep s (u, v)).upMatches = true ↔
          x + T * u.toNat + 1 = y + T * v.toNat + (2 * T) * (u && s.upCarry).toNat) ∧
        ((bussComparisonStep s (u, v)).downMatches = true ↔
          y + T * v.toNat + 1 = x + T * u.toNat + (2 * T) * (v && s.downCarry).toNat) ∧
        ((bussComparisonStep s (u, v)).upCarry = true ↔ x + T * u.toNat + 1 = 2 * T) ∧
        ((bussComparisonStep s (u, v)).downCarry = true ↔ y + T * v.toNat + 1 = 2 * T)
      obtain ⟨hee, hlt, hup, hdown, huc, hdc⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr x y hx hy]
        cases u <;> cases v <;> simp [bussComparisonStep, hee]
      · cases u <;> cases v <;> simp [bussComparisonStep, hlt] <;> omega
      · simp only [bussComparisonStep, Bool.and_eq_true_iff]
        rw [hup, bussComparePlusBit]
        exact (hplus x y hx hy u v s.upCarry (u && s.upCarry) huc).symm
      · simp only [bussComparisonStep, Bool.and_eq_true_iff]
        rw [hdown, bussComparePlusBit]
        exact (hplus y x hy hx v u s.downCarry (v && s.downCarry) hdc).symm
      · cases u <;> simp [bussComparisonStep, huc] <;> omega
      · cases v <;> simp [bussComparisonStep, hdc] <;> omega

/-- A complete scan determines equality, order, and both legal unit
displacements of the two numerical fields. -/
theorem bussComparison_spec (pairs : List (Bool × Bool)) :
    let s := pairs.foldl bussComparisonStep bussComparisonStart
    let x := bussLowValue (pairs.map Prod.fst)
    let y := bussLowValue (pairs.map Prod.snd)
    (s.equal = true ↔ x = y) ∧ (s.less = true ↔ x < y) ∧
      ((s.upMatches && !s.upCarry) = true ↔ y = x + 1) ∧
      ((s.downMatches && !s.downCarry) = true ↔ x = y + 1) := by
  obtain ⟨he, hlt, hu, hd, hc, hc'⟩ := bussComparison_invariant pairs
  refine ⟨he, hlt, ?_, ?_⟩
  · have hb : bussLowValue (compareRight pairs) < 2 ^ pairs.length := by
      simpa only [compareRight, List.length_map] using bussLowValue_lt (compareRight pairs)
    cases h : (pairs.foldl bussComparisonStep bussComparisonStart).upCarry with
    | false =>
        simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hu
        simpa only [h, Bool.not_false, Bool.and_true, eq_comm, compareLeft, compareRight] using hu
    | true =>
        have hcap := hc.mp h
        simp only [Bool.not_true, Bool.and_false]
        constructor
        · intro hh
          cases hh
        · intro hh
          change bussLowValue (compareRight pairs) = bussLowValue (compareLeft pairs) + 1 at hh
          omega
  · have hb : bussLowValue (compareLeft pairs) < 2 ^ pairs.length := by
      simpa only [compareLeft, List.length_map] using bussLowValue_lt (compareLeft pairs)
    cases h : (pairs.foldl bussComparisonStep bussComparisonStart).downCarry with
    | false =>
        simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hd
        simpa only [h, Bool.not_false, Bool.and_true, eq_comm, compareLeft, compareRight] using hd
    | true =>
        have hcap := hc'.mp h
        simp only [Bool.not_true, Bool.and_false]
        constructor
        · intro hh
          cases hh
        · intro hh
          change bussLowValue (compareLeft pairs) = bussLowValue (compareRight pairs) + 1 at hh
          omega

noncomputable section

def comparisonCode : (Bool × BussComparison) ≃ Fin (Fintype.card (Bool × BussComparison)) :=
  Fintype.equivFin _

abbrev ComparisonCell := Option (Bool ⊕ Fin 1)

def comparisonActions (seen : Fin 6 → ComparisonCell) (dir : Move) :
    Fin 6 → ComparisonCell × Move :=
  fun i => (seen i, if i = 4 ∨ i = 5 then dir else .stay)

/-- Read the two LSB-first fields on tapes four and five. The
remaining tracks are stationary at every step. -/
abbrev bussFieldCompare : HolzerLogtimeMachine where
  control := Fintype.card (Bool × BussComparison)
  alphabet := 1
  tapes := 4
  start := fun _ => comparisonCode (false, bussComparisonStart)
  accept := fun _ => false
  query := fun _ => false
  next := fun state seen _ =>
    let (done, result) := comparisonCode.symm state
    if done then none
    else match seen 4, seen 5 with
      | some (.inl a), some (.inl b) =>
          some (comparisonCode (false, bussComparisonStep result (a, b)),
            comparisonActions seen .right)
      | _, _ => some (comparisonCode (true, result), comparisonActions seen .stay)

/-- Embed the two aligned fields and comparison state into the
local machine, retaining all other tracks. -/
def bussComparisonConfig (idle : HolzerLogtimeConfig bussFieldCompare)
    (pairs : List (Bool × Bool)) (i : ℕ) (done : Bool) (result : BussComparison) :
    HolzerLogtimeConfig bussFieldCompare :=
  ⟨comparisonCode (done, result),
    fun j => if j = 4 ∨ j = 5 then i else idle.head j,
    fun j => if j = 4 then fun p => pairs[p]?.map (fun u => Sum.inl u.1)
      else if j = 5 then fun p => pairs[p]?.map (fun u => Sum.inl u.2) else idle.cells j⟩

private theorem comparison_write (idle : HolzerLogtimeConfig bussFieldCompare)
    (pairs : List (Bool × Bool)) (i : ℕ) (d d' : Bool) (r r' : BussComparison) (dir : Move) :
    let z := bussComparisonConfig idle pairs i d r
    bussWrite bussFieldCompare (comparisonCode (d', r'))
      (comparisonActions (fun j => z.cells j (z.head j)) dir) z =
        bussComparisonConfig idle pairs (dir.apply i) d' r' := by
  refine bussConfig_eq ?_ ?_ ?_
  · rfl
  · funext j
    by_cases hj : j = 4 ∨ j = 5 <;> simp [bussWrite, bussComparisonConfig, comparisonActions, hj, Move.apply]
  · funext j
    exact Function.update_eq_self _ _

private theorem comparisonStep_at (w : List Bool) (time i : ℕ)
    (idle : HolzerLogtimeConfig bussFieldCompare) (pairs : List (Bool × Bool))
    (result : BussComparison) (hi : i < pairs.length) :
    bussStep bussFieldCompare w time (bussComparisonConfig idle pairs i false result) =
      some (bussComparisonConfig idle pairs (i + 1) false (bussComparisonStep result pairs[i])) := by
  let z := bussComparisonConfig idle pairs i false result
  let seen (j : Fin 6) := z.cells j (z.head j)
  have h₄ : seen 4 = some (.inl (pairs[i]).1) := by
    change pairs[i]?.map _ = _
    rw [List.getElem?_eq_getElem hi]
    rfl
  have h₅ : seen 5 = some (.inl (pairs[i]).2) := by
    change pairs[i]?.map _ = _
    rw [List.getElem?_eq_getElem hi]
    rfl
  unfold bussStep holzerLogtimeAction
  change (bussFieldCompare.next (comparisonCode (false, result)) seen none).map _ = _
  simp only [bussFieldCompare, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, h₄, h₅,
    Option.map_some]
  exact congrArg some (comparison_write idle pairs i false false _ _ .right)

private theorem comparisonStep_exit (w : List Bool) (time : ℕ)
    (idle : HolzerLogtimeConfig bussFieldCompare) (pairs : List (Bool × Bool)) (result : BussComparison) :
    bussStep bussFieldCompare w time (bussComparisonConfig idle pairs pairs.length false result) =
      some (bussComparisonConfig idle pairs pairs.length true result) := by
  let z := bussComparisonConfig idle pairs pairs.length false result
  let seen (j : Fin 6) := z.cells j (z.head j)
  have h₄ : seen 4 = none := by
    change pairs[pairs.length]?.map _ = _
    rw [List.getElem?_eq_none_iff.mpr le_rfl]
    rfl
  unfold bussStep holzerLogtimeAction
  change (bussFieldCompare.next (comparisonCode (false, result)) seen none).map _ = _
  simp only [bussFieldCompare, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, h₄,
    Option.map_some]
  exact congrArg some (comparison_write idle pairs pairs.length false true _ _ .stay)

/-- The field comparison uses exactly one local transition per pair
of digits, plus one transition at the two blanks. -/
theorem bussFieldCompare_run (w : List Bool) (time : ℕ) (idle : HolzerLogtimeConfig bussFieldCompare)
    (pairs : List (Bool × Bool)) :
    let result := pairs.foldl bussComparisonStep bussComparisonStart
    let z := bussComparisonConfig idle pairs pairs.length true result
    bussContinue bussFieldCompare w time
      (some (bussComparisonConfig idle pairs 0 false bussComparisonStart)) (pairs.length + 1) =
      some z ∧ holzerLogtimeAction bussFieldCompare w (time + (pairs.length + 1)) z = none := by
  have hs (i : ℕ) (hi : i ≤ pairs.length) :
      bussContinue bussFieldCompare w time
        (some (bussComparisonConfig idle pairs 0 false bussComparisonStart)) i =
        some (bussComparisonConfig idle pairs i false
          ((pairs.take i).foldl bussComparisonStep bussComparisonStart)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
        have hi' : i < pairs.length := by omega
        rw [bussContinue, ih (by omega), Option.bind_some, comparisonStep_at _ _ _ _ _ _ hi',
          List.take_succ_eq_append_getElem hi', List.foldl_append, List.foldl_cons, List.foldl_nil]
  constructor
  · rw [bussContinue, hs pairs.length le_rfl, List.take_length, Option.bind_some]
    exact comparisonStep_exit w _ idle pairs _
  · simp [holzerLogtimeAction, bussFieldCompare, bussComparisonConfig]


end

end Agafonov.Closing.Holzer2
