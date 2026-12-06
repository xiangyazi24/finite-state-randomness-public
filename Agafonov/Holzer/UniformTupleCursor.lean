module
public import Agafonov.Holzer.UniformIndexEncoding
public import Agafonov.Holzer.Machine
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
open scoped BigOperators
namespace Agafonov.Holzer
/-- The finite control slot of a cursor on a unary tuple word (Holzer, Lemma 7). -/
inductive UniformTupleSlot (r : ℕ) where
  | left : UniformTupleSlot r
  | field : Fin r → UniformTupleSlot r
  | right : UniformTupleSlot r
  deriving DecidableEq, Fintype
/-- A tuple cursor records a field slot and an offset within that field. -/
structure UniformTupleCursor (r : ℕ) where
  slot : UniformTupleSlot r
  off : ℕ
/-- The number of tape cells preceding field j, counting earlier terminators (Holzer, Lemma 7). -/
def uniformTupleBefore {r : ℕ} (b : Fin r → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if h : i < r then b ⟨i, h⟩ + 1 else 0
private theorem list_sum_ofFn :
    ∀ (r : ℕ) (b : Fin r → ℕ), (List.ofFn b).sum = ∑ i : Fin r, b i
  | 0, b => by simp
  | r + 1, b => by
      simp only [List.ofFn_succ_last, List.sum_append, List.sum_singleton,
        Fin.sum_univ_castSucc]
      exact congrArg (fun x => x + b (Fin.last r))
        (list_sum_ofFn r (fun i : Fin r => b i.castSucc))
private theorem uniformTupleBefore_zero {r : ℕ} (b : Fin r → ℕ) :
    uniformTupleBefore b 0 = 0 := by simp [uniformTupleBefore]
private theorem uniformTupleBefore_succ {r : ℕ} (b : Fin r → ℕ) (j : ℕ) :
    uniformTupleBefore b (j + 1) =
      uniformTupleBefore b j + (if h : j < r then b ⟨j, h⟩ + 1 else 0) := by
  simp [uniformTupleBefore, Finset.sum_range_succ]
private theorem uniformTupleBefore_succ_of_lt {r : ℕ} (b : Fin r → ℕ)
    (j : ℕ) (hj : j < r) :
    uniformTupleBefore b (j + 1) = uniformTupleBefore b j + (b ⟨j, hj⟩ + 1) := by
  rw [uniformTupleBefore_succ]
  simp [hj]
theorem uniformTupleBefore_afterField {r : ℕ} (b : Fin r → ℕ) (j : Fin r) :
    uniformTupleBefore b (j.val + 1) = uniformTupleBefore b j.val + (b j + 1) := by
  rw [uniformTupleBefore_succ_of_lt b j.val j.isLt]
private theorem uniformTupleBefore_mono {r : ℕ} (b : Fin r → ℕ)
    {j k : ℕ} (h : j ≤ k) : uniformTupleBefore b j ≤ uniformTupleBefore b k := by
  induction k generalizing j with
  | zero =>
      obtain rfl : j = 0 := by omega
      exact le_rfl
  | succ k ih =>
      by_cases hjk : j ≤ k
      · exact (ih hjk).trans (by rw [uniformTupleBefore_succ]; omega)
      · have hj : j = k + 1 := by omega
        subst j
        exact le_rfl
private theorem uniformTupleBefore_castSucc {r : ℕ} (b : Fin (r + 1) → ℕ)
    (j : ℕ) (hj : j ≤ r) :
    uniformTupleBefore b j = uniformTupleBefore (fun i : Fin r => b i.castSucc) j := by
  unfold uniformTupleBefore
  apply Finset.sum_congr rfl
  intro i hi
  have hir : i < r := (Finset.mem_range.mp hi).trans_le hj
  have hir' : i < r + 1 := by omega
  have hfin : (⟨i, hir'⟩ : Fin (r + 1)) = (⟨i, hir⟩ : Fin r).castSucc := Fin.ext rfl
  simp only [dite_eq_left hir', dite_eq_left hir, hfin]
private theorem holzerTuple_snoc {r : ℕ} (b : Fin (r + 1) → ℕ) :
    holzerTuple b =
      holzerTuple (fun i : Fin r => b i.castSucc) ++ holzerUnaryCode (b (Fin.last r)) := by
  unfold holzerTuple
  rw [List.ofFn_succ_last, holzerTupleCode_append]
  simp [holzerTupleCode]
theorem uniformTupleBefore_total {r : ℕ} (b : Fin r → ℕ) :
    uniformTupleBefore b r = (holzerTuple b).length := by
  induction r with
  | zero => rw [holzerTuple_length]; simp [uniformTupleBefore]
  | succ r ih =>
      let bp : Fin r → ℕ := fun i => b i.castSucc
      have hbefore : uniformTupleBefore b r = uniformTupleBefore bp r :=
        uniformTupleBefore_castSucc b r le_rfl
      have hprefix : uniformTupleBefore bp r = (holzerTuple bp).length := ih bp
      have hlast : uniformTupleBefore b (r + 1) =
          uniformTupleBefore b r + (b (Fin.last r) + 1) := by
        rw [uniformTupleBefore_succ_of_lt b r (Nat.lt_succ_self r)]
        have hfin : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := Fin.ext rfl
        rw [hfin]
      calc
        uniformTupleBefore b (r + 1) =
            uniformTupleBefore b r + (b (Fin.last r) + 1) := hlast
        _ = (holzerTuple bp).length + (b (Fin.last r) + 1) := by rw [hbefore, hprefix]
        _ = (holzerTuple bp ++ holzerUnaryCode (b (Fin.last r))).length := by
          simp [holzerUnaryCode_length]
        _ = (holzerTuple b).length := by rw [← holzerTuple_snoc b]
namespace UniformTupleCursor
/-- A cursor is valid when its offset names a cell in its slot. -/
def Valid {r : ℕ} (b : Fin r → ℕ) (c : UniformTupleCursor r) : Prop :=
  match c.slot with
  | .left => c.off = 0
  | .field j => c.off ≤ b j
  | .right => c.off = 0
/-- The absolute tape position of a cursor, with markers at both ends. -/
def pos {r : ℕ} (b : Fin r → ℕ) (c : UniformTupleCursor r) : ℕ :=
  match c.slot with
  | .left => 0
  | .field j => 1 + uniformTupleBefore b j.val + c.off
  | .right => (holzerTuple b).length + 1
/-- The symbol observed at a cursor. -/
def sym {r : ℕ} (b : Fin r → ℕ) (c : UniformTupleCursor r) : HolzerTapeSym Bool :=
  match c.slot with
  | .left => .left
  | .field j => .letter (decide (c.off < b j))
  | .right => .right
/-- Move one tape cell to the right, including across field terminators. -/
def stepRight {r : ℕ} (b : Fin r → ℕ) (c : UniformTupleCursor r) : UniformTupleCursor r :=
  match c.slot with
  | .left => if h : r = 0 then ⟨.right, 0⟩ else ⟨.field ⟨0, Nat.pos_of_ne_zero h⟩, 0⟩
  | .field j =>
      if c.off < b j then ⟨.field j, c.off + 1⟩
      else if h : j.val + 1 < r then ⟨.field ⟨j.val + 1, h⟩, 0⟩
      else ⟨.right, 0⟩
  | .right => c
/-- Move one tape cell to the left, including across field beginnings. -/
def stepLeft {r : ℕ} (b : Fin r → ℕ) (c : UniformTupleCursor r) : UniformTupleCursor r :=
  match c.slot with
  | .left => c
  | .right =>
      if h : r = 0 then ⟨.left, 0⟩
      else
        let i : Fin r := ⟨r - 1, by omega⟩
        ⟨.field i, b i⟩
  | .field j =>
      if h : 0 < c.off then ⟨.field j, c.off - 1⟩
      else if h : 0 < j.val then
        let i : Fin r := ⟨j.val - 1, by omega⟩
        ⟨.field i, b i⟩
      else ⟨.left, 0⟩
/-- The cursor transition corresponding to a signed unit direction. -/
def move {r : ℕ} (b : Fin r → ℕ) (c : UniformTupleCursor r) (m : HolzerDir) :
    UniformTupleCursor r :=
  match m with
  | .left => c.stepLeft b
  | .stay => c
  | .right => c.stepRight b
/-- The first data cell under a newly started head. -/
def start {r : ℕ} (_b : Fin r → ℕ) : UniformTupleCursor r :=
  if h : r = 0 then ⟨.right, 0⟩ else ⟨.field ⟨0, Nat.pos_of_ne_zero h⟩, 0⟩
private theorem field_pos_le_next {r : ℕ} (b : Fin r → ℕ)
    (j : Fin r) (off : ℕ) (hoff : off ≤ b j) :
    1 + uniformTupleBefore b j.val + off ≤ uniformTupleBefore b (j.val + 1) := by
  rw [uniformTupleBefore_afterField b j]
  omega
theorem field_pos_le_length {r : ℕ} (b : Fin r → ℕ)
    (j : Fin r) (off : ℕ) (hoff : off ≤ b j) :
    1 + uniformTupleBefore b j.val + off ≤ (holzerTuple b).length := by
  have hnext : j.val + 1 ≤ r := by omega
  calc
    1 + uniformTupleBefore b j.val + off ≤ uniformTupleBefore b (j.val + 1) :=
      field_pos_le_next b j off hoff
    _ ≤ uniformTupleBefore b r := uniformTupleBefore_mono b hnext
    _ = (holzerTuple b).length := uniformTupleBefore_total b
private theorem field_index_lt {r : ℕ} (b : Fin r → ℕ)
    (j : Fin r) (t : ℕ) (ht : t ≤ b j) :
    uniformTupleBefore b j.val + t < (holzerTuple b).length := by
  have h := field_pos_le_length b j t ht
  omega
private theorem field_pos_lt_of_lt {r : ℕ} (b : Fin r → ℕ)
    (j k : Fin r) (u v : ℕ) (hu : u ≤ b j) (hjk : j.val < k.val) :
    1 + uniformTupleBefore b j.val + u <
      1 + uniformTupleBefore b k.val + v := by
  have hleft := field_pos_le_next b j u hu
  have hmiddle : uniformTupleBefore b (j.val + 1) ≤ uniformTupleBefore b k.val := by
    simpa using uniformTupleBefore_mono b (Nat.succ_le_of_lt hjk)
  omega
private theorem getElem_congr_of_eq {α : Type*} {l₁ l₂ : List α} {i j : ℕ}
    (hl : l₁ = l₂) (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) :
    l₁[i]'hi = l₂[j]'hj := by cases hl; cases hij; rfl
private theorem holzerUnaryCode_getElem (a t : ℕ) (ht : t ≤ a) :
    (holzerUnaryCode a)[t]'(by rw [holzerUnaryCode_length]; omega) = decide (t < a) := by
  induction a generalizing t with
  | zero =>
      have ht0 : t = 0 := by omega
      subst t
      simp [holzerUnaryCode]
  | succ a ih =>
      cases t with
      | zero => simp [holzerUnaryCode]
      | succ t =>
          have ht' : t ≤ a := by omega
          simpa [holzerUnaryCode] using ih t ht'
private theorem holzerTuple_field_get {r : ℕ} (b : Fin r → ℕ)
    (j : Fin r) (t : ℕ) (ht : t ≤ b j) :
    (holzerTuple b)[uniformTupleBefore b j.val + t]'(field_index_lt b j t ht) =
      decide (t < b j) := by
  induction r generalizing t with
  | zero => exact Fin.elim0 j
  | succ r ih =>
      cases j using Fin.lastCases with
      | cast i =>
          let bp : Fin r → ℕ := fun x => b x.castSucc
          have htuple : holzerTuple b =
              holzerTuple bp ++ holzerUnaryCode (b (Fin.last r)) := holzerTuple_snoc b
          have hbefore : uniformTupleBefore b i.val = uniformTupleBefore bp i.val :=
            uniformTupleBefore_castSucc b i.val (Nat.le_of_lt i.isLt)
          have ht' : t ≤ bp i := by simpa [bp] using ht
          have hprefix : uniformTupleBefore bp i.val + t < (holzerTuple bp).length :=
            field_index_lt bp i t ht'
          have hidxEq : uniformTupleBefore b i.val + t =
              uniformTupleBefore bp i.val + t := congrArg (fun n => n + t) hbefore
          have hcur : uniformTupleBefore b i.val + t < (holzerTuple b).length :=
            field_index_lt b i.castSucc t ht
          have happend : uniformTupleBefore bp i.val + t <
              (holzerTuple bp ++ holzerUnaryCode (b (Fin.last r))).length := by
            simp only [List.length_append]
            omega
          have h1 : (holzerTuple b)[uniformTupleBefore b i.val + t]'hcur =
              (holzerTuple bp ++ holzerUnaryCode (b (Fin.last r)))[uniformTupleBefore bp i.val + t]'happend :=
            getElem_congr_of_eq htuple hidxEq hcur happend
          have h2 : (holzerTuple bp ++ holzerUnaryCode (b (Fin.last r)))[uniformTupleBefore bp i.val + t]'happend =
              (holzerTuple bp)[uniformTupleBefore bp i.val + t]'hprefix :=
            List.getElem_append_left hprefix
          have h3 : (holzerTuple bp)[uniformTupleBefore bp i.val + t]'hprefix = decide (t < b i.castSucc) := by
            simpa [bp] using ih bp i t ht'
          exact h1.trans (h2.trans h3)
      | last =>
          let bp : Fin r → ℕ := fun x => b x.castSucc
          have htuple : holzerTuple b =
              holzerTuple bp ++ holzerUnaryCode (b (Fin.last r)) := holzerTuple_snoc b
          have hbefore : uniformTupleBefore b r = (holzerTuple bp).length := by
            calc
              uniformTupleBefore b r = uniformTupleBefore bp r :=
                uniformTupleBefore_castSucc b r le_rfl
              _ = (holzerTuple bp).length := uniformTupleBefore_total bp
          have hidxEq : uniformTupleBefore b r + t = (holzerTuple bp).length + t :=
            congrArg (fun n => n + t) hbefore
          have hcur : uniformTupleBefore b r + t < (holzerTuple b).length :=
            field_index_lt b (Fin.last r) t ht
          have happend : (holzerTuple bp).length + t <
              (holzerTuple bp ++ holzerUnaryCode (b (Fin.last r))).length := by
            rw [List.length_append, holzerUnaryCode_length]
            omega
          have hlt2 : t < (holzerUnaryCode (b (Fin.last r))).length := by
            rw [holzerUnaryCode_length]; omega
          have h1 : (holzerTuple b)[uniformTupleBefore b r + t]'hcur =
              (holzerTuple bp ++ holzerUnaryCode (b (Fin.last r)))[(holzerTuple bp).length + t]'happend :=
            getElem_congr_of_eq htuple hidxEq hcur happend
          have h2 : (holzerTuple bp ++ holzerUnaryCode (b (Fin.last r)))[(holzerTuple bp).length + t]'happend =
              (holzerUnaryCode (b (Fin.last r)))[t]'hlt2 := by
            rw [List.getElem_append_right (by omega)]
            simp
          exact h1.trans (h2.trans (holzerUnaryCode_getElem (b (Fin.last r)) t ht))
private theorem sym_right_pos {r : ℕ} (b : Fin r → ℕ)
    (c : UniformTupleCursor r) (h : c.sym b = .right) :
    c.pos b = (holzerTuple b).length + 1 := by
  cases c with
  | mk slot _off =>
      cases slot with
      | left => cases h
      | field _j => cases h
      | right => rfl
private theorem stepRight_valid {r : ℕ} (b : Fin r → ℕ)
    (c : UniformTupleCursor r) (hc : Valid b c) (hnot : c.sym b ≠ .right) :
    Valid b (c.stepRight b) ∧ (c.stepRight b).pos b = c.pos b + 1 := by
  cases c with
  | mk slot off =>
      cases slot with
      | left =>
          have hoff : off = 0 := by simpa [Valid] using hc
          subst off
          by_cases hr : r = 0
          · subst r
            simp only [stepRight]
            constructor
            · simp [Valid]
            · simp [pos, holzerTuple_length]
          · simp only [stepRight, dite_eq_right hr]
            constructor
            · change 0 ≤ b ⟨0, Nat.pos_of_ne_zero hr⟩
              exact Nat.zero_le _
            · change 1 + uniformTupleBefore b 0 + 0 = 0 + 1
              rw [uniformTupleBefore_zero]
      | field j =>
          have hoff : off ≤ b j := by simpa [Valid] using hc
          by_cases hlt : off < b j
          · simp only [stepRight, ite_eq_left hlt]
            constructor
            · change off + 1 ≤ b j
              omega
            · change 1 + uniformTupleBefore b j.val + (off + 1) =
                (1 + uniformTupleBefore b j.val + off) + 1
              omega
          · have heq : off = b j := by omega
            subst off
            by_cases hnext : j.val + 1 < r
            · simp only [stepRight, ite_eq_right (Nat.lt_irrefl _), dite_eq_left hnext]
              constructor
              · change 0 ≤ b ⟨j.val + 1, hnext⟩
                exact Nat.zero_le _
              · change 1 + uniformTupleBefore b (j.val + 1) + 0 =
                  (1 + uniformTupleBefore b j.val + b j) + 1
                rw [uniformTupleBefore_afterField b j]
                omega
            · have hlast : j.val + 1 = r := by omega
              have hprefix : uniformTupleBefore b r =
                  uniformTupleBefore b j.val + (b j + 1) := by
                have h := uniformTupleBefore_afterField b j
                rw [hlast] at h
                exact h
              simp only [stepRight, ite_eq_right (Nat.lt_irrefl _), dite_eq_right hnext]
              constructor
              · simp [Valid]
              · change (holzerTuple b).length + 1 =
                  (1 + uniformTupleBefore b j.val + b j) + 1
                rw [← uniformTupleBefore_total b, hprefix]
                omega
      | right => exact False.elim (hnot rfl)
private theorem stepLeft_valid {r : ℕ} (b : Fin r → ℕ)
    (c : UniformTupleCursor r) (hc : Valid b c) (hnot : c.sym b ≠ .left) :
    Valid b (c.stepLeft b) ∧ (c.stepLeft b).pos b + 1 = c.pos b := by
  cases c with
  | mk slot off =>
      cases slot with
      | left => exact False.elim (hnot rfl)
      | right =>
          have hoff : off = 0 := by simpa [Valid] using hc
          subst off
          by_cases hr : r = 0
          · subst r
            simp only [stepLeft]
            constructor
            · simp [Valid]
            · simp [pos, holzerTuple_length]
          · let j : Fin r := ⟨r - 1, by omega⟩
            have hj : j.val + 1 = r := by dsimp [j]; omega
            have hprefix : uniformTupleBefore b r =
                uniformTupleBefore b j.val + (b j + 1) := by
              have h := uniformTupleBefore_afterField b j
              rw [hj] at h
              exact h
            simp only [stepLeft, dite_eq_right hr]
            constructor
            · change b j ≤ b j
              exact le_rfl
            · change (1 + uniformTupleBefore b j.val + b j) + 1 =
                (holzerTuple b).length + 1
              rw [← uniformTupleBefore_total b, hprefix]
              omega
      | field j =>
          have hoff : off ≤ b j := by simpa [Valid] using hc
          by_cases hpos : 0 < off
          · simp only [stepLeft, dite_eq_left hpos]
            constructor
            · change off - 1 ≤ b j
              omega
            · change (1 + uniformTupleBefore b j.val + (off - 1)) + 1 =
                1 + uniformTupleBefore b j.val + off
              omega
          · have hoff0 : off = 0 := by omega
            subst off
            by_cases hj : 0 < j.val
            · let i : Fin r := ⟨j.val - 1, by omega⟩
              have hi : i.val + 1 = j.val := by dsimp [i]; omega
              have hprefix : uniformTupleBefore b j.val =
                  uniformTupleBefore b i.val + (b i + 1) := by
                rw [← hi, uniformTupleBefore_afterField b i]
              simp only [stepLeft, dite_eq_right (by omega : ¬ 0 < 0), dite_eq_left hj]
              constructor
              · change b i ≤ b i
                exact le_rfl
              · change (1 + uniformTupleBefore b i.val + b i) + 1 =
                  1 + uniformTupleBefore b j.val + 0
                rw [hprefix]
                omega
            · have hj0 : j.val = 0 := by omega
              simp only [stepLeft, dite_eq_right (by omega : ¬ 0 < 0), dite_eq_right hj]
              constructor
              · simp [Valid]
              · change 0 + 1 = 1 + uniformTupleBefore b j.val + 0
                rw [hj0, uniformTupleBefore_zero]
/-- The cursor for the first data cell is valid (Holzer, Lemma 7). -/
theorem uniformTupleCursor_start_valid {r : ℕ} (b : Fin r → ℕ) :
    Valid b (start b) := by
  cases r with
  | zero => simp [start, Valid]
  | succ r => simp [start, Valid]
/-- A newly started cursor has absolute position one (Holzer, Lemma 7). -/
theorem uniformTupleCursor_start_pos {r : ℕ} (b : Fin r → ℕ) :
    (start b).pos b = 1 := by
  cases r with
  | zero => simp [start, pos, holzerTuple_length]
  | succ r => simp [start, pos, uniformTupleBefore]
/-- Every valid cursor is at or before the right marker (Holzer, Lemma 7). -/
theorem Valid.pos_le {r : ℕ} {b : Fin r → ℕ} {c : UniformTupleCursor r}
    (hc : Valid b c) : c.pos b ≤ (holzerTuple b).length + 1 := by
  cases c with
  | mk slot off =>
      cases slot with
      | left => simp [pos]
      | right => simp [pos]
      | field j =>
          have hoff : off ≤ b j := by simpa [Valid] using hc
          have hbound := field_pos_le_length b j off hoff
          simp only [pos]
          omega
/-- Reading a valid cursor agrees with its recorded marker or unary symbol. -/
theorem Valid.read {r : ℕ} {b : Fin r → ℕ} {c : UniformTupleCursor r}
    (hc : Valid b c) :
    ∀ p : Fin ((holzerTuple b).length + 2),
      p.val = c.pos b → HolzerRead (holzerTuple b) p = c.sym b := by
  intro p hp
  cases c with
  | mk slot off =>
      cases slot with
      | left =>
          have hp0 : p.val = 0 := by simpa [pos] using hp
          simp only [HolzerRead, dite_eq_left hp0, sym]
      | right =>
          have hpr : p.val = (holzerTuple b).length + 1 := by simpa [pos] using hp
          have hp0 : p.val ≠ 0 := by omega
          simp only [HolzerRead, dite_eq_right hp0, dite_eq_left hpr, sym]
      | field j =>
          have hoff : off ≤ b j := by simpa [Valid] using hc
          have hpos : p.val = 1 + uniformTupleBefore b j.val + off := by
            simpa [pos] using hp
          have hbound := field_pos_le_length b j off hoff
          have hp0 : p.val ≠ 0 := by omega
          have hpr : p.val ≠ (holzerTuple b).length + 1 := by omega
          have hsub : p.val - 1 = uniformTupleBefore b j.val + off := by omega
          have hget := holzerTuple_field_get b j off hoff
          simp only [HolzerRead, dite_eq_right hp0, dite_eq_right hpr, hsub, hget, sym]
/-- Distinct valid cursors have distinct absolute tape positions. -/
theorem pos_injective {r : ℕ} {b : Fin r → ℕ} {c c' : UniformTupleCursor r}
    (hc : Valid b c) (hc' : Valid b c') (hpos : c.pos b = c'.pos b) : c = c' := by
  cases c with
  | mk s o =>
      cases c' with
      | mk s' o' =>
          cases s with
          | left =>
              cases s' with
              | left =>
                  have ho : o = 0 := by simpa [Valid] using hc
                  have ho' : o' = 0 := by simpa [Valid] using hc'
                  subst o
                  subst o'
                  rfl
              | field j => simp only [pos] at hpos; omega
              | right => simp only [pos] at hpos; omega
          | field j =>
              cases s' with
              | left => simp only [pos] at hpos; omega
              | field k =>
                  have ho : o ≤ b j := by simpa [Valid] using hc
                  have ho' : o' ≤ b k := by simpa [Valid] using hc'
                  simp only [pos] at hpos
                  by_cases hjk : j.val < k.val
                  · have hsep := field_pos_lt_of_lt b j k o o' ho hjk; omega
                  · by_cases hkj : k.val < j.val
                    · have hsep := field_pos_lt_of_lt b k j o' o ho' hkj; omega
                    · have hval : j.val = k.val := by omega
                      have hfields : j = k := Fin.ext hval
                      subst k
                      have heq : o = o' := by omega
                      subst o'
                      rfl
              | right =>
                  have ho : o ≤ b j := by simpa [Valid] using hc
                  have hbound := field_pos_le_length b j o ho
                  simp only [pos] at hpos
                  omega
          | right =>
              cases s' with
              | left => simp only [pos] at hpos; omega
              | field k =>
                  have ho' : o' ≤ b k := by simpa [Valid] using hc'
                  have hbound := field_pos_le_length b k o' ho'
                  simp only [pos] at hpos
                  omega
              | right =>
                  have ho : o = 0 := by simpa [Valid] using hc
                  have ho' : o' = 0 := by simpa [Valid] using hc'
                  subst o
                  subst o'
                  rfl
/-- Every tape position from the left marker through the right marker has a valid cursor representation. -/
theorem exists_valid {r : ℕ} (b : Fin r → ℕ) (π : ℕ)
    (hπ : π ≤ (holzerTuple b).length + 1) :
    ∃ c, Valid b c ∧ c.pos b = π := by
  revert hπ
  induction π with
  | zero =>
      intro _
      exact ⟨⟨.left, 0⟩, by simp [Valid], by simp [pos]⟩
  | succ π ih =>
      intro hπ
      have hprev : π ≤ (holzerTuple b).length + 1 := by omega
      obtain ⟨c, hc, hcpos⟩ := ih hprev
      have hstrict : π < (holzerTuple b).length + 1 := by omega
      have hnot : c.sym b ≠ .right := by
        intro hs
        have hright := sym_right_pos b c hs
        omega
      obtain ⟨hvalid, hstep⟩ := stepRight_valid b c hc hnot
      refine ⟨c.stepRight b, hvalid, ?_⟩
      rw [hstep, hcpos]
/-- A legal unit move preserves cursor validity and changes its position by its signed displacement (Holzer, §2). -/
theorem move_valid {r : ℕ} {b : Fin r → ℕ} {c : UniformTupleCursor r}
    (hc : Valid b c) (m : HolzerDir)
    (hleft : c.sym b = .left → m ≠ .left)
    (hright : c.sym b = .right → m ≠ .right) :
    Valid b (c.move b m) ∧
      ((c.move b m).pos b : ℤ) = (c.pos b : ℤ) + HolzerOffset m := by
  cases m with
  | left =>
      have hnot : c.sym b ≠ .left := by intro hs; exact (hleft hs) rfl
      obtain ⟨hvalid, hpos⟩ := stepLeft_valid b c hc hnot
      refine ⟨by simpa [move] using hvalid, ?_⟩
      change ((c.stepLeft b).pos b : ℤ) = (c.pos b : ℤ) + (-1)
      omega
  | stay => exact ⟨hc, by simp [move, HolzerOffset]⟩
  | right =>
      have hnot : c.sym b ≠ .right := by intro hs; exact (hright hs) rfl
      obtain ⟨hvalid, hpos⟩ := stepRight_valid b c hc hnot
      refine ⟨by simpa [move] using hvalid, ?_⟩
      change ((c.stepRight b).pos b : ℤ) = (c.pos b : ℤ) + 1
      omega
end UniformTupleCursor
/-- Cursor validity does not alter the local legality predicate (Holzer, §2). -/
theorem uniformTupleLegal {r k : ℕ} (b : Fin r → ℕ)
    (c : Fin k → UniformTupleCursor r) (m : Fin k → HolzerDir)
    (_valid : ∀ i, UniformTupleCursor.Valid b (c i)) :
    HolzerLegal (fun i => (c i).sym b) m ↔
      ∀ i, ((c i).sym b = .left → m i ≠ .left) ∧
        ((c i).sym b = .right → m i ≠ .right) :=
  Iff.rfl
/-- A vector of valid cursors observes their symbols on the unary tuple tape (Holzer, §2). -/
theorem uniformTupleCursor_observe {r k q : ℕ} (b : Fin r → ℕ)
    (c : Fin k → UniformTupleCursor r)
    (hc : ∀ i, UniformTupleCursor.Valid b (c i))
    (cfg : HolzerConfig k q (holzerTuple b).length)
    (hpos : ∀ i, (cfg.pos i).val = (c i).pos b) :
    HolzerObserve (holzerTuple b) cfg = fun i => (c i).sym b := by
  funext i
  change HolzerRead (holzerTuple b) (cfg.pos i) = (c i).sym b
  exact UniformTupleCursor.Valid.read (hc i) (cfg.pos i) (hpos i)
/-- The unary tuple length is the sum of field lengths and terminators (Holzer, Lemma 7). -/
theorem uniformTupleCursor_length {r : ℕ} (b : Fin r → ℕ) :
    (holzerTuple b).length = ∑ i : Fin r, (b i + 1) := by
  rw [holzerTuple_length, list_sum_ofFn, Finset.sum_add_distrib]
  simp
end Agafonov.Holzer
