module
public import Agafonov.Holzer.UniformIntervalFormula
@[expose] public section

/-!
# Numerical cursors of the interval formula

Holzer (2002), Theorem 8. A cursor of the heap-address decoder is described by
a kind and six natural numbers. The numerical child and label maps follow the
frozen cursor operations exactly, so that the decoder becomes an arithmetic
iteration over the bits of the heap address.
-/

namespace Agafonov.Holzer

noncomputable section

/-- Numerical description of a cursor: a kind and six fields. -/
structure CurN where
  kd : ℕ
  ua : ℕ
  ub : ℕ
  uc : ℕ
  ud : ℕ
  ue : ℕ
  uf : ℕ

/-- The numerical description of an absent node. -/
def absentN : CurN := ⟨10, 0, 0, 0, 0, 0, 0⟩

/-- The numerical data of a stream needed by the decoder. -/
structure CurEnv where
  b : ℕ
  dep : ℕ
  hgt : ℕ
  st : ℕ
  acc : ℕ → ℕ
  leaf : ℕ → ℕ → ℕ → ℕ → CurN

/-- Numerical form of the normalization of an interval descriptor. -/
def icurN (E : CurEnv) (h a len s r : ℕ) : CurN :=
  if h = 0 ∨ len ≤ 1 then E.leaf a len s r else ⟨8, h - 1, a, len, s, r, 0⟩

/-- Numerical form of one cursor step along a path bit. -/
def childN (E : CurEnv) (x : CurN) (bt : ℕ) : CurN :=
  if x.kd = 0 ∨ x.kd = 1 then absentN
  else if x.kd = 2 then (if bt = 0 then ⟨1, x.ua, 0, 0, 0, 0, 0⟩ else absentN)
  else if x.kd = 3 then
    (if bt = 0 then ⟨0, x.ub, 0, 0, 0, 0, 0⟩ else ⟨2, x.ua, 0, 0, 0, 0, 0⟩)
  else if x.kd = 4 then
    (if bt = 0 then ⟨0, x.ub, 0, 0, 0, 0, 0⟩ else ⟨1, x.ua, 0, 0, 0, 0, 0⟩)
  else if x.kd = 5 then
    (if bt = 0 then ⟨3, x.ua, x.ub, 0, 0, 0, 0⟩ else ⟨4, x.ua, x.uc, 0, 0, 0, 0⟩)
  else if x.kd = 6 then
    (if E.b ≤ x.ua then absentN
      else if bt = 0 then ⟨7, x.ua, 0, 0, 0, 0, 0⟩ else ⟨6, x.ua + 1, 0, 0, 0, 0, 0⟩)
  else if x.kd = 7 then
    (if bt = 0 then ⟨0, E.acc x.ua, 0, 0, 0, 0, 0⟩ else icurN E E.hgt 0 E.dep E.st x.ua)
  else if x.kd = 8 then
    (if E.b ≤ x.uf then absentN
      else if bt = 0 then ⟨9, x.ua, x.ub, x.uc, x.ud, x.ue, x.uf⟩
      else ⟨8, x.ua, x.ub, x.uc, x.ud, x.ue, x.uf + 1⟩)
  else if x.kd = 9 then
    (if bt = 0 then icurN E x.ua x.ub (x.uc / 2) x.ud x.uf
      else icurN E x.ua (x.ub + x.uc / 2) (x.uc - x.uc / 2) x.uf x.ue)
  else absentN

/-- Numerical form of the node label. -/
def labelN (b : ℕ) (x : CurN) : ℕ :=
  if x.kd = 0 then 1 + x.ua
  else if x.kd = 1 then 6 + x.ua
  else if x.kd = 2 then 3
  else if x.kd = 3 ∨ x.kd = 4 ∨ x.kd = 7 ∨ x.kd = 9 then 4
  else if x.kd = 5 then 5
  else if x.kd = 6 then (if b ≤ x.ua then 1 else 5)
  else if x.kd = 8 then (if b ≤ x.uf then 1 else 5)
  else 0

/-- A numerical description matches a cursor. -/
def CurMatch {b n : ℕ} : CWFormulaCursor b n → CurN → Prop
  | .atom (.constant v), x => x.kd = 0 ∧ x.ua = v.toNat
  | .atom (.«variable» j), x => x.kd = 1 ∧ x.ua = j.val
  | .atom (.negVariable j), x => x.kd = 2 ∧ x.ua = j.val
  | .atom (.zeroTerm j ok), x => x.kd = 3 ∧ x.ua = j.val ∧ x.ub = ok.toNat
  | .atom (.oneTerm j ok), x => x.kd = 4 ∧ x.ua = j.val ∧ x.ub = ok.toNat
  | .atom (.queryTest j z o), x =>
      x.kd = 5 ∧ x.ua = j.val ∧ x.ub = z.toNat ∧ x.uc = o.toNat
  | .topChain rs, x => x.kd = 6 ∧ rs = (cwSlots b).drop x.ua
  | .topTerm r, x => x.kd = 7 ∧ x.ua = r.val
  | .midChain h a len s r us, x =>
      x.kd = 8 ∧ x.ua = h ∧ x.ub = a ∧ x.uc = len ∧ x.ud = s.val ∧ x.ue = r.val ∧
        us = (cwSlots b).drop x.uf
  | .midTerm h a len s r u, x =>
      x.kd = 9 ∧ x.ua = h ∧ x.ub = a ∧ x.uc = len ∧ x.ud = s.val ∧ x.ue = r.val ∧
        x.uf = u.val

/-- Matching for an optional cursor: the absent node has kind ten. -/
def CurMatchO {b n : ℕ} : Option (CWFormulaCursor b n) → CurN → Prop
  | none, x => x.kd = 10
  | some c, x => CurMatch c x

/-- The environment is the numerical data of the stream at length `n`. -/
structure CurEnvOk (S : CWStreamSpec) (n : ℕ) (E : CurEnv) : Prop where
  b_eq : E.b = S.b
  dep_eq : E.dep = S.depth n
  hgt_eq : E.hgt = Nat.log 2 (S.depth n) + 1
  st_eq : E.st = S.start.val
  acc_eq : ∀ r : Fin S.b, E.acc r.val = (decide (r ∈ S.accepting)).toNat
  leaf_eq : ∀ (a len : ℕ) (s r : Fin S.b),
    CurMatch (b := S.b) (n := n) (CWFormulaCursor.atom (cwLeafAtom S n a len s r))
      (E.leaf a len s.val r.val)

theorem slots_drop_nil {b i : ℕ} (h : b ≤ i) : (cwSlots b).drop i = [] := by
  apply List.drop_of_length_le
  simpa [cwSlots] using h

theorem slots_drop_cons {b i : ℕ} (h : i < b) :
    (cwSlots b).drop i = ⟨i, h⟩ :: (cwSlots b).drop (i + 1) := by
  have hl : i < (cwSlots b).length := by simpa [cwSlots] using h
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  simp [cwSlots]

theorem curMatch_icur (S : CWStreamSpec) (n : ℕ) (E : CurEnv) (hE : CurEnvOk S n E)
    (h a len : ℕ) (s r : Fin S.b) :
    CurMatch (cwIntervalCursor S n h a len s r) (icurN E h a len s.val r.val) := by
  cases h with
  | zero =>
      unfold icurN cwIntervalCursor
      rw [ite_eq_left (Or.inl rfl)]
      exact hE.leaf_eq a len s r
  | succ h =>
      by_cases hs : len ≤ 1
      · rw [show cwIntervalCursor S n (h + 1) a len s r =
            CWFormulaCursor.atom (cwLeafAtom S n a len s r) by
              simp only [cwIntervalCursor, ite_eq_left hs]]
        unfold icurN
        rw [ite_eq_left (Or.inr hs)]
        exact hE.leaf_eq a len s r
      · have hn : ¬ (h + 1 = 0 ∨ len ≤ 1) := by omega
        rw [show cwIntervalCursor S n (h + 1) a len s r =
            CWFormulaCursor.midChain h a len s r (cwSlots S.b) by
              simp only [cwIntervalCursor, ite_eq_right hs]]
        unfold icurN
        rw [ite_eq_right hn]
        refine ⟨rfl, Nat.add_sub_cancel h 1, rfl, rfl, rfl, rfl, ?_⟩
        exact List.drop_zero.symm

theorem curMatch_child_atom (S : CWStreamSpec) (n : ℕ) (E : CurEnv)
    (c : CWIntervalAtom n) (x : CurN) (hx : CurMatch (b := S.b) (CWFormulaCursor.atom c) x)
    (bit : Bool) :
    CurMatchO (cwCursorChild S n (CWFormulaCursor.atom c) bit) (childN E x bit.toNat) := by
  cases c with
  | constant v =>
      obtain ⟨hk, _⟩ := hx
      have e : childN E x bit.toNat = absentN := by simp [childN, hk]
      rw [e]
      cases bit <;> exact (rfl : absentN.kd = 10)
  | «variable» j =>
      obtain ⟨hk, _⟩ := hx
      have e : childN E x bit.toNat = absentN := by simp [childN, hk]
      rw [e]
      cases bit <;> exact (rfl : absentN.kd = 10)
  | negVariable j =>
      obtain ⟨hk, hua⟩ := hx
      cases bit
      · have e : childN E x 0 = ⟨1, x.ua, 0, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom (CWIntervalAtom.«variable» j))) (childN E x 0)
        rw [e]
        exact ⟨rfl, hua⟩
      · have e : childN E x 1 = absentN := by simp [childN, hk]
        show CurMatchO (none : Option (CWFormulaCursor S.b n)) (childN E x 1)
        rw [e]
        exact rfl
  | zeroTerm j ok =>
      obtain ⟨hk, hua, hub⟩ := hx
      cases bit
      · have e : childN E x 0 = ⟨0, x.ub, 0, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom (CWIntervalAtom.constant ok))) (childN E x 0)
        rw [e]
        exact ⟨rfl, hub⟩
      · have e : childN E x 1 = ⟨2, x.ua, 0, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom (CWIntervalAtom.negVariable j))) (childN E x 1)
        rw [e]
        exact ⟨rfl, hua⟩
  | oneTerm j ok =>
      obtain ⟨hk, hua, hub⟩ := hx
      cases bit
      · have e : childN E x 0 = ⟨0, x.ub, 0, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom (CWIntervalAtom.constant ok))) (childN E x 0)
        rw [e]
        exact ⟨rfl, hub⟩
      · have e : childN E x 1 = ⟨1, x.ua, 0, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom (CWIntervalAtom.«variable» j))) (childN E x 1)
        rw [e]
        exact ⟨rfl, hua⟩
  | queryTest j z o =>
      obtain ⟨hk, hua, hub, huc⟩ := hx
      cases bit
      · have e : childN E x 0 = ⟨3, x.ua, x.ub, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom (CWIntervalAtom.zeroTerm j z))) (childN E x 0)
        rw [e]
        exact ⟨rfl, hua, hub⟩
      · have e : childN E x 1 = ⟨4, x.ua, x.uc, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom (CWIntervalAtom.oneTerm j o))) (childN E x 1)
        rw [e]
        exact ⟨rfl, hua, huc⟩

theorem curMatch_child (S : CWStreamSpec) (n : ℕ) (E : CurEnv) (hE : CurEnvOk S n E)
    (c : CWFormulaCursor S.b n) (x : CurN) (hx : CurMatch c x) (bit : Bool) :
    CurMatchO (cwCursorChild S n c bit) (childN E x bit.toNat) := by
  cases c with
  | atom c => exact curMatch_child_atom S n E c x hx bit
  | topChain rs =>
      obtain ⟨hk, hrs⟩ := hx
      by_cases hb : S.b ≤ x.ua
      · have hnil : rs = [] := by rw [hrs]; exact slots_drop_nil hb
        have e : childN E x bit.toNat = absentN := by simp [childN, hk, hE.b_eq, hb]
        subst hnil
        rw [e]
        cases bit <;> exact (rfl : absentN.kd = 10)
      · have hlt : x.ua < S.b := by omega
        subst hrs
        rw [slots_drop_cons hlt]
        cases bit
        · have e : childN E x 0 = ⟨7, x.ua, 0, 0, 0, 0, 0⟩ := by
            simp [childN, hk, hE.b_eq, hb]
          show CurMatchO (some (CWFormulaCursor.topTerm ⟨x.ua, hlt⟩)) (childN E x 0)
          rw [e]
          exact ⟨rfl, rfl⟩
        · have e : childN E x 1 = ⟨6, x.ua + 1, 0, 0, 0, 0, 0⟩ := by
            simp [childN, hk, hE.b_eq, hb]
          show CurMatchO (some (CWFormulaCursor.topChain ((cwSlots S.b).drop (x.ua + 1))))
            (childN E x 1)
          rw [e]
          exact ⟨rfl, rfl⟩
  | topTerm r =>
      obtain ⟨hk, hua⟩ := hx
      cases bit
      · have e : childN E x 0 = ⟨0, E.acc x.ua, 0, 0, 0, 0, 0⟩ := by simp [childN, hk]
        show CurMatchO (some (CWFormulaCursor.atom
          (CWIntervalAtom.constant (decide (r ∈ S.accepting))))) (childN E x 0)
        rw [e]
        exact ⟨rfl, by rw [hua]; exact hE.acc_eq r⟩
      · have e : childN E x 1 =
            icurN E (Nat.log 2 (S.depth n) + 1) 0 (S.depth n) S.start.val r.val := by
          simp [childN, hk, hE.hgt_eq, hE.dep_eq, hE.st_eq, hua]
        show CurMatchO (some (cwIntervalCursor S n (Nat.log 2 (S.depth n) + 1) 0 (S.depth n)
          S.start r)) (childN E x 1)
        rw [e]
        exact curMatch_icur S n E hE _ _ _ _ _
  | midChain h a len s r us =>
      obtain ⟨hk, hh, ha, hl, hs, hr, hus⟩ := hx
      by_cases hb : S.b ≤ x.uf
      · have hnil : us = [] := by rw [hus]; exact slots_drop_nil hb
        have e : childN E x bit.toNat = absentN := by simp [childN, hk, hE.b_eq, hb]
        subst hnil
        rw [e]
        cases bit <;> exact (rfl : absentN.kd = 10)
      · have hlt : x.uf < S.b := by omega
        subst hus
        rw [slots_drop_cons hlt]
        cases bit
        · have e : childN E x 0 = ⟨9, x.ua, x.ub, x.uc, x.ud, x.ue, x.uf⟩ := by
            simp [childN, hk, hE.b_eq, hb]
          show CurMatchO (some (CWFormulaCursor.midTerm h a len s r ⟨x.uf, hlt⟩)) (childN E x 0)
          rw [e]
          exact ⟨rfl, hh, ha, hl, hs, hr, rfl⟩
        · have e : childN E x 1 = ⟨8, x.ua, x.ub, x.uc, x.ud, x.ue, x.uf + 1⟩ := by
            simp [childN, hk, hE.b_eq, hb]
          show CurMatchO (some (CWFormulaCursor.midChain h a len s r
            ((cwSlots S.b).drop (x.uf + 1)))) (childN E x 1)
          rw [e]
          exact ⟨rfl, hh, ha, hl, hs, hr, rfl⟩
  | midTerm h a len s r u =>
      obtain ⟨hk, hh, ha, hl, hs, hr, hu⟩ := hx
      cases bit
      · have e : childN E x 0 = icurN E h a (len / 2) s.val u.val := by
          simp [childN, hk, hh, ha, hl, hs, hu]
        show CurMatchO (some (cwIntervalCursor S n h a (len / 2) s u)) (childN E x 0)
        rw [e]
        exact curMatch_icur S n E hE _ _ _ _ _
      · have e : childN E x 1 = icurN E h (a + len / 2) (len - len / 2) u.val r.val := by
          simp [childN, hk, hh, ha, hl, hr, hu]
        show CurMatchO (some (cwIntervalCursor S n h (a + len / 2) (len - len / 2) u r))
          (childN E x 1)
        rw [e]
        exact curMatch_icur S n E hE _ _ _ _ _

theorem curMatch_label (S : CWStreamSpec) (n : ℕ) (c : CWFormulaCursor S.b n) (x : CurN)
    (hx : CurMatch c x) : labelN S.b x = cwCursorLabel c := by
  cases c with
  | atom c =>
      cases c with
      | constant v =>
          obtain ⟨hk, hua⟩ := hx
          cases v <;> simp_all [labelN, cwCursorLabel, cwAtomLabel]
      | «variable» j =>
          obtain ⟨hk, hua⟩ := hx
          simp [labelN, cwCursorLabel, cwAtomLabel, hk, hua]
      | negVariable j =>
          obtain ⟨hk, _⟩ := hx
          simp [labelN, cwCursorLabel, cwAtomLabel, hk]
      | zeroTerm j ok =>
          obtain ⟨hk, _⟩ := hx
          simp [labelN, cwCursorLabel, cwAtomLabel, hk]
      | oneTerm j ok =>
          obtain ⟨hk, _⟩ := hx
          simp [labelN, cwCursorLabel, cwAtomLabel, hk]
      | queryTest j z o =>
          obtain ⟨hk, _⟩ := hx
          simp [labelN, cwCursorLabel, cwAtomLabel, hk]
  | topChain rs =>
      obtain ⟨hk, hrs⟩ := hx
      by_cases hb : S.b ≤ x.ua
      · have hnil : rs = [] := by rw [hrs]; exact slots_drop_nil hb
        subst hnil
        simp [labelN, cwCursorLabel, hk, hb]
      · have hlt : x.ua < S.b := by omega
        subst hrs
        rw [slots_drop_cons hlt]
        simp [labelN, cwCursorLabel, hk, hb]
  | topTerm r =>
      obtain ⟨hk, _⟩ := hx
      simp [labelN, cwCursorLabel, hk]
  | midChain h a len s r us =>
      obtain ⟨hk, _, _, _, _, _, hus⟩ := hx
      by_cases hb : S.b ≤ x.uf
      · have hnil : us = [] := by rw [hus]; exact slots_drop_nil hb
        subst hnil
        simp [labelN, cwCursorLabel, hk, hb]
      · have hlt : x.uf < S.b := by omega
        subst hus
        rw [slots_drop_cons hlt]
        simp [labelN, cwCursorLabel, hk, hb]
  | midTerm h a len s r u =>
      obtain ⟨hk, _⟩ := hx
      simp [labelN, cwCursorLabel, hk]

end

end Agafonov.Holzer
