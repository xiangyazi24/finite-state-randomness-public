module
public import Agafonov.MatrixNormality.T36SelectedRootZero
public import Agafonov.MatrixNormality.T36RationalPolynomialSpec
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Semantic, division-free elimination for Theorem 36

Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36
(arXiv:2604.12457v1). All executed coefficient operations are
rational-polynomial list operations. The only coefficient test is
the certified selected-root zero Boolean. A field inverse appears
only in the real-valued proof of back-substitution, not in the
executable elimination procedure.

Each eliminated tail coefficient is p * e_i - e_0 * pivot_i;
the right-hand side is eliminated by the same formula. The pivot
occurrence is removed exactly once, even if syntactically equal
rows occur more than once.
-/

namespace Agafonov.T36Exact

open T36RationalPolynomialArray
open scoped BigOperators

/-- Polynomial coefficients and right-hand side of an affine equation. -/
abbrev RPRow (n : ℕ) := (Fin n → RatPolyArray) × RatPolyArray

namespace RPRow

/-- Interpret a polynomial row at a real argument. -/
noncomputable def eval (x : ℝ) {n : ℕ}
    (e : RPRow n) : (Fin n → ℝ) × ℝ :=
  (fun i => evalReal (e.1 i) x, evalReal e.2 x)

/-- Signed gap: evaluated coefficient pairing minus RHS. -/
noncomputable def gap (x : ℝ) {n : ℕ}
    (e : RPRow n) (y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (evalReal (e.1 i) x * y i)) - evalReal e.2 x

/-- Drop the first coefficient without changing the right-hand side. -/
def tail {n : ℕ} (e : RPRow (n + 1)) : RPRow n :=
  (fun i => e.1 i.succ, e.2)

/-- Fraction-free elimination of the first variable. -/
def elimTail {n : ℕ} (pivot e : RPRow (n + 1)) : RPRow n :=
  (fun i => sub (mul (pivot.1 0) (e.1 i.succ))
    (mul (e.1 0) (pivot.1 i.succ)),
   sub (mul (pivot.1 0) e.2) (mul (e.1 0) pivot.2))

private theorem gap_cons (x : ℝ) {n : ℕ}
    (e : RPRow (n + 1)) (b : ℝ) (y : Fin n → ℝ) :
    gap x e (Fin.cons b y) =
      evalReal (e.1 0) x * b +
        (∑ i : Fin n, (evalReal (e.1 i.succ) x * y i)) -
        evalReal e.2 x := by
  simp [gap, Fin.sum_univ_succ]

private theorem tail_gap (x : ℝ) {n : ℕ}
    (e : RPRow (n + 1)) (b : ℝ) (y : Fin n → ℝ)
    (hz : evalReal (e.1 0) x = 0) :
    gap x (tail e) y = gap x e (Fin.cons b y) := by
  rw [gap_cons]
  simp [gap, tail, hz]

/-- The elimination identity at an arbitrary real argument and any
leading variable, without assuming a nonzero pivot. -/
theorem elimTail_gap (x : ℝ) {n : ℕ}
    (pivot e : RPRow (n + 1)) (b : ℝ) (y : Fin n → ℝ) :
    gap x (elimTail pivot e) y =
      evalReal (pivot.1 0) x * gap x e (Fin.cons b y) -
        evalReal (e.1 0) x * gap x pivot (Fin.cons b y) := by
  rw [gap_cons x e b y, gap_cons x pivot b y]
  simp only [gap, elimTail, evalReal_sub, evalReal_mul]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have hleft :
      (∑ i : Fin n, ((evalReal (pivot.1 0) x *
        evalReal (e.1 i.succ) x) * y i)) =
        evalReal (pivot.1 0) x *
          (∑ i : Fin n, (evalReal (e.1 i.succ) x * y i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright :
      (∑ i : Fin n, ((evalReal (e.1 0) x *
        evalReal (pivot.1 i.succ) x) * y i)) =
        evalReal (e.1 0) x *
          (∑ i : Fin n, (evalReal (pivot.1 i.succ) x * y i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright]
  ring

end RPRow

private def solves (x : ℝ) {n : ℕ}
    (rows : List (RPRow n)) (y : Fin n → ℝ) : Prop :=
  ∀ e ∈ rows, RPRow.gap x e y = 0

/-- Return the first semantically nonzero pivot and the remaining
rows, retaining every occurrence except that particular one. -/
def semanticPivot {q m n : ℕ} (P : CommonRootPacket q m) :
    List (RPRow (n + 1)) →
      Option (RPRow (n + 1) × List (RPRow (n + 1)))
  | [] => none
  | e :: es =>
      if selectedRootZero P (e.1 0) then
        (semanticPivot P es).map (fun z => (z.1, e :: z.2))
      else some (e, es)

private theorem findPivot_none {q m n : ℕ}
    (P : CommonRootPacket q m) :
    ∀ (rows : List (RPRow (n + 1))),
      semanticPivot P rows = none →
        ∀ e ∈ rows, selectedRootZero P (e.1 0) = true := by
  intro rows
  induction rows with
  | nil =>
      intro _ e he
      cases he
  | cons e es ih =>
      intro h f hf
      cases hz : selectedRootZero P (e.1 0) with
      | false =>
          simp [semanticPivot, hz] at h
      | true =>
          have hrest : semanticPivot P es = none := by
            cases hh : semanticPivot P es with
            | none => rfl
            | some z => simp [semanticPivot, hz, hh] at h
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hz
          · exact ih hrest f hf

private theorem cons_head_tail {n : ℕ} (z : Fin (n + 1) → ℝ) :
    (Fin.cons (z 0) (fun i : Fin n => z i.succ) : Fin (n + 1) → ℝ) = z :=
  Fin.cons_self_tail z

private theorem findPivot_some {q m n : ℕ}
    (P : CommonRootPacket q m) :
    ∀ (rows : List (RPRow (n + 1))) (pivot : RPRow (n + 1))
      (rest : List (RPRow (n + 1))),
      semanticPivot P rows = some (pivot, rest) →
        selectedRootZero P (pivot.1 0) = false ∧
        (∀ e, e ∈ rows ↔ e = pivot ∨ e ∈ rest) := by
  intro rows
  induction rows with
  | nil =>
      intro pivot rest h
      cases h
  | cons e es ih =>
      intro pivot rest h
      cases hz : selectedRootZero P (e.1 0) with
      | false =>
          have heq : (e, es) = (pivot, rest) :=
            Option.some.inj (by simpa [semanticPivot, hz] using h)
          have hp : e = pivot := congrArg Prod.fst heq
          have hr : es = rest := congrArg Prod.snd heq
          subst pivot
          subst rest
          refine ⟨hz, ?_⟩
          intro f
          simp [List.mem_cons]
      | true =>
          cases hh : semanticPivot P es with
          | none =>
              simp [semanticPivot, hz, hh] at h
          | some z =>
              rcases z with ⟨p, remain⟩
              have heq : (p, e :: remain) = (pivot, rest) :=
                Option.some.inj (by simpa [semanticPivot, hz, hh] using h)
              have hp : p = pivot := congrArg Prod.fst heq
              have hr : e :: remain = rest := congrArg Prod.snd heq
              subst pivot
              subst rest
              obtain ⟨hnon, hm⟩ := ih p remain hh
              refine ⟨hnon, ?_⟩
              intro f
              simp only [List.mem_cons, hm f]
              tauto

/-- A semantically zero first column is a free variable. -/
private theorem exists_tail_iff (x : ℝ) {n : ℕ}
    (rows : List (RPRow (n + 1)))
    (hz : ∀ e ∈ rows, evalReal (e.1 0) x = 0) :
    (∃ z : Fin (n + 1) → ℝ, solves x rows z) ↔
      ∃ y : Fin n → ℝ, solves x (rows.map RPRow.tail) y := by
  constructor
  · rintro ⟨z, hzrows⟩
    refine ⟨fun i => z i.succ, ?_⟩
    intro f hf
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp hf
    subst f
    have hres :=
      RPRow.tail_gap x e (z 0) (fun i => z i.succ) (hz e he)
    rw [cons_head_tail z] at hres
    exact hres.trans (hzrows e he)
  · rintro ⟨y, hy⟩
    refine ⟨Fin.cons 0 y, ?_⟩
    intro e he
    have hres := RPRow.tail_gap x e 0 y (hz e he)
    exact hres.symm.trans
      (hy _ (List.mem_map.mpr ⟨e, he, rfl⟩))

/-- Real back-substitution, used only in the correctness proof. -/
private noncomputable def pivotHead (x : ℝ) {n : ℕ}
    (pivot : RPRow (n + 1)) (y : Fin n → ℝ) : ℝ :=
  (evalReal pivot.2 x -
    (∑ i : Fin n, (evalReal (pivot.1 i.succ) x * y i))) /
      evalReal (pivot.1 0) x

private theorem pivotHead_zero (x : ℝ) {n : ℕ}
    (pivot : RPRow (n + 1))
    (hp : evalReal (pivot.1 0) x ≠ 0) (y : Fin n → ℝ) :
    RPRow.gap x pivot (Fin.cons (pivotHead x pivot y) y) = 0 := by
  rw [RPRow.gap_cons]
  unfold pivotHead
  rw [mul_div_cancel₀ _ hp]
  ring

/-- Removing a pivot equation and the first variable preserves
solvability in both directions, not just forward soundness. -/
private theorem exists_elim_iff (x : ℝ) {n : ℕ}
    (rows : List (RPRow (n + 1)))
    (pivot : RPRow (n + 1)) (rest : List (RPRow (n + 1)))
    (hp : evalReal (pivot.1 0) x ≠ 0)
    (hmem : ∀ e, e ∈ rows ↔ e = pivot ∨ e ∈ rest) :
    (∃ z : Fin (n + 1) → ℝ, solves x rows z) ↔
      ∃ y : Fin n → ℝ,
        solves x (rest.map (RPRow.elimTail pivot)) y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun i => z i.succ, ?_⟩
    intro f hf
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp hf
    subst f
    have hpzero : RPRow.gap x pivot z = 0 :=
      hz pivot ((hmem pivot).mpr (Or.inl rfl))
    have hezero : RPRow.gap x e z = 0 :=
      hz e ((hmem e).mpr (Or.inr he))
    have hres := RPRow.elimTail_gap x pivot e
      (z 0) (fun i => z i.succ)
    rw [cons_head_tail z, hpzero, hezero] at hres
    simpa using hres
  · rintro ⟨y, hy⟩
    let b := pivotHead x pivot y
    have hpzero : RPRow.gap x pivot (Fin.cons b y) = 0 :=
      pivotHead_zero x pivot hp y
    refine ⟨Fin.cons b y, ?_⟩
    intro e he
    rcases (hmem e).mp he with heq | hrest
    · rw [heq]
      exact hpzero
    · have hred : RPRow.gap x
          (RPRow.elimTail pivot e) y = 0 :=
        hy _ (List.mem_map.mpr ⟨e, hrest, rfl⟩)
      have hres := RPRow.elimTail_gap x pivot e b y
      rw [hpzero, mul_zero, sub_zero] at hres
      have hmul :
          evalReal (pivot.1 0) x *
            RPRow.gap x e (Fin.cons b y) = 0 :=
        hres.symm.trans hred
      exact (mul_eq_zero.mp hmul).resolve_left hp

/-- Exact RHS test at the zero-variable base case. -/
def semanticRhsZero {q m : ℕ} (P : CommonRootPacket q m) :
    List (RPRow 0) → Bool
  | [] => true
  | e :: es => selectedRootZero P e.2 && semanticRhsZero P es

private theorem allZeroRhs_iff {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) :
    ∀ rows : List (RPRow 0),
      semanticRhsZero V.val rows = true ↔
        ∀ e ∈ rows, evalReal e.2 (packetTheta V) = 0 := by
  intro rows
  induction rows with
  | nil =>
      simp [semanticRhsZero]
  | cons e es ih =>
      simp only [semanticRhsZero, Bool.and_eq_true]
      rw [selectedRootZero_correct V e.2, ih]
      constructor
      · rintro ⟨he, hes⟩ f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact he
        · exact hes f hf
      · intro h
        refine ⟨h e (by simp), ?_⟩
        intro f hf
        exact h f (by simp [hf])

private theorem allZeroRhs_correct {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) (rows : List (RPRow 0)) :
    semanticRhsZero V.val rows = true ↔
      ∃ z : Fin 0 → ℝ, solves (packetTheta V) rows z := by
  rw [allZeroRhs_iff V rows]
  constructor
  · intro hz
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    intro e he
    simp [RPRow.gap, hz e he]
  · rintro ⟨z, hz⟩ e he
    simpa [RPRow.gap] using hz e he

/-- Structurally recursive, oracle-free apart from the executable
Boolean selected-root zero test; no polynomial pivot inversion. -/
def solveColumns {q m : ℕ} (P : CommonRootPacket q m) :
    (n : ℕ) → List (RPRow n) → Bool
  | 0, rows => semanticRhsZero P rows
  | n + 1, rows =>
      match semanticPivot P rows with
      | none => solveColumns P n (rows.map RPRow.tail)
      | some (pivot, rest) =>
          solveColumns P n (rest.map (RPRow.elimTail pivot))

/-- Executable semantic linear consistency over polynomial arrays. -/
def solveRowsBool {q m : ℕ} (P : CommonRootPacket q m) :
    {n : ℕ} → List (RPRow n) → Bool :=
  fun {n} rows => solveColumns P n rows

/-- Exact Boolean consistency, including completeness by
real-field back-substitution and all degenerate cases. -/
theorem solveRowsBool_correct {q m n : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) (rows : List (RPRow n)) :
    solveRowsBool V.val rows = true ↔
      ∃ y : Fin n → ℝ,
        ∀ e ∈ rows, RPRow.gap (packetTheta V) e y = 0 := by
  change solveRowsBool V.val rows = true ↔
    ∃ y : Fin n → ℝ, solves (packetTheta V) rows y
  have hmain : ∀ (j : ℕ) (es : List (RPRow j)),
      solveRowsBool V.val es = true ↔
        ∃ y : Fin j → ℝ, solves (packetTheta V) es y := by
    intro j
    induction j with
    | zero =>
        intro es
        exact allZeroRhs_correct V es
    | succ j ih =>
        intro es
        cases hp : semanticPivot V.val es with
        | none =>
            have hz (e : RPRow (j + 1)) (he : e ∈ es) :
                evalReal (e.1 0) (packetTheta V) = 0 :=
              (selectedRootZero_correct V (e.1 0)).mp
                (findPivot_none V.val es hp e he)
            have hiff := exists_tail_iff (packetTheta V) es hz
            simpa only [solveRowsBool, solveColumns, hp] using
              (ih (es.map RPRow.tail)).trans hiff.symm
        | some pair =>
            rcases pair with ⟨pivot, rest⟩
            obtain ⟨hfalse, hmem⟩ :=
              findPivot_some V.val es pivot rest hp
            have hne : evalReal (pivot.1 0) (packetTheta V) ≠ 0 := by
              intro hz
              have htrue :=
                (selectedRootZero_correct V (pivot.1 0)).mpr hz
              rw [hfalse] at htrue
              cases htrue
            have hiff :=
              exists_elim_iff (packetTheta V) es pivot rest hne hmem
            simpa only [solveRowsBool, solveColumns, hp] using
              (ih (rest.map (RPRow.elimTail pivot))).trans hiff.symm
  exact hmain n rows

end Agafonov.T36Exact
