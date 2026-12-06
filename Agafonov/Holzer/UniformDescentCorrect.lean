module
public import Agafonov.Holzer.UniformDescentDefs
public import Agafonov.Holzer.UniformFormulaLabels
@[expose] public section

/-!
# Correctness of the numerical descent

Holzer (2002), Theorem 8. Walking down the heap addresses of a formula tree
with the explicit descent states of `UniformDescentDefs` yields exactly the
instruction of the padded Barrington word at the requested index. The proof
tracks the instruction denoted by a state at a given remaining fuel and shows
that one descent step preserves it, up to the inversion flag.
-/

namespace Agafonov.Holzer

noncomputable section

/-- Apply the inversion flag to an instruction. -/
def descTwistInstr {n : ℕ} (s : Bool) (i : BarringtonInstruction n) :
    BarringtonInstruction n :=
  if s then barringtonInstructionInv i else i

/-- The instruction denoted by a state at a given remaining fuel. -/
def descNodeInstr {n : ℕ} (F : HolzerFormula n) (σ : DescState) (h : ℕ) :
    BarringtonInstruction n :=
  if σ.kst then .constant (barringtonTarget σ.a) else
    match holzerFormulaAt F σ.p with
    | none => uniformBarringtonIdentity
    | some g => uniformBarringtonInstrAt g h σ.a σ.e σ.j

theorem barringtonInstructionInv_inv {n : ℕ} (i : BarringtonInstruction n) :
    barringtonInstructionInv (barringtonInstructionInv i) = i := by
  cases i <;> simp [barringtonInstructionInv]

theorem descTwistInstr_inv {n : ℕ} (s : Bool) (i : BarringtonInstruction n) :
    descTwistInstr s (barringtonInstructionInv i) = descTwistInstr (!s) i := by
  cases s <;> simp [descTwistInstr, barringtonInstructionInv_inv]

theorem descTwistInstr_identity {n : ℕ} (s : Bool) :
    descTwistInstr s (uniformBarringtonIdentity : BarringtonInstruction n) =
      uniformBarringtonIdentity := by
  cases s <;> simp [descTwistInstr, uniformBarringtonIdentity, barringtonInstructionInv]

theorem descNodeInstr_some {n : ℕ} (F : HolzerFormula n) (σ : DescState) (h : ℕ)
    (g : HolzerFormula n) (hk : σ.kst = false)
    (hp : holzerFormulaAt F σ.p = some g) :
    descNodeInstr F σ h = uniformBarringtonInstrAt g h σ.a σ.e σ.j := by
  simp [descNodeInstr, hk, hp]

theorem descNodeInstr_zero {n : ℕ} (F : HolzerFormula n) (σ : DescState)
    (h : ℕ) (hp : σ.p = 0) (hk : σ.kst = false) :
    descNodeInstr F σ h = uniformBarringtonIdentity := by
  simp [descNodeInstr, hp, hk, holzerFormulaAt_zero]

theorem instrAt_const {n : ℕ} (c : Bool) (h : ℕ) (a : BarringtonPerm) (e : Bool)
    (j : ℕ) :
    uniformBarringtonInstrAt (.const c : HolzerFormula n) h a e j =
      if j = 0 then uniformBarringtonLeafInstruction (.const c : HolzerFormula n) a e
      else uniformBarringtonIdentity := by
  cases h <;> simp [uniformBarringtonInstrAt]

theorem instrAt_var {n : ℕ} (i : Fin n) (h : ℕ) (a : BarringtonPerm) (e : Bool)
    (j : ℕ) :
    uniformBarringtonInstrAt (.var i : HolzerFormula n) h a e j =
      if j = 0 then uniformBarringtonLeafInstruction (.var i : HolzerFormula n) a e
      else uniformBarringtonIdentity := by
  cases h <;> simp [uniformBarringtonInstrAt]

theorem instrAt_neg {n : ℕ} (g : HolzerFormula n) (h : ℕ) (a : BarringtonPerm)
    (e : Bool) (j : ℕ) :
    uniformBarringtonInstrAt (.neg g) (h + 1) a e j =
      uniformBarringtonNegAt (j / 8 ^ h) (j % 8 ^ h)
        (fun k => uniformBarringtonInstrAt g h a (!e) k) := by
  rw [uniformBarringtonInstrAt]

theorem instrAt_conj_true {n : ℕ} (g k : HolzerFormula n) (h : ℕ) (a : BarringtonPerm)
    (j : ℕ) :
    uniformBarringtonInstrAt (.conj g k) (h + 1) a true j =
      uniformBarringtonOrAt a (8 ^ h) (j / 8 ^ h) (j % 8 ^ h)
        (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) false t)
        (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) false t) := by
  rw [uniformBarringtonInstrAt]
  simp

theorem instrAt_conj_false {n : ℕ} (g k : HolzerFormula n) (h : ℕ) (a : BarringtonPerm)
    (j : ℕ) :
    uniformBarringtonInstrAt (.conj g k) (h + 1) a false j =
      uniformBarringtonAndAt (8 ^ h) (j / 8 ^ h) (j % 8 ^ h)
        (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) false t)
        (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) false t) := by
  rw [uniformBarringtonInstrAt]
  simp

theorem instrAt_disj_true {n : ℕ} (g k : HolzerFormula n) (h : ℕ) (a : BarringtonPerm)
    (j : ℕ) :
    uniformBarringtonInstrAt (.disj g k) (h + 1) a true j =
      uniformBarringtonAndAt (8 ^ h) (j / 8 ^ h) (j % 8 ^ h)
        (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) true t)
        (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) true t) := by
  rw [uniformBarringtonInstrAt]
  simp

theorem instrAt_disj_false {n : ℕ} (g k : HolzerFormula n) (h : ℕ) (a : BarringtonPerm)
    (j : ℕ) :
    uniformBarringtonInstrAt (.disj g k) (h + 1) a false j =
      uniformBarringtonOrAt a (8 ^ h) (j / 8 ^ h) (j % 8 ^ h)
        (fun t => uniformBarringtonInstrAt g h (a * uniformBarringtonConjugatorS) true t)
        (fun t => uniformBarringtonInstrAt k h (a * uniformBarringtonConjugatorT) true t) := by
  rw [uniformBarringtonInstrAt]
  simp

theorem negAt_ge {n : ℕ} (b r : ℕ) (P : ℕ → BarringtonInstruction n) (hb : 1 ≤ b) :
    uniformBarringtonNegAt b r P = uniformBarringtonIdentity := by
  unfold uniformBarringtonNegAt
  rw [ite_eq_right (by omega)]

theorem negAt_zero {n : ℕ} (r : ℕ) (P : ℕ → BarringtonInstruction n) :
    uniformBarringtonNegAt 0 r P = P r := by
  unfold uniformBarringtonNegAt
  rw [ite_eq_left rfl]

theorem andAt_ge {n : ℕ} (L b r : ℕ) (P Q : ℕ → BarringtonInstruction n)
    (hb : 4 ≤ b) : uniformBarringtonAndAt L b r P Q = uniformBarringtonIdentity := by
  unfold uniformBarringtonAndAt
  split <;> first | rfl | (exfalso; omega)

theorem orAt_ge {n : ℕ} (a : BarringtonPerm) (L b r : ℕ)
    (P Q : ℕ → BarringtonInstruction n)
    (hb : 5 ≤ b) : uniformBarringtonOrAt a L b r P Q = uniformBarringtonIdentity := by
  unfold uniformBarringtonOrAt
  split <;> first | rfl | (exfalso; omega)

/-- Beyond the padded length every instruction is the identity. -/
theorem instrAt_ge {n : ℕ} (h : ℕ) :
    ∀ (g : HolzerFormula n) (a : BarringtonPerm) (e : Bool) (j : ℕ),
      8 ^ h ≤ j → uniformBarringtonInstrAt g h a e j = uniformBarringtonIdentity := by
  induction h with
  | zero =>
      intro g a e j hj
      rw [uniformBarringtonInstrAt, ite_eq_right (by simp at hj; omega)]
  | succ h ih =>
      intro g a e j hj
      have hL : 0 < 8 ^ h := Nat.pow_pos (by decide)
      have hpos : 0 < 8 ^ (h + 1) := Nat.pow_pos (by decide)
      have hb8 : 8 ≤ j / 8 ^ h := by
        rw [Nat.le_div_iff_mul_le hL]
        rw [pow_succ] at hj
        omega
      cases g with
      | const c =>
          rw [instrAt_const, ite_eq_right (by omega)]
      | var i =>
          rw [instrAt_var, ite_eq_right (by omega)]
      | neg g1 =>
          rw [instrAt_neg]
          exact negAt_ge _ _ _ (by omega)
      | conj g1 g2 =>
          cases e
          · rw [instrAt_conj_false]
            exact andAt_ge _ _ _ _ _ (by omega)
          · rw [instrAt_conj_true]
            exact orAt_ge _ _ _ _ _ _ (by omega)
      | disj g1 g2 =>
          cases e
          · rw [instrAt_disj_false]
            exact orAt_ge _ _ _ _ _ _ (by omega)
          · rw [instrAt_disj_true]
            exact andAt_ge _ _ _ _ _ (by omega)

theorem descAnd_ge (σ : DescState) (L b r : ℕ) (e : Bool) (hb : 4 ≤ b) :
    descAnd σ L b r e = { σ with p := 0, big := σ.big / 8 } := by
  unfold descAnd
  split <;> first | rfl | (exfalso; omega)

theorem descOr_ge (σ : DescState) (L b r : ℕ) (e : Bool) (hb : 5 ≤ b) :
    descOr σ L b r e = { σ with p := 0, big := σ.big / 8 } := by
  unfold descOr
  split <;> first | rfl | (exfalso; omega)

/-- A conjunction block step preserves the denoted instruction. -/
theorem descAnd_instr {n : ℕ} (F : HolzerFormula n) (h : ℕ) (σ : DescState)
    (hk : σ.kst = false) (g1 g2 : HolzerFormula n)
    (hl : holzerFormulaAt F (2 * σ.p) = some g1)
    (hr : holzerFormulaAt F (2 * σ.p + 1) = some g2) (b r : ℕ) (e' : Bool) :
    descTwistInstr (descAnd σ (8 ^ h) b r e').s
        (descNodeInstr F (descAnd σ (8 ^ h) b r e') h) =
      descTwistInstr σ.s
        (uniformBarringtonAndAt (8 ^ h) b r
          (fun t => uniformBarringtonInstrAt g1 h
            (σ.a * uniformBarringtonConjugatorS) e' t)
          (fun t => uniformBarringtonInstrAt g2 h
            (σ.a * uniformBarringtonConjugatorT) e' t)) := by
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b) with
    rfl | rfl | rfl | rfl | hge
  · simp [descAnd, descMove, descNodeInstr, uniformBarringtonAndAt, hl, hk]
  · simp [descAnd, descMove, descNodeInstr, uniformBarringtonAndAt, hr, hk]
  · simp [descAnd, descMove, descNodeInstr, uniformBarringtonAndAt, hl, hk,
      descTwistInstr_inv]
  · simp [descAnd, descMove, descNodeInstr, uniformBarringtonAndAt, hr, hk,
      descTwistInstr_inv]
  · have hz := descNodeInstr_zero F { σ with p := 0, big := σ.big / 8 } h rfl hk
    rw [descAnd_ge _ _ _ _ _ hge, andAt_ge _ _ _ _ _ hge, hz]

/-- A disjunction block step preserves the denoted instruction. -/
theorem descOr_instr {n : ℕ} (F : HolzerFormula n) (h : ℕ) (σ : DescState)
    (hk : σ.kst = false) (g1 g2 : HolzerFormula n)
    (hl : holzerFormulaAt F (2 * σ.p) = some g1)
    (hr : holzerFormulaAt F (2 * σ.p + 1) = some g2) (b r : ℕ) (e' : Bool) :
    descTwistInstr (descOr σ (8 ^ h) b r e').s
        (descNodeInstr F (descOr σ (8 ^ h) b r e') h) =
      descTwistInstr σ.s
        (uniformBarringtonOrAt σ.a (8 ^ h) b r
          (fun t => uniformBarringtonInstrAt g1 h
            (σ.a * uniformBarringtonConjugatorS) e' t)
          (fun t => uniformBarringtonInstrAt g2 h
            (σ.a * uniformBarringtonConjugatorT) e' t)) := by
  have hz := descNodeInstr_zero F { σ with p := 0, big := σ.big / 8 } h rfl hk
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b) with
    rfl | rfl | rfl | rfl | rfl | hge
  · by_cases hr0 : r = 0
    · simp [descOr, descNodeInstr, uniformBarringtonOrAt, hr0]
    · rw [descOr, ite_eq_right hr0, hz]
      simp [uniformBarringtonOrAt, hr0, descTwistInstr_identity]
  · simp [descOr, descMove, descNodeInstr, uniformBarringtonOrAt, hr, hk]
  · simp [descOr, descMove, descNodeInstr, uniformBarringtonOrAt, hl, hk]
  · simp [descOr, descMove, descNodeInstr, uniformBarringtonOrAt, hr, hk,
      descTwistInstr_inv]
  · simp [descOr, descMove, descNodeInstr, uniformBarringtonOrAt, hl, hk,
      descTwistInstr_inv]
  · rw [descOr_ge _ _ _ _ _ hge, orAt_ge _ _ _ _ _ _ hge, hz]

theorem descStep_big (lab : ℕ → ℕ) (σ : DescState) :
    (descStep lab σ).big = σ.big / 8 := by
  unfold descStep descAnd descOr descMove
  dsimp only
  repeat' split
  all_goals rfl

theorem descStep_other (lab : ℕ → ℕ) (σ : DescState) (hk : σ.kst = false)
    (hbig : ¬ σ.big < 8) (h3 : lab σ.p ≠ 3) (h4 : lab σ.p ≠ 4) (h5 : lab σ.p ≠ 5) :
    descStep lab σ = { σ with big := σ.big / 8 } := by
  unfold descStep
  rw [ite_eq_right (by simp [hk, hbig])]
  dsimp only
  split
  · next heq => exact absurd heq h3
  · next heq => exact absurd heq h4
  · next heq => exact absurd heq h5
  · rfl

theorem descStep_neg (lab : ℕ → ℕ) (σ : DescState) (hk : σ.kst = false)
    (hbig : ¬ σ.big < 8) (hl : lab σ.p = 3) :
    descStep lab σ =
      if σ.j / (σ.big / 8) = 0 then
        descMove σ (2 * σ.p) σ.a (!σ.e) (σ.j % (σ.big / 8)) false
      else { σ with p := 0, big := σ.big / 8 } := by
  unfold descStep
  simp [hk, hbig, hl]

theorem descStep_conj_true (lab : ℕ → ℕ) (σ : DescState) (hk : σ.kst = false)
    (hbig : ¬ σ.big < 8) (hl : lab σ.p = 4) (he : σ.e = true) :
    descStep lab σ =
      descOr σ (σ.big / 8) (σ.j / (σ.big / 8)) (σ.j % (σ.big / 8)) false := by
  unfold descStep
  simp [hk, hbig, hl, he]

theorem descStep_conj_false (lab : ℕ → ℕ) (σ : DescState) (hk : σ.kst = false)
    (hbig : ¬ σ.big < 8) (hl : lab σ.p = 4) (he : σ.e = false) :
    descStep lab σ =
      descAnd σ (σ.big / 8) (σ.j / (σ.big / 8)) (σ.j % (σ.big / 8)) false := by
  unfold descStep
  simp [hk, hbig, hl, he]

theorem descStep_disj_true (lab : ℕ → ℕ) (σ : DescState) (hk : σ.kst = false)
    (hbig : ¬ σ.big < 8) (hl : lab σ.p = 5) (he : σ.e = true) :
    descStep lab σ =
      descAnd σ (σ.big / 8) (σ.j / (σ.big / 8)) (σ.j % (σ.big / 8)) true := by
  unfold descStep
  simp [hk, hbig, hl, he]

theorem descStep_disj_false (lab : ℕ → ℕ) (σ : DescState) (hk : σ.kst = false)
    (hbig : ¬ σ.big < 8) (hl : lab σ.p = 5) (he : σ.e = false) :
    descStep lab σ =
      descOr σ (σ.big / 8) (σ.j / (σ.big / 8)) (σ.j % (σ.big / 8)) true := by
  unfold descStep
  simp [hk, hbig, hl, he]

theorem descStep_instr {n : ℕ} (F : HolzerFormula n) (h : ℕ) (σ : DescState)
    (hb : σ.big = 8 ^ (h + 1)) :
    descTwistInstr (descStep (holzerFormulaLabel F) σ).s
        (descNodeInstr F (descStep (holzerFormulaLabel F) σ) h) =
      descTwistInstr σ.s (descNodeInstr F σ (h + 1)) := by
  have hL8 : 0 < 8 ^ h := Nat.pow_pos (by decide)
  have hbig : ¬ σ.big < 8 := by
    rw [hb, pow_succ]
    omega
  have hL : σ.big / 8 = 8 ^ h := by
    rw [hb, pow_succ]
    omega
  by_cases hk : σ.kst = true
  · have hs : descStep (holzerFormulaLabel F) σ = { σ with big := σ.big / 8 } := by
      unfold descStep
      rw [ite_eq_left (Or.inl hk)]
    rw [hs]
    simp [descNodeInstr, hk]
  · have hk' : σ.kst = false := by simpa using hk
    cases hp : holzerFormulaAt F σ.p with
    | none =>
        have hlab : holzerFormulaLabel F σ.p = 0 := by
          simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel]
        rw [descStep_other _ σ hk' hbig (by simp [hlab]) (by simp [hlab])
          (by simp [hlab])]
        simp [descNodeInstr, hk', hp, descTwistInstr_identity]
    | some g =>
        have hp0 : 0 < σ.p := by
          rcases Nat.eq_zero_or_pos σ.p with h0 | h0
          · rw [h0, holzerFormulaAt_zero] at hp
            cases hp
          · exact h0
        cases g with
        | const c =>
            have hlab : holzerFormulaLabel F σ.p = if c then 2 else 1 := by
              cases c <;> simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            rw [descStep_other _ σ hk' hbig (by cases c <;> simp [hlab])
              (by cases c <;> simp [hlab]) (by cases c <;> simp [hlab])]
            simp [descNodeInstr, hk', hp, instrAt_const]
        | var i =>
            have hlab : holzerFormulaLabel F σ.p = 6 + i.val := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            rw [descStep_other _ σ hk' hbig (by rw [hlab]; omega)
              (by rw [hlab]; omega) (by rw [hlab]; omega)]
            simp [descNodeInstr, hk', hp, instrAt_var]
        | neg g1 =>
            have hlab : holzerFormulaLabel F σ.p = 3 := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            have hl : holzerFormulaAt F (2 * σ.p) = some g1 := by
              rw [holzerFormulaAt_left F σ.p hp0, hp]
              rfl
            rw [descStep_neg _ σ hk' hbig hlab, hL,
              descNodeInstr_some F σ (h + 1) _ hk' hp, instrAt_neg]
            by_cases hb0 : σ.j / 8 ^ h = 0
            · rw [ite_eq_left hb0, hb0, negAt_zero]
              simp [descMove, descNodeInstr, hk', hl]
            · rw [ite_eq_right hb0, negAt_ge _ _ _ (Nat.one_le_iff_ne_zero.mpr hb0)]
              have hz := descNodeInstr_zero F { σ with p := 0, big := 8 ^ h } h rfl hk'
              rw [hz]
        | conj g1 g2 =>
            have hlab : holzerFormulaLabel F σ.p = 4 := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            have hl : holzerFormulaAt F (2 * σ.p) = some g1 := by
              rw [holzerFormulaAt_left F σ.p hp0, hp]
              rfl
            have hr : holzerFormulaAt F (2 * σ.p + 1) = some g2 := by
              rw [holzerFormulaAt_right F σ.p hp0, hp]
              rfl
            cases he : σ.e with
            | true =>
                rw [descStep_conj_true _ σ hk' hbig hlab he, hL,
                  descNodeInstr_some F σ (h + 1) _ hk' hp, he, instrAt_conj_true]
                exact descOr_instr F h σ hk' g1 g2 hl hr _ _ false
            | false =>
                rw [descStep_conj_false _ σ hk' hbig hlab he, hL,
                  descNodeInstr_some F σ (h + 1) _ hk' hp, he, instrAt_conj_false]
                exact descAnd_instr F h σ hk' g1 g2 hl hr _ _ false
        | disj g1 g2 =>
            have hlab : holzerFormulaLabel F σ.p = 5 := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            have hl : holzerFormulaAt F (2 * σ.p) = some g1 := by
              rw [holzerFormulaAt_left F σ.p hp0, hp]
              rfl
            have hr : holzerFormulaAt F (2 * σ.p + 1) = some g2 := by
              rw [holzerFormulaAt_right F σ.p hp0, hp]
              rfl
            cases he : σ.e with
            | true =>
                rw [descStep_disj_true _ σ hk' hbig hlab he, hL,
                  descNodeInstr_some F σ (h + 1) _ hk' hp, he, instrAt_disj_true]
                exact descAnd_instr F h σ hk' g1 g2 hl hr _ _ true
            | false =>
                rw [descStep_disj_false _ σ hk' hbig hlab he, hL,
                  descNodeInstr_some F σ (h + 1) _ hk' hp, he, instrAt_disj_false]
                exact descOr_instr F h σ hk' g1 g2 hl hr _ _ true

/-- The output of a state at zero fuel is the descriptor of its denoted
instruction. -/
theorem descOut_instr {n : ℕ} (F : HolzerFormula n) (σ : DescState) :
    descOut (holzerFormulaLabel F) σ =
      uniformInstrDescriptor (descTwistInstr σ.s (descNodeInstr F σ 0)) := by
  obtain ⟨p, a, e, j, big, s, k⟩ := σ
  cases k
  · cases hp : holzerFormulaAt F p with
    | none =>
        have hlab : holzerFormulaLabel F p = 0 := by
          simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel]
        cases s <;> simp [descOut, descNodeInstr, hp, hlab, descTwistInstr,
          barringtonInstructionInv, uniformInstrDescriptor, uniformBarringtonIdentity]
    | some g =>
        cases g with
        | const c =>
            have hlab : holzerFormulaLabel F p = if c then 2 else 1 := by
              cases c <;> simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            cases c <;> cases s <;> cases e <;> by_cases hj : j = 0 <;>
              simp [descOut, descNodeInstr, hp, hlab, instrAt_const, hj,
                uniformBarringtonLeafInstruction, descTwistInstr, descTwist,
                barringtonInstructionInv, uniformInstrDescriptor,
                uniformBarringtonIdentity, uniformBarringtonXor]
        | var i =>
            have hlab : holzerFormulaLabel F p = 6 + i.val := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            have h1 : 6 + i.val ≠ 1 := by omega
            have h2 : 6 + i.val ≠ 2 := by omega
            have h6 : 6 ≤ 6 + i.val := by omega
            cases s <;> cases e <;> by_cases hj : j = 0 <;>
              simp [descOut, descNodeInstr, hp, hlab, instrAt_var, hj, h1, h2, h6,
                uniformBarringtonLeafInstruction, descTwistInstr, descTwist,
                barringtonInstructionInv, uniformInstrDescriptor,
                uniformBarringtonIdentity, uniformBarringtonXor]
        | neg g1 =>
            have hlab : holzerFormulaLabel F p = 3 := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            cases s <;> simp [descOut, descNodeInstr, hp, hlab, uniformBarringtonInstrAt,
              uniformBarringtonLeafInstruction, descTwistInstr, barringtonInstructionInv,
              uniformInstrDescriptor, uniformBarringtonIdentity]
        | conj g1 g2 =>
            have hlab : holzerFormulaLabel F p = 4 := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            cases s <;> simp [descOut, descNodeInstr, hp, hlab, uniformBarringtonInstrAt,
              uniformBarringtonLeafInstruction, descTwistInstr, barringtonInstructionInv,
              uniformInstrDescriptor, uniformBarringtonIdentity]
        | disj g1 g2 =>
            have hlab : holzerFormulaLabel F p = 5 := by
              simp [holzerFormulaLabel, hp, holzerFormulaOptionLabel,
                holzerFormulaRootLabel]
            cases s <;> simp [descOut, descNodeInstr, hp, hlab, uniformBarringtonInstrAt,
              uniformBarringtonLeafInstruction, descTwistInstr, barringtonInstructionInv,
              uniformInstrDescriptor, uniformBarringtonIdentity]
  · cases s <;> simp [descOut, descNodeInstr, descTwistInstr, descTwist,
      barringtonInstructionInv, uniformInstrDescriptor]

/-- Running the descent for the remaining fuel yields the descriptor of the
denoted instruction. -/
theorem descRun_instr {n : ℕ} (F : HolzerFormula n) :
    ∀ (h : ℕ) (σ : DescState), σ.big = 8 ^ h →
      descOut (holzerFormulaLabel F) (descRun (holzerFormulaLabel F) h σ) =
        uniformInstrDescriptor (descTwistInstr σ.s (descNodeInstr F σ h))
  | 0, σ, _ => descOut_instr F σ
  | h + 1, σ, hb => by
      have hb' : (descStep (holzerFormulaLabel F) σ).big = 8 ^ h := by
        rw [descStep_big, hb, pow_succ]
        omega
      rw [descRun, descRun_instr F h _ hb', descStep_instr F h σ hb]

/-- The descent run for the logarithmic fuel computes the stream descriptor
of a formula family (Holzer, 2002, Theorem 8). -/
def UniformDescentCorrectStatement : Prop :=
  ∀ (F : (n : ℕ) → HolzerFormula n) (C n j : ℕ),
    descOut (holzerFormulaLabel (F n))
      (descRun (holzerFormulaLabel (F n)) (uniformBarringtonHeight C n)
        (descInit (8 ^ uniformBarringtonHeight C n) j)) =
      uniformStreamDescriptor F C n j

/-- The descent is correct (Holzer, 2002, Theorem 8). -/
theorem uniformDescentCorrect : UniformDescentCorrectStatement := by
  intro F C n j
  rw [descRun_instr (F n) _ _ rfl]
  have hn : descNodeInstr (F n) (descInit (8 ^ uniformBarringtonHeight C n) j)
      (uniformBarringtonHeight C n) =
      uniformBarringtonInstrAt (F n) (uniformBarringtonHeight C n) 1 false j := by
    simp [descNodeInstr, descInit, holzerFormulaAt_one]
  rw [hn]
  simp only [descInit, descTwistInstr, Bool.false_eq_true, ite_false]
  unfold uniformStreamDescriptor uniformFamilyDescriptor uniformBarringtonFamilyInstrAt
  split_ifs with hj
  · rfl
  · rw [instrAt_ge _ _ _ _ _ (by omega)]
    rfl

end

end Agafonov.Holzer
