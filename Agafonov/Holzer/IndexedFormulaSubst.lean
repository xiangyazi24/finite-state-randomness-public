module
public import Agafonov.Holzer.UniformFormulaLabels
public import Agafonov.Holzer.IndexedProjection
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Literal substitution on canonical heap labels

Holzer (2002), Theorem 8 and Corollary 27. A literal replacement
preserves the address of every old node. Its sole possible new
node is the left child of an old variable, when the literal is
negative. Thus a label query needs only two old label queries,
at p and at its parent p/2, and finite arithmetic.
-/

namespace Agafonov.Holzer

/-- The additional child of an old variable, if it is replaced by
a negative literal. No original internal node creates an extra child. -/
def holzerFormulaExtraChild {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (G : HolzerFormula N) (b : Bool) : Option (HolzerFormula n) :=
  match G with
  | .var i => holzerFormulaChild (holzerLiteralFormula (P i)) b
  | _ => none

private theorem formula_child_projection {n N : ℕ}
    (P : Fin N → HolzerGapLiteral n) (G : HolzerFormula N) (b : Bool) :
    holzerFormulaChild (holzerFormulaProjection P G) b =
      match holzerFormulaChild G b with
      | some H => some (holzerFormulaProjection P H)
      | none => holzerFormulaExtraChild P G b := by
  cases G <;> cases b <;> rfl

private theorem formula_extra_child_leaf {n N : ℕ}
    (P : Fin N → HolzerGapLiteral n) (G : HolzerFormula N) (b c : Bool) :
    (holzerFormulaExtraChild P G b).bind (fun H => holzerFormulaChild H c) = none := by
  cases G with
  | const _ => rfl
  | neg _ => rfl
  | conj _ _ => rfl
  | disj _ _ => rfl
  | var i =>
      change (holzerFormulaChild (holzerLiteralFormula (P i)) b).bind
        (fun H => holzerFormulaChild H c)=none
      cases P i with
      | const a => cases b <;> cases a <;> rfl
      | literal j a => cases a <;> cases b <;> cases c <;> rfl

private theorem formula_extra_option_leaf {n N : ℕ}
    (P : Fin N → HolzerGapLiteral n) (Q : Option (HolzerFormula N))
    (b c : Bool) :
    (Q.bind (fun G => holzerFormulaExtraChild P G b)).bind
      (fun H => holzerFormulaChild H c)=none := by
  cases Q with
  | none => rfl
  | some G => exact formula_extra_child_leaf P G b c

/-- Exact subtree substitution at every address, even absent ones.
An old absent node can appear only as the new child of an old
variable. An extra child is a leaf, so its own descendants remain
absent (Holzer, Theorem 8). -/
theorem holzerFormulaAt_projection {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (F : HolzerFormula N) (p : ℕ) :
    holzerFormulaAt (holzerFormulaProjection P F) p =
      match holzerFormulaAt F p with
      | some G => some (holzerFormulaProjection P G)
      | none => if p<2 then none else
          (holzerFormulaAt F (p/2)).bind
            (fun G => holzerFormulaExtraChild P G (decide (p%2=1))) := by
  refine Nat.strong_induction_on p ?_
  intro p ih
  by_cases hp : p<2
  · have he : p=0 ∨ p=1 := by omega
    rcases he with rfl | rfl
    · rw [holzerFormulaAt_zero (holzerFormulaProjection P F),holzerFormulaAt_zero F]; simp
    · rw [holzerFormulaAt_one (holzerFormulaProjection P F),holzerFormulaAt_one F]
  · have h : 2≤p := by omega
    have hlt : p/2<p := by omega
    rw [holzerFormulaAt_step (holzerFormulaProjection P F) p h,
      holzerFormulaAt_step F p h,ih (p/2) hlt]
    cases holzerFormulaAt F (p/2) with
    | none =>
        change ((if p/2<2 then none else
          (holzerFormulaAt F (p/2/2)).bind
            (fun G => holzerFormulaExtraChild P G (decide ((p/2)%2=1)))).bind
          (fun G => holzerFormulaChild G (decide (p%2=1)))) =
          (if p<2 then none else none)
        rw [ite_eq_right hp]
        by_cases hq : p/2<2
        · rw [ite_eq_left hq]; rfl
        · rw [ite_eq_right hq]
          exact formula_extra_option_leaf P _ _ _
    | some G =>
        change holzerFormulaChild (holzerFormulaProjection P G) (decide (p%2=1)) =
          match holzerFormulaChild G (decide (p%2=1)) with
          | some H => some (holzerFormulaProjection P H)
          | none => if p<2 then none else holzerFormulaExtraChild P G (decide (p%2=1))
        simp only [ite_eq_right hp,formula_child_projection]

/-- Arithmetic label of the root of a valid encoded literal.
The cases are constant, positive variable, and negative variable. -/
def holzerLiteralRootLabelCode (c : ℕ) : ℕ :=
  if c<2 then c+1 else if c%2=0 then 6+(c-2)/2 else 3

/-- Arithmetic label of the left child of a valid encoded literal.
Only a negative variable has such a child. -/
def holzerLiteralLeftLabelCode (c : ℕ) : ℕ :=
  if c<2 then 0 else if c%2=0 then 0 else 6+(c-2)/2

/-- The arithmetic root-label rule agrees with the literal grammar. -/
theorem holzerLiteralRootLabelCode_exact {n : ℕ} (l : HolzerGapLiteral n) :
    holzerFormulaRootLabel (holzerLiteralFormula l) =
      holzerLiteralRootLabelCode (holzerLiteralCode l) := by
  cases l with
  | const b => cases b <;> rfl
  | literal i b =>
      cases b with
      | false =>
          change 3=holzerLiteralRootLabelCode (2*i.val+1+2)
          have ha : ¬ (2*i.val+1+2<2) := by omega
          have hb : ¬ ((2*i.val+1+2)%2=0) := by omega
          simp only [holzerLiteralRootLabelCode,ite_eq_right ha,ite_eq_right hb]
      | true =>
          change 6+i.val=holzerLiteralRootLabelCode (2*i.val+2)
          have ha : ¬ (2*i.val+2<2) := by omega
          have hb : (2*i.val+2)%2=0 := by omega
          simp only [holzerLiteralRootLabelCode,ite_eq_right ha,ite_eq_left hb]
          omega

/-- The arithmetic child-label rule agrees with the literal grammar. -/
theorem holzerLiteralLeftLabelCode_exact {n : ℕ} (l : HolzerGapLiteral n) :
    holzerFormulaOptionLabel (holzerFormulaChild (holzerLiteralFormula l) false) =
      holzerLiteralLeftLabelCode (holzerLiteralCode l) := by
  cases l with
  | const b => cases b <;> rfl
  | literal i b =>
      cases b with
      | false =>
          change 6+i.val=holzerLiteralLeftLabelCode (2*i.val+1+2)
          have ha : ¬ (2*i.val+1+2<2) := by omega
          have hb : ¬ ((2*i.val+1+2)%2=0) := by omega
          simp only [holzerLiteralLeftLabelCode,ite_eq_right ha,ite_eq_right hb]
          omega
      | true =>
          change 0=holzerLiteralLeftLabelCode (2*i.val+2)
          have ha : ¬ (2*i.val+2<2) := by omega
          have hb : (2*i.val+2)%2=0 := by omega
          simp only [holzerLiteralLeftLabelCode,ite_eq_right ha,ite_eq_left hb]

private theorem formula_literal_no_right {n : ℕ} (l : HolzerGapLiteral n) :
    holzerFormulaChild (holzerLiteralFormula l) true=none := by
  cases l with
  | const b => cases b <;> rfl
  | literal i b => cases b <;> rfl

/-- The frozen literal decoder also inverts in the other direction
on its successful domain, with no claim on invalid codes. -/
theorem holzerLiteralCode_of_decode {n c : ℕ} {l : HolzerGapLiteral n}
    (h : holzerDecodeLiteral n c=some l) : holzerLiteralCode l=c := by
  cases c with
  | zero =>
      have he : HolzerGapLiteral.const false=l := Option.some.inj h
      subst l
      rfl
  | succ c =>
      cases c with
      | zero =>
          have he : HolzerGapLiteral.const true=l := Option.some.inj h
          subst l
          rfl
      | succ k =>
          change (if hk : k/2<n then
            some (HolzerGapLiteral.literal ⟨k/2,hk⟩ (decide (k%2=0)))
            else none)=some l at h
          split at h
          · have he := Option.some.inj h
            subst l
            by_cases hp : k%2=0
            · simp only [hp,decide_true,holzerLiteralCode]
              omega
            · simp only [hp,decide_false,holzerLiteralCode]
              omega
          · cases h

/-- The numerical substitution rule. A current nonzero internal or
constant label is unchanged. A current variable label is replaced
at the same address. At a formerly absent address, the only possible
new label is a negative literal's left child. All other addresses
retain the absent code (Holzer, Theorem 8). -/
def holzerProjectedNodeCode (ell : ℕ → ℕ) (p a parent : ℕ) : ℕ :=
  if a<6 then
    if a=0 then
      if p<2 then 0
      else if p%2=1 then 0
      else if parent<6 then 0
      else holzerLiteralLeftLabelCode (ell (parent-6))
    else a
  else holzerLiteralRootLabelCode (ell (a-6))

private theorem formula_project_present_label {n N : ℕ}
    (P : Fin N → HolzerGapLiteral n) (ell : ℕ → ℕ)
    (hc : ∀ i : Fin N, ell i.val=holzerLiteralCode (P i))
    (G : HolzerFormula N) (p parent : ℕ) :
    holzerFormulaRootLabel (holzerFormulaProjection P G) =
      holzerProjectedNodeCode ell p (holzerFormulaRootLabel G) parent := by
  cases G with
  | const b => cases b <;> rfl
  | neg _ => rfl
  | conj _ _ => rfl
  | disj _ _ => rfl
  | var i =>
      unfold holzerProjectedNodeCode
      change holzerFormulaRootLabel (holzerLiteralFormula (P i)) =
        (if 6+i.val<6 then
          if 6+i.val=0 then
            if p<2 then 0 else if p%2=1 then 0 else if parent<6 then 0
              else holzerLiteralLeftLabelCode (ell (parent-6))
          else 6+i.val
        else holzerLiteralRootLabelCode (ell (6+i.val-6)))
      rw [ite_eq_right (show ¬ 6+i.val<6 by omega),Nat.add_sub_cancel_left,hc i]
      exact holzerLiteralRootLabelCode_exact (P i)

private theorem formula_project_extra_label {n N : ℕ}
    (P : Fin N → HolzerGapLiteral n) (ell : ℕ → ℕ)
    (hc : ∀ i : Fin N, ell i.val=holzerLiteralCode (P i))
    (Q : Option (HolzerFormula N)) (b : Bool) :
    holzerFormulaOptionLabel (Q.bind (fun G => holzerFormulaExtraChild P G b)) =
      if b then 0 else
      if holzerFormulaOptionLabel Q<6 then 0
      else holzerLiteralLeftLabelCode (ell (holzerFormulaOptionLabel Q-6)) := by
  cases Q with
  | none => cases b <;> rfl
  | some G =>
      cases G with
      | const v => cases v <;> cases b <;> rfl
      | neg _ => cases b <;> rfl
      | conj _ _ => cases b <;> rfl
      | disj _ _ => cases b <;> rfl
      | var i =>
          cases b with
          | true =>
              change holzerFormulaOptionLabel
                (holzerFormulaChild (holzerLiteralFormula (P i)) true)=0
              rw [formula_literal_no_right]; rfl
          | false =>
              change holzerFormulaOptionLabel
                (holzerFormulaChild (holzerLiteralFormula (P i)) false) =
                (if 6+i.val<6 then 0 else holzerLiteralLeftLabelCode (ell (6+i.val-6)))
              rw [ite_eq_right (show ¬ 6+i.val<6 by omega),Nat.add_sub_cancel_left,hc i]
              exact holzerLiteralLeftLabelCode_exact (P i)

/-- The closed numerical rule is exact for canonical heap labels
at every natural address, not only valid tree addresses. -/
theorem holzerFormulaProjection_label {n N : ℕ}
    (P : Fin N → HolzerGapLiteral n) (ell : ℕ → ℕ)
    (hc : ∀ i : Fin N, ell i.val=holzerLiteralCode (P i))
    (F : HolzerFormula N) (p : ℕ) :
    holzerFormulaLabel (holzerFormulaProjection P F) p =
      holzerProjectedNodeCode ell p (holzerFormulaLabel F p)
        (holzerFormulaLabel F (p/2)) := by
  unfold holzerFormulaLabel
  rw [holzerFormulaAt_projection]
  cases holzerFormulaAt F p with
  | some G => exact formula_project_present_label P ell hc G p _
  | none =>
      change holzerFormulaOptionLabel
        (if p<2 then none else (holzerFormulaAt F (p/2)).bind
          (fun G => holzerFormulaExtraChild P G (decide (p%2=1)))) =
        holzerProjectedNodeCode ell p 0
          (holzerFormulaOptionLabel (holzerFormulaAt F (p/2)))
      unfold holzerProjectedNodeCode
      simp only [ite_eq_left (show (0:ℕ)<6 by decide)]
      by_cases hp : p<2
      · simp only [ite_eq_left hp,holzerFormulaOptionLabel]; simp
      · simp only [ite_eq_right hp]
        rw [formula_project_extra_label P ell hc]
        by_cases hb : p%2=1 <;> simp [hb]

/-- The projected family has a canonical closed label function.
It only invokes the old label oracle at the current and parent
addresses; it never evaluates the original formula. -/
def holzerProjectedLabel (m : ℕ → ℕ) (ell lab : ℕ → ℕ → ℕ)
    (n p : ℕ) : ℕ :=
  holzerProjectedNodeCode (ell n) p (lab (m n) p) (lab (m n) (p/2))

/-- The closed form equals the labels of the actual substituted
formula family whenever the selector has valid literal codes. -/
theorem holzerProjectedLabel_exact (F : (n : ℕ) → HolzerFormula n)
    (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ)
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j)=some l) :
    (fun n p => holzerFormulaLabel
      (holzerFormulaProjection (holzerIndexedProjectionLiterals m ell n) (F (m n))) p) =
      holzerProjectedLabel m ell (fun n p => holzerFormulaLabel (F n) p) := by
  funext n p
  unfold holzerProjectedLabel
  apply holzerFormulaProjection_label (holzerIndexedProjectionLiterals m ell n) (ell n)
  intro i
  obtain ⟨l,hl⟩ := hv n i.val i.isLt
  rw [holzerIndexedProjectionLiterals_exact m ell n i l hl]
  exact (holzerLiteralCode_of_decode hl).symm

/-!
The following wrappers derive the needed finite-expression closure
from the four machine-level indexing contracts. They do not
assume a closure property for the uniform formula class.
-/

private abbrev IndexedVal (r : ℕ) := {f : (Fin r → ℕ) → ℕ // LIndexed r f}

private def indexedConst (hb : HolzerIndexedBasicStatement)
    (r c : ℕ) : IndexedVal r := ⟨fun _ => c,hb.1 r c⟩

private def indexedCoordinate (hb : HolzerIndexedBasicStatement)
    (r : ℕ) (i : Fin r) : IndexedVal r := ⟨fun a => a i,hb.2 r i⟩

private def indexedAdd (ha : HolzerIndexedBinaryArithmeticStatement)
    {r : ℕ} (x y : IndexedVal r) : IndexedVal r :=
  ⟨fun a => x.val a+y.val a,(ha r _ _ x.property y.property).1⟩

private def indexedSub (ha : HolzerIndexedBinaryArithmeticStatement)
    {r : ℕ} (x y : IndexedVal r) : IndexedVal r :=
  ⟨fun a => x.val a-y.val a,(ha r _ _ x.property y.property).2.2.1⟩

private def indexedDiv (ha : HolzerIndexedBinaryArithmeticStatement)
    {r : ℕ} (x y : IndexedVal r) : IndexedVal r :=
  ⟨fun a => x.val a/y.val a,(ha r _ _ x.property y.property).2.2.2.1⟩

private def indexedMod (ha : HolzerIndexedBinaryArithmeticStatement)
    {r : ℕ} (x y : IndexedVal r) : IndexedVal r :=
  ⟨fun a => x.val a%y.val a,(ha r _ _ x.property y.property).2.2.2.2.1⟩

private def indexedUnary (hc : HolzerIndexedCompositionStatement)
    {r : ℕ} (f : ℕ → ℕ) (hf : HolzerIndexedUnary f)
    (x : IndexedVal r) : IndexedVal r :=
  ⟨fun a => f (x.val a),hc r 1 (fun a => f (a 0))
    (fun _ => x.val) hf (fun _ => x.property)⟩

private def indexedBinary (hc : HolzerIndexedCompositionStatement)
    {r : ℕ} (f : ℕ → ℕ → ℕ) (hf : HolzerIndexedBinary f)
    (x y : IndexedVal r) : IndexedVal r := by
  let g : Fin 2 → (Fin r → ℕ) → ℕ := Fin.cases x.val (fun _ => y.val)
  have hg : ∀ i, LIndexed r (g i) := by
    intro i
    refine Fin.cases ?_ (fun _j => ?_) i
    · change LIndexed r x.val
      exact x.property
    · change LIndexed r y.val
      exact y.property
  exact ⟨fun a => f (x.val a) (y.val a),hc r 2 (fun a => f (a 0) (a 1)) g hf hg⟩

private def indexedIf (hd : HolzerIndexedDispatchStatement)
    {r : ℕ} (test : (Fin r → ℕ) → Prop) [DecidablePred test]
    (ht : LIndexed r (fun a => if test a then 1 else 0))
    (x y : IndexedVal r) : IndexedVal r := by
  refine ⟨fun a => if test a then x.val a else y.val a,?_⟩
  have hi := hd r 1 (fun a => if test a then 1 else 0)
    (fun _ => y.val) x.val ht (fun _ => y.property) x.property
  have he : holzerIndexDispatch (s := 1) (fun a => if test a then 1 else 0)
      (fun _ => y.val) x.val = (fun a => if test a then x.val a else y.val a) := by
    funext a
    by_cases h : test a <;> simp [holzerIndexDispatch,h]
  rw [he] at hi
  exact hi

private def indexedIfLt (ha : HolzerIndexedBinaryArithmeticStatement)
    (hd : HolzerIndexedDispatchStatement) {r : ℕ}
    (x y yes no : IndexedVal r) : IndexedVal r :=
  indexedIf hd (fun a => x.val a<y.val a)
    (ha r _ _ x.property y.property).2.2.2.2.2.1 yes no

private def indexedIfEq (ha : HolzerIndexedBinaryArithmeticStatement)
    (hd : HolzerIndexedDispatchStatement) {r : ℕ}
    (x y yes no : IndexedVal r) : IndexedVal r :=
  indexedIf hd (fun a => x.val a=y.val a)
    (ha r _ _ x.property y.property).2.2.2.2.2.2 yes no

private def indexedLiteralRoot (hb : HolzerIndexedBasicStatement)
    (ha : HolzerIndexedBinaryArithmeticStatement)
    (hd : HolzerIndexedDispatchStatement) {r : ℕ} (c : IndexedVal r) :
    IndexedVal r :=
  let k := indexedConst hb r
  indexedIfLt ha hd c (k 2) (indexedAdd ha c (k 1))
    (indexedIfEq ha hd (indexedMod ha c (k 2)) (k 0)
      (indexedAdd ha (k 6) (indexedDiv ha (indexedSub ha c (k 2)) (k 2))) (k 3))

private def indexedLiteralLeft (hb : HolzerIndexedBasicStatement)
    (ha : HolzerIndexedBinaryArithmeticStatement)
    (hd : HolzerIndexedDispatchStatement) {r : ℕ} (c : IndexedVal r) :
    IndexedVal r :=
  let k := indexedConst hb r
  indexedIfLt ha hd c (k 2) (k 0)
    (indexedIfEq ha hd (indexedMod ha c (k 2)) (k 0) (k 0)
      (indexedAdd ha (k 6) (indexedDiv ha (indexedSub ha c (k 2)) (k 2))))

/-- Finite-expression indexing of the closed substitution rule.
Only constants, coordinates, arithmetic, composition and finite
dispatch are used. Bounded search is not needed (Holzer, Theorem 8). -/
theorem holzerProjectedLabel_indexed_of_primitives
    (hb : HolzerIndexedBasicStatement)
    (ha : HolzerIndexedBinaryArithmeticStatement)
    (hc : HolzerIndexedCompositionStatement)
    (hd : HolzerIndexedDispatchStatement)
    (m : ℕ → ℕ) (ell lab : ℕ → ℕ → ℕ)
    (hm : HolzerIndexedUnary m) (he : HolzerIndexedBinary ell)
    (hl : HolzerIndexedBinary lab) :
    HolzerIndexedBinary (holzerProjectedLabel m ell lab) := by
  let k := indexedConst hb 2
  let n := indexedCoordinate hb 2 0
  let p := indexedCoordinate hb 2 1
  let len := indexedUnary hc m hm n
  let a := indexedBinary hc lab hl len p
  let par := indexedBinary hc lab hl len (indexedDiv ha p (k 2))
  let lit := indexedBinary hc ell he n (indexedSub ha a (k 6))
  let parentLit := indexedBinary hc ell he n (indexedSub ha par (k 6))
  let extra := indexedIfLt ha hd p (k 2) (k 0)
    (indexedIfEq ha hd (indexedMod ha p (k 2)) (k 1) (k 0)
      (indexedIfLt ha hd par (k 6) (k 0) (indexedLiteralLeft hb ha hd parentLit)))
  let out := indexedIfLt ha hd a (k 6)
    (indexedIfEq ha hd a (k 0) extra a) (indexedLiteralRoot hb ha hd lit)
  exact out.property

/-- Precise outstanding graph-language supplier for uniform formula
substitution. The polynomial-output conjunct is already automatic
from the formula label bound. This proposition asks only for the
actual logspace graph decider for the closed numerical label rule. -/
def HolzerFormulaProjectionGraphStatement : Prop :=
  ∀ (F : (n : ℕ) → HolzerFormula n) (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ),
    HolzerIndexedBinary (fun n p => holzerFormulaLabel (F n) p) →
    HolzerIndexedUnary m → HolzerIndexedBinary ell →
    (∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j)=some l) →
    HolzerIndexGraph 2 (fun a => holzerProjectedLabel m ell
      (fun n p => holzerFormulaLabel (F n) p) (a 0) (a 1)) ∈ Logspace.LogspaceL

/-- The four existing numerical closure contracts would suffice
to discharge the graph-only supplier, without bounded search. -/
theorem holzerFormulaProjectionGraph_of_primitives
    (hb : HolzerIndexedBasicStatement)
    (ha : HolzerIndexedBinaryArithmeticStatement)
    (hc : HolzerIndexedCompositionStatement)
    (hd : HolzerIndexedDispatchStatement) :
    HolzerFormulaProjectionGraphStatement := by
  intro F m ell hF hm he _hv
  exact (holzerProjectedLabel_indexed_of_primitives hb ha hc hd m ell
    (fun n p => holzerFormulaLabel (F n) p) hm he hF).2

/-- The exact uniform reduction-closure contract follows from the
specified graph decider. Formula semantics, depth, polynomial
address bounds, and polynomial label values require no extra
machine hypotheses (Holzer, Theorem 8 and Corollary 27). -/
theorem holzerUniformNC_projectionClosed_of_graph
    (hgraph : HolzerFormulaProjectionGraphStatement) :
    HolzerReductionClosed HolzerUniformNCClass HolzerIndexedProjectionRed := by
  intro A B f hf hred hB
  obtain ⟨m,ell,hm,he,⟨D,e,_hD,hp⟩,hv,_hd,hword⟩ := hf
  obtain ⟨F,K,hF,hindex,hLang⟩ := hB
  let G : (n : ℕ) → HolzerFormula n := fun n =>
    holzerFormulaProjection (holzerIndexedProjectionLiterals m ell n) (F (m n))
  refine ⟨G,K*(Nat.log 2 (D+1)+e+1)+1,?_,?_,?_⟩
  · intro n
    let a := Nat.log 2 (n+1)+1
    let b := Nat.log 2 (D+1)+e+1
    have ha : 1≤a := by
      dsimp only [a]
      omega
    have hb : Nat.log 2 (m n+1)+1≤b*a :=
      holzerProjection_log_bound n (m n) D e (hp n)
    change (holzerFormulaProjection (holzerIndexedProjectionLiterals m ell n)
      (F (m n))).depth≤(K*b+1)*a
    calc
      _ ≤ (F (m n)).depth+1 := holzerFormulaProjection_depth _ _
      _ ≤ K*(Nat.log 2 (m n+1)+1)+1 := Nat.add_le_add (hF (m n)) le_rfl
      _ ≤ K*(b*a)+1 := Nat.add_le_add (Nat.mul_le_mul_left K hb) le_rfl
      _ ≤ K*(b*a)+a := Nat.add_le_add le_rfl ha
      _ = _ := by ring
  · change LIndexed 2 (fun a => holzerFormulaLabel (G (a 0)) (a 1))
    refine ⟨holzerFormulaLabel_polyBound G,?_⟩
    have hlabel : (fun n p => holzerFormulaLabel (G n) p) =
        holzerProjectedLabel m ell (fun n p => holzerFormulaLabel (F n) p) :=
      holzerProjectedLabel_exact F m ell hv
    have hh := congrArg (fun L : ℕ → ℕ → ℕ => fun a : Fin 2 → ℕ => L (a 0) (a 1)) hlabel
    rw [hh]
    exact hgraph F m ell hindex hm he hv
  · intro w
    change w∈A ↔
      (holzerFormulaProjection (holzerIndexedProjectionLiterals m ell w.length)
        (F (m w.length))).eval (HolzerBPInput w)=true
    rw [holzerFormulaProjection_word (holzerIndexedProjectionLiterals m ell w.length)
      F (HolzerBPInput w) (f w) (hword w)]
    exact (hred w).trans (hLang (f w))

/-- The reduction closure from four separate numerical closure
suppliers. In particular no bounded-search supplier is required. -/
theorem holzerUniformNC_projectionClosed_of_primitives
    (hb : HolzerIndexedBasicStatement)
    (ha : HolzerIndexedBinaryArithmeticStatement)
    (hc : HolzerIndexedCompositionStatement)
    (hd : HolzerIndexedDispatchStatement) :
    HolzerReductionClosed HolzerUniformNCClass HolzerIndexedProjectionRed :=
  holzerUniformNC_projectionClosed_of_graph
    (holzerFormulaProjectionGraph_of_primitives hb ha hc hd)

/-- Compatibility with the frozen aggregate numerical supplier.
This is a conditional theorem, not an assumption of uniform
NC-one closure inside the definition of the class. -/
theorem holzerUniformNC_projectionClosed_of_arithmetic
    (h : HolzerIndexedArithmeticStatement) :
    HolzerReductionClosed HolzerUniformNCClass HolzerIndexedProjectionRed :=
  holzerUniformNC_projectionClosed_of_primitives h.1 h.2.1 h.2.2.1 h.2.2.2.1


end Agafonov.Holzer
