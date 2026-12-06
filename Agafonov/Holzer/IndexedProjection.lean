module
public import Agafonov.Holzer.UniformIndexEncoding
public import Agafonov.Holzer.UniformStatement
public import Agafonov.Holzer.GapReduction
public import Agafonov.Holzer.BarringtonBackward
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Indexed literal projections

Holzer (2002), Lemma 7, Theorem 8 and the closure assumptions of
Corollaries 9, 25 and 27. Indexability concerns only the input length
and the output coordinate. Formula substitution and the nonuniform
closure theorem require no construction of an index-graph machine.
-/

namespace Agafonov.Holzer

/-- Numerical literal codes: false, true, positive i, negative i
have codes 0, 1, 2+2i, 3+2i respectively (Holzer, Lemma 7). -/
def holzerLiteralCode {n : ℕ} : HolzerGapLiteral n → ℕ
  | .const false => 0
  | .const true => 1
  | .literal i true => 2*i.val+2
  | .literal i false => (2*i.val+1)+2

/-- Decode a numerical literal; out-of-range addresses are invalid.
In particular only the two constants are valid at input length zero. -/
def holzerDecodeLiteral (n : ℕ) : ℕ → Option (HolzerGapLiteral n)
  | 0 => some (.const false)
  | 1 => some (.const true)
  | k+2 =>
    if h : k/2<n then
      some (.literal ⟨k/2,h⟩ (decide (k%2=0)))
    else none

/-- Decoding every encoded literal recovers the literal itself. -/
theorem holzerDecodeLiteral_code {n : ℕ} (l : HolzerGapLiteral n) :
    holzerDecodeLiteral n (holzerLiteralCode l) = some l := by
  cases l with
  | const b => cases b <;> rfl
  | literal i b =>
    have hi := i.isLt
    cases b with
    | false =>
      have h : (2*i.val+1)/2<n := by omega
      have he : (⟨(2*i.val+1)/2,h⟩ : Fin n) = i := Fin.ext (show (2*i.val+1)/2 = i.val by omega)
      have hp : ¬ ((2*i.val+1)%2=0) := by omega
      change (if h' : (2*i.val+1)/2<n then
        some (HolzerGapLiteral.literal ⟨(2*i.val+1)/2,h'⟩
          (decide ((2*i.val+1)%2=0))) else none) = some (.literal i false)
      have hb : decide ((2*i.val+1)%2=0) = false := by simp only [hp, decide_false]
      rw [dite_eq_left h,he,hb]
    | true =>
      have h : (2*i.val)/2<n := by omega
      have he : (⟨(2*i.val)/2,h⟩ : Fin n) = i := Fin.ext (show (2*i.val)/2 = i.val by omega)
      have hp : (2*i.val)%2=0 := by omega
      change (if h' : (2*i.val)/2<n then
        some (HolzerGapLiteral.literal ⟨(2*i.val)/2,h'⟩
          (decide ((2*i.val)%2=0))) else none) = some (.literal i true)
      have hb : decide ((2*i.val)%2=0) = true := by simp only [hp, decide_true]
      rw [dite_eq_left h,he,hb]

/-- The code is injective at every input length. -/
theorem holzerLiteralCode_injective {n : ℕ} :
    Function.Injective (@holzerLiteralCode n) := by
  intro l l' h
  have he := congrArg (holzerDecodeLiteral n) h
  rw [holzerDecodeLiteral_code,holzerDecodeLiteral_code] at he
  exact Option.some.inj he

/-- Exactly the codes in the interval from zero through 2n+1
are valid (Holzer, Lemma 7). -/
theorem holzerDecodeLiteral_valid_iff (n c : ℕ) :
    (∃ l, holzerDecodeLiteral n c = some l) ↔ c≤2*n+1 := by
  cases c with
  | zero =>
    exact ⟨fun _ => by omega,fun _ => ⟨.const false,rfl⟩⟩
  | succ c =>
    cases c with
    | zero =>
      exact ⟨fun _ => by omega,fun _ => ⟨.const true,rfl⟩⟩
    | succ k =>
      change (∃ l, (if h : k/2<n then
        some (HolzerGapLiteral.literal ⟨k/2,h⟩ (decide (k%2=0)))
        else none) = some l) ↔ k+2≤2*n+1
      by_cases h : k/2<n
      · rw [dite_eq_left h]
        exact ⟨fun _ => by omega,fun _ => ⟨_,rfl⟩⟩
      · rw [dite_eq_right h]
        constructor
        · rintro ⟨l,hl⟩
          cases hl
        · intro hk
          omega

/-- Numerical codes are polynomially bounded by the input length. -/
theorem holzerLiteralCode_bound {n : ℕ} (l : HolzerGapLiteral n) :
    holzerLiteralCode l ≤ 2*n+1 :=
  (holzerDecodeLiteral_valid_iff n _).mp ⟨l,holzerDecodeLiteral_code l⟩

/-- The literal selected at a valid output coordinate. The fallback
makes this function total even before validity has been supplied. -/
def holzerIndexedProjectionLiterals (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ)
    (n : ℕ) (j : Fin (m n)) : HolzerGapLiteral n :=
  (holzerDecodeLiteral n (ell n j.val)).getD (.const false)

/-- On valid codes the total accessor returns the decoded literal. -/
theorem holzerIndexedProjectionLiterals_exact (m : ℕ → ℕ)
    (ell : ℕ → ℕ → ℕ) (n : ℕ) (j : Fin (m n)) (l : HolzerGapLiteral n)
    (h : holzerDecodeLiteral n (ell n j.val) = some l) :
    holzerIndexedProjectionLiterals m ell n j = l := by
  unfold holzerIndexedProjectionLiterals
  rw [h]
  rfl

/-- Concrete length-regular logspace-indexed literal projections
(Holzer, Lemma 7 and the closure assumptions).

The explicit polynomial length bound is redundant with unary
indexability but convenient for later length calculations. On the
valid output domain the decoder must succeed; on all other indices
the numerical selector must return zero. There is no data-dependent
choice of literal kind, address, or sign. -/
def HolzerIndexedProjectionRed : Set (List Bool → List Bool) :=
  {f | ∃ (m : ℕ → ℕ) (ell : ℕ → ℕ → ℕ),
    HolzerIndexedUnary m ∧ HolzerIndexedBinary ell ∧
    (∃ D e : ℕ, 0<D ∧ ∀ n, m n≤D*(n+1)^e) ∧
    (∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j) = some l) ∧
    (∀ n j, m n≤j → ell n j=0) ∧
    ∀ w, f w = List.ofFn (fun j : Fin (m w.length) =>
      (holzerIndexedProjectionLiterals m ell w.length j).eval (HolzerBPInput w))}

/-- Validity and the outside-domain default give a uniform numerical
bound on every selector value, not merely on valid query addresses. -/
theorem holzerIndexedProjection_selector_bound (m : ℕ → ℕ)
    (ell : ℕ → ℕ → ℕ)
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j) = some l)
    (hd : ∀ n j, m n≤j → ell n j=0) (n j : ℕ) :
    ell n j ≤ 2*n+1 := by
  by_cases h : j<m n
  · exact (holzerDecodeLiteral_valid_iff n _).mp (hv n j h)
  · rw [hd n j (by omega)]
    omega

/-- Every reduction has a common output length for each input length,
and that length is L-indexed and polynomially bounded. -/
theorem holzerIndexedProjection_length {f : List Bool → List Bool}
    (hf : f ∈ HolzerIndexedProjectionRed) :
    ∃ m : ℕ → ℕ, HolzerIndexedUnary m ∧
      (∃ D e : ℕ, 0<D ∧ ∀ n, m n≤D*(n+1)^e) ∧
      ∀ w, (f w).length = m w.length := by
  obtain ⟨m,ell,hm,_hell,hp,_hv,_hd,hf⟩ := hf
  refine ⟨m,hm,hp,?_⟩
  intro w
  rw [hf w,List.length_ofFn]

/-- A single polynomial bounds output lengths for all words. -/
theorem holzerIndexedProjection_length_bound {f : List Bool → List Bool}
    (hf : f ∈ HolzerIndexedProjectionRed) :
    ∃ D e : ℕ, 0<D ∧ ∀ w, (f w).length≤D*(w.length+1)^e := by
  obtain ⟨m,_hm,⟨D,e,hD,hp⟩,hlen⟩ := holzerIndexedProjection_length hf
  refine ⟨D,e,hD,?_⟩
  intro w
  rw [hlen w]
  exact hp w.length

/-- Substitution of a polynomially bounded length into a polynomial
size or depth bound (Holzer, Lemma 7 and Theorem 8). -/
theorem holzerProjection_size_bound (n m z D e K d : ℕ)
    (hm : m≤D*(n+1)^e) (hz : z≤K*(m+1)^d) :
    z≤(K*(D+1)^d)*(n+1)^(e*d) :=
  holzerPolynomial_comp_bound (n+1) m z D e K d (by omega) hm hz

/-- A polynomial length change preserves a logarithmic depth bound,
including zero input and output length (Holzer, Theorem 8). -/
theorem holzerProjection_log_bound (n m D e : ℕ)
    (hm : m≤D*(n+1)^e) :
    Nat.log 2 (m+1)+1 ≤ (Nat.log 2 (D+1)+e+1)*(Nat.log 2 (n+1)+1) := by
  have hplus := holzerPolynomial_succ_bound (n+1) m D e (by omega) hm
  have hl := holzerBarrington_log_bound (m+1) (D+1) n e hplus
  let a := Nat.log 2 (n+1)+1
  have ha : 1≤a := by
    dsimp only [a]
    omega
  have hh := Nat.mul_le_mul_left (Nat.log 2 (D+1)+1) ha
  rw [Nat.mul_one] at hh
  change Nat.log 2 (m+1)+1 ≤ (Nat.log 2 (D+1)+e+1)*a
  change Nat.log 2 (m+1) ≤ Nat.log 2 (D+1)+e*a at hl
  calc
    _ ≤ (Nat.log 2 (D+1)+1)+e*a := by omega
    _ ≤ (Nat.log 2 (D+1)+1)*a+e*a := Nat.add_le_add hh le_rfl
    _ = _ := by ring

/-- A literal becomes a constant, a variable, or a negated variable
in the frozen formula grammar (Holzer, Corollary 27). -/
def holzerLiteralFormula {n : ℕ} : HolzerGapLiteral n → HolzerFormula n
  | .const b => .const b
  | .literal i true => .var i
  | .literal i false => .neg (.var i)

/-- Literal substitution has the same evaluation as the existing
literal evaluation, including its polarity convention. -/
theorem holzerLiteralFormula_eval {n : ℕ} (x : Fin n → Bool)
    (l : HolzerGapLiteral n) :
    (holzerLiteralFormula l).eval x = l.eval x := by
  cases l with
  | const b => rfl
  | literal i b => cases b <;> rfl

/-- Literal replacement adds at most one to a leaf's depth. -/
theorem holzerLiteralFormula_depth {n : ℕ} (l : HolzerGapLiteral n) :
    (holzerLiteralFormula l).depth≤1 := by
  cases l with
  | const b => exact Nat.zero_le _
  | literal i b =>
    cases b <;> simp [holzerLiteralFormula,HolzerFormula.depth]

/-- Simultaneously replace all source variables by the specified
literals, leaving the internal Boolean connectives unchanged. -/
def holzerFormulaProjection {n N : ℕ} (P : Fin N → HolzerGapLiteral n) :
    HolzerFormula N → HolzerFormula n
  | .const b => .const b
  | .var i => holzerLiteralFormula (P i)
  | .neg f => .neg (holzerFormulaProjection P f)
  | .conj f g => .conj (holzerFormulaProjection P f) (holzerFormulaProjection P g)
  | .disj f g => .disj (holzerFormulaProjection P f) (holzerFormulaProjection P g)

/-- Formula substitution is exactly evaluation on the projected
assignment (Holzer, Corollary 27). -/
theorem holzerFormulaProjection_eval {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (F : HolzerFormula N) (x : Fin n → Bool) :
    (holzerFormulaProjection P F).eval x = F.eval (fun i => (P i).eval x) := by
  induction F with
  | const b => rfl
  | var i => exact holzerLiteralFormula_eval x (P i)
  | neg f ih => simp only [holzerFormulaProjection,HolzerFormula.eval,ih]
  | conj f g hf hg =>
    simp only [holzerFormulaProjection,HolzerFormula.eval,hf,hg]
  | disj f g hf hg =>
    simp only [holzerFormulaProjection,HolzerFormula.eval,hf,hg]

private theorem projection_max_bound (a b c d : ℕ)
    (ha : a≤c+1) (hb : b≤d+1) :
    max a b≤max c d+1 :=
  max_le (ha.trans (Nat.add_le_add (le_max_left _ _) le_rfl))
    (hb.trans (Nat.add_le_add (le_max_right _ _) le_rfl))

/-- Only leaves may grow; the total depth increases by at most one. -/
theorem holzerFormulaProjection_depth {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (F : HolzerFormula N) :
    (holzerFormulaProjection P F).depth≤F.depth+1 := by
  induction F with
  | const b => exact Nat.zero_le _
  | var i => exact holzerLiteralFormula_depth (P i)
  | neg f ih =>
    exact Nat.add_le_add ih le_rfl
  | conj f g hf hg =>
    exact Nat.add_le_add (projection_max_bound _ _ _ _ hf hg) le_rfl
  | disj f g hf hg =>
    exact Nat.add_le_add (projection_max_bound _ _ _ _ hf hg) le_rfl

/-- The projected assignment is the sequence of actual output bits,
with no dummy variable added to an empty word. -/
theorem holzerProjectionWord_getD {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (x : Fin n → Bool) (z : List Bool)
    (hz : z=List.ofFn (fun i => (P i).eval x)) (j : Fin N) :
    z.getD j.val false = (P j).eval x := by
  subst z
  have hj : j.val < (List.ofFn (fun i => (P i).eval x)).length := by
    rw [List.length_ofFn]
    exact j.isLt
  rw [← List.getElem_eq_getD (h := hj) false,List.getElem_ofFn]

private theorem projection_word_input (z : List Bool) (x : Fin z.length → Bool)
    (hx : ∀ i, x i=z.getD i.val false) : x=HolzerBPInput z := by
  funext i
  rw [hx i]
  exact (List.getElem_eq_getD (h := i.isLt) false).symm

-- Transport at a variable length, rather than rewriting a dependent
-- length inside the evaluation of an already instantiated formula.
private theorem projection_formula_transport (F : (n : ℕ) → HolzerFormula n)
    (z : List Bool) (N : ℕ) (hN : z.length=N) (x : Fin N → Bool)
    (hx : ∀ i, x i=z.getD i.val false) :
    (F N).eval x = (F z.length).eval (HolzerBPInput z) := by
  subst N
  rw [projection_word_input z x hx]

/-- Substitution followed by evaluation equals evaluation of the
original formula on the actual projected word (Holzer, Corollary 27). -/
theorem holzerFormulaProjection_word {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (F : (k : ℕ) → HolzerFormula k) (x : Fin n → Bool) (z : List Bool)
    (hz : z=List.ofFn (fun i => (P i).eval x)) :
    (holzerFormulaProjection P (F N)).eval x =
      (F z.length).eval (HolzerBPInput z) := by
  rw [holzerFormulaProjection_eval]
  have hN : z.length=N := by rw [hz,List.length_ofFn]
  exact projection_formula_transport F z N hN _ (fun i =>
    (holzerProjectionWord_getD P x z hz i).symm)

private theorem projection_bp_transport (G : (n : ℕ) → HolzerLayeredProgram n)
    (z : List Bool) (N : ℕ) (hN : z.length=N) (x : Fin N → Bool)
    (hx : ∀ i, x i=z.getD i.val false) :
    HolzerBPAccepts (G N) x ↔
      HolzerBPAccepts (G z.length) (HolzerBPInput z) := by
  subst N
  rw [projection_word_input z x hx]

/-- The existing branching-program specialization theorem also applies
directly to the same projected word (Holzer, Lemma 7). -/
theorem holzerIndexedBPProjection_word {n N : ℕ} (P : Fin N → HolzerGapLiteral n)
    (G : (k : ℕ) → HolzerLayeredProgram k) (x : Fin n → Bool) (z : List Bool)
    (hz : z=List.ofFn (fun i => (P i).eval x)) :
    HolzerBPAccepts (holzerBPProjection P (G N)) x ↔
      HolzerBPAccepts (G z.length) (HolzerBPInput z) := by
  rw [holzerBP_projection_accepts]
  have hN : z.length=N := by rw [hz,List.length_ofFn]
  exact projection_bp_transport G z N hN _ (fun i =>
    (holzerProjectionWord_getD P x z hz i).symm)

/-- Deterministic constant-width branching programs are closed under
the indexed literal projections. Width and depth are preserved at
the selected source length (Holzer, Lemma 7). -/
theorem HolzerIndexedProjection_closed_constantWidth :
    HolzerReductionClosed (HolzerConstantWidthBPClass true) HolzerIndexedProjectionRed := by
  intro A B f hf hred hB
  obtain ⟨m,ell,_hm,_hell,⟨D,e,_hD,hp⟩,_hv,_hd,hword⟩ := hf
  obtain ⟨G,C,K,d,hC,hK,hG,hLang⟩ := hB
  refine ⟨(fun n => holzerBPProjection
      (holzerIndexedProjectionLiterals m ell n) (G (m n))),
    C,K*(D+1)^d,e*d,hC,Nat.mul_pos hK (Nat.pow_pos (by omega)),?_,?_⟩
  · intro n
    refine ⟨(hG (m n)).1,?_,?_⟩
    · exact holzerProjection_size_bound n (m n) (G (m n)).depth D e K d
        (hp n) (hG (m n)).2.1
    · intro _
      exact holzerBP_projection_det (holzerIndexedProjectionLiterals m ell n)
        (G (m n)) ((hG (m n)).2.2 rfl)
  · intro w
    exact (hred w).trans ((hLang (f w)).trans
      (holzerIndexedBPProjection_word (holzerIndexedProjectionLiterals m ell w.length)
        G (HolzerBPInput w) (f w) (hword w)).symm)

/-- Nonuniform NC-one is closed under the indexed projections.
This is the formula-family substitution proof, independent of the
machine obligations in numerical indexability (Holzer, Corollary 27). -/
theorem HolzerIndexedProjection_closed_nc :
    HolzerReductionClosed HolzerNCOneClass HolzerIndexedProjectionRed := by
  intro A B f hf hred hB
  obtain ⟨m,ell,_hm,_hell,⟨D,e,_hD,hp⟩,_hv,_hd,hword⟩ := hf
  obtain ⟨F,K,hF,hLang⟩ := hB
  let G : (n : ℕ) → HolzerFormula n := fun n =>
    holzerFormulaProjection (holzerIndexedProjectionLiterals m ell n) (F (m n))
  refine ⟨G,K*(Nat.log 2 (D+1)+e+1)+1,?_,?_⟩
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
  · intro w
    change w ∈ A ↔
      (holzerFormulaProjection (holzerIndexedProjectionLiterals m ell w.length)
        (F (m w.length))).eval (HolzerBPInput w) = true
    rw [holzerFormulaProjection_word (holzerIndexedProjectionLiterals m ell w.length)
      F (HolzerBPInput w) (f w) (hword w)]
    exact (hred w).trans (hLang (f w))

/-- The separate advice-closure contract (Holzer, Corollary 25).
Its proof requires a logspace verifier for the new advice format. -/
def HolzerIndexedProjectionClosedAdvice : Prop :=
  HolzerReductionClosed (HolzerAdvicePoly Logspace.LogspaceL) HolzerIndexedProjectionRed


end Agafonov.Holzer
