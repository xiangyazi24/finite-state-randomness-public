module
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Agafonov.Algthermo.LaplaceStatements
public import Agafonov.Normality
@[expose] public section
/-! Finite-word and dimension inequalities for pushdown storage, information-lossless
compression, and the two explicit normal sequences of the half-barrier theorem. -/
namespace Agafonov.Algthermo.Storage
open Filter
open scoped BigOperators ENNReal Classical
noncomputable section
/-- The entropy inequality before passing to an infinite tape or fixing a class. -/
def finiteWordEntropyStatement : Prop :=
  ∀ G : PushdownGambler, ∃ c : ℝ, 0 ≤ c ∧ ∀ (k N : ℕ) (w : Word),
    2 ≤ k → 1 ≤ N → w.length = N*k → 0 < G.wordMass w →
    alignedEntropy w k N ≤ (2 : ℝ)/N * logBits (1/G.wordMass w) + c * logBits k

def halfBarrierStatement : Prop :=
  (∀ (A : Set Mass), (∀ μ ∈ A, ∃ G : PushdownGambler, μ = G.wordMass) →
    ∀ (x : Tape) (strong : Bool),
      ENNReal.ofReal (fsDim strong x) ≤ 2 * extendedDim strong A x) ∧
  ∀ (x : Tape) (τ : Timing) (bounded strong : Bool),
    fsDim strong x ≤ 2 * pdDim τ bounded strong x

def wordwiseComparisonStatement : Prop :=
  ∀ (G : PushdownGambler) (η : ℝ), 0 < η → ∃ μ ∈ fsMasses, ∃ c : ℝ, 0 ≤ c ∧
    ∀ w : Word, (2 : ℝ) ^ (-c - η * w.length) * G.wordMass w ^ 2 ≤ μ w

def boundedInclusionStatement : Prop :=
  ∀ (x : Tape) (τ : Timing) (strong : Bool), pdDim τ false strong x ≤ pdDim τ true strong x

def rationalOptimalityStatement : Prop :=
  ∀ d : ℚ, 0 < d → d < 1 → ∃ x : Tape, fsDim false x = d ∧
    ∀ (τ : Timing) (bounded : Bool), pdDim τ bounded false x = (d : ℝ)/2

/-- Output uses the configuration at the snapshot preceding the read.
Only the final control state is returned alongside the output word. -/
structure Compressor extends Pushdown where
  timing : Timing
  start_late : timing = .late → toPushdown.control.silent start = false
  emit : Fin states → Fin symbols → Bit → Word
  total : ∀ w, toPushdown.control.Defined timing w

def Compressor.atRead (C : Compressor) (w : Word) (r : ℕ) : C.toPushdown.Config :=
  (C.toPushdown.control.snapshot C.timing w r).getD C.start

def Compressor.output (C : Compressor) (w : Word) : Word :=
  (List.ofFn fun r : Fin w.length =>
    let c := C.atRead w r
    C.emit c.state c.top (w.get r)).flatten

def Compressor.Lossless (C : Compressor) : Prop :=
  Function.Injective (fun w => (C.output w, (C.atRead w w.length).state))

def compressorEntropyStatement : Prop :=
  ∀ C : Compressor, C.Lossless →
    (∃ c : ℝ, 0 ≤ c ∧ ∀ (k N : ℕ) (w : Word), 2 ≤ k → 1 ≤ N → w.length = N*k →
      alignedEntropy w k N ≤ (2 : ℝ)/N * (C.output w).length + c * logBits k) ∧
    ∀ x : Tape,
      let rate := fun n : ℕ => ((C.output (prefixList x n)).length : ℝ) / n
      fsDim false x ≤ 2 * liminf rate atTop ∧ fsDim true x ≤ 2 * limsup rate atTop

/-- Lexicographic order uses the most significant binary digit first. -/
def lexStage (j : ℕ) : Word :=
  (List.range (2^j)).flatMap fun m =>
    List.ofFn fun i : Fin j => (if m.testBit (j-1-i.val) then 1 else 0 : Bit)

/-- Locate a symbol in the concatenation of stages indexed starting at one.
For the positive-length stages below the first n+1 stages cover index n. -/
def concatenate (stage : ℕ → Word) (n : ℕ) : Bit :=
  (((List.range (n+1)).flatMap fun j => stage (j+1))[n]?).getD 0

def lexTape : Tape := concatenate lexStage

def mirror (w : Word) : Word := w ++ w.reverse

def mirrorTape : Tape := concatenate (fun j => mirror (lexStage j))

def cutSize (j : ℕ) : ℕ := j * 2 ^ (Nat.log2 (Nat.log2 (j+3)))

def cutMirrorTape : Tape :=
  concatenate fun j =>
    let start := ∑ i ∈ Finset.range j, cutSize i
    mirror (prefixList (fun n => lexTape (start+n)) (cutSize j))

def normalMirrorStatement : Prop :=
  (∀ x : Tape, IsNormal x → ∀ (τ : Timing) (bounded : Bool),
    1/2 ≤ pdDim τ bounded false x) ∧
  IsNormal mirrorTape ∧ ∀ (τ : Timing) (bounded : Bool), pdDim τ bounded false mirrorTape = 1/2

def strongNormalMirrorStatement : Prop :=
  IsNormal cutMirrorTape ∧
    ∀ (τ : Timing) (bounded strong : Bool), pdDim τ bounded strong cutMirrorTape = 1/2

end
end Agafonov.Algthermo.Storage
namespace Agafonov.Algthermo.Storage
open scoped BigOperators Classical
noncomputable section
private abbrev BoundedWord (A : Type) (m : ℕ) := {u : List A // u.length < m}
private def wordVector {A : Type} (z : A) {m : ℕ} (u : BoundedWord A m) : Fin m × (Fin m → A) :=
  (⟨u.val.length,u.property⟩, fun i => (u.val[i.val]?).getD z)
private theorem wordVector_injective {A : Type} (z : A) (m : ℕ) : Function.Injective (wordVector z (m:=m)) := by
  intro u v eq
  have len : u.val.length=v.val.length := congrArg (fun x => x.1.val) eq
  apply Subtype.ext
  apply List.ext_getElem len
  intro i iu iv
  have im : i<m := Nat.lt_trans iu u.property
  have digit := congrArg (fun p => p.2 ⟨i,im⟩) eq
  simpa only [wordVector,List.getElem?_eq_getElem iu,List.getElem?_eq_getElem iv, Option.getD_some] using digit
private abbrev boundedFintype {A : Type} [Fintype A] (z : A) (m : ℕ) : Fintype (BoundedWord A m) :=
  Fintype.ofInjective (wordVector z) (wordVector_injective z m)
private abbrev Block (k : ℕ) := Fin k → Bit
private def spelling {k : ℕ} (b : Block k) : Word := List.ofFn b
private theorem spelling_injective (k : ℕ) : Function.Injective (spelling (k:=k)) := by
  intro a b eq
  funext i
  have h := congrArg (fun w : Word => w[i.val]?) eq
  simpa [spelling,List.getElem?_ofFn,i.isLt] using h
private def encodeBlock (k : ℕ) (u : Word) : Block k := fun i => (u[i.val]?).getD 0
private theorem spelling_encodeBlock {k : ℕ} {u : Word} (len : u.length=k) : spelling (encodeBlock k u)=u := by
  apply List.ext_getElem (by simp [spelling,len])
  intro i il ih
  simp [spelling,encodeBlock,List.getElem_ofFn,List.getElem?_eq_getElem ih]
private def cylinder {k : ℕ} (weight : Block k → ℚ) (u : Word) : ℚ :=
  ∑ b, if u <+: spelling b then weight b else 0
private theorem cylinder_ge_completion {k : ℕ} (weight : Block k→ℚ) (pos : ∀ b, 0 ≤ weight b) {u : Word} {b : Block k}
    (inCylinder : u <+: spelling b) : weight b ≤ cylinder weight u := by
  let g : Block k→ℚ := fun c => if u <+: spelling c then weight c else 0
  have nonneg (c : Block k) (_ : c ∈ (Finset.univ : Finset (Block k))) : 0 ≤ g c := by
    unfold g
    split
    · exact pos c
    · exact le_rfl
  have H : g b ≤ ∑ c : Block k, g c := Finset.single_le_sum nonneg (Finset.mem_univ b)
  have E : g b=weight b := ite_eq_left inCylinder
  rw [E] at H
  exact H
private theorem cylinder_ge_one {k : ℕ} (weight : Block k→ℚ) (pos : ∀ b, 1 ≤ weight b) {u : Word} (len : u.length≤k) : 1≤cylinder weight u := by
  let v := u ++ List.replicate (k-u.length) (0 : Bit)
  have L : v.length=k := by simp [v]; omega
  have inCylinder : u <+: spelling (encodeBlock k v) := by
    rw [spelling_encodeBlock L]
    exact List.prefix_append _ _
  exact (pos _).trans (cylinder_ge_completion weight (fun b => (zero_le_one : (0:ℚ)≤1).trans (pos b)) inCylinder)
private theorem cylinder_split {k : ℕ} (weight : Block k→ℚ) (u : Word) (len : u.length<k) :
    cylinder weight (u++[0]) + cylinder weight (u++[1])=cylinder weight u := by
  unfold cylinder
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : u <+: spelling b
  · obtain ⟨v,E⟩ := h
    cases v with
    | nil =>
      have l := congrArg List.length E
      simp [spelling] at l
      omega
    | cons a v =>
      have ab : a=0 ∨ a=1 := by
        have h := a.isLt
        rcases (show a.val=0 ∨ a.val=1 by omega) with q|q
        · exact Or.inl (Fin.ext q)
        · exact Or.inr (Fin.ext q)
      have inside : u++[a] <+: spelling b := by
        refine ⟨v,?_⟩
        simpa only [List.append_assoc,List.singleton_append] using E
      have outside (c : Bit) (ne : c≠a) : ¬u++[c] <+: spelling b := by
        rintro ⟨t,T⟩
        have M : a::v=c::t := List.append_cancel_left (by simpa only [List.append_assoc,List.singleton_append] using E.trans T.symm)
        exact ne (List.cons.inj M).1.symm
      rcases ab with rfl|rfl
      · rw [ite_eq_left inside,ite_eq_right (outside 1 (by decide)),add_zero,ite_eq_left ⟨_,E⟩]
      · rw [ite_eq_left inside,ite_eq_right (outside 0 (by decide)),zero_add,ite_eq_left ⟨_,E⟩]
  · have h0 : ¬u++[(0:Bit)] <+: spelling b := fun H => h ((List.prefix_append u [0]).trans H)
    have h1 : ¬u++[(1:Bit)] <+: spelling b := fun H => h ((List.prefix_append u [1]).trans H)
    simp [h,h0,h1]
private theorem cylinder_complete {k : ℕ} (weight : Block k→ℚ) (b : Block k) : cylinder weight (spelling b)=weight b := by
  unfold cylinder
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ ne
    have H : ¬spelling b <+: spelling c := by
      intro h
      have E := h.eq_of_length (by simp [spelling] : (spelling b).length=(spelling c).length)
      exact ne ((spelling_injective k E).symm)
    simp [H]
  · simp
private def smoothed {k : ℕ} (hist : List (Block k)) (b : Block k) : ℚ := (hist.count b : ℚ)+1
private theorem smoothed_ge_one {k : ℕ} (hist : List (Block k)) (b : Block k) : 1≤smoothed hist b := by
  unfold smoothed
  exact le_add_of_nonneg_left (by exact_mod_cast Nat.zero_le (hist.count b))
private theorem count_sum {k : ℕ} (hist : List (Block k)) : ∑ b : Block k, hist.count b=hist.length := by
  induction hist with
  | nil => simp
  | cons b hist ih =>
    simp only [List.count_cons,Finset.sum_add_distrib,ih,List.length_cons]
    simp [BEq.beq,eq_comm, Nat.add_comm]
private theorem cylinder_empty {k : ℕ} (hist : List (Block k)) : cylinder (smoothed hist) []=(hist.length : ℚ)+(2 : ℚ)^k := by
  simp only [cylinder,List.nil_prefix,ite_true,smoothed,Finset.sum_add_distrib]
  rw [←Nat.cast_sum,count_sum]
  simp
private abbrev LaplaceState (k M : ℕ) := BoundedWord (Block k) M × BoundedWord Bit k
private def laplaceInitial {k M : ℕ} (hk : 0<k) (hM : 0<M) : LaplaceState k M := (⟨[],hM⟩, ⟨[],hk⟩)
private def laplaceStep {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (b : Bit) : LaplaceState k M := let u := q.2.val++[b]
  if H : u.length<k then (q.1,⟨u,H⟩)
  else
    let hist := encodeBlock k u :: q.1.val
    if K : hist.length<M then (⟨hist,K⟩,⟨[],hk⟩)
    else laplaceInitial hk hM
private def laplaceWager {k M : ℕ} (q : LaplaceState k M) (b : Bit) : ℚ := cylinder (smoothed q.1.val) (q.2.val++[b]) / cylinder (smoothed q.1.val) q.2.val
private theorem laplaceWager_pos {k M : ℕ} (q : LaplaceState k M) (b : Bit) : 0 < laplaceWager q b := by
  have L : (q.2.val++[b]).length≤k := by simpa using Nat.succ_le_of_lt q.2.property
  exact div_pos (lt_of_lt_of_le zero_lt_one (cylinder_ge_one _ (smoothed_ge_one q.1.val) L))
    (lt_of_lt_of_le zero_lt_one (cylinder_ge_one _ (smoothed_ge_one q.1.val) (Nat.le_of_lt q.2.property)))
private theorem laplaceWager_sum {k M : ℕ} (q : LaplaceState k M) : ∑ b, laplaceWager q b=1 := by
  rw [Fin.sum_univ_two]
  unfold laplaceWager
  rw [←add_div,cylinder_split _ _ q.2.property]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (cylinder_ge_one _ (smoothed_ge_one q.1.val) (Nat.le_of_lt q.2.property))))
private def laplaceGambler {k M : ℕ} (hk : 0<k) (hM : 0<M) : WeightedGambler fairLaw (LaplaceState k M) where
  start := laplaceInitial hk hM
  step := laplaceStep hk hM
  factor q b := 2 * (laplaceWager q b : ℝ)
  factor_nonneg q b := mul_nonneg (by norm_num) (by exact_mod_cast (laplaceWager_pos q b).le)
  fair q := by
    rw [Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * (2 * (laplaceWager q 0 : ℝ)) + (2 : ℝ)⁻¹ * (2 * (laplaceWager q 1 : ℝ))=1
    have E := laplaceWager_sum q
    rw [Fin.sum_univ_two] at E
    have D : (laplaceWager q 0 : ℝ)+(laplaceWager q 1 : ℝ)=1 := by exact_mod_cast E
    rw [←mul_assoc,←mul_assoc]
    norm_num [D]
private theorem laplace_rational {k M : ℕ} (hk : 0<k) (hM : 0<M) : (laplaceGambler hk hM).RationalWagers := by
  intro q b
  refine ⟨laplaceWager q b,?_⟩
  change (laplaceWager q b : ℝ)=(2 : ℝ)⁻¹ * (2 * (laplaceWager q b : ℝ))
  rw [←mul_assoc]
  norm_num
private theorem laplaceMass_mem {k M : ℕ} (hk : 0<k) (hM : 0<M) : finiteMass (laplaceGambler hk hM) ∈ fsMasses := by
  let : Fintype (BoundedWord (Block k) M) := boundedFintype (fun _=>0) M
  let : Fintype (BoundedWord Bit k) := boundedFintype 0 k
  exact ⟨LaplaceState k M,inferInstance,laplaceGambler hk hM,laplace_rational hk hM,rfl⟩
private def laplaceProduct {k M : ℕ} (hk : 0<k) (hM : 0<M) : LaplaceState k M → Word → ℚ
  | _,[] => 1
  | q,b::v => laplaceWager q b * laplaceProduct hk hM (laplaceStep hk hM q b) v
private theorem laplaceProduct_cast {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (w : Word) : (laplaceProduct hk hM q w : ℝ)=
      fairLaw.wordMass w * (laplaceGambler hk hM).capital q w := by
  induction w generalizing q with
  | nil => simp [laplaceProduct,LetterDistribution.wordMass,WeightedGambler.capital]
  | cons a w ih =>
    simp only [laplaceProduct,Rat.cast_mul,ih,LetterDistribution.wordMass,WeightedGambler.capital]
    change (laplaceWager q a : ℝ) * (fairLaw.wordMass w * (laplaceGambler hk hM).capital (laplaceStep hk hM q a) w) = ((2 : ℝ)⁻¹ * fairLaw.wordMass w) *
        ((2 * (laplaceWager q a : ℝ)) * (laplaceGambler hk hM).capital (laplaceStep hk hM q a) w)
    ring
private theorem laplaceProduct_cylinder {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (v : Word) (len : (q.2.val++v).length≤k) :
    laplaceProduct hk hM q v=
      cylinder (smoothed q.1.val) (q.2.val++v) / cylinder (smoothed q.1.val) q.2.val := by
  induction v generalizing q with
  | nil =>
    simp only [laplaceProduct,List.append_nil]
    have H := cylinder_ge_one _ (smoothed_ge_one q.1.val) (Nat.le_of_lt q.2.property)
    exact (div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one H))).symm
  | cons a v ih =>
    cases v with
    | nil => simp [laplaceProduct,laplaceWager]
    | cons b v =>
      have Lt : (q.2.val++[a]).length<k := by
        simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢
        omega
      have stepEq : laplaceStep hk hM q a=(q.1,⟨q.2.val++[a],Lt⟩) := by
        unfold laplaceStep
        exact dite_eq_left Lt
      rw [laplaceProduct,stepEq,ih]
      · simp only [laplaceWager]
        rw [List.append_assoc]
        have H := cylinder_ge_one _ (smoothed_ge_one q.1.val) (Nat.le_of_lt Lt)
        have h := ne_of_gt (lt_of_lt_of_le zero_lt_one H)
        field_simp
        rfl
      · simpa only [List.append_assoc,List.singleton_append] using len
private theorem laplaceProduct_incomplete {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (empty : q.2.val=[]) (v : Word) (len : v.length<k) :
    1 / ((M : ℚ)+(2:ℚ)^k) ≤ laplaceProduct hk hM q v := by
  have H : (q.2.val++v).length≤k := by rw [empty,List.nil_append]; exact len.le
  rw [laplaceProduct_cylinder hk hM q v H,empty,List.nil_append,cylinder_empty]
  have pos : (0 : ℚ)<(q.1.val.length : ℚ)+(2 : ℚ)^k := by positivity
  have upper : (q.1.val.length : ℚ)+(2 : ℚ)^k≤(M : ℚ)+(2 : ℚ)^k := add_le_add (show (q.1.val.length : ℚ)≤(M : ℚ) by exact_mod_cast q.1.property.le) le_rfl
  exact (one_div_le_one_div_of_le pos upper).trans
    (div_le_div_of_nonneg_right (cylinder_ge_one _ (smoothed_ge_one q.1.val) len.le) pos.le)
private def completeBlock {k M : ℕ} (hk : 0<k) (hM : 0<M) (hist : BoundedWord (Block k) M) (b : Block k) : LaplaceState k M :=
  if H : (b::hist.val).length<M then (⟨b::hist.val,H⟩,⟨[],hk⟩)
  else laplaceInitial hk hM
private theorem completeBlock_empty {k M : ℕ} (hk : 0<k) (hM : 0<M) (hist : BoundedWord (Block k) M) (b : Block k) :
    (completeBlock hk hM hist b).2.val=[] := by
  unfold completeBlock
  split <;> rfl
private theorem laplaceRun_complete {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (v : Word) (L : (q.2.val++v).length=k) (V : 0<v.length) :
    (laplaceGambler hk hM).run q v = completeBlock hk hM q.1 (encodeBlock k (q.2.val++v)) := by
  induction v generalizing q with
  | nil => simp at V
  | cons b v ih =>
    change (laplaceGambler hk hM).run (laplaceStep hk hM q b) v=_
    cases v with
    | nil =>
      unfold laplaceStep completeBlock
      have H : ¬(q.2.val++[b]).length<k := Nat.not_lt_of_ge (Nat.le_of_eq L.symm)
      rw [dite_eq_right H]
      rfl
    | cons c v =>
      have h : (q.2.val++[b]).length<k := by
        simp only [List.length_append,List.length_cons,List.length_nil] at L ⊢
        omega
      have stepEq : laplaceStep hk hM q b=(q.1,⟨q.2.val++[b],h⟩) := by
        unfold laplaceStep
        exact dite_eq_left h
      rw [stepEq,ih]
      · simp only [List.append_assoc,List.singleton_append]
      · simpa only [List.append_assoc,List.singleton_append] using L
      · simp
private theorem laplaceProduct_full {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (b : Block k) (empty : q.2.val=[]) :
    laplaceProduct hk hM q (spelling b)=
      smoothed q.1.val b / ((q.1.val.length : ℚ)+(2:ℚ)^k) := by
  have len : (q.2.val++spelling b).length≤k := by simp [empty,spelling]
  rw [laplaceProduct_cylinder hk hM q _ len,empty,List.nil_append,cylinder_complete,cylinder_empty]
private theorem laplaceRun_aligned {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (empty : q.2.val=[]) (N : ℕ) (w : Word)
    (length : w.length=N*k) : ((laplaceGambler hk hM).run q w).2.val=[] := by
  induction N generalizing q w with
  | zero =>
    have E : w=[] := List.length_eq_zero_iff.mp (by simpa using length)
    simpa [E,WeightedGambler.run,Selector.run] using empty
  | succ N ih =>
    let u := w.take k
    let v := w.drop k
    have A : u.length=k := by
      simp only [u,List.length_take,length]
      rw [Nat.min_eq_left]
      rw [Nat.succ_mul]
      omega
    have B : v.length=N*k := by
      simp [v,List.length_drop,length,Nat.succ_mul]
    have H : (q.2.val++u).length=k := by simpa [empty] using A
    have X := laplaceRun_complete hk hM q u H (by rwa [A])
    have Z : ((laplaceGambler hk hM).run q u).2.val=[] := by
      rw [X]
      exact completeBlock_empty hk hM _ _
    rw [←List.take_append_drop k w,WeightedGambler.run,Selector.run_append]
    exact ih _ Z v B
private theorem laplaceMass_pos {k M : ℕ} (hk : 0<k) (hM : 0<M) (w : Word) : 0<finiteMass (laplaceGambler hk hM) w := by
  unfold finiteMass
  rw [←laplaceProduct_cast]
  have pos (q : LaplaceState k M) : 0<laplaceProduct hk hM q w := by
    induction w generalizing q with
    | nil => exact zero_lt_one
    | cons a v ih => exact mul_pos (laplaceWager_pos q a) (ih _)
  exact_mod_cast pos (laplaceInitial hk hM)
private theorem laplaceMass_incomplete {k M : ℕ} (hk : 0<k) (hM : 0<M) (N : ℕ) (w : Word) (W : w.length=N*k) (v : Word) (V : v.length<k) :
    finiteMass (laplaceGambler hk hM) w / (M + (2 : ℝ)^k) ≤ finiteMass (laplaceGambler hk hM) (w++v) := by
  let G := laplaceGambler hk hM
  let q := G.run G.start w
  have E : q.2.val=[] := laplaceRun_aligned hk hM _ rfl N w W
  have H : (1:ℝ) / ((M : ℝ)+(2 : ℝ)^k) ≤ (laplaceProduct hk hM q v : ℝ) := by
    have R : Rat.castHom ℝ ((1 : ℚ) / ((M : ℚ)+(2 : ℚ)^k)) ≤ (laplaceProduct hk hM q v : ℝ) := Rat.cast_le.mpr
          (laplaceProduct_incomplete hk hM q E v V)
    change (↑((1 : ℚ) / ((M : ℚ)+(2 : ℚ)^k)) : ℝ) ≤ _ at R
    have powCast : (((2 : ℚ)^k : ℚ) : ℝ)=(2 : ℝ)^k := by
      calc
        _ = (((2 : ℚ):ℝ)^k) := map_pow (Rat.castHom ℝ) _ _
        _ = _ := by rw [Rat.cast_ofNat]
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast,powCast] using R
  rw [laplaceProduct_cast] at H
  change finiteMass G w / ((M : ℝ) + (2 : ℝ)^k) ≤ finiteMass G (w++v)
  unfold finiteMass
  rw [LetterDistribution.wordMass_append,WeightedGambler.capital_append]
  have wpos : 0≤fairLaw.wordMass w * G.capital G.start w := (laplaceMass_pos hk hM w).le
  calc
    _ = (fairLaw.wordMass w * G.capital G.start w) * (1/((M : ℝ)+(2 : ℝ)^k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H wpos
    _ = _ := by dsimp only [q]; ring
private def spellBlocks {k : ℕ} (blocks : List (Block k)) : Word := blocks.flatMap spelling
private def groupProduct {k : ℕ} (seen : List (Block k)) : List (Block k) → ℚ
  | [] => 1
  | b::bs => (smoothed seen b / ((seen.length : ℚ)+(2:ℚ)^k)) * groupProduct (b::seen) bs
private theorem laplaceProduct_append {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (u v : Word) :
    laplaceProduct hk hM q (u++v)=laplaceProduct hk hM q u * laplaceProduct hk hM ((laplaceGambler hk hM).run q u) v := by
  induction u generalizing q with
  | nil => simp [laplaceProduct,WeightedGambler.run,Selector.run]
  | cons b u ih =>
    simp [laplaceProduct,WeightedGambler.run,WeightedGambler.machine,Selector.run,laplaceGambler,ih,mul_assoc]
private theorem laplaceProduct_group {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (empty : q.2.val=[]) (blocks : List (Block k))
    (capacity : q.1.val.length+blocks.length≤M) :
    laplaceProduct hk hM q (spellBlocks blocks)=groupProduct q.1.val blocks := by
  induction blocks generalizing q with
  | nil => rfl
  | cons b bs ih =>
    have L : (q.2.val++spelling b).length=k := by simp [empty,spelling]
    have P : 0<(spelling b).length := by simpa [spelling] using hk
    have F := laplaceRun_complete hk hM q (spelling b) L P
    have E : encodeBlock k (q.2.val++spelling b)=b := by
      apply spelling_injective k
      rw [spelling_encodeBlock L,empty,List.nil_append]
    rw [E] at F
    have U : spellBlocks (b::bs)=spelling b++spellBlocks bs := rfl
    rw [U,laplaceProduct_append hk hM,laplaceProduct_full hk hM q b empty,F]
    cases bs with
    | nil => simp [spellBlocks,laplaceProduct,groupProduct]
    | cons c bs =>
      have lt : (b::q.1.val).length<M := by
        simp only [List.length_cons] at capacity ⊢
        omega
      have D : completeBlock hk hM q.1 b=(⟨b::q.1.val,lt⟩,⟨[],hk⟩) := by
        unfold completeBlock
        exact dite_eq_left lt
      rw [D,ih _ rfl (by simp only [List.length_cons] at capacity ⊢; omega)]
      rfl
private theorem laplaceRun_fullGroup {k M : ℕ} (hk : 0<k) (hM : 0<M) (q : LaplaceState k M) (empty : q.2.val=[]) (blocks : List (Block k))
    (capacity : q.1.val.length+blocks.length=M) :
    (laplaceGambler hk hM).run q (spellBlocks blocks)=laplaceInitial hk hM := by
  induction blocks generalizing q with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at capacity
    exact (q.1.property.ne capacity).elim
  | cons b bs ih =>
    have L : (q.2.val++spelling b).length=k := by simp [empty,spelling]
    have P : 0<(spelling b).length := by simpa [spelling] using hk
    have F := laplaceRun_complete hk hM q (spelling b) L P
    have E : encodeBlock k (q.2.val++spelling b)=b := by
      apply spelling_injective k
      rw [spelling_encodeBlock L,empty,List.nil_append]
    rw [E] at F
    have U : spellBlocks (b::bs)=spelling b++spellBlocks bs := rfl
    rw [U,WeightedGambler.run,Selector.run_append]
    change (laplaceGambler hk hM).run ((laplaceGambler hk hM).run q (spelling b))
      (spellBlocks bs)=laplaceInitial hk hM
    rw [F]
    cases bs with
    | nil =>
      have H : ¬(b::q.1.val).length<M := by
        simp only [List.length_cons,List.length_nil] at capacity ⊢
        omega
      change completeBlock hk hM q.1 b=laplaceInitial hk hM
      unfold completeBlock
      exact dite_eq_right H
    | cons c bs =>
      have H : (b::q.1.val).length<M := by
        simp only [List.length_cons] at capacity ⊢
        omega
      have Q : completeBlock hk hM q.1 b=(⟨b::q.1.val,H⟩,⟨[],hk⟩) := by
        unfold completeBlock
        exact dite_eq_left H
      rw [Q]
      exact ih _ rfl (by simp only [List.length_cons] at capacity ⊢; omega)
private theorem exact_block_spelling (k n : ℕ) (w : Word) (W : w.length=n*k) : ∃ bs : List (Block k), w=spellBlocks bs ∧ bs.length=n := by
  induction n generalizing w with
  | zero =>
    have E : w=[] := List.length_eq_zero_iff.mp (by simpa using W)
    exact ⟨[],E,rfl⟩
  | succ n ih =>
    let u := w.take k
    let v := w.drop k
    have E : u.length=k := by
      simp only [u,List.length_take,W,Nat.succ_mul]
      exact Nat.min_eq_left (by omega)
    have F : v.length=n*k := by simp [v,List.length_drop,W,Nat.succ_mul]
    obtain ⟨bs,V,H⟩ := ih v F
    have U : u=spelling (encodeBlock k u) := (spelling_encodeBlock E).symm
    refine ⟨encodeBlock k u::bs,?_,by simp [H]⟩
    change w=spelling (encodeBlock k u)++spellBlocks bs
    rw [←U,←V]
    exact (List.take_append_drop k w).symm
private theorem spelling_at {k : ℕ} (bs : List (Block k)) (i : ℕ) (I : i<bs.length) (j : Fin k) : (spellBlocks bs)[i*k+j.val]?=some ((bs[i]'I) j) := by
  induction bs generalizing i with
  | nil => simp at I
  | cons b bs ih =>
    change (spelling b++spellBlocks bs)[i*k+j.val]?=some (((b::bs)[i]'I) j)
    cases i with
    | zero =>
      simp [spelling,List.getElem?_append_left,j.isLt]
    | succ i =>
      have X : (spelling b).length=k := by simp [spelling]
      rw [List.getElem?_append_right (by rw [X,Nat.succ_mul]; omega),X]
      have Y : (i+1)*k+j.val-k=i*k+j.val := by rw [Nat.succ_mul]; omega
      rw [Y]
      exact ih i (by simp at I; omega)
private theorem count_as_indices {A : Type} [DecidableEq A] (bs : List A) (a : A) :
    bs.count a = ∑ i ∈ Finset.range bs.length, if bs[i]?=some a then 1 else 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    change (b::bs).count a = (∑ i ∈ Finset.range bs.length, if bs[i]?=some a then 1 else 0) + (if some b=some a then 1 else 0)
    rw [←ih]
    by_cases h : b=a
    · subst b
      simp [List.count_cons_self]
    · simp [List.count_cons_of_ne h,h]
private theorem block_count_spelling {k : ℕ} (bs : List (Block k)) (b : Block k) : bs.count b = stepBlockCount (fun i => ((spellBlocks bs)[i]?).getD 0)
      (spelling b) k 0 bs.length := by
  rw [count_as_indices,stepBlockCount]
  apply Finset.sum_congr rfl
  intro i hi
  have I := Finset.mem_range.mp hi
  have E : prefixList (fun j => ((spellBlocks bs)[(0+i*k)+j]?).getD 0) (spelling b).length = spelling (bs[i]'I) := by
    unfold prefixList spelling
    simp only [List.length_ofFn]
    apply congrArg List.ofFn
    funext j
    simp only [Nat.zero_add,Fin.val_cast,spelling_at bs i I j,Option.getD_some]
  unfold blockIndicator
  rw [E,List.getElem?_eq_getElem I]
  by_cases h : bs[i]=b
  · simp [h]
  · have H : spelling bs[i]≠spelling b := fun e => h (spelling_injective k e)
    simp [h,H]
universe u
private def consecutive_groups {A : Type u} (M : Nat) (hM : 0 < M) (xs : List A) : List (List A) :=
  if _ : 0 < xs.length then
    xs.take M :: consecutive_groups M hM (xs.drop M)
  else []
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  omega
private theorem consecutive_group_shape {A : Type u} (M : Nat) (hM : 0 < M) (xs : List A) : (consecutive_groups M hM xs).flatten = xs ∧
    (∀ ys ∈ consecutive_groups M hM xs, 0 < ys.length ∧ ys.length ≤ M) ∧ (consecutive_groups M hM xs).length = (xs.length + M - 1) / M := by
  rw [consecutive_groups]
  split
  next h =>
    obtain ⟨flat,valid,card⟩ := consecutive_group_shape M hM (xs.drop M)
    refine ⟨by simp [flat, List.take_append_drop], ?_, ?_⟩
    · intro ys hy
      rcases List.mem_cons.mp hy with E | hy
      · subst ys
        rw [List.length_take]
        omega
      · exact valid ys hy
    · simp only [List.length_cons, card, List.length_drop]
      have ht : M ≤ xs.length + M - 1 := by omega
      rw [Nat.div_eq_sub_div hM ht]
      by_cases hh : M ≤ xs.length
      · have E : xs.length + M - 1 - M = (xs.length - M) + M - 1 := by omega
        rw [E]
      · rw [Nat.div_eq_of_lt (by omega : xs.length + M - 1 - M < M), Nat.div_eq_of_lt (by omega : xs.length - M + M - 1 < M)]
  next h =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp only [List.flatten_nil, List.not_mem_nil, false_implies, implies_true, List.length_nil, Nat.zero_add, true_and]
    rw [Nat.div_eq_of_lt (by omega)]
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  omega
private theorem group_normalizer_le (m M q : ℕ) (hm : m ≤ M) (hq : 0 < q) : ((m + q - 1).choose (q - 1) : ℝ) ≤ ((M : ℝ) + q) ^ q := by
  have h : (m + q - 1).choose (q - 1) ≤ (M + q) ^ q := (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega : m + q - 1 ≤ M + q) _).trans (Nat.pow_le_pow_right (by omega : 0 < M + q) (Nat.sub_le _ _)))
  exact_mod_cast h
private theorem factorial_counts_cons {A : Type*} [Fintype A] [DecidableEq A] (w : List A) (b : A) : (∏ a, (((b :: w).count a).factorial : ℝ)) =
      ((w.count b : ℝ) + 1) * ∏ a, ((w.count a).factorial : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), ← Finset.mul_prod_erase Finset.univ (fun a => ((w.count a).factorial : ℝ))
        (Finset.mem_univ b), List.count_cons_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  congr 1
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro a ha
  rw [List.count_cons_of_ne (Finset.ne_of_mem_erase ha).symm]
private theorem factorial_probability_cons {A : Type*} [Fintype A] [DecidableEq A] (w : List A) (b : A) (q : ℕ) :
    ((∏ a, ((w.count a).factorial : ℝ)) / ∏ j ∈ Finset.range w.length, (j + q : ℝ)) * (((w.count b : ℝ) + 1) / (w.length + q : ℝ)) =
    (∏ a, (((b :: w).count a).factorial : ℝ)) /
      ∏ j ∈ Finset.range (b :: w).length, (j + q : ℝ) := by
  rw [factorial_counts_cons, List.length_cons, Finset.prod_range_succ, div_mul_div_comm]
  rw [mul_comm (∏ a, ((w.count a).factorial : ℝ))]
private theorem factorial_group_probability {A : Type*} [Fintype A] (c : A → ℕ) (m q : ℕ) (hc : ∑ a, c a = m) (hq : 0 < q) :
    (∏ a, ((c a).factorial : ℝ)) / (∏ j ∈ Finset.range m, (j + q : ℕ)) = ((Nat.multinomial Finset.univ c : ℝ) * ((m + q - 1).choose (q - 1) : ℝ))⁻¹ := by
  have hden : (∏ j ∈ Finset.range m, (j + q : ℕ)) = m.factorial * (m + q - 1).choose (q - 1) := by
    rw [show (∏ j ∈ Finset.range m, (j + q : ℕ)) = (∏ j ∈ Finset.range m, (q + j : ℕ)) by simp [Nat.add_comm], ← Nat.ascFactorial_eq_prod_range,
      Nat.ascFactorial_eq_factorial_mul_choose', Nat.add_comm q m, Nat.choose_symm_of_eq_add (a := m) (b := q-1) (by omega)]
  have hprod : (∏ a, (c a).factorial) * Nat.multinomial Finset.univ c = m.factorial := by
    rw [Nat.multinomial_spec, hc]
  have ha : 0 < (∏ a, ((c a).factorial : ℝ)) := Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprodR : (∏ a, ((c a).factorial : ℝ)) * (Nat.multinomial Finset.univ c : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast hprod
  rw [hden, Nat.cast_mul, ← hprodR, mul_assoc]
  simpa only [mul_one] using (mul_div_mul_left 1 _ ha.ne').trans (one_div _)
private theorem multinomial_likelihood {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (c : A → ℕ) :
    (Nat.multinomial Finset.univ c : ℝ) * (∏ a, p a ^ c a) ≤ 1 := by
  let m := ∑ a, c a
  have haveMem : c ∈ Finset.piAntidiag Finset.univ m := by
    rw [Finset.mem_piAntidiag]
    exact ⟨rfl, fun a _ => Finset.mem_univ a⟩
  calc
    _ ≤ ∑ j ∈ Finset.piAntidiag Finset.univ m,
        (Nat.multinomial Finset.univ j : ℝ) * ∏ a, p a ^ j a := by
      apply Finset.single_le_sum _ haveMem
      intro j _
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a _ => pow_nonneg (hp a) _)
    _ = (∑ a, p a) ^ m := (Finset.sum_pow_eq_sum_piAntidiag _ _ _).symm
    _ = 1 := by rw [hs, one_pow]
private theorem multinomial_log_cost {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (c : A → ℕ)
    (support : ∀ a, c a ≠ 0 → 0 < p a) :
    Real.log (Nat.multinomial Finset.univ c : ℝ) ≤ -(∑ a, (c a : ℝ) * Real.log (p a)) := by
  have hm : 0 < (Nat.multinomial Finset.univ c : ℝ) := Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hpow (a : A) : 0 < p a ^ c a := by
    by_cases h : c a = 0
    · simp [h]
    · exact pow_pos (support a h) _
  have h := Real.log_le_log (mul_pos hm (Finset.prod_pos fun a _ => hpow a))
    (multinomial_likelihood p hp hs c)
  rw [Real.log_mul hm.ne' (Finset.prod_pos fun a _ => hpow a).ne', Real.log_one, Real.log_prod (fun a _ => (hpow a).ne')] at h
  simp only [Real.log_pow] at h
  exact le_neg_iff_add_nonpos_left.mpr (by simpa only [add_comm] using h)
private theorem log_cost_of_group_product {A G : Type*} [Fintype A] [Fintype G] [DecidableEq A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (c : G → A → ℕ) (N q : ℕ) (B : ℝ)
    (support : ∀ g a, c g a ≠ 0 → 0 < p a)
    (counts : ∀ a, ∑ g, (c g a : ℝ) = N * p a)
    (norm : G → ℝ) (hn : ∀ g, 0 < norm g) (hnB : ∀ g, norm g ≤ B ^ q)
    (μ : ℝ) (hm : μ = ∏ g, ((Nat.multinomial Finset.univ (c g) : ℝ) * norm g)⁻¹) :
    0 < μ ∧ Real.log (1 / μ) / Real.log 2 ≤ N * (-(∑ a, p a * Real.log (p a)) / Real.log 2) + (Fintype.card G : ℝ) * q * (Real.log B / Real.log 2) := by
  let d (g : G) : ℝ := (Nat.multinomial Finset.univ (c g) : ℝ) * norm g
  have hd (g : G) : 0 < d g := mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _)) (hn g)
  have hμ : 0 < μ := by
    rw [hm]
    exact Finset.prod_pos (fun g _ => inv_pos.mpr (hd g))
  refine ⟨hμ, ?_⟩
  have hgroup (g : G) : Real.log (d g) ≤ -(∑ a, (c g a : ℝ) * Real.log (p a)) + q * Real.log B := by
    have hnlog := Real.log_le_log (hn g) (hnB g)
    rw [Real.log_pow] at hnlog
    rw [show d g = _ from rfl, Real.log_mul (Nat.cast_pos.mpr (Nat.multinomial_pos _ _) : 0 < (Nat.multinomial Finset.univ (c g) : ℝ)).ne' (hn g).ne']
    exact add_le_add (multinomial_log_cost p hp hs (c g) (support g)) hnlog
  have H := Finset.sum_le_sum (fun g (_ : g ∈ Finset.univ) => hgroup g)
  have hlog : Real.log (1 / μ) = ∑ g, Real.log (d g) := by
    rw [one_div, Real.log_inv, hm]
    change -Real.log (∏ g, (d g)⁻¹) = _
    rw [Real.log_prod (fun g _ => (inv_pos.mpr (hd g)).ne')]
    simp [Real.log_inv, Finset.sum_neg_distrib]
  have hcount : (∑ g, ∑ a, (c g a : ℝ) * Real.log (p a)) = N * ∑ a, p a * Real.log (p a) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, counts, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hcount] at H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  rw [hlog]
  calc
    _ ≤ (-(N * ∑ a, p a * Real.log (p a)) + (Fintype.card G : ℝ) * (q * Real.log B)) / Real.log 2 :=
      div_le_div_of_nonneg_right H (Real.log_nonneg (by norm_num))
    _ = _ := by ring
private theorem aligned_cost_of_group_product (w : Word) (k N : ℕ) (G : Type*) [Fintype G] {q : ℕ} {B : ℝ} (c : G → Fin (Fintype.card (Fin k → Bit)) → ℕ)
    (counts : ∀ a, ∑ g, c g a = stepBlockCount (fun i => (w[i]?).getD 0) (List.ofFn (blockWordEquiv 2 k a)) k 0 ((N-1)+1))
    (hnN : 0 < N) (norm : G → ℝ) (hn : ∀ g, 0 < norm g)
    (hnB : ∀ g, norm g ≤ B ^ q) (μ : ℝ)
    (hm : μ = ∏ g, ((Nat.multinomial Finset.univ (c g) : ℝ) * norm g)⁻¹) :
    0 < μ ∧ logBits (1 / μ) ≤ N * alignedEntropy w k N + (Fintype.card G : ℝ) * q * logBits B := by
  let law := empiricalBlockLaw (fun i => (w[i]?).getD 0) k (N-1)
  have hNIndex : (N-1)+1=N := Nat.sub_add_cancel hnN
  have hcounts (a) : ∑ g, (c g a : ℝ) = N * law.prob a := by
    rw [← Nat.cast_sum, counts, show law.prob a = (stepBlockCount (fun i => (w[i]?).getD 0) (List.ofFn (blockWordEquiv 2 k a)) k 0 ((N-1)+1) : ℕ) /
          ((N-1 : ℕ) + 1 : ℝ) by rfl]
    have hcast : ((N-1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast hNIndex
    rw [hcast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hnN.ne')]
  have hsupport (g a) (h : c g a ≠ 0) : 0 < law.prob a := by
    have hterm : (0 : ℝ) < c g a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hsum : 0 < ∑ i, (c i a : ℝ) :=
      lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun i => (c i a : ℝ)) (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ g))
    rw [hcounts] at hsum
    exact pos_of_mul_pos_right hsum (Nat.cast_nonneg _)
  exact log_cost_of_group_product law.prob law.nonneg law.sum_eq_one c N q B
    hsupport hcounts norm hn hnB μ hm
private theorem aligned_cost_of_factorials (w : Word) (k M N : ℕ) (hnN : 0 < N) (G : Type*) [Fintype G] (groupCard : Fintype.card G = (N+M-1)/M)
    (c : G → Fin (Fintype.card (Fin k → Bit)) → ℕ) (m : G → ℕ)
    (hm : ∀ g, (∑ a, c g a) = m g) (hmM : ∀ g, m g ≤ M)
    (counts : ∀ a, ∑ g, c g a = stepBlockCount (fun i => (w[i]?).getD 0) (List.ofFn (blockWordEquiv 2 k a)) k 0 ((N-1)+1))
    (μ : ℝ)
    (mass : μ = ∏ g, (∏ a, ((c g a).factorial : ℝ)) / (∏ j ∈ Finset.range (m g), (j + 2^k : ℕ))) :
    0 < μ ∧ logBits (1 / μ) ≤ N * alignedEntropy w k N + (((N + M - 1) / M : ℕ) : ℝ) * (2 : ℝ)^k * logBits (M + (2 : ℝ)^k) := by
  let q : ℕ := 2^k
  have hq : 0 < q := Nat.pow_pos (by decide)
  let norm (g : G) : ℝ := ((m g + q - 1).choose (q - 1) : ℝ)
  have hn (g : G) : 0 < norm g := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnB (g : G) : norm g ≤ ((M : ℝ) + q)^q := group_normalizer_le _ _ _ (hmM g) hq
  have mulMass : μ = ∏ g, ((Nat.multinomial Finset.univ (c g) : ℝ) * norm g)⁻¹ := by
    rw [mass]
    apply Finset.prod_congr rfl
    intro g _
    exact factorial_group_probability (c g) (m g) q (hm g) hq
  simpa only [groupCard, q, Nat.cast_pow, Nat.cast_ofNat] using aligned_cost_of_group_product w k N G c counts hnN norm hn hnB μ mulMass
private theorem group_count_flatten {A : Type*} [DecidableEq A] (g : List (List A)) (a : A) : g.flatten.count a = ∑ i : Fin g.length, (g[i]).count a := by
  induction g with
  | nil => simp
  | cons w g ih =>
    simpa [List.flatten_cons, List.count_append, Fin.sum_univ_succ] using congrArg (fun n => w.count a + n) ih
private def factorialProduct {k : ℕ} (seen : List (Block k)) : ℝ := (∏ b : Block k, ((seen.count b).factorial : ℝ)) /
    ∏ j ∈ Finset.range seen.length, (j + ((2^k : ℕ) : ℝ))
private theorem groupProduct_factorials {k : ℕ} (seen next : List (Block k)) : factorialProduct seen * (groupProduct seen next : ℝ) =
      factorialProduct (next.reverse++seen) := by
  induction next generalizing seen with
  | nil => simp [groupProduct]
  | cons b bs ih =>
    have R : ((smoothed seen b / ((seen.length : ℚ)+(2:ℚ)^k) : ℚ) : ℝ) = ((seen.count b : ℝ)+1) / ((seen.length : ℝ)+((2^k : ℕ) : ℝ)) := by
      have P : (((2 : ℚ)^k : ℚ) : ℝ)=((2^k : ℕ) : ℝ) := by
        calc
          _ = (((2 : ℚ):ℝ)^k) := map_pow (Rat.castHom ℝ) _ _
          _ = _ := by norm_cast
      simp only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,smoothed,P]
    simp only [groupProduct,Rat.cast_mul,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [←mul_assoc,R]
    have factor := factorial_probability_cons seen b (2^k)
    change factorialProduct seen * (((seen.count b : ℝ)+1) / ((seen.length : ℝ)+((2^k : ℕ) : ℝ))) = factorialProduct (b::seen) at factor
    rw [factor,ih]
private theorem groupProduct_multiset {k : ℕ} (bs : List (Block k)) : (groupProduct [] bs : ℝ) = (∏ b : Block k, ((bs.count b).factorial : ℝ)) /
        (∏ j ∈ Finset.range bs.length, (j + 2^k : ℕ)) := by
  have E := groupProduct_factorials [] bs
  simpa [factorialProduct,Nat.cast_prod,Nat.cast_add] using E
private theorem laplaceProduct_consecutive {k M : ℕ} (hk : 0<k) (hM : 0<M) (bs : List (Block k)) :
    laplaceProduct hk hM (laplaceInitial hk hM) (spellBlocks bs) = ((consecutive_groups M hM bs).map (groupProduct [])).prod := by
  rw [consecutive_groups]
  split
  next h =>
    have L : (bs.take M).length ≤ M := by simp
    have W : spellBlocks bs = spellBlocks (bs.take M) ++ spellBlocks (bs.drop M) := by
      simp [spellBlocks, ← List.flatMap_append, List.take_append_drop]
    rw [W, laplaceProduct_append, laplaceProduct_group hk hM _ rfl _ (by simp [laplaceInitial]), List.map_cons, List.prod_cons]
    by_cases full : M ≤ bs.length
    · have E : (bs.take M).length=M := by simp [Nat.min_eq_left full]
      rw [laplaceRun_fullGroup hk hM _ rfl _ (by simpa [laplaceInitial] using E)]
      exact congrArg (groupProduct [] (bs.take M) * ·) (laplaceProduct_consecutive hk hM _)
    · have E : bs.drop M=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_drop]
        omega
      have H : consecutive_groups M hM ([] : List (Block k)) = [] := by rw [consecutive_groups]; simp
      simp [E,H,spellBlocks,laplaceProduct,laplaceInitial]
  next h =>
    have E : bs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [E,spellBlocks,laplaceProduct]
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega
/-- The Laplace predictor resets after a complete superblock. Its cylinder
mass therefore factors there, with the same bound on aligned log loss. -/
theorem laplaceSuperblock_factors (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    ∃ μ ∈ fsMasses,
      (∀ u v : Word, u.length = M * k → μ (u ++ v) = μ u * μ v) ∧
      LaplaceAlignedEstimate k M μ := by
  let G := laplaceGambler hk hM
  let μ := finiteMass G
  refine ⟨μ, laplaceMass_mem hk hM, ?_, ?_⟩
  · intro u v hu
    obtain ⟨bs, hbs, hn⟩ := exact_block_spelling k M u hu
    have hreset : G.run G.start u = G.start := by
      rw [hbs]
      exact laplaceRun_fullGroup hk hM _ rfl bs (by simpa only [G, laplaceGambler, laplaceInitial, List.length_nil, Nat.zero_add] using hn)
    dsimp only [μ, finiteMass]
    rw [LetterDistribution.wordMass_append, WeightedGambler.capital_append, hreset]
    ring
  intro N w hN hw
  obtain ⟨bs,W,L⟩ := exact_block_spelling k N w hw
  let groups := consecutive_groups M hM bs
  obtain ⟨flat,caps,card⟩ := consecutive_group_shape M hM bs
  let e := blockWordEquiv 2 k
  let c (g : Fin groups.length) (a : Fin (Fintype.card (Fin k → Bit))) := (groups[g]).count (e a)
  let m (g : Fin groups.length) := (groups[g]).length
  have counts (a : Fin (Fintype.card (Fin k → Bit))) :
      (∑ g,c g a) = stepBlockCount (fun i => (w[i]?).getD 0)
        (List.ofFn (blockWordEquiv 2 k a)) k 0 ((N-1)+1) := by
    rw [← group_count_flatten groups (e a),show groups.flatten=bs from flat, Nat.sub_add_cancel hN, W, ← L]
    exact block_count_spelling bs (e a)
  have totals (g : Fin groups.length) : ∑ a,c g a=m g := by
    exact (e.sum_comp (fun b => (groups[g]).count b)).trans (count_sum _)
  have bound (g : Fin groups.length) : m g≤M := (caps _ (List.getElem_mem g.isLt)).2
  have mass : μ w = ∏ g, (∏ a, ((c g a).factorial : ℝ)) / (∏ j ∈ Finset.range (m g), (j + 2^k : ℕ)) := by
    rw [W,show μ (spellBlocks bs)= (laplaceProduct hk hM (laplaceInitial hk hM) (spellBlocks bs) : ℝ) from
        (laplaceProduct_cast hk hM _ _).symm, laplaceProduct_consecutive, Rat.cast_list_prod]
    simp only [List.map_map, Function.comp_def]
    rw [← List.ofFn_getElem_eq_map,List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro g hg
    rw [groupProduct_multiset]
    exact congrArg (· / (↑(∏ j ∈ Finset.range (m g), (j + 2^k : ℕ)) : ℝ))
      (e.prod_comp (fun b => (((groups[g]).count b).factorial : ℝ))).symm
  have H := aligned_cost_of_factorials w k M N hN (Fin groups.length)
    (by simpa [groups,L] using card) c m totals bound counts (μ w) mass
  exact ⟨H.1,H.2,fun v hv => laplaceMass_incomplete hk hM N w hw v hv⟩
/-- The rational Laplace predictor controls the last fragment as well as all complete blocks. -/
theorem laplaceSuperblock : laplaceSuperblockStatement := by
  intro k M hk hM
  obtain ⟨μ, hμ, _, h⟩ := laplaceSuperblock_factors k M hk hM
  exact ⟨μ, hμ, h⟩

end
end Agafonov.Algthermo.Storage
