module
public import Agafonov.Holzer.AdviceLayerReplayCorrect
public import Agafonov.Holzer.UniformStatement
public import Agafonov.Holzer.ComplexityTheorems
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# The lower inclusion with polynomial advice

Holzer (2002), Theorem 26 (Petersen, 1998, Theorem 1).
The five-head scanner is a single explicit proposition-valued premise.
All coding, padding and width normalization are separate from it.
-/

namespace Agafonov.Holzer

noncomputable section

/-- The all-word square-scan contract, including common finite
duration and the exact blocked-final acceptance convention
(Holzer, Theorem 26). -/
def HolzerSquareScanStatement (h : ℕ) : Prop :=
  ∃ q : ℕ, ∃ M : HolzerMachine Bool 5 q,
    HolzerDeterministic M.instruction ∧
    HolzerU (HolzerUniformExecution M) ∧
    ∀ N : ℕ, ∀ z : List Bool, z.length = N →
      (HolzerUniformAccepts M z ↔
        ∃ m : ℕ, 2 ≤ m ∧ N = m*m ∧ adviceReplay h m z = true)

/-- A synchronized deterministic scanner belongs to either of the
two trajectory classes in Theorem 26. -/
theorem holzerSquareScan_language_class {q : ℕ} (M : HolzerMachine Bool 5 q)
    (hdet : HolzerDeterministic M.instruction)
    (hU : HolzerU (HolzerUniformExecution M))
    (mode : HolzerTrajectory) (hmode : mode = .synchronized ∨ mode = .full) :
    HolzerUniformLanguage M ∈ HolzerUniformDiClass Bool 5 true false mode := by
  change Finite Bool ∧ Nonempty Bool ∧ 0 < (5 : ℕ) ∧
    ∃ r : ℕ, ∃ D : HolzerMachine Bool 5 r,
      (true = true → HolzerDeterministic D.instruction) ∧
      (false = true → HolzerOneWay D.instruction) ∧
      HolzerUniformDI mode D ∧ HolzerUniformLanguage D = HolzerUniformLanguage M
  refine ⟨inferInstance,⟨false⟩,by decide,q,M,
    (fun _ => hdet),(fun h => by cases h),?_,rfl⟩
  rcases hmode with h | h
  · subst mode
    exact hU
  · subst mode
    exact HolzerU_implies_F hU

/-- The same witness works in the synchronized and full conventions
(Holzer, Theorem 26). -/
theorem holzerSquareScan_machine_classes {h : ℕ} (hs : HolzerSquareScanStatement h) :
    ∃ q : ℕ, ∃ M : HolzerMachine Bool 5 q,
      HolzerDeterministic M.instruction ∧
      HolzerUniformLanguage M ∈ HolzerUniformDiClass Bool 5 true false .synchronized ∧
      HolzerUniformLanguage M ∈ HolzerUniformDiClass Bool 5 true false .full := by
  obtain ⟨q,M,hd,hU,_⟩ := hs
  exact ⟨q,M,hd,holzerSquareScan_language_class M hd hU .synchronized (Or.inl rfl),
    holzerSquareScan_language_class M hd hU .full (Or.inr rfl)⟩

/-- The root of the padded square length (Holzer, Theorem 26). -/
def adviceSquareSide (h n d : ℕ) : ℕ := h*(n+d+3)

/-- The square root accommodates the raw input and the encoded rows.
The block length divides it (Holzer, Theorem 26). -/
theorem adviceSquare_parameters (h n d : ℕ) (hh : 0 < h) :
    n ≤ adviceSquareSide h n d ∧
    2 ≤ adviceSquareSide h n d ∧
    h ∣ adviceSquareSide h n d ∧
    d+3 ≤ adviceSquareSide h n d / h := by
  have hmul : n+d+3 ≤ adviceSquareSide h n d := by
    unfold adviceSquareSide
    calc
      n+d+3 = (n+d+3)*1 := (Nat.mul_one _).symm
      _ ≤ (n+d+3)*h := Nat.mul_le_mul_left _ (by omega)
      _ = h*(n+d+3) := Nat.mul_comm _ _
  refine ⟨by omega,by omega,⟨n+d+3,rfl⟩,?_⟩
  unfold adviceSquareSide
  rw [Nat.mul_div_cancel_left _ hh]
  omega

/-- The code fits before the entire final m-symbol data row, not
just before the raw n-symbol input (Holzer, Theorem 26). -/
theorem adviceCodeFitsSquare (h n d : ℕ) (hh : 0 < h) :
    (d+2)*adviceSquareSide h n d*h + adviceSquareSide h n d ≤
      adviceSquareSide h n d * adviceSquareSide h n d := by
  have hgap : h*(d+2)+1 ≤ adviceSquareSide h n d := by
    unfold adviceSquareSide
    have hp : 1 ≤ h*(n+1) := Nat.mul_pos hh (Nat.succ_pos n)
    calc
      h*(d+2)+1 ≤ h*(d+2)+h*(n+1) := Nat.add_le_add le_rfl hp
      _ = h*(n+d+3) := by ring
  calc
    _ = adviceSquareSide h n d * (h*(d+2)+1) := by ring
    _ ≤ adviceSquareSide h n d * adviceSquareSide h n d :=
      Nat.mul_le_mul_left _ hgap

/-- Root parameter for one encoded program of fixed width
(Holzer, Theorem 26). -/
def adviceLayerSquareSide {n : ℕ} (C : ℕ) (B : HolzerLayeredProgram n) : ℕ :=
  adviceSquareSide (adviceLayerBlockLength C) n B.depth

/-- The explicit zero padding before the final data row
(Holzer, Theorem 26). -/
def adviceSquarePad {n C : ℕ} (B : HolzerLayeredProgram n) (hw : B.width ≤ C) :
    List Bool :=
  let m := adviceLayerSquareSide C B
  List.replicate (m*m-(adviceLayerCodeRows B hw m).length-m) false

/-- The advice prefix is the binary code followed by precisely
the zeros necessary to leave n unmodified input bits (Theorem 26). -/
def adviceSquarePrefix {n C : ℕ} (B : HolzerLayeredProgram n) (hw : B.width ≤ C) :
    List Bool :=
  let m := adviceLayerSquareSide C B
  let c := adviceLayerCodeRows B hw m
  c ++ List.replicate (m*m-c.length-n) false

/-- No underflow: the encoded rows end before the final data row
(Holzer, Theorem 26). -/
theorem adviceSquareCode_bound {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) :
    (adviceLayerCodeRows B hw (adviceLayerSquareSide C B)).length +
        adviceLayerSquareSide C B ≤
      adviceLayerSquareSide C B * adviceLayerSquareSide C B := by
  rw [adviceLayerCodeRows_length]
  exact adviceCodeFitsSquare (adviceLayerBlockLength C) n B.depth
    (adviceLayerBlockLength_pos C)

/-- Exact padded length, including the raw input length (Theorem 26). -/
theorem adviceSquarePrefix_length {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) :
    (adviceSquarePrefix B hw).length + n =
      adviceLayerSquareSide C B * adviceLayerSquareSide C B := by
  let m := adviceLayerSquareSide C B
  let c := adviceLayerCodeRows B hw m
  have hfit : c.length+m ≤ m*m := adviceSquareCode_bound B hw
  have hn : n ≤ m := (adviceSquare_parameters (adviceLayerBlockLength C) n B.depth
    (adviceLayerBlockLength_pos C)).1
  change (c ++ List.replicate (m*m-c.length-n) false).length+n=m*m
  simp only [List.length_append, List.length_replicate]
  omega

private theorem replay_replicate_append (a b : ℕ) :
    List.replicate (a+b) false = List.replicate a false ++ List.replicate b false := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

/-- The final data row is exactly the left-padded raw word,
and its padding is disjoint from the encoded commands (Theorem 26). -/
theorem adviceSquarePrefix_split {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) :
    adviceSquarePrefix B hw =
      (adviceLayerCodeRows B hw (adviceLayerSquareSide C B) ++ adviceSquarePad B hw) ++
        List.replicate (adviceLayerSquareSide C B-n) false := by
  let m := adviceLayerSquareSide C B
  let c := adviceLayerCodeRows B hw m
  have hfit : c.length+m ≤ m*m := adviceSquareCode_bound B hw
  have hn : n ≤ m := (adviceSquare_parameters (adviceLayerBlockLength C) n B.depth
    (adviceLayerBlockLength_pos C)).1
  have he : m*m-c.length-n = (m*m-c.length-m)+(m-n) := by omega
  change c ++ List.replicate (m*m-c.length-n) false =
    (c ++ List.replicate (m*m-c.length-m) false) ++ List.replicate (m-n) false
  rw [he,replay_replicate_append,List.append_assoc]

/-- Polynomial depth gives polynomial square-root size
(Holzer, Theorem 26). -/
theorem adviceSquareSide_bound (h n d D e : ℕ) (hd : d ≤ D*(n+1)^e) :
    adviceSquareSide h n d ≤ h*(D+3)*(n+1)^(e+1) := by
  have hbase : 0 < n+1 := Nat.succ_pos n
  have hp : (n+1)^e ≤ (n+1)^(e+1) :=
    Nat.pow_le_pow_right hbase (Nat.le_succ e)
  have hn : n+1 ≤ (n+1)^(e+1) := by
    calc
      n+1 = (n+1)^1 := (pow_one _).symm
      _ ≤ (n+1)^(e+1) := Nat.pow_le_pow_right hbase (by omega)
  have hd' : d ≤ D*(n+1)^(e+1) := hd.trans (Nat.mul_le_mul_left D hp)
  have hsum : n+d+3 ≤ D*(n+1)^(e+1)+3*(n+1)^(e+1) := by
    have hp' : 1 ≤ (n+1)^(e+1) := by omega
    omega
  unfold adviceSquareSide
  calc
    _ ≤ h*(D*(n+1)^(e+1)+3*(n+1)^(e+1)) := Nat.mul_le_mul_left h hsum
    _ = _ := by ring

/-- A single polynomial bounds advice lengths for the entire fixed
width, polynomial depth family (Holzer, Theorem 26). -/
theorem adviceSquarePrefix_polynomial {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (D e : ℕ) (hd : B.depth ≤ D*(n+1)^e) :
    (adviceSquarePrefix B hw).length ≤
      (adviceLayerBlockLength C*(D+3))^2*(n+1)^((e+1)*2) := by
  let m := adviceLayerSquareSide C B
  let K := adviceLayerBlockLength C*(D+3)
  have hlen : (adviceSquarePrefix B hw).length+n=m*m :=
    adviceSquarePrefix_length B hw
  have hs : m ≤ K*(n+1)^(e+1) :=
    adviceSquareSide_bound (adviceLayerBlockLength C) n B.depth D e hd
  change (adviceSquarePrefix B hw).length ≤ K^2*(n+1)^((e+1)*2)
  calc
    _ ≤ m*m := by omega
    _ ≤ (K*(n+1)^(e+1))*(K*(n+1)^(e+1)) := Nat.mul_le_mul hs hs
    _ = (K*(n+1)^(e+1))^2 := (pow_two _).symm
    _ = _ := by rw [mul_pow,← pow_mul]

private theorem replay_square_unique {m r : ℕ} (he : m*m=r*r) : m=r := by
  by_contra hne
  by_cases hlt : m<r
  · have hmr : m*m<r*r := by
      calc
        m*m ≤ m*r := Nat.mul_le_mul_left _ hlt.le
        _ < r*r := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  · have hgt : r<m := by omega
    have hrm : r*r<m*m := by
      calc
        r*r ≤ r*m := Nat.mul_le_mul_left _ hgt.le
        _ < m*m := Nat.mul_lt_mul_of_pos_right hgt (by omega)
    omega

/-- The exact advice word gives the source program's acceptance,
conditional only on the all-word scanner specification (Theorem 26). -/
theorem adviceSquarePrefix_accepts {q : ℕ} (M : HolzerMachine Bool 5 q)
    (hspec : ∀ N : ℕ, ∀ z : List Bool, z.length=N →
      (HolzerUniformAccepts M z ↔
        ∃ m : ℕ, 2≤m ∧ N=m*m ∧ adviceReplay (adviceLayerBlockLength 5) m z=true))
    (w : List Bool) (B : HolzerLayeredProgram w.length)
    (hw : B.width ≤ 5) (hd : HolzerBPDeterministic B) :
    HolzerUniformAccepts M (adviceSquarePrefix B hw ++ w) ↔
      HolzerBPAccepts B (HolzerBPInput w) := by
  let m := adviceLayerSquareSide 5 B
  let a := adviceSquarePrefix B hw
  have hparams := adviceSquare_parameters (adviceLayerBlockLength 5) w.length B.depth
    (adviceLayerBlockLength_pos 5)
  have hn : w.length ≤ m := hparams.1
  have hm : 2 ≤ m := hparams.2.1
  have hlen : (a++w).length=m*m := by
    rw [List.length_append]
    exact adviceSquarePrefix_length B hw
  have hr : adviceReplay (adviceLayerBlockLength 5) m (a++w) = true ↔
      HolzerBPAccepts B (HolzerBPInput w) := by
    change adviceReplayAtWidth 5 (adviceLayerBlockLength 5) m (a++w) = true ↔ _
    have ha : a = (adviceLayerCodeRows B hw m ++ adviceSquarePad B hw) ++
        List.replicate (m-w.length) false := adviceSquarePrefix_split B hw
    rw [ha]
    simpa only [List.append_assoc] using
      (adviceReplay_correct w B hw hd m (by omega) hn (adviceSquarePad B hw))
  change HolzerUniformAccepts M (a++w) ↔ _
  rw [hspec (m*m) (a++w) hlen]
  constructor
  · rintro ⟨r,_hr,he,hval⟩
    have he' := replay_square_unique he
    rw [← he'] at hval
    exact hr.mp hval
  · intro hb
    exact ⟨m,hm,rfl,hr.mpr hb⟩

-- The public Barrington forward proposition existentially quantifies
-- the width. Its existing constructive proof uses precisely five.
-- Expose that width fact without changing the public proposition.
private theorem replay_barrington_five (L : Set (List Bool))
    (hL : L ∈ HolzerNCOneClass) :
    ∃ (B : (n : ℕ) → HolzerLayeredProgram n) (D e : ℕ), 0 < D ∧
      (∀ n, (B n).width ≤ 5 ∧ (B n).depth ≤ D*(n+1)^e ∧
        HolzerBPDeterministic (B n)) ∧
      ∀ w, w ∈ L ↔ HolzerBPAccepts (B w.length) (HolzerBPInput w) := by
  obtain ⟨F,C,hF,hLang⟩ := hL
  let p : (n : ℕ) → List (BarringtonInstruction n) :=
    fun n => Classical.choose (barringtonFormula_exists (F n) 1)
  have hp (n : ℕ) :
      (p n).length ≤ (4 : ℕ)^(F n).depth ∧
        ∀ x, barringtonValue x (p n) =
          if (F n).eval x then barringtonTarget 1 else 1 :=
    Classical.choose_spec (barringtonFormula_exists (F n) 1)
  let B : (n : ℕ) → HolzerLayeredProgram n :=
    fun n => barringtonLayered (p n) (barringtonTarget 1)
  refine ⟨B,4^C,2*C,Nat.pow_pos (by decide),?_,?_⟩
  · intro n
    refine ⟨le_rfl,?_,barringtonLayered_det (p n) _⟩
    change (p n).length ≤ (4 : ℕ)^C*(n+1)^(2*C)
    exact (hp n).1.trans
      ((Nat.pow_le_pow_of_le (by decide : 1 < (4 : ℕ)) (hF n)).trans
        (barringtonPow_bound C n))
  · intro w
    rw [hLang w]
    change (F w.length).eval (HolzerBPInput w) = true ↔
      HolzerBPAccepts (barringtonLayered (p w.length) (barringtonTarget 1))
        (HolzerBPInput w)
    exact (barringtonLayered_correct (p w.length) (barringtonTarget 1)
      (fun x => (F w.length).eval x) barringtonTarget_moves (hp w.length).2
      (HolzerBPInput w)).symm

/-- Constant-width programs, with an arbitrary family width bound,
are contained in polynomial advice to the fixed five-slot scanner,
conditional on its machine supplier (Holzer, Theorem 26). -/
def HolzerConstantWidthAdviceStatement (mode : HolzerTrajectory) : Prop :=
  HolzerSquareScanStatement (adviceLayerBlockLength 5) →
    HolzerConstantWidthBPClass true ⊆
      HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode)

/-- Both trajectory conventions follow from the same fixed scanner.
Width normalization uses the backward Barrington theorem followed by
the existing explicit width-five forward construction (Theorem 26). -/
theorem HolzerConstantWidthAdviceStatement_holds (mode : HolzerTrajectory)
    (hmode : mode = .synchronized ∨ mode = .full) :
    HolzerConstantWidthAdviceStatement mode := by
  intro hs L hL
  obtain ⟨q,M,hdet,hU,hspec⟩ := hs
  have hNC : L ∈ HolzerNCOneClass :=
    HolzerBarringtonBackwardStatement_holds (holzerConstantWidth_det_subset hL)
  obtain ⟨B,D,e,_hD,hB,hLang⟩ := replay_barrington_five L hNC
  refine ⟨HolzerUniformLanguage M,holzerSquareScan_language_class M hdet hU mode hmode,
    (fun n => adviceSquarePrefix (B n) (hB n).1),
    (adviceLayerBlockLength 5*(D+3))^2,(e+1)*2,?_,?_,?_⟩
  · have hK : 0 < adviceLayerBlockLength 5*(D+3) :=
      Nat.mul_pos (adviceLayerBlockLength_pos 5) (by omega)
    exact Nat.pow_pos hK
  · intro n
    exact adviceSquarePrefix_polynomial (B n) (hB n).1 D e (hB n).2.1
  · intro w
    change w ∈ L ↔ HolzerUniformAccepts M (adviceSquarePrefix (B w.length)
      (hB w.length).1 ++ w)
    exact (hLang w).trans
      (adviceSquarePrefix_accepts M hspec w (B w.length)
        (hB w.length).1 (hB w.length).2.2).symm

/-- Synchronized lower inclusion for the entire constant-width class
(Holzer, Theorem 26). -/
theorem holzerConstantWidthAdvice_synchronized :
    HolzerConstantWidthAdviceStatement .synchronized :=
  HolzerConstantWidthAdviceStatement_holds .synchronized (Or.inl rfl)

/-- Full-trajectory lower inclusion for the entire constant-width
class (Holzer, Theorem 26). -/
theorem holzerConstantWidthAdvice_full :
    HolzerConstantWidthAdviceStatement .full :=
  HolzerConstantWidthAdviceStatement_holds .full (Or.inr rfl)

/-- The conditional synchronized NC-one lower inclusion of
Holzer's Theorem 26. -/
def HolzerLowerNCStatement : Prop :=
  HolzerSquareScanStatement (adviceLayerBlockLength 5) →
    HolzerNCOneClass ⊆ HolzerAdvicePoly
      (HolzerUniformDiClass Bool 5 true false .synchronized)

/-- The conditional lower inclusion, by the public forward
Barrington theorem (Holzer, Theorem 26). -/
theorem HolzerLowerNCStatement_holds : HolzerLowerNCStatement := by
  intro hs
  exact HolzerBarringtonForwardStatement_holds.trans
    (holzerConstantWidthAdvice_synchronized hs)

/-- The identical lower inclusion in the full convention
(Holzer, Theorem 26). -/
theorem holzerLowerNC_full (hs : HolzerSquareScanStatement (adviceLayerBlockLength 5)) :
    HolzerNCOneClass ⊆ HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false .full) :=
  HolzerBarringtonForwardStatement_holds.trans (holzerConstantWidthAdvice_full hs)

end


end Agafonov.Holzer
