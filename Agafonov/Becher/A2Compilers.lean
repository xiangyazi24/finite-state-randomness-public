import Agafonov.Becher.A2Unary
import Agafonov.Becher.A2Rates
import Agafonov.Becher.A2Grouping
import Agafonov.Becher.A2SelectionProof
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite block and tagged-frame compilers

Becher and Heiber, Normal numbers and finite automata,
TCS 477 (2013), Lemmas 1 and 3. Complete blocks have fixed
width, and the incomplete blocks are part of the finite record.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

local instance (a r : ℕ) : Fintype (ShortOutput a r) :=
  Fintype.ofInjective encodeShortOutput encodeShortOutput_injective

private theorem serialLength {α β : Type} (f : α → List β) (k : ℕ)
    (hf : ∀ x, (f x).length = k) (u : List α) :
    (u.flatMap f).length = k * u.length := by
  induction u with
  | nil => simp
  | cons x u ih =>
      rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons,
        Nat.mul_succ, Nat.add_comm]

private theorem serialInjective {α β : Type} (f : α → List β) (k : ℕ)
    (hk : 0 < k) (hf : ∀ x, (f x).length = k)
    (hi : Function.Injective f) :
    Function.Injective (fun u : List α => u.flatMap f) := by
  intro u v h
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons y v =>
          have he := congrArg List.length h
          change 0 = ((y :: v).flatMap f).length at he
          rw [serialLength f k hf, List.length_cons, Nat.mul_succ] at he
          omega
  | cons x u ih =>
      cases v with
      | nil =>
          have he := congrArg List.length h
          change ((x :: u).flatMap f).length = 0 at he
          rw [serialLength f k hf, List.length_cons, Nat.mul_succ] at he
          omega
      | cons y v =>
          change f x ++ u.flatMap f = f y ++ v.flatMap f at h
          obtain ⟨hhead, htail⟩ := List.append_inj h ((hf x).trans (hf y).symm)
          rw [hi hhead, ih htail]

private theorem singleLength {a b q : ℕ} (C : SequentialTable a b 1 q)
    (u : List (Fin a)) : C.totalLength u = (C.output u 0).length := by
  unfold SequentialTable.totalLength
  exact Fin.sum_univ_one _

private theorem flattenAppend {a r : ℕ} (u v : List (Fin (groupedCard a r))) :
    flattenGrouped (u ++ v) = flattenGrouped u ++ flattenGrouped v := by
  exact List.flatMap_append

private theorem flattenLength {a r : ℕ} (u : List (Fin (groupedCard a r))) :
    (flattenGrouped u).length = r * u.length :=
  serialLength _ r (fun _ => List.length_ofFn) u

private theorem flattenInjective {a r : ℕ} (hr : 0 < r) :
    Function.Injective (flattenGrouped (a := a) (r := r)) :=
  serialInjective _ r hr (fun _ => List.length_ofFn)
    (List.ofFn_injective.comp (blockWordEquiv a r).injective)

private theorem prefixSnoc {α : Type} (x : ℕ → α) (n : ℕ) :
    prefixList x (n+1) = prefixList x n ++ [x n] := by
  have hs : prefixList (fun i => x (n+i)) 1 = [x n] := by simp [prefixList]
  rw [prefix_add, hs]

private theorem flattenPrefix {a : ℕ} (r : ℕ) (x : ℕ → Fin a) (n : ℕ) :
    flattenGrouped (prefixList (groupedStream r x) n) =
      prefixList x (r*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [prefixSnoc, flattenAppend, ih, Nat.mul_succ]
      have h : flattenGrouped [groupedStream r x n] =
          prefixList (fun i => x (r*n+i)) r := by
        change List.ofFn (blockWordEquiv a r (groupedStream r x n)) ++ [] = _
        rw [List.append_nil, groupedStream_decode]
        change List.ofFn (fun i : Fin r => x (n * r + i.val)) =
          List.ofFn (fun i : Fin r => x (r * n + i.val))
        rw [Nat.mul_comm n r]
      rw [h, ← prefix_add]

private def blockCode {a r : ℕ} (w : List (Fin a)) (h : w.length = r) :
    Fin (groupedCard a r) :=
  (blockWordEquiv a r).symm (fun i => w.get ⟨i.val, h ▸ i.isLt⟩)

private theorem blockCodeDecode {a r : ℕ} (w : List (Fin a)) (h : w.length = r) :
    List.ofFn (blockWordEquiv a r (blockCode w h)) = w := by
  subst r
  simp [blockCode]

private def emptyBuffer {a r : ℕ} (hr : 0 < r) : ShortOutput a r :=
  ⟨[], hr⟩

/-- Lemmas 1 and 3: append a letter, releasing a block exactly when
the buffer attains the specified positive length. -/
private def cutStep {a r : ℕ} (hr : 0 < r)
    (w : ShortOutput a r) (x : Fin a) :
    ShortOutput a r × List (Fin (groupedCard a r)) :=
  if h : (w.val ++ [x]).length = r then
    (emptyBuffer hr, [blockCode (w.val ++ [x]) h])
  else
    (⟨w.val ++ [x], by
      have hw := w.property
      simp only [List.length_append, List.length_singleton] at h ⊢
      omega⟩, [])

private theorem cutStepSound {a r : ℕ} (hr : 0 < r)
    (w : ShortOutput a r) (x : Fin a) :
    flattenGrouped (cutStep hr w x).2 ++ (cutStep hr w x).1.val =
      w.val ++ [x] := by
  by_cases h : (w.val ++ [x]).length = r
  · rw [cutStep, dif_pos h]
    change (List.ofFn (blockWordEquiv a r (blockCode (w.val ++ [x]) h)) ++ []) ++ [] = _
    simp only [List.append_nil, blockCodeDecode]
  · rw [cutStep, dif_neg h]
    rfl

private def controlRun {α σ γ : Type} (f : σ → α → σ × List γ) (p : σ) :
    List α → σ × List γ
  | [] => (p, [])
  | x :: u =>
      let z := f p x
      let t := controlRun f z.1 u
      (t.1, z.2 ++ t.2)

private theorem cutSound {a r : ℕ} (hr : 0 < r)
    (w : ShortOutput a r) (u : List (Fin a)) :
    flattenGrouped (controlRun (cutStep hr) w u).2 ++
      (controlRun (cutStep hr) w u).1.val = w.val ++ u := by
  induction u generalizing w with
  | nil =>
      change [] ++ w.val = w.val ++ []
      simp
  | cons x u ih =>
      let z := cutStep hr w x
      let t := controlRun (cutStep hr) z.1 u
      change flattenGrouped (z.2 ++ t.2) ++ t.1.val = w.val ++ x :: u
      rw [flattenAppend, List.append_assoc]
      have ht : flattenGrouped t.2 ++ t.1.val = z.1.val ++ u :=
        ih z.1
      rw [ht, ← List.append_assoc]
      have hz : flattenGrouped z.2 ++ z.1.val = w.val ++ [x] :=
        cutStepSound hr w x
      rw [hz, List.append_assoc]
      rfl

private theorem splitQuotient {a r : ℕ} (hr : 0 < r)
    (v : List (Fin (groupedCard a r))) (w : ShortOutput a r)
    (u : List (Fin a)) (h : flattenGrouped v ++ w.val = u) :
    u.length / r = v.length := by
  have hh := congrArg List.length h
  simp only [List.length_append, flattenLength] at hh
  have he : u.length = w.val.length + v.length*r := by
    rw [← hh, Nat.mul_comm r v.length, Nat.add_comm]
  rw [he, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt w.property, Nat.zero_add]

private theorem cutPrefix {a r : ℕ} (hr : 0 < r) (x : ℕ → Fin a) (n : ℕ) :
    (controlRun (cutStep hr) (emptyBuffer hr) (prefixList x n)).2 =
      prefixList (groupedStream r x) (n/r) := by
  let t := controlRun (cutStep hr) (emptyBuffer hr) (prefixList x n)
  have hs : flattenGrouped t.2 ++ t.1.val = prefixList x n :=
    cutSound hr (emptyBuffer hr) (prefixList x n)
  have hq := splitQuotient hr t.2 t.1 (prefixList x n) hs
  rw [prefix_length] at hq
  have hle : r*(n/r) ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hsplit : prefixList x n =
      prefixList x (r*(n/r)) ++
        prefixList (fun i => x (r*(n/r)+i)) (n-r*(n/r)) := by
    rw [← prefix_add, Nat.add_sub_of_le hle]
  rw [hsplit] at hs
  have hlen : (flattenGrouped t.2).length = (prefixList x (r*(n/r))).length := by
    rw [flattenLength, prefix_length, hq]
  apply flattenInjective hr
  rw [flattenPrefix]
  exact List.append_inj_left hs hlen

/-- Realize a finite control and a fixed output encoding as a
numbered one-tape sequential table. -/
private def realize {a b : ℕ} {σ γ : Type} [Fintype σ]
    (s : σ) (f : σ → Fin a → σ × List γ) (code : γ → List (Fin b)) :
    SequentialTable a b 1 (Fintype.card σ) where
  start := Fintype.equivFin σ s
  step p x :=
    let z := f ((Fintype.equivFin σ).symm p) x
    (Fintype.equivFin σ z.1, fun _ => z.2.flatMap code)

private theorem realizeRun {a b : ℕ} {σ γ : Type} [Fintype σ]
    (s : σ) (f : σ → Fin a → σ × List γ) (code : γ → List (Fin b))
    (p : σ) (u : List (Fin a)) :
    (realize s f code).runFrom (Fintype.equivFin σ p) u =
      (Fintype.equivFin σ (controlRun f p u).1,
        fun _ => (controlRun f p u).2.flatMap code) := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      have hs : (realize s f code).step (Fintype.equivFin σ p) x =
          (Fintype.equivFin σ (f p x).1, fun _ => (f p x).2.flatMap code) := by
        simp [realize]
      rw [SequentialTable.runFrom, hs, ih]
      simp only [controlRun, List.flatMap_append]

private theorem realizeRecord {a b : ℕ} {σ γ : Type} [Fintype σ]
    (s : σ) (f : σ → Fin a → σ × List γ) (code : γ → List (Fin b))
    (u : List (Fin a)) :
    (realize s f code).record u =
      (Fintype.equivFin σ (controlRun f s u).1,
        fun _ => (controlRun f s u).2.flatMap code) :=
  realizeRun s f code s u

private theorem singletonSerial {α : Type} (u : List α) :
    u.flatMap (fun x => [x]) = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
      rw [List.flatMap_cons, ih]
      rfl

private theorem groupedRate {a b r q s : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : 0 < r) (C : SequentialTable a b 1 q)
    (D : SequentialTable (groupedCard a r) b 1 s) (x : ℕ → Fin a)
    (h : ∀ n, D.totalLength (prefixList (groupedStream r x) n) =
      C.totalLength (prefixList x (r*n))) :
    D.streamRate (groupedCard_ge_two a r ha hr) hb (groupedStream r x) =
      C.streamRate ha hb x := by
  rw [multiplesRateStatement_holds a b 1 q ha hb Nat.one_pos C x r hr]
  unfold SequentialTable.streamRate
  apply liminf_congr
  apply Eventually.of_forall
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · have hnr : r*n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hr) hn
    simp only [SequentialTable.prefixRatio, if_neg hn, if_neg hnr, h,
      a2_grouped_informationUnit, ENNReal.ofReal_mul (Nat.cast_nonneg r),
      ENNReal.ofReal_natCast, Nat.cast_mul]
    rw [show (n : ℝ≥0∞) * ((r : ℝ≥0∞) * ENNReal.ofReal (informationUnit a b)) =
      (r : ℝ≥0∞) * (n : ℝ≥0∞) * ENNReal.ofReal (informationUnit a b) by ac_rfl]

/-- Lemma 1: a macro read executes the physical machine on its
entire decoded block. -/
private def contractTable {a b r q : ℕ} (C : SequentialTable a b 1 q) :
    SequentialTable (groupedCard a r) b 1 q where
  start := C.start
  step p x := C.runFrom p (List.ofFn (blockWordEquiv a r x))

private theorem contractRun {a b r q : ℕ} (C : SequentialTable a b 1 q)
    (p : Fin q) (u : List (Fin (groupedCard a r))) :
    (contractTable (r := r) C).runFrom p u = C.runFrom p (flattenGrouped u) := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      rw [SequentialTable.runFrom]
      change
        (((contractTable (r := r) C).runFrom
          (C.runFrom p (List.ofFn (blockWordEquiv a r x))).1 u).1,
          fun i => (C.runFrom p (List.ofFn (blockWordEquiv a r x))).2 i ++
            ((contractTable (r := r) C).runFrom
              (C.runFrom p (List.ofFn (blockWordEquiv a r x))).1 u).2 i) =
          C.runFrom p (List.ofFn (blockWordEquiv a r x) ++ flattenGrouped u)
      rw [ih, C.runFrom_append]

private theorem contractOutput {a b r q : ℕ} (C : SequentialTable a b 1 q)
    (u : List (Fin (groupedCard a r))) :
    (contractTable (r := r) C).output u 0 = C.output (flattenGrouped u) 0 :=
  congrArg (fun z => z.2 0) (contractRun C C.start u)

private def expandStep {a b r q : ℕ} (hr : 0 < r)
    (D : SequentialTable (groupedCard a r) b 1 q)
    (p : Fin q × ShortOutput a r) (x : Fin a) :
    (Fin q × ShortOutput a r) × List (Fin b) :=
  let t := cutStep hr p.2 x
  let z := D.runFrom p.1 t.2
  ((z.1, t.1), z.2 0)

private theorem expandRun {a b r q : ℕ} (hr : 0 < r)
    (D : SequentialTable (groupedCard a r) b 1 q)
    (p : Fin q) (w : ShortOutput a r) (u : List (Fin a)) :
    controlRun (expandStep hr D) (p,w) u =
      (((D.runFrom p (controlRun (cutStep hr) w u).2).1,
        (controlRun (cutStep hr) w u).1),
        (D.runFrom p (controlRun (cutStep hr) w u).2).2 0) := by
  induction u generalizing p w with
  | nil => rfl
  | cons x u ih =>
      simp only [controlRun, expandStep, ih, SequentialTable.runFrom_append]

/-- Lemma 1: both compilers retain exactly the information required
for finite losslessness and preserve the normalized liminf. -/
theorem alphabetPowerCompilersStatement_holds : alphabetPowerCompilersStatement := by
  intro a b r ha hb hr
  constructor
  · intro q C hC
    refine ⟨q, contractTable C, ?_, contractOutput C, ?_⟩
    · intro u v he
      apply flattenInjective hr
      apply hC
      exact (contractRun C C.start u).symm.trans
        (he.trans (contractRun C C.start v))
    · intro x
      apply groupedRate ha hb hr C (contractTable C) x
      intro n
      rw [singleLength, singleLength, contractOutput, flattenPrefix]
  · intro q D hD
    let s : Fin q × ShortOutput a r := (D.start, emptyBuffer hr)
    let C := realize s (expandStep hr D) (fun x => [x])
    let e := Fintype.equivFin (Fin q × ShortOutput a r)
    let R (u : List (Fin a)) := controlRun (cutStep hr) (emptyBuffer hr) u
    have hrec (u : List (Fin a)) : C.record u =
        (e ((D.runFrom D.start (R u).2).1, (R u).1),
          fun _ => (D.runFrom D.start (R u).2).2 0) := by
      dsimp only [C, s, e, R]
      rw [realizeRecord, expandRun, singletonSerial]
    have hC : C.FiniteLossless := by
      intro u v he
      rw [hrec u, hrec v] at he
      have hs := e.injective (congrArg Prod.fst he)
      have hstate : (D.runFrom D.start (R u).2).1 =
          (D.runFrom D.start (R v).2).1 :=
        congrArg (fun z : Fin q × ShortOutput a r => z.1) hs
      have hbuffer : (R u).1 = (R v).1 :=
        congrArg (fun z : Fin q × ShortOutput a r => z.2) hs
      have ho := congrArg (fun z => z.2 0) he
      have hm : (R u).2 = (R v).2 := by
        apply hD
        apply Prod.ext
        · exact hstate
        · funext i
          have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
          subst i
          exact ho
      have hu : flattenGrouped (R u).2 ++ (R u).1.val = u :=
        cutSound hr (emptyBuffer hr) u
      have hv : flattenGrouped (R v).2 ++ (R v).1.val = v :=
        cutSound hr (emptyBuffer hr) v
      rw [hm, hbuffer] at hu
      exact hu.symm.trans hv
    have hout (u : List (Fin a)) : C.output u 0 = D.output (R u).2 0 :=
      congrArg (fun z => z.2 0) (hrec u)
    have hp (x : ℕ → Fin a) (n : ℕ) : C.output (prefixList x n) 0 =
        D.output (prefixList (groupedStream r x) (n/r)) 0 := by
      rw [hout]
      change D.output (controlRun (cutStep hr) (emptyBuffer hr) (prefixList x n)).2 0 = _
      rw [cutPrefix]
    refine ⟨_, C, hC, hp, ?_⟩
    intro x
    symm
    apply groupedRate ha hb hr C D x
    intro n
    have hdiv : r*n/r = n := by rw [Nat.mul_comm r n, Nat.mul_div_cancel _ hr]
    rw [singleLength, singleLength, hp, hdiv]

/-- Lemma 1: the two finite-record compilers yield both infimum
inequalities without requiring attainment. -/
theorem alphabetPowerStatement_holds : alphabetPowerStatement :=
  alphabetPower_of_compilers alphabetPowerCompilersStatement_holds

private abbrev Frame (b m : ℕ) := Fin 2 × Fin (groupedCard b m)

private def frameWord {b m : ℕ} (hb : 2 ≤ b) (z : Frame b m) : List (Fin b) :=
  Fin.castLE hb z.1 :: List.ofFn (blockWordEquiv b m z.2)

private theorem frameLength {b m : ℕ} (hb : 2 ≤ b) (z : Frame b m) :
    (frameWord hb z).length = m+1 := by
  simp [frameWord]

private theorem frameInjective {b m : ℕ} (hb : 2 ≤ b) :
    Function.Injective (frameWord (m := m) hb) := by
  intro z v h
  obtain ⟨ht, hw⟩ := List.cons.inj h
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun i : Fin b => i.val) ht
  · exact (blockWordEquiv b m).injective (List.ofFn_injective hw)

private def project {b m : ℕ} (i : Fin 2) (u : List (Frame b m)) :
    List (Fin (groupedCard b m)) :=
  u.filterMap (fun z => if i = z.1 then some z.2 else none)

private theorem projectAppend {b m : ℕ} (i : Fin 2) (u v : List (Frame b m)) :
    project i (u ++ v) = project i u ++ project i v := by
  exact List.filterMap_append

private theorem projectTag {b m : ℕ} (i j : Fin 2)
    (u : List (Fin (groupedCard b m))) :
    project i (u.map (fun z => (j,z))) = if i = j then u else [] := by
  induction u with
  | nil => simp [project]
  | cons x u ih =>
      simp only [project] at ih
      by_cases h : i = j <;> simp [project, h, ih]

private theorem projectLength {b m : ℕ} (u : List (Frame b m)) :
    (project 0 u).length + (project 1 u).length = u.length := by
  induction u with
  | nil => rfl
  | cons z u ih =>
      rcases z with ⟨i,v⟩
      fin_cases i <;> simp [project] at ih ⊢ <;> omega

private abbrev FrameControl (b m q : ℕ) :=
  Fin q × (Fin 2 → ShortOutput b m)

/-- Lemma 3: emit the left tape's complete frames, then the right
tape's complete frames, retaining the two separate remainders. -/
private def frameStep {a b m q : ℕ} (hm : 0 < m)
    (C : SequentialTable a b 2 q) (p : FrameControl b m q) (x : Fin a) :
    FrameControl b m q × List (Frame b m) :=
  let z := C.step p.1 x
  let t := fun i => controlRun (cutStep hm) (p.2 i) (z.2 i)
  ((z.1, fun i => (t i).1),
    (t 0).2.map (fun v => (0,v)) ++ (t 1).2.map (fun v => (1,v)))

private theorem frameStepProject {a b m q : ℕ} (hm : 0 < m)
    (C : SequentialTable a b 2 q) (p : FrameControl b m q) (x : Fin a) (i : Fin 2) :
    project i (frameStep hm C p x).2 =
      (controlRun (cutStep hm) (p.2 i) ((C.step p.1 x).2 i)).2 := by
  fin_cases i <;> simp [frameStep, projectAppend, projectTag]

private theorem frameRunSound {a b m q : ℕ} (hm : 0 < m)
    (C : SequentialTable a b 2 q) (p : FrameControl b m q) (u : List (Fin a)) :
    (controlRun (frameStep hm C) p u).1.1 = (C.runFrom p.1 u).1 ∧
      ∀ i, flattenGrouped (project i (controlRun (frameStep hm C) p u).2) ++
        ((controlRun (frameStep hm C) p u).1.2 i).val =
          (p.2 i).val ++ (C.runFrom p.1 u).2 i := by
  induction u generalizing p with
  | nil =>
      constructor
      · rfl
      · intro i
        change [] ++ (p.2 i).val = (p.2 i).val ++ []
        simp
  | cons x u ih =>
      let z := frameStep hm C p x
      let t := controlRun (frameStep hm C) z.1 u
      have ht := ih z.1
      constructor
      · exact ht.1
      · intro i
        change flattenGrouped (project i (z.2 ++ t.2)) ++ (t.1.2 i).val =
          (p.2 i).val ++ ((C.step p.1 x).2 i ++ (C.runFrom z.1.1 u).2 i)
        rw [projectAppend, flattenAppend, List.append_assoc]
        have htape : flattenGrouped (project i t.2) ++ (t.1.2 i).val =
            (z.1.2 i).val ++ (C.runFrom z.1.1 u).2 i := ht.2 i
        rw [htape, ← List.append_assoc]
        have hz : flattenGrouped (project i z.2) ++ (z.1.2 i).val =
            (p.2 i).val ++ (C.step p.1 x).2 i := by
          change flattenGrouped (project i (frameStep hm C p x).2) ++
            (controlRun (cutStep hm) (p.2 i) ((C.step p.1 x).2 i)).1.val = _
          rw [frameStepProject]
          exact cutSound hm (p.2 i) ((C.step p.1 x).2 i)
        rw [hz, List.append_assoc]

private theorem frameRecords {a b m q : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (C : SequentialTable a b 2 q) (hC : C.FiniteLossless) :
    ∃ (s : ℕ) (D : SequentialTable a b 1 s), D.FiniteLossless ∧
      ∀ u : List (Fin a), D.totalLength u =
        (m+1) * ((C.output u 0).length/m + (C.output u 1).length/m) := by
  let p : FrameControl b m q := (C.start, fun _ => emptyBuffer hm)
  let D := realize p (frameStep hm C) (frameWord hb)
  let e := Fintype.equivFin (FrameControl b m q)
  let R (u : List (Fin a)) := controlRun (frameStep hm C) p u
  have hrec (u : List (Fin a)) : D.record u =
      (e (R u).1, fun _ => (R u).2.flatMap (frameWord hb)) :=
    realizeRecord p (frameStep hm C) (frameWord hb) u
  have hs (u : List (Fin a)) : (R u).1.1 = C.endState u ∧
      ∀ i, flattenGrouped (project i (R u).2) ++ ((R u).1.2 i).val =
        C.output u i := frameRunSound hm C p u
  refine ⟨_,D,?_,?_⟩
  · intro u v he
    rw [hrec u, hrec v] at he
    have hp := e.injective (congrArg Prod.fst he)
    have hf : (R u).2 = (R v).2 :=
      serialInjective (frameWord hb) (m+1) (Nat.succ_pos m)
        (frameLength hb) (frameInjective hb) (congrArg (fun z => z.2 0) he)
    apply hC
    apply Prod.ext
    · exact (hs u).1.symm.trans ((congrArg Prod.fst hp).trans (hs v).1)
    · funext i
      change C.output u i = C.output v i
      rw [← (hs u).2 i, ← (hs v).2 i, hf, hp]
  · intro u
    have hl (i : Fin 2) : (C.output u i).length / m = (project i (R u).2).length :=
      splitQuotient hm _ _ _ ((hs u).2 i)
    rw [singleLength]
    change ((D.record u).2 0).length = _
    rw [hrec, serialLength (frameWord hb) (m+1) (frameLength hb),
      hl 0, hl 1, projectLength]

private theorem quotientUpper (m t : ℕ) (hm : 0 < m) :
    t ≤ (t/m+1)*m := by
  have he := Nat.mod_add_div t m
  rw [Nat.mul_comm m (t/m)] at he
  have hr := Nat.mod_lt t hm
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem frameLengthBounds (m A B : ℕ) (hm : 0 < m) :
    ((m+1)*(A/m+B/m))*m ≤ (m+1)*(A+B) ∧
    (m+1)*(A+B) ≤ ((m+1)*(A/m+B/m)+2*(m+1))*m := by
  have hlo : (A/m+B/m)*m ≤ A+B := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self A m) (Nat.div_mul_le_self B m)
  have hhi : A+B ≤ (A/m+B/m+2)*m := by
    calc
      _ ≤ (A/m+1)*m+(B/m+1)*m :=
        Nat.add_le_add (quotientUpper m A hm) (quotientUpper m B hm)
      _ = _ := by ring
  constructor
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hlo
  · calc
      _ ≤ (m+1)*((A/m+B/m+2)*m) := Nat.mul_le_mul_left _ hhi
      _ = _ := by ring

private theorem frameLengthEstimate {a b m q s : ℕ} (hm : 0 < m)
    (C : SequentialTable a b 2 q) (D : SequentialTable a b 1 s)
    (h : ∀ u : List (Fin a), D.totalLength u =
      (m+1)*((C.output u 0).length/m+(C.output u 1).length/m))
    (u : List (Fin a)) :
    (D.totalLength u : ℝ≥0∞) ≤
      (1+(1 : ℝ≥0∞)/(m : ℝ≥0∞))*(C.totalLength u : ℝ≥0∞) ∧
    (1+(1 : ℝ≥0∞)/(m : ℝ≥0∞))*(C.totalLength u : ℝ≥0∞) ≤
      (D.totalLength u : ℝ≥0∞)+((2*(m+1) : ℕ) : ℝ≥0∞) := by
  have ht : C.totalLength u = (C.output u 0).length + (C.output u 1).length := by
    unfold SequentialTable.totalLength
    exact Fin.sum_univ_two _
  obtain ⟨hlo,hhi⟩ := frameLengthBounds m (C.output u 0).length (C.output u 1).length hm
  rw [← h u, ← ht] at hlo hhi
  have hmne : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hmt : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  have hk : (1+(1 : ℝ≥0∞)/(m : ℝ≥0∞)) =
      ((m+1 : ℕ) : ℝ≥0∞)/(m : ℝ≥0∞) := by
    rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div, ENNReal.div_self hmne hmt]
  have hscale : (1+(1 : ℝ≥0∞)/(m : ℝ≥0∞))*(C.totalLength u : ℝ≥0∞) =
      (((m+1)*C.totalLength u : ℕ) : ℝ≥0∞)/(m : ℝ≥0∞) := by
    rw [hk, Nat.cast_mul]
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [hscale]
  constructor
  · apply (ENNReal.le_div_iff_mul_le (Or.inl hmne) (Or.inl hmt)).mpr
    exact_mod_cast hlo
  · apply (ENNReal.div_le_iff hmne hmt).mpr
    exact_mod_cast hhi

private theorem vanishingRate (K : ℕ) (I : ℝ≥0∞) (hI : I ≠ 0) (hIt : I ≠ ∞) :
    Tendsto (fun n : ℕ => (K : ℝ≥0∞)/((n : ℝ≥0∞)*I)) atTop (𝓝 0) := by
  have hK : (K : ℝ≥0∞)/I ≠ ∞ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (by simp) (by simp [hI])
  have ht := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)/I)
    ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hK)
  rw [mul_zero] at ht
  refine ht.congr (fun n => ?_)
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hIt) (Or.inr hI)]
  ring

private theorem scaledLiminf (K : ℝ≥0∞) (hK : K ≠ 0) (hKt : K ≠ ∞)
    (f : ℕ → ℝ≥0∞) :
    liminf (fun n => K*f n) atTop = K*liminf f atTop := by
  have hlo := ENNReal.le_liminf_mul (u := fun _ : ℕ => K) (v := f) (f := atTop)
  rw [liminf_const] at hlo
  have hhi := ENNReal.liminf_mul_le (u := fun _ : ℕ => K) (v := f) (f := atTop)
    (Or.inl (by rw [limsup_const]; exact hK))
    (Or.inl (by rw [limsup_const]; exact hKt))
  rw [limsup_const] at hhi
  exact le_antisymm hhi hlo

private theorem frameRate {a b m q s : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hm : 0 < m) (C : SequentialTable a b 2 q) (D : SequentialTable a b 1 s)
    (h : ∀ u : List (Fin a), D.totalLength u =
      (m+1)*((C.output u 0).length/m+(C.output u 1).length/m))
    (x : ℕ → Fin a) :
    D.streamRate ha hb x =
      (1+(1 : ℝ≥0∞)/(m : ℝ≥0∞))*C.streamRate ha hb x := by
  let K : ℝ≥0∞ := 1+1/(m : ℝ≥0∞)
  let I := ENNReal.ofReal (informationUnit a b)
  let F : ℕ → ℝ≥0∞ := fun n => K*C.prefixRatio ha hb x n
  let G := D.prefixRatio ha hb x
  let E : ℕ → ℝ≥0∞ := fun n =>
    ((2*(m+1) : ℕ) : ℝ≥0∞)/((n : ℝ≥0∞)*I)
  have hK : K ≠ 0 := by
    change 1+1/(m : ℝ≥0∞) ≠ 0
    simp
  have hKt : K ≠ ∞ := by
    change 1+1/(m : ℝ≥0∞) ≠ ∞
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.div_ne_top ENNReal.one_ne_top (by exact_mod_cast Nat.ne_of_gt hm)⟩
  have he : Tendsto E atTop (𝓝 0) :=
    vanishingRate (2*(m+1)) I (ENNReal.ofReal_pos.mpr (informationUnit_pos ha hb)).ne'
      ENNReal.ofReal_ne_top
  have hbnd : ∀ᶠ n : ℕ in atTop, G n ≤ F n ∧ F n ≤ (G+E) n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨hl,hu⟩ := frameLengthEstimate hm C D h (prefixList x n)
    change (D.totalLength (prefixList x n) : ℝ≥0∞) ≤
      K*(C.totalLength (prefixList x n) : ℝ≥0∞) at hl
    change K*(C.totalLength (prefixList x n) : ℝ≥0∞) ≤
      (D.totalLength (prefixList x n) : ℝ≥0∞)+((2*(m+1) : ℕ) : ℝ≥0∞) at hu
    have hnz : n ≠ 0 := by omega
    let T : ℝ≥0∞ := (n : ℝ≥0∞)*I
    change D.prefixRatio ha hb x n ≤ K*C.prefixRatio ha hb x n ∧
      K*C.prefixRatio ha hb x n ≤
        D.prefixRatio ha hb x n+((2*(m+1) : ℕ) : ℝ≥0∞)/T
    simp only [SequentialTable.prefixRatio, if_neg hnz]
    change (D.totalLength (prefixList x n) : ℝ≥0∞)/T ≤
      K*((C.totalLength (prefixList x n) : ℝ≥0∞)/T) ∧
      K*((C.totalLength (prefixList x n) : ℝ≥0∞)/T) ≤
        (D.totalLength (prefixList x n) : ℝ≥0∞)/T+((2*(m+1) : ℕ) : ℝ≥0∞)/T
    have hmul : K*((C.totalLength (prefixList x n) : ℝ≥0∞)/T) =
        (K*(C.totalLength (prefixList x n) : ℝ≥0∞))/T := by
      simp only [div_eq_mul_inv, mul_assoc]
    rw [hmul, ← ENNReal.add_div]
    exact ⟨ENNReal.div_le_div_right hl T, ENNReal.div_le_div_right hu T⟩
  have hlim : liminf G atTop = liminf F atTop := by
    apply le_antisymm
    · exact liminf_le_liminf (hbnd.mono (fun _ hn => hn.1))
    · calc
        _ ≤ liminf (G+E) atTop := liminf_le_liminf (hbnd.mono (fun _ hn => hn.2))
        _ = _ := ENNReal.liminf_add_of_right_tendsto_zero he G
  change liminf G atTop = K*liminf (C.prefixRatio ha hb x) atTop
  rw [hlim]
  exact scaledLiminf K hK hKt _

/-- Lemma 3: the tagged-frame serialization is information-lossless,
has the specified exact finite length, and incurs precisely the
asymptotic factor one plus the reciprocal of the payload size. -/
theorem twoOutputCompilerStatement_holds : twoOutputCompilerStatement := by
  intro a b q m ha hb hm C hC
  obtain ⟨s,D,hD,hlen⟩ := frameRecords hb hm C hC
  exact ⟨s,D,hD,hlen,frameRate ha hb hm C D hlen⟩

/-- Lemma 3: taking arbitrarily large payload sizes removes the
individual-machine overhead from the infimum. -/
theorem twoOutputRatioStatement_holds : twoOutputRatioStatement :=
  twoOutputRatioStatement_of_lemmas twoOutputCompilerStatement_holds

end
end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.alphabetPowerCompilersStatement_holds
#print axioms Agafonov.Becher.A2.alphabetPowerStatement_holds
#print axioms Agafonov.Becher.A2.twoOutputCompilerStatement_holds
#print axioms Agafonov.Becher.A2.twoOutputRatioStatement_holds
