import Agafonov.Kamae1973.StagePaint
import Agafonov.Kamae1973.StationaryInternalWindows
import Mathlib.Tactic.Linarith

/-!
# Finite-stage pair-law estimate

Internal windows of the selected painted blocks inherit the selected block-law
estimate by contraction and stationarity. The starts outside those windows
have total relative mass at most the sum of the macroblock, tail, and internal
edge budgets. This is the pair-law estimate in the finite painting argument
for Kamae (1973), Theorem 3, p. 139, finite painting lemma 15.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

private def internalWord {C : Type*} {L r : ℕ}
    (u : Fin L → C) (j : Fin (L + 1 - r)) (hrL : r ≤ L) : Fin r → C :=
  fun i => u ⟨j.val + i.val, by omega⟩

private theorem segment_eq_internalWord {C : Type*} {L r : ℕ}
    (u : Fin L → C) (j : Fin (L + 1 - r)) (hrL : r ≤ L) :
    ((List.ofFn u).drop j.val).take r = List.ofFn (internalWord u j hrL) := by
  apply List.ext_get
  · simp [List.length_take, List.length_drop]
    omega
  · intro n hnLeft hnRight
    simp [internalWord]

private def assignedPairBlock {A B : Type*}
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (j : SelectedBlock H Q) : Fin L → A × B :=
  fun i =>
    (label j i, blockAt t (selectedBlockStart a L Q offset j) L i)

private noncomputable def selectedInternalLaw {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    (Fin r → A × B) → ℝ :=
  fun w =>
    ((((Finset.univ : Finset
        (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
      internalWord
          (assignedPairBlock t a L Q H offset label z.1) z.2 hrL = w).card : ℕ) : ℝ) /
      (Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) : ℝ)

private theorem selectedBlock_card (H Q : ℕ) :
    Fintype.card (SelectedBlock H Q) = H * (Q - 1) := by
  let e : SelectedBlock H Q ≃ Fin H × Fin (Q - 1) :=
    { toFun := fun j => (j.macroIdx, j.slot)
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := by
        intro j
        cases j
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  calc
    Fintype.card (SelectedBlock H Q) =
        Fintype.card (Fin H × Fin (Q - 1)) := Fintype.card_congr e
    _ = H * (Q - 1) := by simp

private theorem selectedInternalDomain_card
    (H Q L r : ℕ) :
    Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) =
      H * (Q - 1) * (L + 1 - r) := by
  simp [selectedBlock_card]

private theorem selectedInternalDomain_nonempty
    (H Q L r : ℕ) (hH : 0 < H) (hQ : 2 ≤ Q)
    (_hr : 1 ≤ r) (hrL : r ≤ L) :
    Nonempty (SelectedBlock H Q × Fin (L + 1 - r)) := by
  have hslot : 0 < Q - 1 := by omega
  have hwindow : 0 < L + 1 - r := by omega
  exact ⟨(⟨⟨0, hH⟩, ⟨0, hslot⟩⟩, ⟨0, hwindow⟩)⟩

private def selectedInternalCell {H Q L r : ℕ}
    (hr : 1 ≤ r) (hrL : r ≤ L)
    (z : SelectedBlock H Q × Fin (L + 1 - r)) :
    SelectedCell H Q L :=
  ⟨z.1.macroIdx, z.1.slot, ⟨z.2.val, by omega⟩⟩

private theorem selectedInternalCell_injective {H Q L r : ℕ}
    (hr : 1 ≤ r) (hrL : r ≤ L) :
    Function.Injective (selectedInternalCell (H := H) (Q := Q) hr hrL) := by
  rintro ⟨⟨zm, zs⟩, zj⟩ ⟨⟨wm, ws⟩, wj⟩ h
  have hm : zm = wm := congrArg (fun c => c.«macro») h
  have hs : zs = ws := congrArg (fun c => c.slot) h
  have hjval : (zj : ℕ) = (wj : ℕ) :=
    congrArg (fun c => (c.cell : ℕ)) h
  have hj : zj = wj := Fin.ext hjval
  cases hm
  cases hs
  cases hj
  rfl

private def selectedInternalOffset
    (M L r : ℕ) {H Q : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (z : SelectedBlock H Q × Fin (L + 1 - r)) : ℕ :=
  selectedCellOffset (Q := Q) M L offset (selectedInternalCell hr hrL z)

private theorem selectedInternalOffset_injective
    (M L Q H r : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hM : M = Q * L) (hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L) :
    Function.Injective
      (selectedInternalOffset M L r (Q := Q) hr hrL offset) :=
  (selectedCellOffset_injective M L Q H hL hQ hM offset).comp
    (selectedInternalCell_injective hr hrL)

private theorem extends_selectedCell {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (z : SelectedCell data.macroblocks
      param.blocksPerMacro param.blockLength) :
    x (a + selectedCellOffset (Q := param.blocksPerMacro)
        param.macroLength param.blockLength data.offsets z) =
      data.labels z.toBlock z.cell := by
  have hstage :=
    hx ⟨selectedCellOffset (Q := param.blocksPerMacro)
        param.macroLength param.blockLength data.offsets z,
      selectedCellOffset_lt_stage data z⟩
  exact hstage.trans (data.stageWord_selected filler z)

private theorem selectedInternalWindow_eq {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength)
    (z : SelectedBlock data.macroblocks param.blocksPerMacro ×
      Fin (param.blockLength + 1 - r)) :
    blockAt (fun n => (x n, t n))
        (a + selectedInternalOffset param.macroLength
          param.blockLength r (Q := param.blocksPerMacro)
          hr hrL data.offsets z) r =
      internalWord
        (assignedPairBlock t a param.blockLength param.blocksPerMacro
          data.macroblocks data.offsets data.labels z.1) z.2 hrL := by
  funext i
  let c : Fin param.blockLength :=
    ⟨z.2.val + i.val, by omega⟩
  let cell : SelectedCell data.macroblocks
      param.blocksPerMacro param.blockLength :=
    ⟨z.1.macroIdx, z.1.slot, c⟩
  have hfirst := extends_selectedCell data filler x hx cell
  have hoffset :
      a + selectedInternalOffset param.macroLength param.blockLength
          r (Q := param.blocksPerMacro) hr hrL data.offsets z + i.val =
        a + selectedCellOffset (Q := param.blocksPerMacro)
          param.macroLength param.blockLength data.offsets cell := by
    unfold selectedInternalOffset selectedInternalCell selectedCellOffset
    dsimp [cell, c]
    omega
  have hblock :
      a + selectedInternalOffset param.macroLength param.blockLength
          r (Q := param.blocksPerMacro) hr hrL data.offsets z + i.val =
        selectedBlockStart a param.blockLength param.blocksPerMacro
          data.offsets z.1 + c.val := by
    unfold selectedInternalOffset selectedInternalCell selectedCellOffset
      selectedBlockStart
    rw [param.macro_eq]
    dsimp [c]
    omega
  apply Prod.ext
  · change x (a + selectedInternalOffset param.macroLength
        param.blockLength r (Q := param.blocksPerMacro)
        hr hrL data.offsets z + i.val) =
      data.labels z.1 c
    rw [hoffset]
    simpa [cell, SelectedCell.toBlock] using hfirst
  · change t (a + selectedInternalOffset param.macroLength
        param.blockLength r (Q := param.blocksPerMacro)
        hr hrL data.offsets z + i.val) =
      blockAt t
        (selectedBlockStart a param.blockLength param.blocksPerMacro
          data.offsets z.1) param.blockLength c
    rw [hblock]
    rfl

private theorem card_filter_range_eq_countP
    (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ,
          ih, hp]

private theorem shifted_prefix_eq_blockAt
    {C : Type*} (y : ℕ → C) (a s r : ℕ) (w : Fin r → C) :
    prefixList (fun j => y (a + (s + j))) r = List.ofFn w ↔
      blockAt y (a + s) r = w := by
  simp only [prefixList, List.ofFn_inj]
  have hfunctions :
      (fun i : Fin r => y (a + (s + i))) = blockAt y (a + s) r := by
    funext i
    simp only [blockAt]
    rw [Nat.add_assoc]
  rw [hfunctions]

private theorem intervalWordCount_eq_filter_card
    {C : Type*} [DecidableEq C]
    (y : ℕ → C) (a T r : ℕ) (w : Fin r → C) :
    intervalWordCount y a T (List.ofFn w) =
      ((Finset.range T).filter fun s =>
        blockAt y (a + s) r = w).card := by
  unfold intervalWordCount wordCount
  simp only [List.length_ofFn]
  have hcount := card_filter_range_eq_countP
    (fun i =>
      decide (prefixList (fun j => y (a + (i + j))) r = List.ofFn w)) T
  simp only [decide_eq_true_eq] at hcount
  calc
    (List.range T).countP (fun i =>
        decide (prefixList (fun j => y (a + (i + j))) r = List.ofFn w)) =
      ((Finset.range T).filter fun i =>
        prefixList (fun j => y (a + (i + j))) r = List.ofFn w).card :=
      hcount.symm
    _ = ((Finset.range T).filter fun s =>
        blockAt y (a + s) r = w).card := by
      apply congrArg Finset.card
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hs, hw⟩
        exact ⟨hs, (shifted_prefix_eq_blockAt y a s r w).mp hw⟩
      · rintro ⟨hs, hw⟩
        exact ⟨hs, (shifted_prefix_eq_blockAt y a s r w).mpr hw⟩

private theorem selectedInternalCount_le_interval {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength)
    (w : Fin r → Fin b × Bool) :
    ((Finset.univ : Finset
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r))).filter fun z =>
      internalWord
        (assignedPairBlock t a param.blockLength param.blocksPerMacro
          data.macroblocks data.offsets data.labels z.1) z.2 hrL = w).card ≤
      intervalWordCount (fun n => (x n, t n)) a T (List.ofFn w) := by
  classical
  let source :=
    (Finset.univ : Finset
      (SelectedBlock data.macroblocks param.blocksPerMacro ×
        Fin (param.blockLength + 1 - r))).filter fun z =>
      internalWord
        (assignedPairBlock t a param.blockLength param.blocksPerMacro
          data.macroblocks data.offsets data.labels z.1) z.2 hrL = w
  let f :
      SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r) → ℕ :=
    selectedInternalOffset param.macroLength param.blockLength r
      (Q := param.blocksPerMacro) hr hrL data.offsets
  let target := (Finset.range T).filter fun s =>
    blockAt (fun n => (x n, t n)) (a + s) r = w
  have hinj : Function.Injective f := by
    dsimp [f]
    exact selectedInternalOffset_injective
      param.macroLength param.blockLength param.blocksPerMacro
      data.macroblocks r
      (lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength)
      param.two_le_blocksPerMacro param.macro_eq hr hrL data.offsets
  have hsubset : source.image f ⊆ target := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨z, hz, rfl⟩
    have hzparts := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_range.mpr (by
        simpa [f, selectedInternalOffset] using
          selectedCellOffset_lt_stage data (selectedInternalCell hr hrL z))
    · calc
        blockAt (fun n => (x n, t n)) (a + f z) r =
            internalWord
              (assignedPairBlock t a param.blockLength param.blocksPerMacro
                data.macroblocks data.offsets data.labels z.1) z.2 hrL := by
          simpa [f] using
            (selectedInternalWindow_eq data filler x hx r hr hrL z)
        _ = w := hzparts.2
  have hcard : source.card = (source.image f).card := by
    rw [Finset.card_image_of_injective _ hinj]
  rw [intervalWordCount_eq_filter_card]
  change source.card ≤ target.card
  calc
    source.card = (source.image f).card := hcard
    _ ≤ target.card := Finset.card_le_card hsubset

private theorem selectedInternalLaw_scaled_le_interval {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T) (hH : 0 < data.macroblocks)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength)
    (w : Fin r → Fin b × Bool) :
    (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) *
      selectedInternalLaw t a param.blockLength param.blocksPerMacro
        data.macroblocks r hrL data.offsets data.labels w ≤
      intervalEmpiricalLaw (fun n => (x n, t n)) a T r w := by
  letI : Nonempty
      (SelectedBlock data.macroblocks param.blocksPerMacro ×
        Fin (param.blockLength + 1 - r)) :=
    selectedInternalDomain_nonempty data.macroblocks
      param.blocksPerMacro param.blockLength r hH
      param.two_le_blocksPerMacro hr hrL
  have hcard :
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcount :=
    selectedInternalCount_le_interval data filler x hx r hr hrL w
  unfold selectedInternalLaw intervalEmpiricalLaw
  have hcancel :
      (Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) *
        (((((Finset.univ : Finset
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r))).filter fun z =>
          internalWord
            (assignedPairBlock t a param.blockLength param.blocksPerMacro
              data.macroblocks data.offsets data.labels z.1) z.2 hrL = w).card : ℕ) : ℝ) /
          (Fintype.card
            (SelectedBlock data.macroblocks param.blocksPerMacro ×
              Fin (param.blockLength + 1 - r)) : ℝ)) =
        (((((Finset.univ : Finset
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r))).filter fun z =>
          internalWord
            (assignedPairBlock t a param.blockLength param.blocksPerMacro
              data.macroblocks data.offsets data.labels z.1) z.2 hrL = w).card : ℕ) : ℝ) /
          (T : ℝ)) := by
    field_simp [hcard, ne_of_gt hTreal]
  rw [hcancel]
  exact (div_le_div_iff_of_pos_right hTreal).2 (Nat.cast_le.mpr hcount)

private theorem sum_card_fibers
    {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    (f : I → D) :
    ∑ d : D, ((Finset.univ : Finset I).filter fun i => f i = d).card =
      Fintype.card I := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem selectedInternalLaw_sum_eq_one {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ)
    (hH : 0 < H) (hQ : 2 ≤ Q) (hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    ∑ w, selectedInternalLaw t a L Q H r hrL offset label w = 1 := by
  classical
  letI : Nonempty (SelectedBlock H Q × Fin (L + 1 - r)) :=
    selectedInternalDomain_nonempty H Q L r hH hQ hr hrL
  have hcountNat :=
    sum_card_fibers (fun z : SelectedBlock H Q × Fin (L + 1 - r) =>
      internalWord (assignedPairBlock t a L Q H offset label z.1)
        z.2 hrL)
  have hcountReal :
      (∑ w : Fin r → A × B,
        ((((Finset.univ : Finset
          (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
          internalWord (assignedPairBlock t a L Q H offset label z.1)
            z.2 hrL = w).card : ℕ) : ℝ)) =
        (Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) : ℝ) := by
    rw [← Nat.cast_sum, hcountNat]
  have hcard :
      (Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold selectedInternalLaw
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, hcountReal, mul_inv_cancel₀ hcard]

private theorem cast_card_filter_eq_sum_ite
    {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
      ∑ i : I, if p i then (1 : ℝ) else 0 := by
  classical
  calc
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
        ∑ i ∈ Finset.univ.filter p, (1 : ℝ) := by simp
    _ = ∑ i : I, if p i then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

private theorem sum_cast_fiber_card_on_event
    {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (f : I → U) (E : U → Prop) [DecidablePred E] :
    (∑ u : U, if E u then
      ((((Finset.univ : Finset I).filter fun i => f i = u).card : ℕ) : ℝ)
      else 0) =
      ((((Finset.univ : Finset I).filter fun i => E (f i)).card : ℕ) : ℝ) := by
  classical
  calc
    (∑ u : U, if E u then
        ((((Finset.univ : Finset I).filter fun i => f i = u).card : ℕ) : ℝ)
        else 0) =
      ∑ u : U, ∑ i : I,
        if E u ∧ f i = u then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [cast_card_filter_eq_sum_ite]
      by_cases hu : E u
      · rw [if_pos hu]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : f i = u <;> simp [hu, hi]
      · rw [if_neg hu]
        symm
        apply Finset.sum_eq_zero
        intro i _
        simp [hu]
    _ = ∑ i : I, ∑ u : U,
        if E u ∧ f i = u then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ i : I, if E (f i) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : E (f i)
      · rw [if_pos hi]
        calc
          (∑ u : U, if E u ∧ f i = u then (1 : ℝ) else 0) =
              ∑ u : U, if u = f i then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hfu : f i = u
            · subst u
              simp [hi]
            · have huf : u ≠ f i := by
                intro h
                exact hfu h.symm
              simp [hfu, huf]
          _ = 1 := by simp
      · rw [if_neg hi]
        apply Finset.sum_eq_zero
        intro u _
        by_cases hfu : f i = u
        · subst u
          simp [hi]
        · simp [hfu]
    _ = ((((Finset.univ : Finset I).filter fun i => E (f i)).card : ℕ) : ℝ) :=
      (cast_card_filter_eq_sum_ite (fun i => E (f i))).symm

private theorem selectedPairLaw_eq_fiberRatio {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (u : Fin L → A × B) :
    selectedPairLaw t a L Q H offset label u =
      (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
        assignedPairBlock t a L Q H offset label j = u).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) := by
  classical
  unfold selectedPairLaw reindexLaw selectedCoordinateLaw
  have hfilter :
      ((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
        label j = ((wordPairEquiv L).symm u).1 ∧
          blockAt t (selectedBlockStart a L Q offset j) L =
            ((wordPairEquiv L).symm u).2) =
      ((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
        assignedPairBlock t a L Q H offset label j = u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change
      (label j = (fun i => (u i).1) ∧
        blockAt t (selectedBlockStart a L Q offset j) L =
          (fun i => (u i).2)) ↔
        assignedPairBlock t a L Q H offset label j = u
    constructor
    · rintro ⟨hlabel, hblock⟩
      funext i
      change
        (label j i,
          blockAt t (selectedBlockStart a L Q offset j) L i) = u i
      rw [hlabel, hblock]
    · intro hpair
      constructor
      · funext i
        have hi := congrFun hpair i
        change
          (label j i,
            blockAt t (selectedBlockStart a L Q offset j) L i) = u i at hi
        simpa using congrArg Prod.fst hi
      · funext i
        have hi := congrFun hpair i
        change
          (label j i,
            blockAt t (selectedBlockStart a L Q offset j) L i) = u i at hi
        simpa using congrArg Prod.snd hi
  rw [hfilter]

private theorem selectedPairLaw_internal_sum {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (j : Fin (L + 1 - r)) (w : Fin r → A × B) :
    (∑ u : Fin L → A × B,
      if internalWord u j hrL = w then
        selectedPairLaw t a L Q H offset label u else 0) =
      (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
        internalWord
          (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) := by
  classical
  calc
    (∑ u : Fin L → A × B,
      if internalWord u j hrL = w then
        selectedPairLaw t a L Q H offset label u else 0) =
      ∑ u : Fin L → A × B,
        if internalWord u j hrL = w then
          (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
            assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ) /
            (Fintype.card (SelectedBlock H Q) : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [selectedPairLaw_eq_fiberRatio]
    _ = (∑ u : Fin L → A × B,
        if internalWord u j hrL = w then
          ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
            assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ)
        else 0) / (Fintype.card (SelectedBlock H Q) : ℝ) := by
      simp only [div_eq_mul_inv]
      calc
        (∑ u : Fin L → A × B,
          if internalWord u j hrL = w then
            ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
              assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ) *
              (Fintype.card (SelectedBlock H Q) : ℝ)⁻¹
          else 0) =
            ∑ u : Fin L → A × B,
              (if internalWord u j hrL = w then
                ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
                  assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ)
              else 0) * (Fintype.card (SelectedBlock H Q) : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : internalWord u j hrL = w <;> simp [hu]
        _ = (∑ u : Fin L → A × B,
              if internalWord u j hrL = w then
                ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
                  assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ)
              else 0) * (Fintype.card (SelectedBlock H Q) : ℝ)⁻¹ := by
          rw [← Finset.sum_mul]
    _ = (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
        internalWord
          (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) := by
      rw [sum_cast_fiber_card_on_event]

private theorem sum_internal_filter_card {I K : Type*}
    [Fintype I] [Fintype K]
    (E : I → K → Prop) [∀ i k, Decidable (E i k)] :
    (∑ k : K,
      ((((Finset.univ : Finset I).filter fun i => E i k).card : ℕ) : ℝ)) =
      ((((Finset.univ : Finset (I × K)).filter fun z =>
        E z.1 z.2).card : ℕ) : ℝ) := by
  classical
  calc
    (∑ k : K,
      ((((Finset.univ : Finset I).filter fun i => E i k).card : ℕ) : ℝ)) =
      ∑ k : K, ∑ i : I, if E i k then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cast_card_filter_eq_sum_ite]
    _ = ∑ i : I, ∑ k : K, if E i k then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ z : I × K, if E z.1 z.2 then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ((((Finset.univ : Finset (I × K)).filter fun z =>
        E z.1 z.2).card : ℕ) : ℝ) :=
      (cast_card_filter_eq_sum_ite (fun z : I × K => E z.1 z.2)).symm

private theorem internalWindowLaw_selectedPair_eq {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (w : Fin r → A × B) :
    internalWindowLaw L r
        (selectedPairLaw t a L Q H offset label) w =
      (((((Finset.univ : Finset
          (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
        internalWord
          (assignedPairBlock t a L Q H offset label z.1) z.2 hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) /
        (L : ℝ) := by
  classical
  unfold internalWindowLaw
  calc
    (∑ j : Fin (L + 1 - r), ∑ u : Fin L → A × B,
        if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w then
          selectedPairLaw t a L Q H offset label u else 0) / (L : ℝ) =
      (∑ j : Fin (L + 1 - r), ∑ u : Fin L → A × B,
        if internalWord u j hrL = w then
          selectedPairLaw t a L Q H offset label u else 0) / (L : ℝ) := by
      apply congrArg (fun q : ℝ => q / (L : ℝ))
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro u _
      have hiff :
          (((List.ofFn u).drop j.val).take r = List.ofFn w) ↔
            internalWord u j hrL = w := by
        rw [segment_eq_internalWord u j hrL]
        simp only [List.ofFn_inj]
      by_cases hsegment : ((List.ofFn u).drop j.val).take r = List.ofFn w
      · have hinternal : internalWord u j hrL = w := hiff.mp hsegment
        rw [if_pos hsegment, if_pos hinternal]
      · have hinternal : internalWord u j hrL ≠ w := by
          intro h
          exact hsegment (hiff.mpr h)
        rw [if_neg hsegment, if_neg hinternal]
    _ = (∑ j : Fin (L + 1 - r),
        (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
          internalWord
            (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ) /
          (Fintype.card (SelectedBlock H Q) : ℝ))) / (L : ℝ) := by
      apply congrArg (fun q : ℝ => q / (L : ℝ))
      apply Finset.sum_congr rfl
      intro j _
      exact selectedPairLaw_internal_sum t a L Q H r hrL
        offset label j w
    _ = ((∑ j : Fin (L + 1 - r),
        ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
          internalWord
            (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ)) /
          (Fintype.card (SelectedBlock H Q) : ℝ)) / (L : ℝ) := by
      apply congrArg (fun q : ℝ => q / (L : ℝ))
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    _ = (((((Finset.univ : Finset
          (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
        internalWord
          (assignedPairBlock t a L Q H offset label z.1) z.2 hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) / (L : ℝ) := by
      rw [sum_internal_filter_card]

private theorem selectedInternalLaw_eq_rescaled_internalWindow {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ)
    (hH : 0 < H) (hL : 0 < L) (hQ : 2 ≤ Q)
    (_hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    selectedInternalLaw t a L Q H r hrL offset label =
      fun w =>
        (L : ℝ) / ((L + 1 - r : ℕ) : ℝ) *
          internalWindowLaw L r
            (selectedPairLaw t a L Q H offset label) w := by
  classical
  letI : Nonempty (SelectedBlock H Q) :=
    ⟨⟨⟨0, hH⟩, ⟨0, by omega⟩⟩⟩
  have hblock : (Fintype.card (SelectedBlock H Q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hwindowNat : 0 < L + 1 - r := by omega
  have hwindow : ((L + 1 - r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwindowNat)
  funext w
  have hmap := internalWindowLaw_selectedPair_eq
    t a L Q H r hrL offset label w
  unfold selectedInternalLaw
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hmap]
  field_simp [hblock, hLreal, hwindow]

private theorem finiteLOne_const_mul {D : Type*} [Fintype D]
    (c : ℝ) (hc : 0 ≤ c) (p q : D → ℝ) :
    finiteLOne (fun d => c * p d) (fun d => c * q d) =
      c * finiteLOne p q := by
  classical
  unfold finiteLOne
  calc
    (∑ d : D, |c * p d - c * q d|) =
      ∑ d : D, c * |p d - q d| := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ = c * ∑ d : D, |p d - q d| := by
      rw [Finset.mul_sum]

private theorem law_eq_rescaled_internalWindow {C : Type*}
    [Fintype C] [DecidableEq C]
    (ν : BlockFamily C) (L r : ℕ)
    (hL : 0 < L) (hr : 1 ≤ r) (hrL : r ≤ L) :
    ν.law r =
      fun w => (L : ℝ) / ((L + 1 - r : ℕ) : ℝ) *
        internalWindowLaw L r (ν.law L) w := by
  have hwindowNat : 0 < L + 1 - r := by omega
  have hwindow : ((L + 1 - r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwindowNat)
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  funext w
  have hstat := congrFun
    (stationary_internalWindow_average ν L r hL hr hrL) w
  rw [hstat]
  field_simp [hwindow, hLreal]

private theorem selectedInternalDomain_card_le_stage {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength) :
    Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) ≤ T := by
  calc
    Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) =
      data.macroblocks * (param.blocksPerMacro - 1) *
        (param.blockLength + 1 - r) :=
      selectedInternalDomain_card _ _ _ _
    _ ≤ data.macroblocks * (param.blocksPerMacro - 1) *
        param.blockLength := by
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ data.macroblocks * param.blocksPerMacro * param.blockLength := by
      exact Nat.mul_le_mul_right param.blockLength
        (Nat.mul_le_mul_left data.macroblocks (by omega))
    _ = data.macroblocks * param.macroLength := by
      rw [param.macro_eq]
      ring
    _ ≤ T := by
      rw [data.macroblocks_eq]
      exact Nat.div_mul_le_self T param.macroLength

private theorem selectedBlockCells_card_le_stage {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param) :
    Fintype.card (SelectedBlock data.macroblocks param.blocksPerMacro) *
        param.blockLength ≤ T := by
  calc
    Fintype.card (SelectedBlock data.macroblocks param.blocksPerMacro) *
        param.blockLength =
      data.macroblocks * (param.blocksPerMacro - 1) *
        param.blockLength := by rw [selectedBlock_card]
    _ ≤ data.macroblocks * param.blocksPerMacro * param.blockLength := by
      exact Nat.mul_le_mul_right param.blockLength
        (Nat.mul_le_mul_left data.macroblocks (by omega))
    _ = data.macroblocks * param.macroLength := by
      rw [param.macro_eq]
      ring
    _ ≤ T := by
      rw [data.macroblocks_eq]
      exact Nat.div_mul_le_self T param.macroLength

private theorem StageAssignmentData.scaled_internal_error_le {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T) (hH : 0 < data.macroblocks)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength) :
    (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) *
      finiteLOne
        (selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels)
        (ν.law r) ≤
      9 * β := by
  let c : ℝ :=
    (param.blockLength : ℝ) /
      ((param.blockLength + 1 - r : ℕ) : ℝ)
  let d : ℝ :=
    (Fintype.card
      (SelectedBlock data.macroblocks param.blocksPerMacro ×
        Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ)
  let lam := selectedPairLaw t a param.blockLength param.blocksPerMacro
    data.macroblocks data.offsets data.labels
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hwindowNat : 0 < param.blockLength + 1 - r := by omega
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hselected :
      selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels =
        fun w => c * internalWindowLaw param.blockLength r lam w := by
    dsimp [c, lam]
    exact selectedInternalLaw_eq_rescaled_internalWindow
      t a param.blockLength param.blocksPerMacro data.macroblocks r
      hH hL param.two_le_blocksPerMacro hr hrL data.offsets data.labels
  have htarget :
      ν.law r =
        fun w => c * internalWindowLaw param.blockLength r
          (ν.law param.blockLength) w := by
    dsimp [c]
    exact law_eq_rescaled_internalWindow ν param.blockLength r hL hr hrL
  have hscaled :
      finiteLOne
        (selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels)
        (ν.law r) =
      c * finiteLOne
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength)) := by
    rw [hselected, htarget]
    exact finiteLOne_const_mul c hc _ _
  have hcontract :=
    internalWindowMap_lOne_contraction param.blockLength r hL hr hrL
      lam (ν.law param.blockLength)
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hwindow :
      ((param.blockLength + 1 - r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwindowNat)
  have hdc :
      d * c =
        ((Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro) *
            param.blockLength : ℕ) : ℝ) / (T : ℝ) := by
    dsimp [d, c]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp [hwindow, ne_of_gt hTreal]
  have hdc_le : d * c ≤ 1 := by
    rw [hdc]
    apply (div_le_one hTreal).2
    exact_mod_cast selectedBlockCells_card_le_stage data
  calc
    d * finiteLOne
        (selectedInternalLaw t a param.blockLength param.blocksPerMacro
          data.macroblocks r hrL data.offsets data.labels)
        (ν.law r) =
      (d * c) * finiteLOne
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength)) := by
      rw [hscaled]
      ring
    _ ≤ finiteLOne
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength)) := by
      have hnonneg := finiteLOne_nonneg
        (internalWindowLaw param.blockLength r lam)
        (internalWindowLaw param.blockLength r
          (ν.law param.blockLength))
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdc_le hnonneg
    _ ≤ finiteLOne lam (ν.law param.blockLength) := hcontract
    _ ≤ 9 * β := data.selected_pair_close

private theorem coreDeletionFraction_le
    (T L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hT : 0 < T) (hfloor : H = T / (Q * L)) :
    ((T - H * ((Q - 1) * L) : ℕ) : ℝ) / (T : ℝ) ≤
      (1 : ℝ) / Q + ((Q * L : ℕ) : ℝ) / T := by
  let M := Q * L
  let C := (Q - 1) * L
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (by omega) hL
  have hMsplit : M = C + L := by
    dsimp [M, C]
    nth_rewrite 1 [show Q = (Q - 1) + 1 by omega]
    rw [Nat.add_mul, one_mul]
  have hlower : H * M ≤ T := by
    rw [hfloor]
    exact Nat.div_mul_le_self T M
  have hdecomp : T = T % M + H * M := by
    calc
      T = T % M + M * (T / M) := (Nat.mod_add_div T M).symm
      _ = T % M + H * M := by rw [← hfloor, Nat.mul_comm]
  have hmod : T % M < M := Nat.mod_lt T hM
  have hupper : T ≤ H * M + M := by omega
  have hsplit : H * M = H * C + H * L := by
    rw [hMsplit, Nat.mul_add]
  have hsmall : H * C ≤ T := by omega
  have hdeleted : T - H * C ≤ H * L + M := by omega
  have hdeletedReal :
      ((T - H * C : ℕ) : ℝ) ≤
        ((H * L : ℕ) : ℝ) + (M : ℝ) := by
    exact_mod_cast hdeleted
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hQreal : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcrossNat : Q * (H * L) ≤ T := by
    calc
      Q * (H * L) = H * M := by
        dsimp [M]
        ring
      _ ≤ T := hlower
  have hcrossReal :
      (Q : ℝ) * ((H * L : ℕ) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hcrossNat
  have hHLratio :
      ((H * L : ℕ) : ℝ) / (T : ℝ) ≤ (1 : ℝ) / (Q : ℝ) := by
    have hdiv :
        ((H * L : ℕ) : ℝ) ≤ (T : ℝ) / (Q : ℝ) := by
      apply (le_div_iff₀ hQreal).2
      simpa [mul_comm] using hcrossReal
    apply (div_le_iff₀ hTreal).2
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  change ((T - H * C : ℕ) : ℝ) / (T : ℝ) ≤
    (1 : ℝ) / Q + (M : ℝ) / T
  calc
    ((T - H * C : ℕ) : ℝ) / (T : ℝ) ≤
        (((H * L : ℕ) : ℝ) + (M : ℝ)) / (T : ℝ) :=
      (div_le_div_iff_of_pos_right hTreal).2 hdeletedReal
    _ = ((H * L : ℕ) : ℝ) / (T : ℝ) + (M : ℝ) / (T : ℝ) := by
      rw [add_div]
    _ ≤ (1 : ℝ) / (Q : ℝ) + (M : ℝ) / (T : ℝ) :=
      add_le_add_left hHLratio _

private theorem StageAssignmentData.uncovered_weight_le {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T)
    (hmacro : (param.macroLength : ℝ) / (T : ℝ) ≤ β)
    (r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    1 -
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) ≤
      3 * β := by
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hrL : r ≤ param.blockLength := hrR.trans param.resolution_le
  have hdomain := selectedInternalDomain_card_le_stage data r hr hrL
  have hcells := selectedBlockCells_card_le_stage data
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdomainCast :
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hdomain
  have honeSub :
      1 -
        (Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) =
        ((T - Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r)) : ℕ) : ℝ) / (T : ℝ) := by
    rw [Nat.cast_sub hdomain]
    field_simp [ne_of_gt hTreal]
  have hwindowSplit :
      param.blockLength + 1 - r + (r - 1) = param.blockLength := by
    omega
  have hmissingNat :
      T - data.macroblocks * (param.blocksPerMacro - 1) *
          (param.blockLength + 1 - r) =
        (T - data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength)) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) := by
    have hbaseEdge :
        data.macroblocks * (param.blocksPerMacro - 1) *
            (param.blockLength + 1 - r) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) =
        data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength) := by
      calc
        data.macroblocks * (param.blocksPerMacro - 1) *
              (param.blockLength + 1 - r) +
            data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) =
          (data.macroblocks * (param.blocksPerMacro - 1)) *
            ((param.blockLength + 1 - r) + (r - 1)) := by
              rw [Nat.mul_add]
        _ = (data.macroblocks * (param.blocksPerMacro - 1)) *
            param.blockLength := by rw [hwindowSplit]
        _ = data.macroblocks * ((param.blocksPerMacro - 1) *
            param.blockLength) := by rw [Nat.mul_assoc]
    have hcore :
        data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength) ≤ T := by
      simpa [selectedBlock_card, Nat.mul_assoc] using hcells
    have hsum :
        data.macroblocks * (param.blocksPerMacro - 1) *
              (param.blockLength + 1 - r) +
            data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) ≤ T := by
      rw [hbaseEdge]
      exact hcore
    have hedgeLe :
        data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) ≤
          T - data.macroblocks * (param.blocksPerMacro - 1) *
            (param.blockLength + 1 - r) := by
      apply Nat.le_sub_of_add_le
      simpa [Nat.add_comm] using hsum
    calc
      T - data.macroblocks * (param.blocksPerMacro - 1) *
          (param.blockLength + 1 - r) =
        (T - data.macroblocks * (param.blocksPerMacro - 1) *
            (param.blockLength + 1 - r) -
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1)) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) :=
        (Nat.sub_add_cancel hedgeLe).symm
      _ = (T -
          (data.macroblocks * (param.blocksPerMacro - 1) *
              (param.blockLength + 1 - r) +
            data.macroblocks * (param.blocksPerMacro - 1) * (r - 1))) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) := by
        rw [Nat.sub_sub]
      _ = (T - data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength)) +
          data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) := by
        rw [hbaseEdge]
  have hfloor :
      data.macroblocks =
        T / (param.blocksPerMacro * param.blockLength) := by
    calc
      data.macroblocks = T / param.macroLength := data.macroblocks_eq
      _ = T / (param.blocksPerMacro * param.blockLength) := by
        rw [param.macro_eq]
  have hcoreFraction :=
    coreDeletionFraction_le T param.blockLength param.blocksPerMacro
      data.macroblocks hL param.two_le_blocksPerMacro hT hfloor
  have hedgeRatio :
      ((data.macroblocks * (param.blocksPerMacro - 1) *
          (r - 1) : ℕ) : ℝ) / (T : ℝ) ≤
        ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) := by
    have hcells' :
        data.macroblocks * (param.blocksPerMacro - 1) *
          param.blockLength ≤ T := by
      simpa [selectedBlock_card] using hcells
    have hmul := Nat.mul_le_mul_right (r - 1) hcells'
    have hmul' :
        data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) *
            param.blockLength ≤
          (r - 1) * T := by
      calc
        data.macroblocks * (param.blocksPerMacro - 1) * (r - 1) *
            param.blockLength =
          (data.macroblocks * (param.blocksPerMacro - 1) *
            param.blockLength) * (r - 1) := by ring
        _ ≤ T * (r - 1) := hmul
        _ = (r - 1) * T := by rw [Nat.mul_comm]
    apply (div_le_div_iff₀ hTreal (Nat.cast_pos.mpr hL)).2
    exact_mod_cast hmul'
  have hedgeParam :
      ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) ≤ β := by
    have hcast : ((r - 1 : ℕ) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hinv : 0 ≤ ((param.blockLength : ℝ)⁻¹) :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hratio :
        ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) ≤
          ((R - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hcast hinv
    exact hratio.trans param.edge_le
  rw [honeSub, selectedInternalDomain_card, hmissingNat, Nat.cast_add, add_div]
  have hmacroRewritten :
      (((param.blocksPerMacro * param.blockLength : ℕ) : ℝ) / (T : ℝ)) ≤ β := by
    rw [← param.macro_eq]
    exact hmacro
  calc
    ((T - data.macroblocks * ((param.blocksPerMacro - 1) *
          param.blockLength) : ℕ) : ℝ) / (T : ℝ) +
        ((data.macroblocks * (param.blocksPerMacro - 1) *
          (r - 1) : ℕ) : ℝ) / (T : ℝ) ≤
      ((1 : ℝ) / param.blocksPerMacro +
        (((param.blocksPerMacro * param.blockLength : ℕ) : ℝ) / (T : ℝ))) +
        ((r - 1 : ℕ) : ℝ) / (param.blockLength : ℝ) :=
      add_le_add hcoreFraction hedgeRatio
    _ ≤ β + β + β := by
      exact add_le_add
        (add_le_add param.reciprocal_blocks_le hmacroRewritten)
        hedgeParam
    _ = 3 * β := by ring

private theorem finiteLOne_le_scaled_restriction
    {D : Type*} [Fintype D]
    (p q s : D → ℝ) (d : ℝ)
    (_hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z)
    (hp1 : ∑ z, p z = 1) (hq1 : ∑ z, q z = 1)
    (hs1 : ∑ z, s z = 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hsub : ∀ z, d * s z ≤ p z) :
    finiteLOne p q ≤ d * finiteLOne s q + 2 * (1 - d) := by
  classical
  have hpoint (z : D) :
      |p z - q z| ≤
        d * |s z - q z| + (p z - d * s z) + (1 - d) * q z := by
    have hres : 0 ≤ p z - d * s z := sub_nonneg.mpr (hsub z)
    have htail : 0 ≤ (1 - d) * q z :=
      mul_nonneg (sub_nonneg.mpr hd1) (hq0 z)
    have hid :
        p z - q z =
          d * (s z - q z) + ((p z - d * s z) - (1 - d) * q z) := by
      ring
    rw [hid]
    calc
      |d * (s z - q z) + ((p z - d * s z) - (1 - d) * q z)| ≤
          |d * (s z - q z)| +
            |(p z - d * s z) - (1 - d) * q z| := abs_add_le _ _
      _ ≤ |d * (s z - q z)| +
          (|p z - d * s z| + |(1 - d) * q z|) := by
        gcongr
        exact abs_sub _ _
      _ = d * |s z - q z| + (p z - d * s z) +
          (1 - d) * q z := by
        rw [abs_mul, abs_of_nonneg hd0, abs_of_nonneg hres,
          abs_of_nonneg htail]
        ring
  unfold finiteLOne
  calc
    (∑ z : D, |p z - q z|) ≤
      ∑ z : D,
        (d * |s z - q z| + (p z - d * s z) + (1 - d) * q z) :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = (∑ z : D, d * |s z - q z|) +
        ((∑ z : D, p z) - ∑ z : D, d * s z) +
        ∑ z : D, (1 - d) * q z := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    _ = d * (∑ z : D, |s z - q z|) +
        ((∑ z : D, p z) - d * (∑ z : D, s z)) +
        (1 - d) * (∑ z : D, q z) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = d * (∑ z : D, |s z - q z|) + 2 * (1 - d) := by
      rw [hp1, hs1, hq1]
      ring

/-- The finite word painted on a valid stage has pair empirical laws within
`15β` of the prescribed joining at every resolution up to `R`. This is the
pair-law conclusion of the finite stage-painting lemma in Kamae (1973),
Theorem 3, p. 139, finite painting lemma 15. -/
theorem StageAssignmentData.pair_lOne_le {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T)
    (hmacro : (param.macroLength : ℝ) / (T : ℝ) ≤ β)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    finiteLOne
        (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
        (ν.law r) ≤
      15 * β := by
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hrL : r ≤ param.blockLength := hrR.trans param.resolution_le
  by_cases hH : 0 < data.macroblocks
  · let d : ℝ :=
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ)
    let s : (Fin r → Fin b × Bool) → ℝ :=
      selectedInternalLaw t a param.blockLength param.blocksPerMacro
        data.macroblocks r hrL data.offsets data.labels
    have hp0 : ∀ w, 0 ≤
        intervalEmpiricalLaw (fun i => (x i, t i)) a T r w :=
      fun w => intervalEmpiricalLaw_nonneg _ _ _ _ _
    have hq0 : ∀ w, 0 ≤ ν.law r w := ν.nonneg r
    have hp1 :
        ∑ w, intervalEmpiricalLaw (fun i => (x i, t i)) a T r w = 1 :=
      intervalEmpiricalLaw_sum_eq_one _ a hT r
    have hq1 : ∑ w, ν.law r w = 1 := ν.normalized r
    have hs1 : ∑ w, s w = 1 := by
      dsimp [s]
      exact selectedInternalLaw_sum_eq_one t a param.blockLength
        param.blocksPerMacro data.macroblocks r hH
        param.two_le_blocksPerMacro hr hrL data.offsets data.labels
    have hd0 : 0 ≤ d := by
      dsimp [d]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hd1 : d ≤ 1 := by
      dsimp [d]
      apply (div_le_one (Nat.cast_pos.mpr hT)).2
      exact_mod_cast selectedInternalDomain_card_le_stage data r hr hrL
    have hsub : ∀ w, d * s w ≤
        intervalEmpiricalLaw (fun i => (x i, t i)) a T r w := by
      intro w
      dsimp [d, s]
      exact selectedInternalLaw_scaled_le_interval
        data hT hH filler x hx r hr hrL w
    have hbase := finiteLOne_le_scaled_restriction
      (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
      (ν.law r) s d hp0 hq0 hp1 hq1 hs1 hd0 hd1 hsub
    have hcontrolled : d * finiteLOne s (ν.law r) ≤ 9 * β := by
      dsimp [d, s]
      exact data.scaled_internal_error_le hT hH r hr hrL
    have huncovered := data.uncovered_weight_le hT hmacro r hr hrR
    calc
      finiteLOne
          (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
          (ν.law r) ≤
        d * finiteLOne s (ν.law r) + 2 * (1 - d) := hbase
      _ ≤ 9 * β + 2 * (3 * β) :=
        add_le_add hcontrolled
          (mul_le_mul_of_nonneg_left huncovered (by norm_num))
      _ = 15 * β := by ring
  · have hHzero : data.macroblocks = 0 := Nat.eq_zero_of_not_pos hH
    have hM : 0 < param.macroLength := by
      rw [param.macro_eq]
      have hQ : 0 < param.blocksPerMacro :=
        lt_of_lt_of_le (by norm_num) param.two_le_blocksPerMacro
      exact Nat.mul_pos hQ hL
    have hfloor : T / param.macroLength = 0 := by
      rw [← data.macroblocks_eq, hHzero]
    have hdecomp : T = T % param.macroLength := by
      calc
        T = T % param.macroLength +
            param.macroLength * (T / param.macroLength) :=
          (Nat.mod_add_div T param.macroLength).symm
        _ = T % param.macroLength := by rw [hfloor]; simp
    have hTltM : T < param.macroLength := by
      rw [hdecomp]
      exact Nat.mod_lt T hM
    have hcast : (T : ℝ) < (param.macroLength : ℝ) := by
      exact_mod_cast hTltM
    have hratio :
        (1 : ℝ) < (param.macroLength : ℝ) / (T : ℝ) := by
      apply (lt_div_iff₀ (Nat.cast_pos.mpr hT)).2
      simpa using hcast
    have hβlarge : 1 < β := lt_of_lt_of_le hratio hmacro
    have htwo := finiteLOne_le_two_of_probability
      (intervalEmpiricalLaw (fun i => (x i, t i)) a T r)
      (ν.law r)
      (fun w => intervalEmpiricalLaw_nonneg _ _ _ _ _)
      (ν.nonneg r)
      (intervalEmpiricalLaw_sum_eq_one _ a hT r)
      (ν.normalized r)
    exact htwo.trans (by linarith)

end

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.StageAssignmentData.pair_lOne_le
