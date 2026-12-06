module
public import Agafonov.Holzer.LayerGapProjectionRows
@[expose] public section

/-! # Indexed configuration-word literal projection

Holzer (2002), Lemma 7. The rectangular configuration rows, phase
dispatch, and three-bit token selector are all fixed arithmetic
expressions in the input length and output address. -/

namespace Agafonov.Holzer

noncomputable section

open scoped Classical

private def moveNumber (n p : ℕ) : HolzerDir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => if p + 1 < n + 2 then p + 1 else p

private theorem moveNumber_exact {n : ℕ} (p : Fin (n + 2)) (m : HolzerDir) :
    moveNumber n p.val m = (layerGapMovePosition p m).val := by
  cases m with
  | left => rfl
  | stay => rfl
  | right =>
      by_cases h : p.val + 1 < n + 2
      <;> simp [moveNumber, layerGapMovePosition, h]

private def enabledCode {k q : ℕ} (M : HolzerMachine Bool k q)
    (a : HolzerAction k q) (s : Fin q) (v : HolzerView Bool k) : ℕ := by
  classical
  exact if HolzerEnabled M.instruction s v a then 1 else 0

private def blockedCode {k q : ℕ} (M : HolzerMachine Bool k q)
    (s : Fin q) (v : HolzerView Bool k) : ℕ := by
  classical
  exact if (¬ ∃ a, HolzerEnabled M.instruction s v a) ∧ s ∈ M.final then 1 else 0

private def initRow {k q : ℕ} (M : HolzerMachine Bool k q) (n : ℕ) : ℕ :=
  rowPack n M.start.val (fun _ : Fin k => 1) (fun _ => 0) 0

private def readRow (k n r : ℕ) (i : Fin k) (b : Bool) : ℕ :=
  rowPack n (rowState k n r) (rowPos k n r)
    (fun j => if j = i then (if b then 1 else 0) else rowBit k r j) 0

private def chooseRow {k q : ℕ} (n r : ℕ) (a : HolzerAction k q) : ℕ :=
  rowPack n a.1.val
    (fun i => moveNumber n (rowPos k n r i) (a.2 i)) (fun _ => 0) 1

private def finishRow (k n r : ℕ) : ℕ :=
  rowPack n (rowState k n r) (rowPos k n r) (fun _ => 0) 0

private def edgeFlag {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (p : LayerGapConfigPhase k q) (n r j : ℕ) (b : Bool) : ℕ :=
  if r = 0 then
    if j = (match p with | .init => initRow M n | _ => 0) then 1 else 0
  else
    match p with
    | .init => 0
    | .read i =>
        if j = (if rowMode k r = 0 then readRow k n r i b else r) then 1 else 0
    | .choose a =>
        if rowMode k r = 0 then
          if tableLookup (enabledCode M a) n r = 1 then
            if det then (if j = chooseRow n r a then 1 else 0)
            else if j = r then 1 else if j = chooseRow n r a then 1 else 0
          else if j = r then 1 else 0
        else if j = r then 1 else 0
    | .finish =>
        if rowMode k r = 0 then
          if tableLookup (blockedCode M) n r = 1 then (if j = 0 then 1 else 0) else 0
        else if j = finishRow k n r then 1 else 0

private theorem ixFlag (h : HolzerIndexedArithmeticStatement) {r k q : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool)
    (p : LayerGapConfigPhase k q) (bit : Bool)
    {N R J : (Fin r → ℕ) → ℕ}
    (hn : LIndexed r N) (hr : LIndexed r R) (hj : LIndexed r J) :
    LIndexed r (fun a => edgeFlag M det p (N a) (R a) (J a) bit) := by
  have hs := ixState (k := k) h hn hr
  have hp := ixPos (k := k) h hn hr
  have hm := ixMode (k := k) h hr
  cases p with
  | init =>
      have hi : LIndexed r (fun a => initRow M (N a)) := by
        unfold initRow
        exact ixPack h hn (ixConst h) (ixConst h)
          (fun _ => ixConst h) (fun _ => ixConst h)
      dsimp [edgeFlag]
      gap_arith h
  | read i =>
      have hi : LIndexed r (fun a => readRow k (N a) (R a) i bit) := by
        unfold readRow
        apply ixPack h hn hs (ixConst h) hp
        intro j
        by_cases he : j = i
        · simp only [he, ite_eq_left]
          exact ixConst h
        · simp only [he, ite_false]
          exact ixBit h hr j
      dsimp [edgeFlag]
      gap_arith h
  | choose act =>
      have hi : LIndexed r (fun a => chooseRow (N a) (R a) act) := by
        unfold chooseRow
        apply ixPack h hn (ixConst h) (ixConst h) _ (fun _ => ixConst h)
        intro i
        have hv := hp i
        cases he : act.2 i <;> simp only [moveNumber] <;> gap_arith h
      have he := ixTable h (enabledCode M act) hn hr
      cases det <;> dsimp [edgeFlag] <;> gap_arith h
  | finish =>
      have hi : LIndexed r (fun a => finishRow k (N a) (R a)) := by
        unfold finishRow
        exact ixPack h hn hs (ixConst h) hp (fun _ => ixConst h)
      have he := ixTable h (blockedCode M) hn hr
      dsimp [edgeFlag]
      gap_arith h

private theorem slot_eq_number {k q n : ℕ}
    (j : Fin (layerGapConfigWidth k q n)) (s : LayerGapConfigSlot k q n) :
    j.val = (layerGapSlotEquiv k q n s).val ↔
      (layerGapSlotEquiv k q n).symm j = s := by
  constructor
  · intro h
    rw [Fin.ext h, Equiv.symm_apply_apply]
  · intro h
    rw [← h, Equiv.apply_symm_apply]

private theorem slot_accept_number {k q n : ℕ} :
    (layerGapSlotEquiv k q n
      (layerGapAcceptSlot : LayerGapConfigSlot k q n)).val = 0 :=
  rfl

private theorem flag_slot {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (p : LayerGapConfigPhase k q)
    (s : LayerGapConfigSlot k q n)
    (j : Fin (layerGapConfigWidth k q n)) (b : Bool) :
    edgeFlag M det p n (layerGapSlotEquiv k q n s).val j.val b =
      (if (layerGapSlotEquiv k q n).symm j ∈
        layerGapSuccessors M det p s b then 1 else 0) := by
  classical
  have hjv : ∀ t : LayerGapConfigSlot k q n,
      j.val = (layerGapSlotEquiv k q n t).val ↔
        (layerGapSlotEquiv k q n).symm j = t := fun t => slot_eq_number j t
  cases s with
  | inl a =>
      have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
      subst a
      have hz : (layerGapSlotEquiv k q n (.inl 0)).val = 0 := rfl
      have hi :
          initRow M n =
            (layerGapSlotEquiv k q n
              (layerGapLive (HolzerInitial M.start))).val := rfl
      have hj0 : j.val = 0 ↔ (layerGapSlotEquiv k q n).symm j = Sum.inl 0 := by
        have := hjv (Sum.inl 0)
        rwa [hz] at this
      have hji : j.val = initRow M n ↔
          (layerGapSlotEquiv k q n).symm j = layerGapLive (HolzerInitial M.start) := by
        rw [hi]
        exact hjv _
      rw [hz]
      cases p
      · simp [edgeFlag, layerGapSuccessors, hji]
      · simp [edgeFlag, layerGapSuccessors, hj0]
      · simp [edgeFlag, layerGapSuccessors, hj0]
      · simp [edgeFlag, layerGapSuccessors, hj0]
  | inr s =>
      obtain ⟨c, v, m⟩ := s
      obtain ⟨hs, hp, hb, hm⟩ := slot_decodes c v m
      have hn := slot_nonzero c v m
      have hjr := hjv (Sum.inr (c, v, m))
      generalize hr : (layerGapSlotEquiv k q n (.inr (c, v, m))).val = r at hs hp hb hm hn hjr ⊢
      cases p with
      | init =>
          simp [edgeFlag, hn, layerGapSuccessors]
      | read i =>
          have hrow : readRow k n r i b =
              (layerGapSlotEquiv k q n
                (layerGapPending c (Function.update v i (if b then 1 else 0)))).val := by
            unfold readRow
            rw [hs]
            have hpos : rowPos k n r = fun i => (c.pos i).val := funext hp
            have hbuf :
                (fun j => if j = i then (if b then 1 else 0) else rowBit k r j) =
                (fun j => (Function.update v i (if b then 1 else 0) j).val) := by
              funext j
              by_cases hj : j = i
              · subst j
                cases b <;> simp [Function.update_self]
              · simp [hj, hb]
            rw [hpos, hbuf]
            rfl
          by_cases h : m = 0
          · subst m
            have hm0 : rowMode k r = 0 := by simpa using hm
            have hjp : j.val = readRow k n r i b ↔
                (layerGapSlotEquiv k q n).symm j =
                  layerGapPending c (Function.update v i (if b then 1 else 0)) := by
              rw [hrow]
              exact hjv _
            simp [edgeFlag, hn, hm0, hjp, layerGapSuccessors]
          · have hm1 : rowMode k r ≠ 0 := by
              rw [hm]
              exact fun e => h (Fin.ext e)
            simp [edgeFlag, hn, hm1, hjr, h, layerGapSuccessors]
      | choose a =>
          have hrow : chooseRow n r a =
              (layerGapSlotEquiv k q n
                (layerGapSelected (layerGapMoveConfig c a))).val := by
            unfold chooseRow
            have he :
                (fun i => moveNumber n (rowPos k n r i) (a.2 i)) =
                (fun i => ((layerGapMoveConfig c a).pos i).val) := by
              funext i
              rw [hp i]
              exact moveNumber_exact (c.pos i) (a.2 i)
            rw [he]
            rfl
          have he := table_slot (enabledCode M a) c v m
          rw [hr] at he
          by_cases hz : m = 0
          · subst m
            have hm0 : rowMode k r = 0 := by simpa using hm
            have hjs : j.val = chooseRow n r a ↔
                (layerGapSlotEquiv k q n).symm j =
                  layerGapSelected (layerGapMoveConfig c a) := by
              rw [hrow]
              exact hjv _
            have hjp : j.val = r ↔
                (layerGapSlotEquiv k q n).symm j = layerGapPending c v := hjr
            by_cases ha :
                HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a
            · have he1 : tableLookup (enabledCode M a) n r = 1 := by
                rw [he]
                simp [enabledCode, ha]
              cases det
              · by_cases hP : (layerGapSlotEquiv k q n).symm j = layerGapPending c v <;>
                  by_cases hQ : (layerGapSlotEquiv k q n).symm j =
                    layerGapSelected (layerGapMoveConfig c a) <;>
                  simp [edgeFlag, hn, hm0, he1, hjs, hjp, hP, hQ, layerGapSuccessors, ha]
              · simp [edgeFlag, hn, hm0, he1, hjs, layerGapSuccessors, ha]
            · have he1 : tableLookup (enabledCode M a) n r ≠ 1 := by
                rw [he]
                simp [enabledCode, ha]
              simp [edgeFlag, hn, hm0, he1, hjp, layerGapSuccessors, ha]
          · have hm1 : rowMode k r ≠ 0 := by
              rw [hm]
              exact fun e => hz (Fin.ext e)
            simp [edgeFlag, hn, hm1, hjr, hz, layerGapSuccessors]
      | finish =>
          have hrow : finishRow k n r =
              (layerGapSlotEquiv k q n (layerGapLive c)).val := by
            unfold finishRow
            rw [hs, show rowPos k n r = (fun i => (c.pos i).val) from funext hp]
            rfl
          have he := table_slot (blockedCode M) c v m
          rw [hr] at he
          by_cases hz : m = 0
          · subst m
            have hm0 : rowMode k r = 0 := by simpa using hm
            have hja : j.val = 0 ↔
                (layerGapSlotEquiv k q n).symm j = layerGapAcceptSlot := by
              have := hjv layerGapAcceptSlot
              rwa [slot_accept_number] at this
            by_cases ha :
                (¬ ∃ a, HolzerEnabled M.instruction c.state
                  (layerGapBufferedView c v) a) ∧ c.state ∈ M.final
            · have he1 : tableLookup (blockedCode M) n r = 1 := by
                rw [he]
                simp only [blockedCode]
                rw [ite_eq_left ha]
              have hsucc : layerGapSuccessors M det .finish
                  (Sum.inr (c, v, 0) : LayerGapConfigSlot k q n) b =
                    [layerGapAcceptSlot] := by
                simp only [layerGapSuccessors]
                rw [ite_eq_left trivial, ite_eq_left ha]
              simp [edgeFlag, hn, hm0, he1, hja, hsucc]
            · have he1 : tableLookup (blockedCode M) n r ≠ 1 := by
                rw [he]
                simp only [blockedCode]
                rw [ite_eq_right ha]
                omega
              have hsucc : layerGapSuccessors M det .finish
                  (Sum.inr (c, v, 0) : LayerGapConfigSlot k q n) b = [] := by
                simp only [layerGapSuccessors]
                rw [ite_eq_left trivial, ite_eq_right ha]
              simp [edgeFlag, hn, hm0, he1, hsucc]
          · have hm1 : rowMode k r ≠ 0 := by
              rw [hm]
              exact fun e => hz (Fin.ext e)
            have hjl : j.val = finishRow k n r ↔
                (layerGapSlotEquiv k q n).symm j = layerGapLive c := by
              rw [hrow]
              exact hjv _
            simp [edgeFlag, hn, hm1, hjl, hz, layerGapSuccessors]

private theorem flag_exact {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (p : LayerGapConfigPhase k q)
    (r j : Fin (layerGapConfigWidth k q n)) (b : Bool) :
    edgeFlag M det p n r.val j.val b =
      (if (layerGapSlotEquiv k q n).symm j ∈
        layerGapSuccessors M det p ((layerGapSlotEquiv k q n).symm r) b then 1 else 0) := by
  simpa only [Equiv.apply_symm_apply] using
    flag_slot M det p ((layerGapSlotEquiv k q n).symm r) j b

private def queryCell {k q : ℕ} (p : LayerGapConfigPhase k q) (n r : ℕ) : ℕ :=
  match p with
  | .read i => if r = 0 then 0 else rowPos k n r i
  | _ => 0

private theorem ixQuery (h : HolzerIndexedArithmeticStatement) {r k q : ℕ}
    (p : LayerGapConfigPhase k q)
    {N R : (Fin r → ℕ) → ℕ}
    (hn : LIndexed r N) (hr : LIndexed r R) :
    LIndexed r (fun a => queryCell p (N a) (R a)) := by
  cases p with
  | init => exact ixConst h
  | choose _ => exact ixConst h
  | finish => exact ixConst h
  | read i =>
      unfold queryCell
      exact ixEq h hr (ixConst h) (ixConst h) (ixPos h hn hr i)

private theorem query_exact {k q n : ℕ}
    (p : LayerGapConfigPhase k q) (r : Fin (layerGapConfigWidth k q n)) :
    layerGapPhaseQuery p ((layerGapSlotEquiv k q n).symm r) =
      (if h : 0 < queryCell p n r.val ∧ queryCell p n r.val < n + 1 then
        some ⟨queryCell p n r.val - 1, by omega⟩ else none) := by
  cases p with
  | init => rfl
  | choose _ => rfl
  | finish => rfl
  | read i =>
      let e := layerGapSlotEquiv k q n
      have he : r = e (e.symm r) := (e.apply_symm_apply r).symm
      generalize hs : e.symm r = s at he
      subst r
      cases s with
      | inl a =>
          have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
          subst a
          change none =
            (if h : 0 < queryCell (.read i : LayerGapConfigPhase k q) n 0 ∧
              _ then some _ else none)
          simp [queryCell]
      | inr s =>
          obtain ⟨c, v, m⟩ := s
          obtain ⟨_hs, hp, _hb, _hm⟩ := slot_decodes c v m
          have hq :
              queryCell (.read i : LayerGapConfigPhase k q) n
                (e (.inr (c, v, m))).val = (c.pos i).val := by
            have hn := slot_nonzero c v m
            show (if (layerGapSlotEquiv k q n (.inr (c, v, m))).val = 0 then 0
              else rowPos k n (layerGapSlotEquiv k q n (.inr (c, v, m))).val i) = _
            rw [ite_eq_right hn, hp i]
          simp only [layerGapPhaseQuery, layerGapPositionQuery, hq]

private def edgeCode {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (p : LayerGapConfigPhase k q) (n r j : ℕ) : ℕ :=
  let a := queryCell p n r
  let f := edgeFlag M det p n r j false
  let t := edgeFlag M det p n r j true
  if 0 < a then
    if a < n + 1 then
      if f = t then f else if t = 1 then 2 * (a - 1) + 2 else (2 * (a - 1) + 1) + 2
    else f
  else f

private theorem ixEdge (h : HolzerIndexedArithmeticStatement) {r k q : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (p : LayerGapConfigPhase k q)
    {N R J : (Fin r → ℕ) → ℕ}
    (hn : LIndexed r N) (hr : LIndexed r R) (hj : LIndexed r J) :
    LIndexed r (fun a => edgeCode M det p (N a) (R a) (J a)) := by
  have hf := ixFlag h M det p false hn hr hj
  have ht := ixFlag h M det p true hn hr hj
  have ha := ixQuery h p hn hr
  unfold edgeCode
  dsimp only
  gap_arith h

private theorem edge_exact {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (p : LayerGapConfigPhase k q)
    (r j : Fin (layerGapConfigWidth k q n)) :
    edgeCode M det p n r.val j.val =
      holzerLiteralCode (layerGapConfigEdgeLiteral M det p r j) := by
  classical
  unfold edgeCode layerGapConfigEdgeLiteral
  dsimp only
  rw [query_exact p r, flag_exact M det p r j false, flag_exact M det p r j true]
  by_cases hl : 0 < queryCell p n r.val <;>
    by_cases hu : queryCell p n r.val < n + 1
  all_goals
    by_cases hf :
        (layerGapSlotEquiv k q n).symm j ∈
          layerGapSuccessors M det p ((layerGapSlotEquiv k q n).symm r) false <;>
      by_cases ht :
        (layerGapSlotEquiv k q n).symm j ∈
          layerGapSuccessors M det p ((layerGapSlotEquiv k q n).symm r) true <;>
      simp [hl, hu, hf, ht, layerGapTableLiteral, holzerLiteralCode]

-- A phase index selects a fixed branch, not a length-dependent configuration.
private def phaseEdge {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (n l r j : ℕ) : ℕ :=
  if l = 0 then edgeCode M det .init n r j
  else if h : (l - 1) % layerGapMacroLength k q < (layerGapMacroPhases k q).length then
    edgeCode M det ((layerGapMacroPhases k q)[(l - 1) % layerGapMacroLength k q]'h) n r j
  else 0

private theorem ixPhase (h : HolzerIndexedArithmeticStatement) {s k q : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool)
    {N L R J : (Fin s → ℕ) → ℕ}
    (hn : LIndexed s N) (hl : LIndexed s L)
    (hr : LIndexed s R) (hj : LIndexed s J) :
    LIndexed s (fun a => phaseEdge M det (N a) (L a) (R a) (J a)) := by
  have htag : LIndexed s (fun a => (L a - 1) % layerGapMacroLength k q) := by
    gap_arith h
  have hi := ixEdge h M det .init hn hr hj
  have htab : LIndexed s (fun a =>
      holzerIndexDispatch
        (fun a => (L a - 1) % layerGapMacroLength k q)
        (fun i : Fin (layerGapMacroPhases k q).length => fun a =>
          edgeCode M det ((layerGapMacroPhases k q)[i.val]'i.isLt)
            (N a) (R a) (J a))
        (fun _ => 0) a) :=
    h.2.2.2.1 s _ _ _ _ htag
      (fun i => ixEdge h M det _ hn hr hj) (ixConst h)
  exact ixEq h hl (ixConst h) hi htab

private theorem phase_exact {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (l : Fin (layerGapConfigDepth k q n))
    (r j : Fin (layerGapConfigWidth k q n)) :
    phaseEdge M det n l.val r.val j.val =
      holzerLiteralCode
        (layerGapConfigEdgeLiteral M det (layerGapConfigPhaseAt k q n l) r j) := by
  obtain ⟨hz, hs⟩ := layerGapConfigPhaseAtStatement k q n l
  unfold phaseEdge
  by_cases h : l.val = 0
  · rw [ite_eq_left h, hz h]
    exact edge_exact M det .init r j
  · have hm :
        (l.val - 1) % layerGapMacroLength k q <
          (layerGapMacroPhases k q).length := by
      rw [layerGapMacroPhases_length]
      exact Nat.mod_lt _ (by unfold layerGapMacroLength; omega)
    have he := hs (by omega)
    rw [List.getElem?_eq_getElem hm] at he
    rw [ite_eq_right h, dite_eq_left hm, Option.some.inj he]
    exact edge_exact M det _ r j

private def tokenShape (i len b d z u L rem col tail ph : ℕ) : ℕ :=
  if i < len then
    if z < d * L then
      if rem = 0 then (if u = 0 then 0 else 1)
      else if col < b then (if u = 2 then ph else 0)
      else if u = 1 then 1 else 0
    else if tail = 0 then (if u = 0 then 1 else 0)
    else if tail - 1 < b then
      if tail = 1 then (if u = 1 then 0 else 1) else if u = 2 then 0 else 1
    else 1
  else 0

private def tokenCode {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (n i : ℕ) : ℕ :=
  let b := layerGapConfigWidth k q n
  let d := layerGapConfigDepth k q n
  let z := i / 3
  let L := layerGapLayerSize b
  let rem := z % L
  let row := (rem - 1) / (b + 1)
  let col := (rem - 1) % (b + 1)
  tokenShape i (layerGapProjectionLength k q n) b d z (i % 3) L rem col
    (z - d * L) (phaseEdge M det n (z / L) row col)

/-- Length indexability is a fixed polynomial expression (Holzer, Lemma 7). -/
theorem layerGapProjectionLength_indexed
    (h : HolzerIndexedArithmeticStatement) (k q : ℕ) :
    HolzerIndexedUnary (layerGapProjectionLength k q) := by
  unfold HolzerIndexedUnary layerGapProjectionLength layerGapConfigTokenCount
    layerGapConfigDepth layerGapConfigWidth layerGapConfigCount layerGapLayerSize
  gap_arith h

private theorem ixTokenShape (h : HolzerIndexedArithmeticStatement) {r : ℕ}
    {I Len B D Z U L Rem Col T P : (Fin r → ℕ) → ℕ}
    (hI : LIndexed r I) (hLen : LIndexed r Len) (hB : LIndexed r B)
    (hD : LIndexed r D) (hZ : LIndexed r Z) (hU : LIndexed r U)
    (hL : LIndexed r L) (hRem : LIndexed r Rem)
    (hCol : LIndexed r Col) (hT : LIndexed r T) (hP : LIndexed r P) :
    LIndexed r (fun a => tokenShape (I a) (Len a) (B a) (D a) (Z a) (U a)
      (L a) (Rem a) (Col a) (T a) (P a)) := by
  unfold tokenShape
  gap_arith h

private theorem ixToken (h : HolzerIndexedArithmeticStatement) {k q : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) :
    HolzerIndexedBinary (tokenCode M det) := by
  change LIndexed 2 (fun a => tokenCode M det (a 0) (a 1))
  have hn : LIndexed 2 (fun a => a 0) := ixCoord h 0
  have hi : LIndexed 2 (fun a => a 1) := ixCoord h 1
  have hb : LIndexed 2 (fun a => layerGapConfigWidth k q (a 0)) := by
    unfold layerGapConfigWidth layerGapConfigCount
    gap_arith h
  have hd : LIndexed 2 (fun a => layerGapConfigDepth k q (a 0)) := by
    unfold layerGapConfigDepth layerGapConfigCount
    gap_arith h
  have hm : LIndexed 2 (fun a => layerGapProjectionLength k q (a 0)) :=
    h.2.2.1 2 1 _ (fun _ a => a 0)
      (layerGapProjectionLength_indexed h k q) (fun _ => hn)
  have hL : LIndexed 2
      (fun a => layerGapLayerSize (layerGapConfigWidth k q (a 0))) := by
    unfold layerGapLayerSize
    gap_arith h
  have hz := ixDiv h hi (ixConst (c := 3) h)
  have hu := ixMod h hi (ixConst (c := 3) h)
  have hrem := ixMod h hz hL
  have hrow := ixDiv h (ixSub h hrem (ixConst (c := 1) h))
    (ixAdd h hb (ixConst (c := 1) h))
  have hcol := ixMod h (ixSub h hrem (ixConst (c := 1) h))
    (ixAdd h hb (ixConst (c := 1) h))
  have hph := ixPhase h M det hn (ixDiv h hz hL) hrow hcol
  have htail := ixSub h hz (ixMul h hd hL)
  exact ixTokenShape h hi hm hb hd hz hu hL hrem hcol htail hph

private theorem tag_zero {k q n : ℕ}
    (r : Fin (layerGapConfigWidth k q n)) :
    layerGapConfigTag k q n r =
      (if r.val = 0 then .accept else .reject) := by
  classical
  unfold layerGapConfigTag layerGapTag
  have he := slot_eq_number r (layerGapAcceptSlot : LayerGapConfigSlot k q n)
  rw [slot_accept_number] at he
  by_cases h : r.val = 0
  · simp [h, he.mp h]
  · have hn := fun hh => h (he.mpr hh)
    simp [h]
    exact hn

private theorem token_exact {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (n i : ℕ) :
    tokenCode M det n i = layerGapProjectionCode M det n i := by
  let b := layerGapConfigWidth k q n
  let d := layerGapConfigDepth k q n
  let z := i / 3
  let u : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  have hL : 0 < layerGapLayerSize b := by
    unfold layerGapLayerSize
    omega
  by_cases hi : i < layerGapProjectionLength k q n
  · have hi' : i < 3 * layerGapConfigTokenCount k q n := hi
    have hz : z < d * (layerGapLayerSize b) + (b + 2) := by
      change i / 3 < layerGapConfigTokenCount k q n
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      omega
    unfold layerGapProjectionCode
    rw [layerGapConfigLiteral, ite_eq_left hi']
    change _ =
      holzerLiteralCode (layerGapConfigKindLiteral M det n u (layerGapConfigKind d b z))
    unfold tokenCode tokenShape
    dsimp only
    rw [ite_eq_left hi]
    change
      (if z < d * (layerGapLayerSize b) then
        if z % (layerGapLayerSize b) = 0 then (if u.val = 0 then 0 else 1)
        else if (z % (layerGapLayerSize b) - 1) % (b + 1) < b then
          (if u.val = 2 then
            phaseEdge M det n (z / (layerGapLayerSize b)) ((z % (layerGapLayerSize b) - 1) / (b + 1))
              ((z % (layerGapLayerSize b) - 1) % (b + 1)) else 0)
        else if u.val = 1 then 1 else 0
      else if z - d * (layerGapLayerSize b) = 0 then (if u.val = 0 then 1 else 0)
      else if z - d * (layerGapLayerSize b) - 1 < b then
        if z - d * (layerGapLayerSize b) = 1 then (if u.val = 1 then 0 else 1)
        else if u.val = 2 then 0 else 1
      else 1) = _
    clear_value u
    by_cases h : z < d * (layerGapLayerSize b)
    · have hl : z / (layerGapLayerSize b) < d := (Nat.div_lt_iff_lt_mul hL).mpr h
      have hm : z % (layerGapLayerSize b) < 1 + b * (b + 1) := Nat.mod_lt _ hL
      by_cases hzero : z % (layerGapLayerSize b) = 0
      · rw [ite_eq_left h, ite_eq_left hzero]
        simp only [layerGapConfigKind, ite_eq_left h, dite_eq_left hl, ite_eq_left hzero,
          layerGapConfigKindLiteral]
        fin_cases u <;> rfl
      · have hr : (z % (layerGapLayerSize b) - 1) / (b + 1) < b :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < b + 1)).mpr (by omega)
        by_cases hj : (z % (layerGapLayerSize b) - 1) % (b + 1) < b
        · rw [ite_eq_left h, ite_eq_right hzero, ite_eq_left hj]
          simp only [layerGapConfigKind, ite_eq_left h, dite_eq_left hl, ite_eq_right hzero,
            dite_eq_left hr, dite_eq_left hj, layerGapConfigKindLiteral,
            layerGapIndicatorBitLiteral]
          by_cases hu : u.val = 2
          · rw [ite_eq_left hu, ite_eq_left hu]
            exact phase_exact M det ⟨_, hl⟩ ⟨_, hr⟩ ⟨_, hj⟩
          · rw [ite_eq_right hu, ite_eq_right hu]
            rfl
        · rw [ite_eq_left h, ite_eq_right hzero, ite_eq_right hj]
          simp only [layerGapConfigKind, ite_eq_left h, dite_eq_left hl, ite_eq_right hzero,
            dite_eq_left hr, dite_eq_right hj, layerGapConfigKindLiteral]
          fin_cases u <;> rfl
    · rw [ite_eq_right h]
      by_cases he : z - d * (layerGapLayerSize b) = 0
      · rw [ite_eq_left he]
        simp only [layerGapConfigKind, ite_eq_right h, ite_eq_left he, layerGapConfigKindLiteral]
        fin_cases u <;> rfl
      · rw [ite_eq_right he]
        by_cases ht : z - d * (layerGapLayerSize b) - 1 < b
        · rw [ite_eq_left ht]
          simp only [layerGapConfigKind, ite_eq_right h, ite_eq_right he, dite_eq_left ht,
            layerGapConfigKindLiteral, tag_zero]
          by_cases htag : z - d * (layerGapLayerSize b) = 1
          · have htag' : z - d * (layerGapLayerSize b) - 1 = 0 := by omega
            rw [ite_eq_left htag]
            change _ =
              holzerLiteralCode
                (layerGapConstantBitLiteral n
                  (if z - d * (layerGapLayerSize b) - 1 = 0 then .accept else .reject) u)
            rw [ite_eq_left htag']
            fin_cases u <;> rfl
          · have htag' : z - d * (layerGapLayerSize b) - 1 ≠ 0 := by omega
            rw [ite_eq_right htag]
            change _ =
              holzerLiteralCode
                (layerGapConstantBitLiteral n
                  (if z - d * (layerGapLayerSize b) - 1 = 0 then .accept else .reject) u)
            rw [ite_eq_right htag']
            fin_cases u <;> rfl
        · have hend : z - d * (layerGapLayerSize b) = b + 1 := by omega
          rw [ite_eq_right ht]
          simp only [layerGapConfigKind, ite_eq_right h, ite_eq_right he, dite_eq_right ht,
            ite_eq_left hend, layerGapConfigKindLiteral]
          fin_cases u <;> rfl
  · unfold tokenCode tokenShape
    dsimp only
    rw [ite_eq_right hi, layerGapProjectionCode_outside M det n i (Nat.not_lt.mp hi)]

/-- All literal codes are L-indexed under the arithmetic suppliers (Holzer, Lemma 7). -/
theorem layerGapProjectionCode_indexed (h : HolzerIndexedArithmeticStatement)
    {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) :
    HolzerIndexedBinary (layerGapProjectionCode M det) := by
  have he : tokenCode M det = layerGapProjectionCode M det :=
    funext (fun n => funext (token_exact M det n))
  rw [← he]
  exact ixToken h M det

/-- The configuration word is an indexed projection of the original input (Holzer, Lemma 7). -/
theorem layerGapConfigWord_indexedProjection
    (h : HolzerIndexedArithmeticStatement) {k q : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) :
    layerGapConfigWord M det ∈ HolzerIndexedProjectionRed := by
  refine ⟨layerGapProjectionLength k q, layerGapProjectionCode M det,
    layerGapProjectionLength_indexed h k q,
    layerGapProjectionCode_indexed h M det,
    layerGapProjectionLength_polynomial k q, ?_, ?_, ?_⟩
  · intro n j _hj
    exact ⟨_, layerGapProjectionCode_valid M det n j⟩
  · exact layerGapProjectionCode_outside M det
  · intro w
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_ofFn]
    by_cases hj : j < layerGapProjectionLength k q w.length
    · rw [dite_eq_left hj, layerGapConfigWord_literal M det w j hj,
        holzerIndexedProjectionLiterals_exact _ _ _ _ _
          (layerGapProjectionCode_valid M det _ _)]
    · rw [dite_eq_right hj]
      have hlen : (layerGapConfigWord M det w).length ≤ j := by
        rw [layerGapConfigWord_length]
        exact Nat.not_lt.mp hj
      rw [List.getElem?_eq_none hlen]

end
end Agafonov.Holzer

