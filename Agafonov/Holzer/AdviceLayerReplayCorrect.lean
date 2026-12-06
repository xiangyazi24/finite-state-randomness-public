module
public import Agafonov.Holzer.AdviceLayerCommands
public import Mathlib.Tactic.Ring
@[expose] public section
/-!
# Correctness of the fixed layer-command scan

Holzer (2002), Theorem 26 (Petersen). The scan commits the pending
slot only at a row boundary; after Finish, the verdict is absorbing.
-/
namespace Agafonov.Holzer

noncomputable section
private theorem replay_getD_offset {α : Type} (a b : List α) (i : ℕ) (d : α) :
    (a ++ b).getD (a.length + i) d = b.getD i d := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.cons_append, List.length_cons]
    rw [show a.length + 1 + i = (a.length + i) + 1 by omega,
      List.getD_cons_succ]
    exact ih

private theorem replay_code_block_zero {C : ℕ} (a : AdviceLayerCommand C)
    (b : List Bool) :
    adviceLayerBlockAt (adviceLayerBlockLength C) (adviceLayerCode a ++ b) 0 =
      adviceLayerCode a := by
  apply List.ext_getElem
  · simp [adviceLayerBlockAt, adviceLayerCode_length]
  · intro i _hi hk
    simp only [adviceLayerBlockAt, List.getElem_ofFn, Nat.zero_mul, Nat.zero_add]
    have hbig : i < (adviceLayerCode a ++ b).length := by
      simp only [List.length_append]
      omega
    rw [← List.getElem_eq_getD (h := hbig) false, List.getElem_append_left hk]
private theorem replay_code_block_shift {C : ℕ} (a : AdviceLayerCommand C)
    (b : List Bool) (c : ℕ) :
    adviceLayerBlockAt (adviceLayerBlockLength C) (adviceLayerCode a ++ b) (c+1) =
      adviceLayerBlockAt (adviceLayerBlockLength C) b c := by
  unfold adviceLayerBlockAt
  apply congrArg (fun f : Fin (adviceLayerBlockLength C) → Bool => List.ofFn f)
  funext i
  rw [show (c+1)*adviceLayerBlockLength C+i.val =
      (adviceLayerCode a).length+(c*adviceLayerBlockLength C+i.val) by
      rw [adviceLayerCode_length]
      ring]
  exact replay_getD_offset (adviceLayerCode a) b _ false

private theorem replay_decode_cons {C : ℕ} (a : AdviceLayerCommand C)
    (b : List Bool) :
    decodeAdviceLayerStream (adviceLayerBlockLength C) (adviceLayerCode a ++ b) =
      a :: decodeAdviceLayerStream (adviceLayerBlockLength C) b := by
  have hh := adviceLayerBlockLength_pos C
  unfold decodeAdviceLayerStream
  simp only [ite_eq_right (Nat.ne_of_gt hh), List.length_append, adviceLayerCode_length,
    Nat.add_div_left _ hh, List.range_succ_eq_map, List.map_cons, List.map_map,
    replay_code_block_zero, decodeAdviceLayerCommand_code]
  apply congrArg (List.cons a)
  apply congrArg (fun f : ℕ → AdviceLayerCommand C =>
    (List.range (b.length / adviceLayerBlockLength C)).map f)
  funext c
  change decodeAdviceLayerCommand
      (adviceLayerBlockAt (adviceLayerBlockLength C) (adviceLayerCode a ++ b) (c+1)) =
    decodeAdviceLayerCommand (adviceLayerBlockAt (adviceLayerBlockLength C) b c)
  rw [replay_code_block_shift]
/-- Every complete encoded prefix decodes in order, independently of
the contents and block alignment of the remaining bits (Theorem 26). -/
theorem adviceLayerDecode_prefix {C : ℕ} (a : List (AdviceLayerCommand C))
    (b : List Bool) :
    decodeAdviceLayerStream (adviceLayerBlockLength C) (a.flatMap adviceLayerCode ++ b) =
      a ++ decodeAdviceLayerStream (adviceLayerBlockLength C) b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    rw [List.flatMap_cons, List.append_assoc, replay_decode_cons, ih, List.cons_append]

private theorem replay_code_length {C : ℕ} (a : List (AdviceLayerCommand C)) :
    (a.flatMap adviceLayerCode).length = a.length * adviceLayerBlockLength C := by
  induction a with
  | nil => simp
  | cons c a ih =>
    simp only [List.flatMap_cons, List.length_append, adviceLayerCode_length,
      ih, List.length_cons]
    ring
private theorem replay_flatten_length {α : Type} {k m : ℕ}
    (f : Fin k → List α) (hf : ∀ i, (f i).length = m) :
    (List.ofFn f).flatten.length = k*m := by
  induction k with
  | zero => simp [List.ofFn_zero]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf,
      ih (fun i => f i.succ) (fun i => hf i.succ)]
    ring

/-- The binary prefix contains exactly depth+2 rows of m complete
blocks (Holzer, Theorem 26). -/
theorem adviceLayerCodeRows_length {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (m : ℕ) :
    (adviceLayerCodeRows B hw m).length =
      (B.depth+2)*m*adviceLayerBlockLength C := by
  unfold adviceLayerCodeRows adviceLayerCommandList
  rw [replay_code_length, replay_flatten_length
    (adviceLayerCommandRows B hw m) (adviceLayerCommandRows_length B hw m)]
private theorem replay_scan_done {C m : ℕ} (hm : 0 < m) (z : List Bool)
    (cs : List (AdviceLayerCommand C)) (j : Fin m)
    (s : AdviceLayerReplayState C) (b : Bool) (hb : s.done = some b) :
    adviceLayerReplayScan m hm z cs j s = s := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    have ha : adviceLayerReplayApply s c (adviceLayerDataBit m z j) = s := by
      unfold adviceLayerReplayApply
      rw [hb]
    have hc : adviceLayerReplayCommit s = s := by
      unfold adviceLayerReplayCommit
      rw [hb]
    rw [adviceLayerReplayScan, ha]
    split
    · rw [hc]
      exact ih _
    · exact ih _

-- Scan the remaining columns of a row, followed by an arbitrary stream.
private theorem replay_scan_boundary {C m : ℕ} (hm : 0 < m) (z : List Bool)
    (f : Fin m → AdviceLayerCommand C) (p : ℕ → AdviceLayerReplayState C)
    (rest : List (AdviceLayerCommand C))
    (step : ∀ j : Fin m, adviceLayerReplayApply (p j.val) (f j)
      (adviceLayerDataBit m z j) = p (j.val+1))
    (xs : List (AdviceLayerCommand C)) :
    ∀ (j : ℕ) (hj : j < m) (hlen : j+xs.length=m),
      (∀ i (hi : i < xs.length), xs[i]'hi = f ⟨j+i, by omega⟩) →
      adviceLayerReplayScan m hm z (xs++rest) ⟨j,hj⟩ (p j) =
        adviceLayerReplayScan m hm z rest ⟨0,hm⟩ (adviceLayerReplayCommit (p m)) := by
  induction xs with
  | nil =>
    intro j hj hlen _
    simp only [List.length_nil, Nat.add_zero] at hlen
    omega
  | cons a xs ih =>
    intro j hj hlen hf
    have hhead : a = f ⟨j,hj⟩ := hf 0 (by simp)
    simp only [List.length_cons] at hlen
    have hstep : adviceLayerReplayApply (p j) (f ⟨j,hj⟩)
        (adviceLayerDataBit m z ⟨j,hj⟩) = p (j+1) := step ⟨j,hj⟩
    rw [List.cons_append, adviceLayerReplayScan, hhead, hstep]
    by_cases hlast : j+1=m
    · have hlast' : (⟨j,hj⟩ : Fin m).val+1=m := hlast
      rw [dite_eq_left hlast', hlast]
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil, List.nil_append]
    · have hlast' : (⟨j,hj⟩ : Fin m).val+1 ≠ m := hlast
      rw [dite_eq_right hlast']
      apply ih (j+1) (by omega) (by omega)
      intro i hi
      have he := hf (i+1) (by
        simp only [List.length_cons]
        omega)
      exact he.trans (congrArg f (Fin.ext (by first | omega | (dsimp only; omega))))
private theorem replay_scan_row {C m : ℕ} (hm : 0 < m) (z : List Bool)
    (f : Fin m → AdviceLayerCommand C) (p : ℕ → AdviceLayerReplayState C)
    (rest : List (AdviceLayerCommand C))
    (step : ∀ j : Fin m, adviceLayerReplayApply (p j.val) (f j)
      (adviceLayerDataBit m z j) = p (j.val+1)) :
    adviceLayerReplayScan m hm z (List.ofFn f ++ rest) ⟨0,hm⟩ (p 0) =
      adviceLayerReplayScan m hm z rest ⟨0,hm⟩ (adviceLayerReplayCommit (p m)) := by
  apply replay_scan_boundary hm z f p rest step (List.ofFn f) 0 hm (by simp)
  intro i hi
  simp only [List.getElem_ofFn, Nat.zero_add]

-- A row with exactly one effective command and a stationary register
-- value on either side of that command.
private theorem replay_scan_single {C m : ℕ} (hm : 0 < m) (z : List Bool)
    (f : Fin m → AdviceLayerCommand C) (k : Fin m)
    (s u : AdviceLayerReplayState C) (rest : List (AdviceLayerCommand C))
    (hs : ∀ j, j ≠ k → adviceLayerReplayApply s (f j)
      (adviceLayerDataBit m z j) = s)
    (hu : ∀ j, j ≠ k → adviceLayerReplayApply u (f j)
      (adviceLayerDataBit m z j) = u)
    (hk : adviceLayerReplayApply s (f k) (adviceLayerDataBit m z k) = u) :
    adviceLayerReplayScan m hm z (List.ofFn f ++ rest) ⟨0,hm⟩ s =
      adviceLayerReplayScan m hm z rest ⟨0,hm⟩ (adviceLayerReplayCommit u) := by
  let p : ℕ → AdviceLayerReplayState C := fun j => if j ≤ k.val then s else u
  have hp : ∀ j : Fin m, adviceLayerReplayApply (p j.val) (f j)
      (adviceLayerDataBit m z j) = p (j.val+1) := by
    intro j
    dsimp only [p]
    by_cases hlt : j.val < k.val
    · rw [ite_eq_left (by omega : j.val ≤ k.val), ite_eq_left (by omega : j.val+1 ≤ k.val)]
      exact hs j (fun he => by
        have hv := congrArg Fin.val he
        omega)
    · by_cases he : j = k
      · subst j
        rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ k.val+1 ≤ k.val)]
        exact hk
      · have hv : j.val ≠ k.val := fun hh => he (Fin.ext hh)
        rw [ite_eq_right (by omega : ¬ j.val ≤ k.val),
          ite_eq_right (by omega : ¬ j.val+1 ≤ k.val)]
        exact hu j he
  have hpzero : p 0 = s := by
    dsimp only [p]
    rw [ite_eq_left (Nat.zero_le _)]
  have hpm : p m = u := by
    dsimp only [p]
    rw [ite_eq_right (by have h := k.isLt; omega : ¬ m ≤ k.val)]
  have h := replay_scan_row hm z f p rest hp
  rw [hpzero, hpm] at h
  exact h
private def replayReady {C : ℕ} (s : Fin (C+1)) : AdviceLayerReplayState C :=
  ⟨s,s,none⟩

private def replayVerdict {C : ℕ} (s : Fin (C+1)) (b : Bool) : AdviceLayerReplayState C :=
  ⟨s,s,some b⟩
private theorem replay_init_command {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (j : Fin m) :
    adviceLayerCommandAt B hw m ⟨0, by omega⟩ j =
      if j.val=0 then .init (adviceLayerEmbedSlot B hw B.start) else .nop := by
  by_cases hj : j.val=0 <;> simp [adviceLayerCommandAt, hj]

private theorem replay_finish_command {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (j : Fin m) :
    adviceLayerCommandAt B hw m ⟨B.depth+1, by omega⟩ j =
      if j.val=0 then .finish (adviceLayerAcceptsSlot B) else .nop := by
  by_cases hj : j.val=0 <;> simp [adviceLayerCommandAt, hj]
private theorem replay_layer_command {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (t : Fin B.depth) (j : Fin m) :
    adviceLayerCommandAt B hw m ⟨t.val+1, by have ht := t.isLt; omega⟩ j =
      .update (adviceLayerUpdateTable B hw m t j) := by
  unfold adviceLayerCommandAt
  rw [dite_eq_right (by omega : t.val+1 ≠ 0),
    dite_eq_left (show t.val+1 ≤ B.depth from t.isLt)]
  have he : (⟨t.val+1-1, by have ht := t.isLt; omega⟩ : Fin B.depth) = t :=
    Fin.ext (by first | omega | (dsimp only; omega))
  change AdviceLayerCommand.update
      (adviceLayerUpdateTable B hw m ⟨t.val+1-1, by have ht := t.isLt; omega⟩ j) =
    AdviceLayerCommand.update (adviceLayerUpdateTable B hw m t j)
  rw [he]

private theorem replay_init_row {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (hm : 0 < m) (z : List Bool)
    (rest : List (AdviceLayerCommand C)) :
    adviceLayerReplayScan m hm z (adviceLayerCommandRows B hw m ⟨0,by omega⟩ ++ rest)
        ⟨0,hm⟩ (adviceLayerReplayInitial C) =
      adviceLayerReplayScan m hm z rest ⟨0,hm⟩
        (replayReady (adviceLayerEmbedSlot B hw B.start)) := by
  refine replay_scan_single hm z (adviceLayerCommandAt B hw m ⟨0,by omega⟩)
    ⟨0,hm⟩ (adviceLayerReplayInitial C)
    (replayReady (adviceLayerEmbedSlot B hw B.start)) rest ?_ ?_ ?_
  · intro j hj
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [replay_init_command, ite_eq_right hn]
    rfl
  · intro j hj
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [replay_init_command, ite_eq_right hn]
    rfl
  · rw [replay_init_command, ite_eq_left rfl]
    rfl
private theorem replay_finish_row {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (hm : 0 < m) (z : List Bool) (s : Fin B.width)
    (rest : List (AdviceLayerCommand C)) :
    adviceLayerReplayScan m hm z
      (adviceLayerCommandRows B hw m ⟨B.depth+1,by omega⟩ ++ rest) ⟨0,hm⟩
        (replayReady (adviceLayerEmbedSlot B hw s)) =
      adviceLayerReplayScan m hm z rest ⟨0,hm⟩
        (replayVerdict (adviceLayerEmbedSlot B hw s)
          (adviceLayerAcceptsSlot B (adviceLayerEmbedSlot B hw s))) := by
  refine replay_scan_single hm z (adviceLayerCommandAt B hw m ⟨B.depth+1,by omega⟩)
    ⟨0,hm⟩ (replayReady (adviceLayerEmbedSlot B hw s))
    (replayVerdict (adviceLayerEmbedSlot B hw s)
      (adviceLayerAcceptsSlot B (adviceLayerEmbedSlot B hw s))) rest ?_ ?_ ?_
  · intro j hj
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [replay_finish_command, ite_eq_right hn]
    rfl
  · intro j hj
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [replay_finish_command, ite_eq_right hn]
    rfl
  · rw [replay_finish_command, ite_eq_left rfl]
    rfl

private def replayNodeUpdate {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (m : ℕ) (v : HolzerBranchNode n B.width)
    (j : Fin m) (bit : Bool) : Option (Fin (C+1)) :=
  match v with
  | .query i l r =>
    if j.val=m-n+i.val then some (adviceLayerEmbedSlot B hw (if bit then r else l))
    else none
  | .split _ _ => if j.val=0 then some (adviceLayerSink C) else none
  | .relay r => if j.val=0 then some (adviceLayerEmbedSlot B hw r) else none
private theorem replay_update_actual {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (t : Fin B.depth) (s : Fin B.width) (j : Fin m) (b : Bool) :
    adviceLayerUpdateTable B hw m t j (adviceLayerEmbedSlot B hw s) b =
      replayNodeUpdate B hw m (B.nodes t s) j b := by
  unfold adviceLayerUpdateTable
  rw [dite_eq_left (show (adviceLayerEmbedSlot B hw s).val < B.width from s.isLt)]
  have he : (⟨(adviceLayerEmbedSlot B hw s).val, s.isLt⟩ : Fin B.width) = s :=
    Fin.ext rfl
  change replayNodeUpdate B hw m
      (B.nodes t ⟨(adviceLayerEmbedSlot B hw s).val,s.isLt⟩) j b =
    replayNodeUpdate B hw m (B.nodes t s) j b
  rw [he]

private theorem replay_node_active {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (hm : 0 < m) (hn : n ≤ m)
    (z : List Bool) (x : Fin n → Bool)
    (hdata : ∀ (i : Fin n) (j : Fin m), j.val=m-n+i.val →
      adviceLayerDataBit m z j = x i)
    (v : HolzerBranchNode n B.width) (r : Fin B.width)
    (hdet : match v with | .split _ _ => False | _ => True)
    (hr : HolzerBranchStep x v r) :
    ∃ k : Fin m, ∀ j : Fin m,
      replayNodeUpdate B hw m v j (adviceLayerDataBit m z j) =
        if j=k then some (adviceLayerEmbedSlot B hw r) else none := by
  cases v with
  | query i l u =>
    change r = (if x i then u else l) at hr
    subst r
    let k : Fin m := ⟨m-n+i.val,by have hi := i.isLt; omega⟩
    refine ⟨k,?_⟩
    intro j
    change (if j.val=m-n+i.val then
        some (adviceLayerEmbedSlot B hw
          (if adviceLayerDataBit m z j then u else l)) else none) =
      if j=k then some (adviceLayerEmbedSlot B hw (if x i then u else l)) else none
    by_cases he : j=k
    · subst j
      rw [ite_eq_left (show k.val=m-n+i.val from rfl), ite_eq_left rfl, hdata i k rfl]
    · have hv : j.val ≠ m-n+i.val := fun h => he (Fin.ext h)
      rw [ite_eq_right hv, ite_eq_right he]
  | split _ _ => exact hdet.elim
  | relay u =>
    change r=u at hr
    subst r
    refine ⟨⟨0,hm⟩,?_⟩
    intro j
    change (if j.val=0 then some (adviceLayerEmbedSlot B hw u) else none) =
      if j = (⟨0,hm⟩ : Fin m) then some (adviceLayerEmbedSlot B hw u) else none
    by_cases he : j = (⟨0,hm⟩ : Fin m)
    · subst j
      rfl
    · have hv : j.val ≠ 0 := fun h => he (Fin.ext h)
      rw [ite_eq_right hv, ite_eq_right he]
private theorem replay_layer_row {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (hm : 0 < m) (hn : n ≤ m)
    (z : List Bool) (x : Fin n → Bool)
    (hdata : ∀ (i : Fin n) (j : Fin m), j.val=m-n+i.val →
      adviceLayerDataBit m z j = x i)
    (hd : HolzerBPDeterministic B) (t : Fin B.depth) (s r : Fin B.width)
    (hr : HolzerBranchStep x (B.nodes t s) r)
    (rest : List (AdviceLayerCommand C)) :
    adviceLayerReplayScan m hm z
      (adviceLayerCommandRows B hw m ⟨t.val+1,by have ht := t.isLt; omega⟩ ++ rest)
      ⟨0,hm⟩ (replayReady (adviceLayerEmbedSlot B hw s)) =
      adviceLayerReplayScan m hm z rest ⟨0,hm⟩
        (replayReady (adviceLayerEmbedSlot B hw r)) := by
  obtain ⟨k,hk⟩ := replay_node_active B hw hm hn z x hdata
    (B.nodes t s) r (hd t s) hr
  let a := adviceLayerEmbedSlot B hw s
  let b := adviceLayerEmbedSlot B hw r
  have htab (j : Fin m) :
      adviceLayerUpdateTable B hw m t j a (adviceLayerDataBit m z j) =
        if j=k then some b else none :=
    (replay_update_actual B hw t s j _).trans (hk j)
  refine replay_scan_single hm z
    (adviceLayerCommandAt B hw m ⟨t.val+1,by have ht := t.isLt; omega⟩)
    k (replayReady a) ⟨a,b,none⟩ rest ?_ ?_ ?_
  · intro j hj
    rw [replay_layer_command B hw t j]
    change (⟨a,(adviceLayerUpdateTable B hw m t j a
      (adviceLayerDataBit m z j)).getD a,none⟩ : AdviceLayerReplayState C) = replayReady a
    rw [htab j, ite_eq_right hj]
    rfl
  · intro j hj
    rw [replay_layer_command B hw t j]
    change (⟨a,(adviceLayerUpdateTable B hw m t j a
      (adviceLayerDataBit m z j)).getD b,none⟩ : AdviceLayerReplayState C) = ⟨a,b,none⟩
    rw [htab j, ite_eq_right hj]
    rfl
  · rw [replay_layer_command B hw t k]
    change (⟨a,(adviceLayerUpdateTable B hw m t k a
      (adviceLayerDataBit m z k)).getD a,none⟩ : AdviceLayerReplayState C) = ⟨a,b,none⟩
    rw [htab k, ite_eq_left rfl]
    rfl

private def replayNext {n b : ℕ} (x : Fin n → Bool) : HolzerBranchNode n b → Fin b
  | .query i l r => if x i then r else l
  | .split l _ => l
  | .relay r => r
private theorem replay_next_step {n b : ℕ} (x : Fin n → Bool)
    (v : HolzerBranchNode n b) (hd : ∀ l r, v ≠ HolzerBranchNode.split l r)
    (s : Fin b) : HolzerBranchStep x v s ↔ s = replayNext x v := by
  cases v with
  | query _ _ _ => rfl
  | split l r => exact (hd l r rfl).elim
  | relay _ => rfl

private theorem replay_det_ne {n : ℕ} {B : HolzerLayeredProgram n}
    (hd : HolzerBPDeterministic B) (t : Fin B.depth) (s : Fin B.width) :
    ∀ l r, B.nodes t s ≠ HolzerBranchNode.split l r := by
  intro l r h
  have := hd t s
  simp [h] at this

private def replaySlot {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) : ℕ → Fin B.width
  | 0 => B.start
  | t+1 => if ht : t < B.depth then replayNext x (B.nodes ⟨t,ht⟩ (replaySlot B x t))
    else replaySlot B x t
private theorem replay_slot_step {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (hd : HolzerBPDeterministic B) (t : ℕ) (ht : t < B.depth) :
    HolzerBranchStep x (B.nodes ⟨t,ht⟩ (replaySlot B x t)) (replaySlot B x (t+1)) := by
  apply (replay_next_step x (B.nodes ⟨t,ht⟩ (replaySlot B x t))
    (replay_det_ne hd ⟨t,ht⟩ (replaySlot B x t)) _).mpr
  rw [replaySlot, dite_eq_left ht]

private theorem replay_slot_reach {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (hd : HolzerBPDeterministic B)
    (t : ℕ) (ht : t ≤ B.depth) (s : Fin B.width) :
    HolzerBPReach B x t s ↔ s = replaySlot B x t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have ht' : t < B.depth := by omega
    rw [replaySlot, dite_eq_left ht']
    constructor
    · rintro ⟨h,r,hr,hs⟩
      have he := (ih (by omega) r).mp hr
      subst r
      exact (replay_next_step x (B.nodes ⟨t,h⟩ (replaySlot B x t))
        (replay_det_ne hd ⟨t,h⟩ (replaySlot B x t)) _).mp hs
    · intro hs
      refine ⟨ht',replaySlot B x t,(ih (by omega) _).mpr rfl,?_⟩
      exact (replay_next_step x (B.nodes ⟨t,ht'⟩ (replaySlot B x t))
        (replay_det_ne hd ⟨t,ht'⟩ (replaySlot B x t)) _).mpr hs
-- At each boundary the current and pending slots both equal the
-- unique reached slot; the done register is still none.
private theorem replay_layers_from {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (hm : 0 < m) (hn : n ≤ m) (z : List Bool)
    (x : Fin n → Bool) (hd : HolzerBPDeterministic B)
    (hdata : ∀ (i : Fin n) (j : Fin m), j.val=m-n+i.val →
      adviceLayerDataBit m z j = x i)
    (rest : List (AdviceLayerCommand C)) (rows : List (List (AdviceLayerCommand C))) :
    ∀ (t : ℕ) (hlen : t+rows.length=B.depth),
      (∀ i (hi : i < rows.length), rows[i]'hi =
        adviceLayerCommandRows B hw m ⟨t+i+1,by omega⟩) →
      adviceLayerReplayScan m hm z (rows.flatten++rest) ⟨0,hm⟩
        (replayReady (adviceLayerEmbedSlot B hw (replaySlot B x t))) =
      adviceLayerReplayScan m hm z rest ⟨0,hm⟩
        (replayReady (adviceLayerEmbedSlot B hw (replaySlot B x B.depth))) := by
  induction rows with
  | nil =>
    intro t hlen _
    have he : t=B.depth := by
      simp only [List.length_nil, Nat.add_zero] at hlen
      exact hlen
    subst t
    rfl
  | cons a rows ih =>
    intro t hlen hf
    simp only [List.length_cons] at hlen
    have ht : t < B.depth := by omega
    have ha : a = adviceLayerCommandRows B hw m ⟨t+1,by omega⟩ := hf 0 (by simp)
    rw [List.flatten_cons, List.append_assoc, ha,
      replay_layer_row B hw hm hn z x hdata hd ⟨t,ht⟩
        (replaySlot B x t) (replaySlot B x (t+1)) (replay_slot_step B x hd t ht)]
    apply ih (t+1) (by omega)
    intro i hi
    have he := hf (i+1) (by
      simp only [List.length_cons]
      omega)
    exact he.trans (congrArg (adviceLayerCommandRows B hw m) (Fin.ext (by first | omega | (dsimp only; omega))))

private theorem replay_commands_rows {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (m : ℕ) :
    adviceLayerCommandList B hw m =
      adviceLayerCommandRows B hw m ⟨0,by omega⟩ ++
        ((List.ofFn (fun t : Fin B.depth => adviceLayerCommandRows B hw m
          ⟨t.val+1,by have ht := t.isLt; omega⟩)).flatten ++
          adviceLayerCommandRows B hw m ⟨B.depth+1,by omega⟩) := by
  unfold adviceLayerCommandList
  rw [List.ofFn_succ, List.flatten_cons]
  have htail :
      List.ofFn (fun i : Fin (B.depth+1) => adviceLayerCommandRows B hw m i.succ) =
        List.ofFn (fun t : Fin B.depth => adviceLayerCommandRows B hw m
          ⟨t.val+1,by have ht := t.isLt; omega⟩) ++
          [adviceLayerCommandRows B hw m ⟨B.depth+1,by omega⟩] := by
    exact List.ofFn_succ_last
  rw [htail, List.flatten_append, List.flatten_singleton]
  rfl

private theorem replay_accepts_actual {n C : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (s : Fin B.width) :
    adviceLayerAcceptsSlot B (adviceLayerEmbedSlot B hw s) = decide (s ∈ B.final) := by
  unfold adviceLayerAcceptsSlot
  rw [dite_eq_left (show (adviceLayerEmbedSlot B hw s).val < B.width from s.isLt)]
  have he : (⟨(adviceLayerEmbedSlot B hw s).val, s.isLt⟩ : Fin B.width) = s :=
    Fin.ext rfl
  change decide ((⟨(adviceLayerEmbedSlot B hw s).val,s.isLt⟩ : Fin B.width) ∈ B.final) =
    decide (s ∈ B.final)
  rw [he]

private theorem replay_decoded_correct {n C m : ℕ} (B : HolzerLayeredProgram n)
    (hw : B.width ≤ C) (hm : 0 < m) (hn : n ≤ m)
    (z : List Bool) (x : Fin n → Bool) (hd : HolzerBPDeterministic B)
    (hdata : ∀ (i : Fin n) (j : Fin m), j.val=m-n+i.val →
      adviceLayerDataBit m z j = x i)
    (rest : List (AdviceLayerCommand C)) :
    (adviceLayerReplayScan m hm z (adviceLayerCommandList B hw m ++ rest)
      ⟨0,hm⟩ (adviceLayerReplayInitial C)).done.getD false = true ↔
      HolzerBPAccepts B x := by
  rw [replay_commands_rows]
  simp only [List.append_assoc]
  rw [replay_init_row B hw hm z]
  let rows := List.ofFn (fun t : Fin B.depth => adviceLayerCommandRows B hw m
    ⟨t.val+1,by have ht := t.isLt; omega⟩)
  have hlen : 0+rows.length=B.depth := by simp [rows]
  have hf : ∀ i (hi : i < rows.length), rows[i]'hi =
      adviceLayerCommandRows B hw m ⟨0+i+1,by omega⟩ := by
    intro i hi
    simp only [rows, List.getElem_ofFn, Nat.zero_add]
  have hmid := replay_layers_from B hw hm hn z x hd hdata
    (adviceLayerCommandRows B hw m ⟨B.depth+1,by omega⟩ ++ rest) rows 0 hlen hf
  change (adviceLayerReplayScan m hm z
    (rows.flatten ++ (adviceLayerCommandRows B hw m ⟨B.depth+1,by omega⟩ ++ rest))
    ⟨0,hm⟩ (replayReady (adviceLayerEmbedSlot B hw (replaySlot B x 0)))).done.getD false =
      true ↔ HolzerBPAccepts B x
  rw [hmid, replay_finish_row B hw hm z (replaySlot B x B.depth) rest]
  let s := adviceLayerEmbedSlot B hw (replaySlot B x B.depth)
  let v := adviceLayerAcceptsSlot B s
  change (adviceLayerReplayScan m hm z rest ⟨0,hm⟩
    (replayVerdict s v)).done.getD false = true ↔ HolzerBPAccepts B x
  rw [replay_scan_done hm z rest ⟨0,hm⟩ (replayVerdict s v) v rfl]
  change adviceLayerAcceptsSlot B (adviceLayerEmbedSlot B hw (replaySlot B x B.depth)) =
    true ↔ HolzerBPAccepts B x
  rw [replay_accepts_actual B hw]
  constructor
  · intro hb
    exact ⟨replaySlot B x B.depth,
      (replay_slot_reach B x hd B.depth le_rfl _).mpr rfl,of_decide_eq_true hb⟩
  · rintro ⟨s,hs,hf'⟩
    have he := (replay_slot_reach B x hd B.depth le_rfl s).mp hs
    subst s
    exact decide_eq_true hf'
private theorem replay_suffix_data (w pre : List Bool) (m : ℕ)
    (hn : w.length ≤ m) (i : Fin w.length) (j : Fin m) (hj : j.val=m-w.length+i.val) :
    adviceLayerDataBit m (pre ++ (List.replicate (m-w.length) false ++ w)) j =
      HolzerBPInput w i := by
  unfold adviceLayerDataBit
  have he : (pre ++ (List.replicate (m-w.length) false ++ w)).length-m+j.val =
      (pre ++ List.replicate (m-w.length) false).length+i.val := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [he, ← List.append_assoc, replay_getD_offset]
  exact (List.getElem_eq_getD (h := i.isLt) false).symm

/-- Holzer, Theorem 26: the prefix replay is correct for arbitrary
trailing padding. Only positivity of m and the suffix fit are needed;
the square-length and divisibility conditions belong to advice sizing. -/
theorem adviceReplay_correct {C : ℕ} (w : List Bool)
    (B : HolzerLayeredProgram w.length) (hw : B.width ≤ C)
    (hd : HolzerBPDeterministic B) (m : ℕ) (hm : 0 < m) (hn : w.length ≤ m)
    (pad : List Bool) :
    adviceReplayAtWidth C (adviceLayerBlockLength C) m
      (adviceLayerCodeRows B hw m ++ pad ++ (List.replicate (m-w.length) false ++ w)) =
      true ↔ HolzerBPAccepts B (HolzerBPInput w) := by
  let z := adviceLayerCodeRows B hw m ++ pad ++ (List.replicate (m-w.length) false ++ w)
  let rest : List (AdviceLayerCommand C) := decodeAdviceLayerStream (adviceLayerBlockLength C)
    (pad ++ (List.replicate (m-w.length) false ++ w))
  have hdec : decodeAdviceLayerStream (adviceLayerBlockLength C) z =
      adviceLayerCommandList B hw m ++ rest := by
    dsimp only [z, rest, adviceLayerCodeRows]
    rw [List.append_assoc, adviceLayerDecode_prefix]
  change adviceReplayAtWidth C (adviceLayerBlockLength C) m z = true ↔ _
  rw [adviceReplayAtWidth, dite_eq_left hm]
  change (adviceLayerReplayScan m hm z
    (decodeAdviceLayerStream (C := C) (adviceLayerBlockLength C) z)
    ⟨0,hm⟩ (adviceLayerReplayInitial C)).done.getD false = true ↔ _
  rw [hdec]
  have hdata (i : Fin w.length) (j : Fin m) (hj : j.val=m-w.length+i.val) :
      adviceLayerDataBit m z j = HolzerBPInput w i := by
    change adviceLayerDataBit m
      ((adviceLayerCodeRows B hw m ++ pad) ++ (List.replicate (m-w.length) false ++ w))
      j = HolzerBPInput w i
    exact replay_suffix_data w (adviceLayerCodeRows B hw m ++ pad) m hn i j hj
  exact replay_decoded_correct B hw hm hn z (HolzerBPInput w) hd hdata rest
end

end Agafonov.Holzer
