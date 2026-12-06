module
public import Agafonov.Holzer.AdviceSquareScanPlan
public import Agafonov.Holzer.AdviceLayerReplay
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
@[expose] public section
/-! # The finite replay overlay
Holzer (2002), Theorem 26. The tape reads below are only data updates.
Neither the command alphabet nor any decoded value affects the schedule. -/
namespace Agafonov.Holzer
noncomputable section
/-- Finite data: fixed block buffer, committed slot, pending slot and
sticky verdict. A partial block need never clear the unused buffer. -/
abbrev AdviceScanData (h : ℕ) := (Fin h → Bool) × (Fin 6 × Fin 6 × Option Bool)
/-- Read the three replay fields of the finite product. -/
def adviceScanReplay {h : ℕ} (d : AdviceScanData h) : AdviceLayerReplayState 5 :=
  ⟨d.2.1,d.2.2.1,d.2.2.2⟩
def adviceScanPack {h : ℕ} (b : Fin h → Bool) (s : AdviceLayerReplayState 5) :
    AdviceScanData h := (b,s.current,s.pending,s.done)
/-- Packing preserves the three replay fields (Theorem 26). -/
private theorem replay_pack {h : ℕ} (b : Fin h → Bool) (s : AdviceLayerReplayState 5) :
    adviceScanReplay (adviceScanPack b s)=s := by
  cases s
  rfl
/-- The finite initial data, independently of the input. -/
def adviceScanInitial (h : ℕ) : AdviceScanData h :=
  adviceScanPack (fun _ => false) (adviceLayerReplayInitial 5)
def scanBit : HolzerTapeSym Bool → Bool
  | .letter b => b
  | _ => false
/-- Reading a bit fills one buffer slot. The full-block phase applies
the command with X stationary; the Right check alone commits a row. -/
def adviceScanUpdate (h : ℕ) (e : AdviceScanPhase h) (d : AdviceScanData h)
    (v : HolzerView Bool 5) : AdviceScanData h :=
  match e with
  | .read i =>
      if hi : i.val<h then
        match v 3 with
        | .letter b => (Function.update d.1 ⟨i.val,hi⟩ b,d.2)
        | _ => d
      else adviceScanPack d.1 (adviceLayerReplayApply (adviceScanReplay d)
        (decodeAdviceLayerCommand (List.ofFn d.1)) (scanBit (v 2)))
  | .check =>
      if v 2=.right then adviceScanPack d.1 (adviceLayerReplayCommit (adviceScanReplay d))
      else d
  | _ => d
/-- The single concrete table, with an accepting predicate rather
than a data-dependent terminal phase (Holzer, Theorem 26). -/
def adviceSquareScanTable (h : ℕ) : MarkerPhaseTable (AdviceScanPhase h) (AdviceScanData h) 5 :=
  adviceScanTable h (adviceScanInitial h) (adviceScanUpdate h)
    (fun d => (adviceScanReplay d).done.getD false)
local notation "S" => adviceScanState
local notation "R" => adviceScanRead
abbrev EState (h : ℕ) := MarkerState (AdviceScanPhase h) 5 × AdviceScanData h
/-- An incomplete command only updates a buffer slot on a letter (Theorem 26). -/
private theorem scan_update_short {h k : ℕ} (hk : k<h) (d : AdviceScanData h)
    (v : HolzerView Bool 5) :
    adviceScanUpdate h (R h k hk.le) d v =
      match v 3 with
      | .letter b => (Function.update d.1 ⟨k,hk⟩ b,d.2)
      | _ => d := by
  change (if hi : k<h then
      (match v 3 with
      | .letter b => (Function.update d.1 ⟨k,hi⟩ b,d.2)
      | _ => d)
    else adviceScanPack d.1 (adviceLayerReplayApply (adviceScanReplay d)
      (decodeAdviceLayerCommand (List.ofFn d.1)) (scanBit (v 2)))) = _
  rw [dite_eq_left hk]
/-- A completed block executes its decoded command (Theorem 26). -/
private theorem scan_update_full {h : ℕ} (d : AdviceScanData h) (v : HolzerView Bool 5) :
    adviceScanUpdate h (R h h le_rfl) d v =
      adviceScanPack d.1 (adviceLayerReplayApply (adviceScanReplay d)
        (decodeAdviceLayerCommand (List.ofFn d.1)) (scanBit (v 2))) := by
  change (if hi : h<h then
      (match v 3 with
      | .letter b => (Function.update d.1 ⟨h,hi⟩ b,d.2)
      | _ => d)
    else adviceScanPack d.1 (adviceLayerReplayApply (adviceScanReplay d)
      (decodeAdviceLayerCommand (List.ofFn d.1)) (scanBit (v 2)))) = _
  rw [dite_eq_right (Nat.lt_irrefl h)]
def scanView {h : ℕ} (w : List Bool) (s : MarkerState (AdviceScanPhase h) 5) :
    HolzerView Bool 5 :=
  fun i => HolzerRead w ⟨w.length+1-s.2 i,by omega⟩
private theorem scan_view_right {h : ℕ} (w : List Bool)
    (s : MarkerState (AdviceScanPhase h) 5) (i : Fin 5) :
    scanView w s i=.right ↔ s.2 i=0 := by
  unfold scanView
  rw [bp_read_right]
  change w.length+1-s.2 i=w.length+1 ↔ s.2 i=0
  omega
private theorem scan_view_letter {h : ℕ} (w : List Bool)
    (s : MarkerState (AdviceScanPhase h) 5) (i : Fin 5)
    (hp : 0<s.2 i) (hl : s.2 i≤w.length) :
    scanView w s i=.letter (w.getD (w.length-s.2 i) false) := by
  have he : w.length+1-s.2 i-1=w.length-s.2 i := by omega
  have hz : w.length+1-s.2 i≠0 := by omega
  have hr : w.length+1-s.2 i≠w.length+1 := by omega
  unfold scanView HolzerRead
  rw [dite_eq_right hz,dite_eq_right hr]
  congr 1
  rw [List.getElem_eq_getD (h := (by omega : w.length+1-s.2 i-1<w.length)) false,he]
/-- A timed step with the actual finite-data update attached. This
relation is mathematical; its projection is the marker-only plan. -/
def adviceScanDataStep {h : ℕ} (w : List Bool) (x y : EState h) : Prop :=
  MarkerStep w.length (adviceScanPlan h) x.1 y.1 ∧
    y.2=adviceScanUpdate h x.1.1 x.2 (scanView w x.1)
private theorem silent_lift {h : ℕ} (w : List Bool) (P : MarkerPlan (AdviceScanPhase h) 5)
    (d : AdviceScanData h)
    (hs : ∀ x y, MarkerStep w.length P x y → adviceScanDataStep w (x,d) (y,d))
    {x y : MarkerState (AdviceScanPhase h) 5} {t : ℕ}
    (hp : MarkerTimed (MarkerStep w.length P) x t y) :
    MarkerTimed (adviceScanDataStep w) (x,d) t (y,d) := by
  induction t generalizing y with
  | zero =>
      change y=x at hp
      subst y
      rfl
  | succ t ih =>
      obtain ⟨u,hu,huy⟩ := hp
      exact ⟨(u,d),ih hu,hs u y huy⟩
private theorem root_data {h : ℕ} (w : List Bool) (d : AdviceScanData h)
    {x z : MarkerState MarkerSquarePhase 5} {t : ℕ}
    (hp : MarkerTimed (MarkerStep w.length markerSquareTable.rule) x t z) :
    MarkerTimed (adviceScanDataStep w) (adviceScanEmbed h x,d) t (adviceScanEmbed h z,d) := by
  induction t generalizing z with
  | zero =>
      change z=x at hp
      subst z
      rfl
  | succ t ih =>
      obtain ⟨u,hu,huz⟩ := hp
      have hs := adviceScan_root_lift h w.length (marker_timed_single huz)
      obtain ⟨v,hv,he⟩ := hs
      change v=adviceScanEmbed h u at hv
      subst v
      exact ⟨(adviceScanEmbed h u,d),ih hu,he,rfl⟩
private def copyOnly (h : ℕ) : MarkerPlan (AdviceScanPhase h) 5 :=
  fun e v =>
    match e with
    | .copyConsume => markerAddConsume true .copyConsume .copyRestore (.root .failure) v
    | .copyRestore => markerAddRestore true .copyRestore (R h 0 (Nat.zero_le h)) (.root .failure) v
    | _ => none
private theorem copy_data {h : ℕ} (w : List Bool) (d : AdviceScanData h)
    {m a : ℕ} (hm : m≤w.length) (ha : a≤w.length+1) :
    MarkerTimed (adviceScanDataStep w)
      (S .copyConsume m 0 0 a w.length,d) (2*m+2)
      (S (R h 0 (Nat.zero_le h)) m 0 m a w.length,d) := by
  have hspec : MarkerAddSpec (copyOnly h) true .copyConsume .copyRestore
      (R h 0 (Nat.zero_le h)) (.root .failure) := by constructor <;> intro v <;> rfl
  have hp := marker_addBase_success hspec (n := w.length) (m := m) (x := a)
    (y := 0) (s := w.length) hm ha (by omega) (by omega : 0+m≤w.length)
  change MarkerTimed (MarkerStep w.length (copyOnly h))
    (S .copyConsume m 0 0 a w.length) (2*m+2)
    (S (R h 0 (Nat.zero_le h)) m 0 (0+m) a w.length) at hp
  rw [Nat.zero_add] at hp
  apply silent_lift w (copyOnly h) d _ hp
  intro x y hs
  obtain ⟨e,p⟩ := x
  obtain ⟨l,hl,hb⟩ := hs
  cases e <;> first | exact ⟨⟨l,hl,hb⟩,rfl⟩ | cases hl
private def blockPrefix {h : ℕ} (w : List Bool) (c k : ℕ)
    (old : Fin h → Bool) : Fin h → Bool :=
  fun i => if i.val<k then w.getD (c*h+i.val) false else old i
private theorem blockPrefix_zero {h : ℕ} (w : List Bool) (c : ℕ) (old : Fin h → Bool) :
    blockPrefix w c 0 old=old := by
  funext i
  simp [blockPrefix]
private theorem blockPrefix_succ {h : ℕ} (w : List Bool) (c k : ℕ) (hk : k<h)
    (old : Fin h → Bool) :
    Function.update (blockPrefix w c k old) ⟨k,hk⟩ (w.getD (c*h+k) false) =
      blockPrefix w c (k+1) old := by
  funext i
  by_cases he : i.val=k
  · have hi : i=(⟨k,hk⟩ : Fin h) := Fin.ext he
    subst i
    simp [blockPrefix,Function.update]
  · have hi : i≠(⟨k,hk⟩ : Fin h) := fun h' => he (congrArg Fin.val h')
    rw [Function.update_of_ne hi]
    unfold blockPrefix
    by_cases hl : i.val<k
    · rw [ite_eq_left hl,ite_eq_left (by omega : i.val<k+1)]
    · rw [ite_eq_right hl,ite_eq_right (by omega : ¬ i.val<k+1)]
private theorem blockPrefix_full {h : ℕ} (w : List Bool) (c : ℕ) (old : Fin h → Bool) :
    List.ofFn (blockPrefix w c h old)=adviceLayerBlockAt h w c := by
  unfold adviceLayerBlockAt
  apply congrArg (fun b : Fin h → Bool => List.ofFn b)
  funext i
  exact ite_eq_left i.isLt
private theorem read_data {h : ℕ} (w : List Bool) (d : AdviceScanData h)
    {m x a c k : ℕ} (hm : m≤w.length) (hx : x≤w.length)
    (ha : w.length=c*h+a) (hk : k≤h) (hka : k≤a) :
    MarkerTimed (adviceScanDataStep w)
      (S (R h 0 (Nat.zero_le h)) m 0 x a w.length,d) k
      (S (R h k hk) m 0 x (a-k) w.length,(blockPrefix w c k d.1,d.2)) := by
  induction k with
  | zero =>
      rw [blockPrefix_zero]
      cases d
      rfl
  | succ k ih =>
      have hp := ih (by omega) (by omega)
      have hs := scan_read_step (h := h) (n := w.length) (m := m) (x := x)
        (a := a-k) (j := k) (by omega) hm hx (by omega) (by omega)
      have he : a-k-1=a-(k+1) := by omega
      rw [he] at hs
      refine ⟨_,hp,hs,?_⟩
      have hv := scan_view_letter w (S (R h k (by omega)) m 0 x (a-k) w.length) 3
        (by change 0<a-k; omega) (by change a-k≤w.length; omega)
      change scanView w (S (R h k (by omega)) m 0 x (a-k) w.length) 3 =
        .letter (w.getD (w.length-(a-k)) false) at hv
      have hi : w.length-(a-k)=c*h+k := by omega
      rw [hi] at hv
      change (blockPrefix w c (k+1) d.1,d.2) =
        adviceScanUpdate h (R h k (by omega)) (blockPrefix w c k d.1,d.2)
          (scanView w (S (R h k (by omega)) m 0 x (a-k) w.length))
      rw [scan_update_short (by omega : k<h),hv]
      exact congrArg (fun f : Fin h → Bool => (f,d.2))
        (blockPrefix_succ w c k (by omega : k<h) d.1).symm
private def nextColumn {m : ℕ} (hm : 0<m) (j : Fin m) : Fin m :=
  if he : j.val+1=m then ⟨0,hm⟩ else ⟨j.val+1,by have hj := j.isLt; omega⟩
private theorem next_distance {m : ℕ} (hm : 0<m) (j : Fin m) :
    adviceScanNext m (m-j.val)=m-(nextColumn hm j).val := by
  have hj := j.isLt
  by_cases he : j.val+1=m
  · have hx : m-j.val=1 := by omega
    rw [adviceScanNext,ite_eq_left hx,nextColumn,dite_eq_left he]
    rfl
  · have hx : m-j.val≠1 := by omega
    rw [adviceScanNext,ite_eq_right hx,nextColumn,dite_eq_right he]
    change m-j.val-1=m-(j.val+1)
    omega
private def replayNext {m : ℕ} (w : List Bool) (j : Fin m)
    (s : AdviceLayerReplayState 5) (cmd : AdviceLayerCommand 5) : AdviceLayerReplayState 5 :=
  let u := adviceLayerReplayApply s cmd (adviceLayerDataBit m w j)
  if j.val+1=m then adviceLayerReplayCommit u else u
private theorem command_data {h : ℕ} (w : List Bool) (d : AdviceScanData h)
    {m a c : ℕ} (hm : 0<m) (hml : m≤w.length) (j : Fin m)
    (ha : w.length=c*h+a) (hb : h≤a) :
    ∃ d', MarkerTimed (adviceScanDataStep w)
      (S (R h 0 (Nat.zero_le h)) m 0 (m-j.val) a w.length,d)
      (adviceScanCost h m (m-j.val))
      (S (R h 0 (Nat.zero_le h)) m 0 (m-(nextColumn hm j).val) (a-h) w.length,d') ∧
      adviceScanReplay d'=replayNext w j (adviceScanReplay d)
        (decodeAdviceLayerCommand (adviceLayerBlockAt h w c)) := by
  have hj := j.isLt
  let x := m-j.val
  have hx : 0<x := by dsimp [x]; omega
  have hxm : x≤m := by dsimp [x]; omega
  let b := blockPrefix w c h d.1
  let u := adviceLayerReplayApply (adviceScanReplay d)
    (decodeAdviceLayerCommand (adviceLayerBlockAt h w c)) (adviceLayerDataBit m w j)
  have hp := read_data (h := h) w d (m := m) (x := x) (a := a) (c := c) (k := h)
    hml (by omega) ha le_rfl hb
  change MarkerTimed (adviceScanDataStep w) _ h
    (S (R h h le_rfl) m 0 x (a-h) w.length,(b,d.2)) at hp
  have hbit := scan_view_letter w (S (R h h le_rfl) m 0 x (a-h) w.length) 2
    (by change 0<x; exact hx) (by change x≤w.length; exact hxm.trans hml)
  change scanView w (S (R h h le_rfl) m 0 x (a-h) w.length) 2 =
    .letter (w.getD (w.length-x) false) at hbit
  have hidx : w.length-x=w.length-m+j.val := by dsimp [x]; omega
  rw [hidx] at hbit
  have he : adviceScanDataStep w
      (S (R h h le_rfl) m 0 x (a-h) w.length,(b,d.2))
      (S .advance m 0 x (a-h) w.length,adviceScanPack b u) := by
    refine ⟨scan_execute_step h hml (by omega) (by omega),?_⟩
    change adviceScanPack b u=adviceScanUpdate h (R h h le_rfl) (b,d.2)
      (scanView w (S (R h h le_rfl) m 0 x (a-h) w.length))
    rw [scan_update_full,hbit]
    change adviceScanPack b (adviceLayerReplayApply (adviceScanReplay d)
        (decodeAdviceLayerCommand (adviceLayerBlockAt h w c)) (adviceLayerDataBit m w j)) =
      adviceScanPack b (adviceLayerReplayApply (adviceScanReplay d)
        (decodeAdviceLayerCommand (List.ofFn b)) (adviceLayerDataBit m w j))
    rw [show List.ofFn b=adviceLayerBlockAt h w c from blockPrefix_full w c d.1]
  have hv : adviceScanDataStep w
      (S .advance m 0 x (a-h) w.length,adviceScanPack b u)
      (S .check m 0 (x-1) (a-h) w.length,adviceScanPack b u) :=
    ⟨scan_advance_step h hml (by omega) hx (by omega),rfl⟩
  have hpath := marker_timed_append (marker_timed_append hp (marker_timed_single he)) (marker_timed_single hv)
  by_cases hwrap : j.val+1=m
  · have hx' : x=1 := by dsimp [x]; omega
    have hzero : x-1=0 := by omega
    rw [hzero] at hpath
    let d' := adviceScanPack b (adviceLayerReplayCommit u)
    have hc : adviceScanDataStep w (S .check m 0 0 (a-h) w.length,adviceScanPack b u)
        (S .copyConsume m 0 0 (a-h) w.length,d') := by
      refine ⟨scan_check_wrap h hml (by omega),?_⟩
      have hright := (scan_view_right (h := h) w (S .check m 0 0 (a-h) w.length) 2).mpr rfl
      change adviceScanPack b (adviceLayerReplayCommit u) =
        (if scanView w (S (AdviceScanPhase.check : AdviceScanPhase h) m 0 0 (a-h) w.length) 2=.right then
          adviceScanPack b (adviceLayerReplayCommit (adviceScanReplay (adviceScanPack b u))) else adviceScanPack b u)
      rw [ite_eq_left hright,replay_pack]
    have hcopy := copy_data (h := h) w d' hml (by omega : a-h≤w.length+1)
    have ht := marker_timed_append (marker_timed_append hpath (marker_timed_single hc)) hcopy
    refine ⟨d',?_,?_⟩
    · change MarkerTimed (adviceScanDataStep w) _ (adviceScanCost h m x)
        (S (R h 0 (Nat.zero_le h)) m 0 (m-(nextColumn hm j).val) (a-h) w.length,d')
      rw [adviceScanCost,ite_eq_left hx',nextColumn,dite_eq_left hwrap]
      change MarkerTimed (adviceScanDataStep w) _ (h+3+(2*m+2))
        (S (R h 0 (Nat.zero_le h)) m 0 m (a-h) w.length,d')
      exact ht
    · unfold replayNext
      rw [ite_eq_left hwrap]
      change adviceScanReplay (adviceScanPack b (adviceLayerReplayCommit u))=adviceLayerReplayCommit u
      exact replay_pack b (adviceLayerReplayCommit u)
  · have hx' : x≠1 := by dsimp [x]; omega
    have hpos : 0<x-1 := by omega
    have hc : adviceScanDataStep w (S .check m 0 (x-1) (a-h) w.length,adviceScanPack b u)
        (S (R h 0 (Nat.zero_le h)) m 0 (x-1) (a-h) w.length,adviceScanPack b u) := by
      refine ⟨scan_check_nowrap h hml (by omega) hpos (by omega),?_⟩
      have hnot : scanView w (S (AdviceScanPhase.check : AdviceScanPhase h) m 0 (x-1) (a-h) w.length) 2≠.right := by
        intro hh
        have hz := (scan_view_right w (S (AdviceScanPhase.check : AdviceScanPhase h) m 0 (x-1) (a-h) w.length) 2).mp hh
        change x-1=0 at hz
        omega
      change adviceScanPack b u =
        (if scanView w (S (AdviceScanPhase.check : AdviceScanPhase h) m 0 (x-1) (a-h) w.length) 2=.right then
          adviceScanPack b (adviceLayerReplayCommit (adviceScanReplay (adviceScanPack b u))) else adviceScanPack b u)
      rw [ite_eq_right hnot]
    have ht := marker_timed_append hpath (marker_timed_single hc)
    refine ⟨adviceScanPack b u,?_,?_⟩
    · have hnext : m-(nextColumn hm j).val=x-1 := by
        rw [← next_distance hm j]
        change adviceScanNext m x=x-1
        rw [adviceScanNext,ite_eq_right hx']
      change MarkerTimed (adviceScanDataStep w) _ (adviceScanCost h m x) _
      rw [adviceScanCost,ite_eq_right hx',hnext]
      exact ht
    · unfold replayNext
      rw [ite_eq_right hwrap]
      change adviceScanReplay (adviceScanPack b u)=u
      exact replay_pack b u
def commandSlice (h : ℕ) (w : List Bool) (c b : ℕ) : List (AdviceLayerCommand 5) :=
  (List.range b).map (fun i => decodeAdviceLayerCommand (adviceLayerBlockAt h w (c+i)))
private theorem range_map_shift {α : Type} (F : ℕ → α) (c b : ℕ) :
    (List.range (b+1)).map (fun i => F (c+i))=F c::(List.range b).map (fun i => F (c+1+i)) := by
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  refine congrArg₂ List.cons rfl (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply]
  congr 1
  omega
private theorem commandSlice_succ (h : ℕ) (w : List Bool) (c b : ℕ) :
    commandSlice h w c (b+1)=decodeAdviceLayerCommand (adviceLayerBlockAt h w c)::commandSlice h w (c+1) b :=
  range_map_shift (fun k => decodeAdviceLayerCommand (adviceLayerBlockAt h w k)) c b
private theorem scan_replay_cons {m : ℕ} (hm : 0<m) (w : List Bool) (j : Fin m)
    (s : AdviceLayerReplayState 5) (cmd : AdviceLayerCommand 5) (cs : List (AdviceLayerCommand 5)) :
    adviceLayerReplayScan m hm w (cmd::cs) j s =
      adviceLayerReplayScan m hm w cs (nextColumn hm j) (replayNext w j s cmd) := by
  rw [adviceLayerReplayScan]
  unfold nextColumn replayNext
  by_cases he : j.val+1=m
  · rw [dite_eq_left he,ite_eq_left he,dite_eq_left he]
  · rw [dite_eq_right he,ite_eq_right he,dite_eq_right he]

/-- Every complete-command prefix has the abstract replay semantics
with the cyclic column given by its actual X distance (Theorem 26). -/
theorem adviceScan_commands_data {h : ℕ} (w : List Bool) (b : ℕ) {m : ℕ}
    (hm : 0<m) (hml : m≤w.length) (j : Fin m) (a c : ℕ) (d : AdviceScanData h)
    (ha : w.length=c*h+a) (hb : b*h≤a) :
    ∃ d', MarkerTimed (adviceScanDataStep w)
      (S (R h 0 (Nat.zero_le h)) m 0 (m-j.val) a w.length,d)
      (adviceScanTicks h m b (m-j.val))
      (S (R h 0 (Nat.zero_le h)) m 0 (adviceScanAfter m b (m-j.val)) (a-b*h) w.length,d') ∧
      adviceScanReplay d'=adviceLayerReplayScan m hm w (commandSlice h w c b) j (adviceScanReplay d) := by
  induction b generalizing j a c d with
  | zero =>
      refine ⟨d,?_,rfl⟩
      change (S (R h 0 (Nat.zero_le h)) m 0 (m-j.val) (a-0*h) w.length,d) =
        (S (R h 0 (Nat.zero_le h)) m 0 (m-j.val) a w.length,d)
      rw [Nat.zero_mul,Nat.sub_zero]
  | succ b ih =>
      have hb' : b*h+h≤a := by rw [Nat.succ_mul] at hb; exact hb
      obtain ⟨u,hu,hv⟩ := command_data (h := h) w d hm hml j ha (by omega)
      have hn : w.length=(c+1)*h+(a-h) := by rw [Nat.succ_mul]; omega
      obtain ⟨v,hp,hr⟩ := ih (nextColumn hm j) (a-h) (c+1) u hn (by omega)
      rw [← next_distance hm j] at hp
      have hu' := hu
      rw [← next_distance hm j] at hu'
      have hpath := marker_timed_append hu' hp
      have he : a-h-b*h=a-(b+1)*h := by rw [Nat.succ_mul]; omega
      rw [he] at hpath
      refine ⟨v,hpath,?_⟩
      rw [hr,hv,commandSlice_succ,scan_replay_cons]

private theorem tail_data {h : ℕ} (w : List Bool) (d : AdviceScanData h)
    {m x a c : ℕ} (hm : m≤w.length) (hx : x≤w.length)
    (ha : w.length=c*h+a) (hr : a<h) :
    ∃ d', MarkerTimed (adviceScanDataStep w)
      (S (R h 0 (Nat.zero_le h)) m 0 x a w.length,d) (a+1)
      (S .done m 0 x 0 w.length,d') ∧ adviceScanReplay d'=adviceScanReplay d := by
  have hp := read_data (h := h) w d (m := m) (x := x) (a := a) (c := c) (k := a)
    hm hx ha hr.le le_rfl
  rw [Nat.sub_self] at hp
  let d' : AdviceScanData h := (blockPrefix w c a d.1,d.2)
  have hs : adviceScanDataStep w (S (R h a hr.le) m 0 x 0 w.length,d')
      (S .done m 0 x 0 w.length,d') := by
    refine ⟨scan_stop_step hr hm hx,?_⟩
    change d'=adviceScanUpdate h (R h a hr.le) d'
      (scanView w (S (R h a hr.le) m 0 x 0 w.length))
    have hright := (scan_view_right w (S (R h a hr.le) m 0 x 0 w.length) 3).mpr rfl
    rw [scan_update_short hr,hright]
  exact ⟨d',marker_timed_append hp (marker_timed_single hs),rfl⟩

private theorem square_data {h : ℕ} (hh : 0<h) (w : List Bool) {m : ℕ}
    (hm : 2≤m) (hn : w.length=m*m) :
    ∃ d', MarkerTimed (adviceScanDataStep w)
      (adviceScanEmbed h (markerStart markerSquareTable w.length),adviceScanInitial h)
      (adviceScanTotalTime h w.length m)
      (S .done m 0 (adviceScanAfter m (w.length/h) m) 0 w.length,d') ∧
      (adviceScanReplay d').done.getD false=adviceReplay h m w := by
  have hml : m≤w.length := by
    have h := Nat.mul_le_mul_left m (show 1≤m by omega)
    rw [Nat.mul_one,← hn] at h
    exact h
  have hp := root_data w (adviceScanInitial h) (marker_square_success_run hm hn)
  rw [← hn] at hp
  have hs : adviceScanDataStep w
      (S (.root .success) m 0 0 w.length w.length,adviceScanInitial h)
      (S .copyConsume m 0 0 w.length w.length,adviceScanInitial h) :=
    ⟨scan_root_success_step h hml,rfl⟩
  have hc := copy_data (h := h) w (adviceScanInitial h) hml (by omega : w.length≤w.length+1)
  have hready := marker_timed_append (marker_timed_append hp (marker_timed_single hs)) hc
  have hm' : 0<m := by omega
  let j : Fin m := ⟨0,hm'⟩
  obtain ⟨u,hu,he⟩ := adviceScan_commands_data (h := h) w (w.length/h)
    hm' hml j w.length 0 (adviceScanInitial h) (by omega)
    (Nat.div_mul_le_self w.length h)
  change MarkerTimed (adviceScanDataStep w)
    (S (R h 0 (Nat.zero_le h)) m 0 (m-0) w.length w.length,adviceScanInitial h) _
    (S (R h 0 (Nat.zero_le h)) m 0 (adviceScanAfter m (w.length/h) (m-0))
      (w.length-w.length/h*h) w.length,u) at hu
  rw [Nat.sub_zero] at hu
  have hsum : w.length/h*h+w.length%h=w.length := by
    rw [Nat.mul_comm (w.length/h) h]
    exact Nat.div_add_mod w.length h
  have hrem : w.length-w.length/h*h=w.length%h := by omega
  rw [hrem] at hu
  have hx := (adviceScan_after_bound (w.length/h) hm' (le_rfl : m≤m)).2.trans hml
  obtain ⟨v,hv,hr⟩ := tail_data (h := h) w u hml hx hsum.symm (Nat.mod_lt w.length hh)
  refine ⟨v,marker_timed_append (marker_timed_append hready hu) hv,?_⟩
  rw [hr,he]
  unfold adviceReplay adviceReplayAtWidth
  rw [dite_eq_left hm']
  have hcmd : commandSlice h w 0 (w.length/h)=decodeAdviceLayerStream (C := 5) h w := by
    unfold commandSlice decodeAdviceLayerStream
    rw [ite_eq_right (Nat.ne_of_gt hh)]
    simp only [Nat.zero_add]
  have hinit : adviceScanReplay (adviceScanInitial h)=adviceLayerReplayInitial 5 :=
    replay_pack (fun _ : Fin h => false) (adviceLayerReplayInitial 5)
  change (adviceLayerReplayScan m hm' w (commandSlice h w 0 (w.length/h))
      ⟨0,hm'⟩ (adviceScanReplay (adviceScanInitial h))).done.getD false =
    (adviceLayerReplayScan m hm' w (decodeAdviceLayerStream (C := 5) h w)
      ⟨0,hm'⟩ (adviceLayerReplayInitial 5)).done.getD false
  rw [hcmd,hinit]

def forgetData {h : ℕ} (w : List Bool)
    (c : HolzerConfig 5 (Fintype.card (AdviceScanPhase h × AdviceScanData h)) w.length) :
    EState h :=
  (markerAbstract (E := AdviceScanPhase h) (D := AdviceScanData h) c,
    (markerDecode (AdviceScanPhase h) (AdviceScanData h) c).1.2)

private theorem view_numbered {h : ℕ} (w : List Bool)
    (c : HolzerConfig 5 (Fintype.card (AdviceScanPhase h × AdviceScanData h)) w.length) :
    scanView w (forgetData w c).1=HolzerObserve w c := by
  funext i
  unfold scanView HolzerObserve
  apply congrArg (HolzerRead w)
  apply Fin.ext
  change w.length+1-markerDistance (c.pos i)=(c.pos i).val
  have he := marker_distance_balance (c.pos i)
  omega

private theorem data_number_lift {h : ℕ} (w : List Bool) (t : ℕ)
    (c : HolzerConfig 5 (Fintype.card (AdviceScanPhase h × AdviceScanData h)) w.length)
    (z : EState h) (hs : adviceScanDataStep w (forgetData w c) z) :
    ∃ d, HolzerStep (HolzerUniformExecution (adviceSquareScanTable h).machine) w t c d ∧ forgetData w d=z := by
  let P := adviceSquareScanTable h
  have hstep : MarkerStep w.length P.rule (forgetData w c).1 z.1 := by
    change MarkerStep w.length (adviceScanTable h _ _ _).rule _ _
    rw [adviceScan_rule_eq]
    exact hs.1
  obtain ⟨d,hd,hz⟩ := marker_number_lift P w t c z.1 hstep
  refine ⟨d,hd,Prod.ext hz ?_⟩
  have hb : BpStep w P.table (markerDecode (AdviceScanPhase h) (AdviceScanData h) c)
      (markerDecode (AdviceScanPhase h) (AdviceScanData h) d) := by
    apply (bpStep_instruction w P.table _ _).mpr
    rw [marker_decode_number (E := AdviceScanPhase h) (D := AdviceScanData h),
      marker_decode_number (E := AdviceScanPhase h) (D := AdviceScanData h)]
    exact (headUniform_step P.machine w t c d).mp hd
  obtain ⟨l,hl,_⟩ := hb
  have he := (marker_row_mem P _ _ _ l).mp hl
  change (markerDecode (AdviceScanPhase h) (AdviceScanData h) d).1.2=z.2
  rw [hs.2,view_numbered]
  exact he.2

/-- A data-annotated schedule lifts at the same time to the actual
numbered machine, preserving both phase coordinates and replay fields. -/
theorem adviceScan_data_run_lift {h : ℕ} (w : List Bool) (t : ℕ) (z : EState h)
    (hp : MarkerTimed (adviceScanDataStep w)
      (adviceScanEmbed h (markerStart markerSquareTable w.length),adviceScanInitial h) t z) :
    ∃ c, HolzerRun (HolzerUniformExecution (adviceSquareScanTable h).machine) w t c ∧ forgetData w c=z := by
  induction t generalizing z with
  | zero =>
      change z=(adviceScanEmbed h (markerStart markerSquareTable w.length),adviceScanInitial h) at hp
      subst z
      refine ⟨HolzerInitial (adviceSquareScanTable h).machine.start,rfl,Prod.ext ?_ ?_⟩
      · exact marker_abstract_initial (adviceSquareScanTable h)
      · change ((bpCode (AdviceScanPhase h × AdviceScanData h)).symm
          (bpCode (AdviceScanPhase h × AdviceScanData h) (.root .precheck,adviceScanInitial h))).2=_
        rw [Equiv.symm_apply_apply]
  | succ t ih =>
      obtain ⟨u,hu,hz⟩ := hp
      obtain ⟨c,hc,he⟩ := ih u hu
      have hs : adviceScanDataStep w (forgetData w c) z := by rw [he]; exact hz
      obtain ⟨d,hd,hf⟩ := data_number_lift w t c z hs
      exact ⟨d,⟨c,hc,hd⟩,hf⟩

private theorem scanner_accepts_square {h : ℕ} (hh : 0<h) (w : List Bool)
    {m : ℕ} (hm : 2≤m) (hn : w.length=m*m) :
    HolzerUniformAccepts (adviceSquareScanTable h).machine w ↔ adviceReplay h m w=true := by
  obtain ⟨d,hp,he⟩ := square_data hh w hm hn
  obtain ⟨c,hc,hz⟩ := adviceScan_data_run_lift w _ _ hp
  have hphase : (markerDecode (AdviceScanPhase h) (AdviceScanData h) c).1.1=.done :=
    congrArg (fun s : EState h => s.1.1) hz
  have hdata : (markerDecode (AdviceScanPhase h) (AdviceScanData h) c).1.2=d :=
    congrArg Prod.snd hz
  have ht : (adviceSquareScanTable h).terminal (markerDecode (AdviceScanPhase h) (AdviceScanData h) c).1.1=true := by
    rw [hphase]
    rfl
  refine (marker_accept_terminal (adviceSquareScanTable h) w _ c hc ht).trans ?_
  rw [hphase,hdata]
  change ((adviceScanReplay d).done.getD false=true) ↔ _
  rw [he]

private theorem scanner_rejects_nonsquare {h : ℕ} (w : List Bool)
    (hn : ¬ ∃ m : ℕ, 2≤m ∧ w.length=m*m) :
    ¬ HolzerUniformAccepts (adviceSquareScanTable h).machine w := by
  obtain ⟨T,z,hp,hz⟩ := adviceScan_nonsquare_run h w.length hn
  have ht : MarkerTimed (MarkerStep w.length (adviceSquareScanTable h).rule)
      (markerStart (adviceSquareScanTable h) w.length) T z := by
    change MarkerTimed (MarkerStep w.length (adviceScanTable h _ _ _).rule)
      (markerStart (adviceScanTable h _ _ _) w.length) T z
    rw [adviceScan_rule_eq,adviceScan_start_eq]
    exact hp
  obtain ⟨c,hc,he⟩ := marker_run_lift (adviceSquareScanTable h) w T z ht
  have hphase : (markerDecode (AdviceScanPhase h) (AdviceScanData h) c).1.1=.root .failure :=
    (congrArg Prod.fst he).trans hz
  have ht' : (adviceSquareScanTable h).terminal (markerDecode (AdviceScanPhase h) (AdviceScanData h) c).1.1=true := by
    rw [hphase]
    rfl
  intro ha
  have hb := (marker_accept_terminal (adviceSquareScanTable h) w T c hc ht').mp ha
  rw [hphase] at hb
  change false=true at hb
  cases hb

private theorem scan_square_unique {a b : ℕ} (he : a*a=b*b) : a=b := by
  by_contra hne
  by_cases hlt : a<b
  · have h : a*a<b*b := calc
      a*a ≤ a*b := Nat.mul_le_mul_left _ hlt.le
      _ < b*b := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  · have hgt : b<a := by omega
    have h : b*b<a*a := calc
      b*b ≤ b*a := Nat.mul_le_mul_left _ hgt.le
      _ < a*a := Nat.mul_lt_mul_of_pos_right hgt (by omega)
    omega

/-- The all-word five-head scanner, including synchronization and
the exact arbitrary-word replay predicate (Holzer, Theorem 26). -/
theorem holzerSquareScan_holds :
    HolzerSquareScanStatement (adviceLayerBlockLength 5) := by
  let h := adviceLayerBlockLength 5
  have hh : 0<h := adviceLayerBlockLength_pos 5
  have hmach := adviceScan_machine_holds hh (adviceScanInitial h) (adviceScanUpdate h)
    (fun d => (adviceScanReplay d).done.getD false)
  refine ⟨_,(adviceSquareScanTable h).machine,hmach.1,hmach.2.1,?_⟩
  intro N w hw
  subst N
  by_cases hs : ∃ m : ℕ, 2≤m ∧ w.length=m*m
  · obtain ⟨m,hm,hn⟩ := hs
    rw [scanner_accepts_square hh w hm hn]
    constructor
    · intro he
      exact ⟨m,hm,hn,he⟩
    · rintro ⟨r,_hr,hrr,he⟩
      have hmr := scan_square_unique (hn.symm.trans hrr)
      subst r
      exact he
  · constructor
    · intro he
      exact (scanner_rejects_nonsquare (h := h) w hs he).elim
    · rintro ⟨m,hm,hn,_⟩
      exact (hs ⟨m,hm,hn⟩).elim

end
end Agafonov.Holzer

