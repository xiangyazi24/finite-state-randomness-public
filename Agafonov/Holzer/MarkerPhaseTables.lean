module
public import Agafonov.Holzer.HeadProgramNumbering
public import Agafonov.Holzer.LemmaTwo
@[expose] public section
/-!
# Marker-only schedules with finite data
Holzer (2002), Definition 1, Lemma 2, and Theorem 26.
A schedule is separated from the data updated at each real unit step.
Right distances are mathematical coordinates, not observations made
by the machine. The only schedule observations are the three markers.
-/
namespace Agafonov.Holzer

/-- The ordinary letters are deliberately identified (Definition 1). -/
inductive MarkerStatus where
  | left
  | inside
  | right
  deriving DecidableEq
abbrev MarkerView (k : ℕ) := Fin k → MarkerStatus
def markerSymbol : HolzerTapeSym Bool → MarkerStatus
  | .left => .left
  | .letter _ => .inside
  | .right => .right
def markerMask {k : ℕ} (v : HolzerView Bool k) : MarkerView k :=
  fun i => markerSymbol (v i)

def markerDistance {n : ℕ} (p : Fin (n + 2)) : ℕ :=
  n + 1 - p.val
def markerStatusAt (n d : ℕ) : MarkerStatus :=
  if d = 0 then .right else if d = n + 1 then .left else .inside
/-- Right-distance coordinates are bounded and recover the physical
coordinate exactly (Holzer, Definition 1). -/
theorem marker_distance_balance {n : ℕ} (p : Fin (n + 2)) :
    markerDistance p + p.val = n + 1 := by
  have hp := p.isLt
  unfold markerDistance
  omega
/-- The numerical marker test agrees with the actual masked read,
including the two markers on the empty word (Definition 1). -/
theorem marker_read_status (w : List Bool) (p : Fin (w.length + 2)) :
    markerSymbol (HolzerRead w p) = markerStatusAt w.length (markerDistance p) := by
  have hp := p.isLt
  by_cases hl : p.val = 0
  · rw [(bp_read_left w p).mpr hl]
    simp [markerSymbol,markerStatusAt,markerDistance,hl]
  · by_cases hr : p.val = w.length + 1
    · rw [(bp_read_right w p).mpr hr]
      simp [markerSymbol,markerStatusAt,markerDistance,hr]
    · have hn : w.length + 1 - p.val ≠ 0 := by omega
      have hm : w.length + 1 - p.val ≠ w.length + 1 := by omega
      simp [HolzerRead,hl,hr,markerSymbol,markerStatusAt,markerDistance,hn,hm]

/-- A fixed signed action has at most one bounded successor (Lemma 2). -/
theorem marker_local_unique {k q : ℕ} (δ : HolzerInstruction Bool k q)
    (w : List Bool) (c d e : HolzerConfig k q w.length)
    (a : HolzerAction k q) (hd : HolzerLocalStep δ w c a d)
    (he : HolzerLocalStep δ w c a e) : d = e := by
  have hs : d.state = e.state := hd.2.1.trans he.2.1.symm
  have hp : d.pos = e.pos := by
    funext i
    apply Fin.ext
    have hdi : ((d.pos i).val : ℤ) = ((c.pos i).val : ℤ) +
        HolzerOffset (a.2 i) := hd.2.2 i
    have hei : ((e.pos i).val : ℤ) = ((c.pos i).val : ℤ) +
        HolzerOffset (a.2 i) := he.2.2 i
    omega
  cases d
  cases e
  cases hs
  cases hp
  rfl
/-- Every legal enabled action has exactly one successor, without
clipping outward moves (Holzer, Lemma 2). -/
theorem marker_action_exists_unique {k q : ℕ} (δ : HolzerInstruction Bool k q)
    (w : List Bool) (c : HolzerConfig k q w.length) (a : HolzerAction k q)
    (ha : HolzerEnabled δ c.state (HolzerObserve w c) a) :
    ∃! d, HolzerLocalStep δ w c a d := by
  obtain ⟨d,hd⟩ := HolzerLocalStep_exists δ w c a ha
  exact ⟨d,hd,fun e he => marker_local_unique δ w c e d a he hd⟩
/-- Exact finite paths, with the number of actual steps retained
(Holzer, Definition 1). A zero-time path has equal endpoints. -/
def MarkerTimed {X : Type} (R : X → X → Prop) (x : X) : ℕ → X → Prop
  | 0,z => z = x
  | t+1,z => ∃ y, MarkerTimed R x t y ∧ R y z
theorem marker_timed_single {X : Type} {R : X → X → Prop} {x y : X}
    (h : R x y) : MarkerTimed R x 1 y :=
  ⟨x,rfl,h⟩

/-- Compose exact timed paths by adding their real durations. -/
theorem marker_timed_append {X : Type} {R : X → X → Prop}
    {x y z : X} {a b : ℕ}
    (h : MarkerTimed R x a y) (g : MarkerTimed R y b z) :
    MarkerTimed R x (a+b) z := by
  induction b generalizing z with
  | zero =>
      change z = y at g
      subst z
      exact h
  | succ b ih =>
      obtain ⟨u,hu,hz⟩ := g
      exact ⟨u,ih hu,hz⟩
/-- Split a timed path at an arbitrary specified step. -/
theorem marker_timed_split {X : Type} {R : X → X → Prop}
    {x z : X} {a b : ℕ} (h : MarkerTimed R x (a+b) z) :
    ∃ y, MarkerTimed R x a y ∧ MarkerTimed R y b z := by
  induction b generalizing z with
  | zero => exact ⟨z,h,rfl⟩
  | succ b ih =>
      obtain ⟨u,hu,hz⟩ := h
      obtain ⟨y,hy,hyu⟩ := ih hu
      exact ⟨y,hy,u,hyu,hz⟩
/-- Functional local steps give unique endpoints at each exact time. -/
theorem marker_timed_unique {X : Type} {R : X → X → Prop}
    (hf : ∀ x y z, R x y → R x z → y = z)
    {x y z : X} {t : ℕ} (hy : MarkerTimed R x t y)
    (hz : MarkerTimed R x t z) : y = z := by
  induction t generalizing y z with
  | zero => exact hy.trans hz.symm
  | succ t ih =>
      obtain ⟨u,hu,hy'⟩ := hy
      obtain ⟨v,hv,hz'⟩ := hz
      have he := ih hu hv
      subst v
      exact hf u y z hy' hz'
/-- No positive-duration real path starts at a blocked configuration. -/
theorem marker_timed_blocked {X : Type} {R : X → X → Prop} {x y : X}
    (hb : ∀ z, ¬ R x z) {t : ℕ} (h : MarkerTimed R x t y) :
    t = 0 := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
      obtain ⟨u,hu,hy⟩ := h
      have ht := ih hu
      subst t
      change u = x at hu
      subst u
      exact (hb y hy).elim

/-- A functional schedule with one completed blocked path has no
earlier deadlock and no longer path (Holzer, Definition 1, U). -/
theorem marker_timed_halt {X : Type} {R : X → X → Prop}
    (hf : ∀ x y z, R x y → R x z → y = z)
    {x z : X} {T : ℕ} (hT : MarkerTimed R x T z)
    (hb : ∀ u, ¬ R z u) {t : ℕ} {y : X}
    (ht : MarkerTimed R x t y) :
    t ≤ T ∧ ((∀ u, ¬ R y u) ↔ t = T) := by
  have hle : t ≤ T := by
    by_contra hn
    have he : T + (t-T) = t := by omega
    have h' : MarkerTimed R x (T+(t-T)) y := by rw [he]; exact ht
    obtain ⟨v,hv,hr⟩ := marker_timed_split h'
    have hvz := marker_timed_unique hf hv hT
    subst v
    have hz := marker_timed_blocked hb hr
    omega
  refine ⟨hle,?_⟩
  constructor
  · intro hby
    have he : t + (T-t) = T := by omega
    have h' : MarkerTimed R x (t+(T-t)) z := by rw [he]; exact hT
    obtain ⟨v,hv,hr⟩ := marker_timed_split h'
    have hvy := marker_timed_unique hf hv ht
    subst v
    have hh := marker_timed_blocked hby hr
    omega
  · intro he
    subst t
    have hyz := marker_timed_unique hf ht hT
    subst y
    exact hb
abbrev MarkerPlan (E : Type) (k : ℕ) :=
  E → MarkerView k → Option (E × BpMotion k)
abbrev MarkerState (E : Type) (k : ℕ) := E × (Fin k → ℕ)
/-- The numerical schedule uses right distances. The signed displacement
is the negative of the distance change. A successor must be bounded;
the source bound is inherited from a bounded initial configuration. -/
def MarkerStep {E : Type} {k : ℕ} (n : ℕ) (plan : MarkerPlan E k)
    (x y : MarkerState E k) : Prop :=
  ∃ m : BpMotion k,
    plan x.1 (fun i => markerStatusAt n (x.2 i)) = some (y.1,m) ∧
    ∀ i, y.2 i ≤ n+1 ∧
      (y.2 i : ℤ) + HolzerOffset (m i) = (x.2 i : ℤ)

/-- The schedule relation is functional even outside reachable states. -/
theorem marker_step_unique {E : Type} {k : ℕ} (n : ℕ) (plan : MarkerPlan E k)
    (x y z : MarkerState E k) (hy : MarkerStep n plan x y)
    (hz : MarkerStep n plan x z) : y = z := by
  obtain ⟨m,hm,hy⟩ := hy
  obtain ⟨l,hl,hz⟩ := hz
  have he := Option.some.inj (hm.symm.trans hl)
  have hs : y.1 = z.1 := (Prod.mk.inj he).1
  have hml : m = l := (Prod.mk.inj he).2
  subst l
  apply Prod.ext hs
  funext i
  have hyi := (hy i).2
  have hzi := (hz i).2
  omega
/-- A finite phase table with a separate finite data register.
The phase/motion rule has no data argument, enforcing the independence
hypothesis structurally. Data may use the complete actual view.
The terminal gate always produces an empty row (Holzer, Theorem 26). -/
structure MarkerPhaseTable (E D : Type) (k : ℕ) where
  start : E
  initData : D
  terminal : E → Bool
  plan : MarkerPlan E k
  update : E → D → HolzerView Bool k → D
  accept : E → D → Bool
def MarkerPhaseTable.rule {E D : Type} {k : ℕ}
    (P : MarkerPhaseTable E D k) : MarkerPlan E k :=
  fun e v => if P.terminal e then none else P.plan e v
def MarkerPhaseTable.table {E D : Type} {k : ℕ}
    (P : MarkerPhaseTable E D k) : BpTable (E × D) k :=
  fun s v =>
    match P.rule s.1 (markerMask v) with
    | none => []
    | some (e,m) => [((e,P.update s.1 s.2 v),m)]

/-- The raw finite table is functional, even on invalid views. -/
theorem marker_table_functional {E D : Type} {k : ℕ}
    (P : MarkerPhaseTable E D k) : BpFunctional P.table := by
  intro s v a b ha hb
  cases h : P.rule s.1 (markerMask v) with
  | none =>
      have hn : P.table s v = [] := by simp [MarkerPhaseTable.table,h]
      rw [hn] at ha
      exact (List.not_mem_nil ha).elim
  | some p =>
      obtain ⟨e,m⟩ := p
      have hn : P.table s v = [((e,P.update s.1 s.2 v),m)] := by
        simp [MarkerPhaseTable.table,h]
      rw [hn] at ha hb
      exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
/-- Exact singleton-row membership, including the actual data update. -/
theorem marker_row_mem {E D : Type} {k : ℕ}
    (P : MarkerPhaseTable E D k) (s t : E × D)
    (v : HolzerView Bool k) (m : BpMotion k) :
    (t,m) ∈ P.table s v ↔
      P.rule s.1 (markerMask v) = some (t.1,m) ∧
        t.2 = P.update s.1 s.2 v := by
  obtain ⟨e,d⟩ := t
  cases h : P.rule s.1 (markerMask v) with
  | none => simp [MarkerPhaseTable.table,h]
  | some a =>
      obtain ⟨f,l⟩ := a
      simp only [MarkerPhaseTable.table,h,List.mem_singleton,Prod.mk.injEq,
        Option.some.injEq]
      constructor
      · rintro ⟨⟨he,hd⟩,hm⟩
        exact ⟨⟨he.symm,hm.symm⟩,hd⟩
      · rintro ⟨⟨he,hm⟩,hd⟩
        exact ⟨⟨he.symm,hd⟩,hm.symm⟩
/-- Project a bounded labelled configuration to the abstract schedule. -/
def markerForget {E D : Type} {k n : ℕ}
    (c : BpConfiguration (E × D) k n) : MarkerState E k :=
  (c.1.1,fun i => markerDistance (c.2 i))
/-- One physical step reflects to one real abstract step. -/
theorem marker_bp_sound {E D : Type} {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool)
    {c d : BpConfiguration (E × D) k w.length}
    (h : BpStep w P.table c d) :
    MarkerStep w.length P.rule (markerForget c) (markerForget d) := by
  obtain ⟨m,hm,hp⟩ := h
  have hr := (marker_row_mem P c.1 d.1 (fun i => HolzerRead w (c.2 i)) m).mp hm
  have hv : markerMask (fun i => HolzerRead w (c.2 i)) =
      (fun i => markerStatusAt w.length (markerDistance (c.2 i))) :=
    funext (fun i => marker_read_status w (c.2 i))
  rw [hv] at hr
  refine ⟨m,hr.1,?_⟩
  intro i
  change markerDistance (d.2 i) ≤ w.length+1 ∧
    (markerDistance (d.2 i) : ℤ) + HolzerOffset (m i) =
      (markerDistance (c.2 i) : ℤ)
  have hc := marker_distance_balance (c.2 i)
  have hd := marker_distance_balance (d.2 i)
  have hh := hp i
  constructor <;> omega

/-- One abstract step lifts with the specified data update, using only
bounded signed physical moves. This is valid from any represented
configuration, not just the initial one. -/
theorem marker_bp_lift {E D : Type} {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool)
    (c : BpConfiguration (E × D) k w.length) (z : MarkerState E k)
    (h : MarkerStep w.length P.rule (markerForget c) z) :
    ∃ d, BpStep w P.table c d ∧ markerForget d = z := by
  obtain ⟨m,hm,hp⟩ := h
  let p : BpPositions k w.length := fun i =>
    ⟨w.length+1-z.2 i,by have hi := (hp i).1; omega⟩
  let d : BpConfiguration (E × D) k w.length :=
    ((z.1,P.update c.1.1 c.1.2 (fun i => HolzerRead w (c.2 i))),p)
  have hv : markerMask (fun i => HolzerRead w (c.2 i)) =
      (fun i => markerStatusAt w.length (markerDistance (c.2 i))) :=
    funext (fun i => marker_read_status w (c.2 i))
  refine ⟨d,⟨m,?_,?_⟩,?_⟩
  · apply (marker_row_mem P c.1 d.1 (fun i => HolzerRead w (c.2 i)) m).mpr
    refine ⟨?_,rfl⟩
    rw [hv]
    exact hm
  · intro i
    change ((w.length+1-z.2 i : ℕ) : ℤ) =
      ((c.2 i).val : ℤ) + HolzerOffset (m i)
    have hc := marker_distance_balance (c.2 i)
    have hi := (hp i).1
    have he := (hp i).2
    change (z.2 i : ℤ) + HolzerOffset (m i) = (markerDistance (c.2 i) : ℤ) at he
    omega
  · refine Prod.ext ?_ ?_
    · rfl
    funext i
    change w.length+1-(w.length+1-z.2 i) = z.2 i
    have hi := (hp i).1
    omega
noncomputable section
/-- Fixed finite numbering, with final membership gated by terminal phase. -/
def MarkerPhaseTable.machine {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) : HolzerMachine Bool k (Fintype.card (E × D)) where
  start := bpCode (E × D) (P.start,P.initData)
  final := Finset.univ.filter (fun s =>
    P.terminal ((bpCode (E × D)).symm s).1 = true ∧
    P.accept ((bpCode (E × D)).symm s).1 ((bpCode (E × D)).symm s).2 = true)
  instruction := bpInstruction P.table
/-- Global determinism of the compiled machine (Holzer, Definition 1). -/
theorem marker_machine_det {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) : HolzerDeterministic P.machine.instruction :=
  bpInstruction_det P.table (marker_table_functional P)

def markerDecode (E D : Type) [Fintype E] [Fintype D] {k n : ℕ}
    (c : HolzerConfig k (Fintype.card (E × D)) n) :
    BpConfiguration (E × D) k n :=
  ((bpCode (E × D)).symm c.state,c.pos)
theorem marker_decode_number {E D : Type} [Fintype E] [Fintype D] {k n : ℕ}
    (c : HolzerConfig k (Fintype.card (E × D)) n) :
    bpConfig (markerDecode E D c) = c := by
  cases c with
  | mk s p =>
      change HolzerConfig.mk (bpCode (E × D) ((bpCode (E × D)).symm s)) p = _
      rw [Equiv.apply_symm_apply]
theorem marker_number_decode {E D : Type} [Fintype E] [Fintype D] {k n : ℕ}
    (c : BpConfiguration (E × D) k n) :
    markerDecode E D (bpConfig c) = c := by
  obtain ⟨s,p⟩ := c
  change ((bpCode (E × D)).symm (bpCode (E × D) s),p) = (s,p)
  rw [Equiv.symm_apply_apply]
def markerAbstract {E D : Type} [Fintype E] [Fintype D] {k n : ℕ}
    (c : HolzerConfig k (Fintype.card (E × D)) n) : MarkerState E k :=
  markerForget (markerDecode E D c)

def markerStart {E D : Type} {k : ℕ} (P : MarkerPhaseTable E D k) (n : ℕ) :
    MarkerState E k :=
  (P.start,fun _ => n)
theorem marker_abstract_initial {E D : Type} [Fintype E] [Fintype D] {k n : ℕ}
    (P : MarkerPhaseTable E D k) :
    markerAbstract (E := E) (D := D)
      (HolzerInitial (k := k) (n := n) P.machine.start) = markerStart P n := by
  apply Prod.ext
  · simp [markerAbstract,markerForget,markerDecode,HolzerInitial,
      MarkerPhaseTable.machine,markerStart]
  · funext i
    change n+1-1 = n
    omega
/-- Exact reflection of a numbered step. -/
theorem marker_number_sound {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (t : ℕ)
    {c d : HolzerConfig k (Fintype.card (E × D)) w.length}
    (h : HolzerStep (HolzerUniformExecution P.machine) w t c d) :
    MarkerStep w.length P.rule (markerAbstract (E := E) (D := D) c)
      (markerAbstract (E := E) (D := D) d) := by
  have hs := (headUniform_step P.machine w t c d).mp h
  apply marker_bp_sound P w
  apply (bpStep_instruction w P.table (markerDecode E D c) (markerDecode E D d)).mpr
  rw [marker_decode_number (E := E) (D := D) c,marker_decode_number (E := E) (D := D) d]
  exact hs
/-- Exact lifting of a numbered step at any time, including a
stationary administrative step (Holzer, Definition 1). -/
theorem marker_number_lift {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (t : ℕ)
    (c : HolzerConfig k (Fintype.card (E × D)) w.length) (z : MarkerState E k)
    (h : MarkerStep w.length P.rule (markerAbstract (E := E) (D := D) c) z) :
    ∃ d, HolzerStep (HolzerUniformExecution P.machine) w t c d ∧
      markerAbstract (E := E) (D := D) d = z := by
  obtain ⟨d,hd,hz⟩ := marker_bp_lift P w (markerDecode E D c) z h
  refine ⟨bpConfig d,?_,?_⟩
  · apply (headUniform_step P.machine w t c (bpConfig d)).mpr
    have hs := (bpStep_instruction w P.table (markerDecode E D c) d).mp hd
    rw [marker_decode_number (E := E) (D := D) c] at hs
    exact hs
  · change markerForget (markerDecode E D (bpConfig d)) = z
    rw [marker_number_decode (E := E) (D := D) d]
    exact hz

/-- Blockedness is preserved and reflected, not just reachability. -/
theorem marker_blocked_iff {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (t : ℕ)
    (c : HolzerConfig k (Fintype.card (E × D)) w.length) :
    HolzerBlocked (HolzerUniformExecution P.machine) w t c ↔
      ∀ z, ¬ MarkerStep w.length P.rule (markerAbstract (E := E) (D := D) c) z := by
  constructor
  · intro hb z hz
    obtain ⟨d,hd,_⟩ := marker_number_lift P w t c z hz
    exact hb d hd
  · intro hb d hd
    exact hb _ (marker_number_sound P w t hd)
/-- Every real run projects at the very same time (Holzer, Definition 1). -/
theorem marker_run_sound {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (t : ℕ)
    (c : HolzerConfig k (Fintype.card (E × D)) w.length)
    (h : HolzerRun (HolzerUniformExecution P.machine) w t c) :
    MarkerTimed (MarkerStep w.length P.rule) (markerStart P w.length) t
      (markerAbstract (E := E) (D := D) c) := by
  induction t generalizing c with
  | zero =>
      change c = HolzerInitial P.machine.start at h
      subst c
      exact marker_abstract_initial P
  | succ t ih =>
      obtain ⟨d,hd,hs⟩ := h
      exact ⟨_,ih d hd,marker_number_sound P w t hs⟩
/-- Every abstract timed run lifts at that time on every word of its
length; no data branch can suppress a scheduled legal transition. -/
theorem marker_run_lift {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (t : ℕ) (z : MarkerState E k)
    (h : MarkerTimed (MarkerStep w.length P.rule) (markerStart P w.length) t z) :
    ∃ c, HolzerRun (HolzerUniformExecution P.machine) w t c ∧
      markerAbstract (E := E) (D := D) c = z := by
  induction t generalizing z with
  | zero =>
      change z = markerStart P w.length at h
      subst z
      exact ⟨HolzerInitial P.machine.start,rfl,marker_abstract_initial P⟩
  | succ t ih =>
      obtain ⟨u,hu,hz⟩ := h
      obtain ⟨c,hc,he⟩ := ih u hu
      have hs : MarkerStep w.length P.rule (markerAbstract (E := E) (D := D) c) z := by
        rw [he]
        exact hz
      obtain ⟨d,hd,hf⟩ := marker_number_lift P w t c z hs
      exact ⟨d,⟨c,hc,hd⟩,hf⟩
private theorem marker_relength {E D : Type} {k : ℕ}
    (P : MarkerPhaseTable E D k) {n m : ℕ} (h : n = m)
    (t : ℕ) (z : MarkerState E k) :
    MarkerTimed (MarkerStep n P.rule) (markerStart P n) t z ↔
      MarkerTimed (MarkerStep m P.rule) (markerStart P m) t z := by
  subst m
  rfl

/-- Simultaneous induction invariant: at every common defined time
of two equal-length words, both phase and all right distances agree.
The finite data values need not agree (Holzer, Definition 1). -/
theorem marker_same_time {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w v : List Bool) (hl : w.length = v.length)
    (t : ℕ) (c : HolzerConfig k (Fintype.card (E × D)) w.length)
    (d : HolzerConfig k (Fintype.card (E × D)) v.length)
    (hc : HolzerRun (HolzerUniformExecution P.machine) w t c)
    (hd : HolzerRun (HolzerUniformExecution P.machine) v t d) :
    markerAbstract (E := E) (D := D) c = markerAbstract (E := E) (D := D) d :=
  marker_timed_unique (marker_step_unique w.length P.rule)
    (marker_run_sound P w t c hc)
    ((marker_relength P hl.symm t _).mp (marker_run_sound P v t d hd))
/-- The projected terminal phase has no successor at any data value. -/
theorem marker_terminal_blocked {E D : Type} {k n : ℕ}
    (P : MarkerPhaseTable E D k) (z : MarkerState E k)
    (h : P.terminal z.1 = true) : ∀ u, ¬ MarkerStep n P.rule z u := by
  intro u hu
  obtain ⟨m,hm,_⟩ := hu
  simp [MarkerPhaseTable.rule,h] at hm
/-- A marker-only schedule with a finite terminal trace for each length
is synchronized on all words, not just accepted words (Holzer,
Definition 1 and Theorem 26). -/
theorem marker_synchronized {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k)
    (hT : ∀ n, ∃ T z, MarkerTimed (MarkerStep n P.rule) (markerStart P n) T z ∧
      P.terminal z.1 = true) :
    HolzerU (HolzerUniformExecution P.machine) := by
  constructor
  · intro w v hl t c d hc hd
    have he := marker_same_time P w v hl t c d hc hd
    funext i
    have hh := congrFun (congrArg Prod.snd he) i
    change markerDistance (c.pos i) = markerDistance (d.pos i) at hh
    have hc' := marker_distance_balance (c.pos i)
    have hd' := marker_distance_balance (d.pos i)
    change (c.pos i).val = (d.pos i).val
    omega
  · intro n
    obtain ⟨T,z,hz,ht⟩ := hT n
    refine ⟨T,?_⟩
    intro w hw
    have h' := (marker_relength P hw.symm T z).mp hz
    obtain ⟨c,hc,_⟩ := marker_run_lift P w T z h'
    refine ⟨⟨c,hc⟩,?_⟩
    intro t d hd
    have hp := marker_run_sound P w t d hd
    have hb := marker_timed_halt (marker_step_unique w.length P.rule)
      h' (marker_terminal_blocked P z ht) hp
    exact ⟨hb.1,(marker_blocked_iff P w t d).trans hb.2⟩
/-- On a fixed word the numbered run is unique at each defined time. -/
theorem marker_machine_run_unique {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (t : ℕ)
    (c d : HolzerConfig k (Fintype.card (E × D)) w.length)
    (hc : HolzerRun (HolzerUniformExecution P.machine) w t c)
    (hd : HolzerRun (HolzerUniformExecution P.machine) w t d) : c = d := by
  induction t generalizing c d with
  | zero => exact hc.trans hd.symm
  | succ t ih =>
      obtain ⟨u,hu,hc'⟩ := hc
      obtain ⟨v,hv,hd'⟩ := hd
      have he := ih u v hu hv
      subst v
      obtain ⟨a,ha⟩ := (headUniform_step P.machine w t u c).mp hc'
      obtain ⟨b,hb⟩ := (headUniform_step P.machine w t u d).mp hd'
      have hab := marker_machine_det P u.state (HolzerObserve w u) a b ha.1 hb.1
      subst b
      exact marker_local_unique P.machine.instruction w u c d a ha hb

/-- Final membership is precisely terminal phase and accepting data. -/
theorem marker_exit_iff {E D : Type} [Fintype E] [Fintype D] {k n : ℕ}
    (P : MarkerPhaseTable E D k) (c : HolzerConfig k (Fintype.card (E × D)) n) :
    c.state ∈ P.machine.final ↔
      P.terminal (markerDecode E D c).1.1 = true ∧
      P.accept (markerDecode E D c).1.1 (markerDecode E D c).1.2 = true := by
  change c.state ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter]
  simp [markerDecode]
/-- At the common terminal time, acceptance equals the final-data
predicate. Nonterminal final entry cannot be mistaken for acceptance
(Holzer, Definition 1 and Theorem 26). -/
theorem marker_accept_terminal {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (T : ℕ)
    (c : HolzerConfig k (Fintype.card (E × D)) w.length)
    (hc : HolzerRun (HolzerUniformExecution P.machine) w T c)
    (ht : P.terminal (markerDecode E D c).1.1 = true) :
    HolzerUniformAccepts P.machine w ↔
      P.accept (markerDecode E D c).1.1 (markerDecode E D c).1.2 = true := by
  have hblock : ∀ z, ¬ MarkerStep w.length P.rule
      (markerAbstract (E := E) (D := D) c) z :=
    marker_terminal_blocked P _ ht
  constructor
  · rintro ⟨t,d,⟨hd,hb⟩,hf⟩
    have htime := marker_timed_halt (marker_step_unique w.length P.rule)
      (marker_run_sound P w T c hc) hblock (marker_run_sound P w t d hd)
    have he := htime.2.mp ((marker_blocked_iff P w t d).mp hb)
    subst t
    have hdc := marker_machine_run_unique P w T d c hd hc
    subst d
    exact ((marker_exit_iff P c).mp hf).2
  · intro ha
    exact ⟨T,c,⟨hc,(marker_blocked_iff P w T c).mpr hblock⟩,
      (marker_exit_iff P c).mpr ⟨ht,ha⟩⟩
/-- The complete timed separation contract (Holzer, Theorem 26). -/
theorem marker_phase_holds {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k)
    (hT : ∀ n, ∃ T z, MarkerTimed (MarkerStep n P.rule) (markerStart P n) T z ∧
      P.terminal z.1 = true) :
    HolzerDeterministic P.machine.instruction ∧
    HolzerU (HolzerUniformExecution P.machine) ∧
    HolzerF (HolzerUniformExecution P.machine) :=
  ⟨marker_machine_det P,marker_synchronized P hT,
    HolzerU_implies_F (marker_synchronized P hT)⟩
end

end Agafonov.Holzer
