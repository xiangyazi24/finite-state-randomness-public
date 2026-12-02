import Agafonov.Holzer.LemmaTwelveSource
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Branching programs as nonuniform multi-head machines

Holzer (2002), Lemma 12, converse. Each layer enumerates the
available source slots. Pending branches execute exactly the
operation for their current slot; completed branches are inert
until the layer boundary. The terminal scan tests the set of
accepting slots. The only length-dependent memory is in the
prescribed instruction list and the k bounded head positions.
-/

namespace Agafonov.Holzer

noncomputable def bpSweep {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth) :
    List (Fin B.width) → List (BpTable (BpControl C k) k)
  | [] => []
  | u :: us => bpSource head e u (B.nodes t u) ++ bpSweep B head e t us

theorem bpSweep_length {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth)
    (us : List (Fin B.width)) :
    (bpSweep B head e t us).length = us.length * (4*(n+1)+3) := by
  induction us with
  | nil => simp [bpSweep]
  | cons u us ih =>
      simp only [bpSweep, List.length_append, bpSource_length, List.length_cons, ih]
      ring

theorem bpSweep_functional {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth)
    (h : HolzerBPDeterministic B) (us : List (Fin B.width)) :
    ∀ δ ∈ bpSweep B head e t us, BpFunctional δ := by
  induction us with
  | nil => intro δ hd; cases hd
  | cons u us ih =>
      intro δ hd
      change δ ∈ bpSource head e u (B.nodes t u) ++ bpSweep B head e t us at hd
      rcases List.mem_append.mp hd with hm | hm
      · have hns : BpNoSplit (B.nodes t u) := by
          have h' := h t u
          cases hv : B.nodes t u <;> simp_all [BpNoSplit]
        exact bpSource_functional head e u (B.nodes t u) hns δ hm
      · exact ih δ hm

theorem bpSweep_done {k C : ℕ} (w : List Bool) (B : HolzerLayeredProgram w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length)
    (t : Fin B.depth) (us : List (Fin B.width)) (s : Fin B.width)
    (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpSweep B head e t us) (bpAt e 4 s) d ↔ d = bpAt e 4 s := by
  induction us generalizing d with
  | nil => rfl
  | cons u us ih =>
      change BpExec w (bpSource head e u (B.nodes t u) ++ bpSweep B head e t us)
        (bpAt e 4 s) d ↔ _
      rw [bpExec_prefix_eq w _ _ _ _ _ (fun r =>
        bpSource_inactive w head e u s (B.nodes t u) 4 (Or.inr rfl)
          (fun h => (by decide : (4 : BpPhase) ≠ 0) h.1) r)]
      exact ih d

/-- Exactly one source operation executes on a pending branch
whose slot occurs in the scheduled list. Repeated addresses are
harmless because the completed tag is persistent within a layer. -/
theorem bpSweep_hit {k C : ℕ} (w : List Bool) (B : HolzerLayeredProgram w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length)
    (t : Fin B.depth) (us : List (Fin B.width)) (s : Fin B.width)
    (hs : s ∈ us) (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpSweep B head e t us) (bpAt e 0 s) d ↔
      ∃ r, HolzerBranchStep (HolzerBPInput w) (B.nodes t s) r ∧ d = bpAt e 4 r := by
  induction us generalizing d with
  | nil => cases hs
  | cons u us ih =>
      change BpExec w (bpSource head e u (B.nodes t u) ++ bpSweep B head e t us)
        (bpAt e 0 s) d ↔ _
      by_cases he : s = u
      · subst u
        rw [bpExec_append]
        constructor
        · rintro ⟨c,hc,hd⟩
          obtain ⟨r,hr,rfl⟩ := (bpSource_active w head e s (B.nodes t s) c).mp hc
          exact ⟨r,hr,(bpSweep_done w B head e t us r d).mp hd⟩
        · rintro ⟨r,hr,hd⟩
          exact ⟨bpAt e 4 r,
            (bpSource_active w head e s (B.nodes t s) _).mpr ⟨r,hr,rfl⟩,
            (bpSweep_done w B head e t us r d).mpr hd⟩
      · have hm : s ∈ us := (List.mem_cons.mp hs).resolve_left he
        rw [bpExec_prefix_eq w _ _ _ _ _ (fun r =>
          bpSource_inactive w head e u s (B.nodes t u) 0 (Or.inl rfl)
            (fun h => he h.2) r)]
        exact ih (d := d) hm

def bpReset {C k : ℕ} (s : BpControl C k) : BpControl C k :=
  ((s.1.1,0),s.2)

noncomputable def bpLayer {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth) :
    List (BpTable (BpControl C k) k) :=
  bpSweep B head e t (List.finRange B.width) ++ [bpUpdate bpReset]

theorem bpLayer_length {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth) :
    (bpLayer B head e t).length = B.width*(4*(n+1)+3)+1 := by
  simp [bpLayer, bpSweep_length]

theorem bpLayer_functional {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth)
    (h : HolzerBPDeterministic B) :
    ∀ δ ∈ bpLayer B head e t, BpFunctional δ := by
  intro δ hd
  change δ ∈ bpSweep B head e t (List.finRange B.width) ++ [bpUpdate bpReset] at hd
  rcases List.mem_append.mp hd with hm | hm
  · exact bpSweep_functional B head e t h _ δ hm
  · have he := List.mem_singleton.mp hm
    subst δ
    exact bpUpdate_functional _

theorem bpLayer_correct {k C : ℕ} (w : List Bool) (B : HolzerLayeredProgram w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length)
    (t : Fin B.depth) (s : Fin B.width)
    (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpLayer B head e t) (bpAt e 0 s) d ↔
      ∃ r, HolzerBranchStep (HolzerBPInput w) (B.nodes t s) r ∧ d = bpAt e 0 r := by
  unfold bpLayer
  rw [bpExec_append]
  constructor
  · rintro ⟨c,hc,hd⟩
    obtain ⟨r,hr,rfl⟩ :=
      (bpSweep_hit w B head e t _ s (List.mem_finRange s) c).mp hc
    exact ⟨r,hr,(bpUpdate_correct w bpReset _ _).mp hd⟩
  · rintro ⟨r,hr,hd⟩
    exact ⟨bpAt e 4 r,
      (bpSweep_hit w B head e t _ s (List.mem_finRange s) _).mpr ⟨r,hr,rfl⟩,
      (bpUpdate_correct w bpReset _ _).mpr hd⟩

noncomputable def bpLayers {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) :
    ℕ → List (BpTable (BpControl C k) k)
  | 0 => []
  | t+1 => bpLayers B head e t ++
      (if ht : t < B.depth then bpLayer B head e ⟨t,ht⟩ else [])

theorem bpLayers_length {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : ℕ)
    (ht : t ≤ B.depth) :
    (bpLayers B head e t).length = t*(B.width*(4*(n+1)+3)+1) := by
  induction t with
  | zero => simp [bpLayers]
  | succ t ih =>
      have hlt : t < B.depth := by omega
      rw [bpLayers, dif_pos hlt, List.length_append, bpLayer_length, ih hlt.le]
      ring

theorem bpLayers_functional {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n)
    (h : HolzerBPDeterministic B) (t : ℕ) :
    ∀ δ ∈ bpLayers B head e t, BpFunctional δ := by
  induction t with
  | zero => intro δ hd; cases hd
  | succ t ih =>
      intro δ hd
      rw [bpLayers] at hd
      rcases List.mem_append.mp hd with hm | hm
      · exact ih δ hm
      · by_cases ht : t < B.depth
        · rw [dif_pos ht] at hm
          exact bpLayer_functional B head e ⟨t,ht⟩ h δ hm
        · rw [dif_neg ht] at hm
          cases hm

theorem bpLayers_correct {k C : ℕ} (w : List Bool) (B : HolzerLayeredProgram w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length) (t : ℕ)
    (ht : t ≤ B.depth) (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpLayers B head e t) (bpAt e 0 B.start) d ↔
      ∃ s, HolzerBPReach B (HolzerBPInput w) t s ∧ d = bpAt e 0 s := by
  induction t generalizing d with
  | zero =>
      constructor
      · intro hd
        exact ⟨B.start,rfl,hd⟩
      · rintro ⟨s,hs,hd⟩
        change s = B.start at hs
        subst s
        exact hd
  | succ t ih =>
      have hlt : t < B.depth := by omega
      rw [bpLayers, dif_pos hlt, bpExec_append]
      constructor
      · rintro ⟨c,hc,hd⟩
        obtain ⟨s,hs,rfl⟩ := (ih (d := c) hlt.le).mp hc
        obtain ⟨r,hr,he⟩ := (bpLayer_correct w B head e ⟨t,hlt⟩ s d).mp hd
        exact ⟨r,⟨hlt,s,hs,hr⟩,he⟩
      · rintro ⟨r,⟨h,s,hs,hr⟩,hd⟩
        exact ⟨bpAt e 0 s,(ih (d := bpAt e 0 s) hlt.le).mpr ⟨s,hs,rfl⟩,
          (bpLayer_correct w B head e ⟨t,h⟩ s d).mpr ⟨r,hr,hd⟩⟩

noncomputable def bpTerminal {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n) :
    List (Fin b) → List (BpTable (BpControl C k) k)
  | [] => []
  | u :: us => bpSelect (e u) 4 ++ bpTerminal e us

theorem bpTerminal_length {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (us : List (Fin b)) :
    (bpTerminal e us).length = us.length*(2*(n+1)+1) := by
  induction us with
  | nil => simp [bpTerminal]
  | cons u us ih =>
      simp only [bpTerminal, List.length_append, bpSelect, bpProbe_length, List.length_cons, ih]
      ring

theorem bpTerminal_functional {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (us : List (Fin b)) : ∀ δ ∈ bpTerminal e us, BpFunctional δ := by
  induction us with
  | nil => intro δ hd; cases hd
  | cons u us ih =>
      intro δ hd
      change δ ∈ bpSelect (e u) 4 ++ bpTerminal e us at hd
      rcases List.mem_append.mp hd with hm | hm
      · exact bpProbe_functional _ _ δ hm
      · exact ih δ hm

theorem bpTerminal_correct {k C b : ℕ} (w : List Bool)
    (e : Fin b ↪ ProgramSlot k C w.length) (us : List (Fin b)) (s : Fin b)
    (ph : BpPhase) (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpTerminal e us) (bpAt e ph s) d ↔
      d = bpAt e (if ph = 0 ∧ s ∈ us then 4 else ph) s := by
  induction us generalizing ph d with
  | nil =>
      change d = bpAt e ph s ↔ d = bpAt e (if ph = 0 ∧ s ∈ ([] : List (Fin b))
        then 4 else ph) s
      simp
  | cons u us ih =>
      change BpExec w (bpSelect (e u) 4 ++ bpTerminal e us) (bpAt e ph s) d ↔ _
      rw [bpExec_prefix_eq w _ _ _ _ _ (fun r => bpSelect_correct w e u s ph 4 r), ih]
      by_cases hp : ph = 0
      · by_cases he : s = u
        · subst u
          simp [hp]
        · by_cases hm : s ∈ us <;> simp [hp,he,hm]
      · simp [hp]

def bpAcceptList {n : ℕ} (B : HolzerLayeredProgram n) : List (Fin B.width) :=
  (List.finRange B.width).filter (fun s => decide (s ∈ B.final))

theorem bpAcceptList_mem {n : ℕ} (B : HolzerLayeredProgram n) (s : Fin B.width) :
    s ∈ bpAcceptList B ↔ s ∈ B.final := by
  simp [bpAcceptList]

theorem bpAcceptList_bound {n : ℕ} (B : HolzerLayeredProgram n) :
    (bpAcceptList B).length ≤ B.width := by
  calc
    (bpAcceptList B).length ≤ (List.finRange B.width).length := List.length_filter_le _ _
    _ = B.width := List.length_finRange

noncomputable def bpInitialize {k C n : ℕ} (B : HolzerLayeredProgram n)
    (e : Fin B.width ↪ ProgramSlot k C n) : List (BpTable (BpControl C k) k) :=
  [bpUpdate (fun _ => bpStatus k (e B.start).1 0)] ++
    bpWalk (fun _ => some (bpInitialPos k n,(e B.start).2))

theorem bpInitialize_length {k C n : ℕ} (B : HolzerLayeredProgram n)
    (e : Fin B.width ↪ ProgramSlot k C n) :
    (bpInitialize B e).length = n+2 := by
  simp [bpInitialize, bpWalk_length]

theorem bpInitialize_functional {k C n : ℕ} (B : HolzerLayeredProgram n)
    (e : Fin B.width ↪ ProgramSlot k C n) :
    ∀ δ ∈ bpInitialize B e, BpFunctional δ := by
  intro δ hd
  unfold bpInitialize at hd
  rcases List.mem_append.mp hd with hm | hm
  · have he := List.mem_singleton.mp hm
    subst δ
    exact bpUpdate_functional _
  · exact bpWalk_functional _ δ hm

theorem bpInitialize_correct {k C : ℕ} (w : List Bool) (B : HolzerLayeredProgram w.length)
    (e : Fin B.width ↪ ProgramSlot k C w.length) (c : Fin C)
    (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpInitialize B e) (bpStatus k c 0,bpInitialPos k w.length) d ↔
      d = bpAt e 0 B.start := by
  unfold bpInitialize
  rw [bpExec_prefix_eq w _ _ _ _ _ (fun r => bpUpdate_correct w _ _ r)]
  exact bpWalk_some w _ (bpStatus k (e B.start).1 0) (bpInitialPos k w.length)
    (e B.start).2 rfl d

noncomputable def bpSimProgram {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) :
    List (BpTable (BpControl C k) k) :=
  bpInitialize B e ++ (bpLayers B head e B.depth ++ bpTerminal e (bpAcceptList B))

theorem bpSim_length {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) :
    (bpSimProgram B head e).length ≤
      (n+2) + (B.depth*(B.width*(4*(n+1)+3)+1) + B.width*(2*(n+1)+1)) := by
  unfold bpSimProgram
  rw [List.length_append, List.length_append, bpInitialize_length,
    bpLayers_length B head e B.depth le_rfl, bpTerminal_length]
  exact add_le_add le_rfl
    (add_le_add le_rfl (Nat.mul_le_mul_right _ (bpAcceptList_bound B)))

theorem bpSim_functional {k C n : ℕ} (B : HolzerLayeredProgram n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (h : HolzerBPDeterministic B) :
    ∀ δ ∈ bpSimProgram B head e, BpFunctional δ := by
  intro δ hd
  unfold bpSimProgram at hd
  rcases List.mem_append.mp hd with hm | hm
  · exact bpInitialize_functional B e δ hm
  · rcases List.mem_append.mp hm with hl | ht
    · exact bpLayers_functional B head e h B.depth δ hl
    · exact bpTerminal_functional e (bpAcceptList B) δ ht

/-- Lemma 12: the scheduled local program accepts exactly at a
reachable accepting slot of the last branching-program layer. -/
theorem bpSim_correct {k C : ℕ} (w : List Bool) (B : HolzerLayeredProgram w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length) (c : Fin C) :
    (∃ d, BpExec w (bpSimProgram B head e)
      (bpStatus k c 0,bpInitialPos k w.length) d ∧ d.1.1.2 = 4) ↔
      HolzerBPAccepts B (HolzerBPInput w) := by
  classical
  have hprefix (d : BpConfiguration (BpControl C k) k w.length) :
      BpExec w (bpSimProgram B head e)
        (bpStatus k c 0,bpInitialPos k w.length) d ↔
      BpExec w (bpLayers B head e B.depth ++ bpTerminal e (bpAcceptList B))
        (bpAt e 0 B.start) d := by
    unfold bpSimProgram
    exact bpExec_prefix_eq w _ _ _ _ d (fun r => bpInitialize_correct w B e c r)
  constructor
  · rintro ⟨d,hd,ha⟩
    obtain ⟨z,hz,ht⟩ := (bpExec_append w _ _ _ _).mp ((hprefix d).mp hd)
    obtain ⟨s,hs,rfl⟩ := (bpLayers_correct w B head e B.depth le_rfl z).mp hz
    have he := (bpTerminal_correct w e (bpAcceptList B) s 0 d).mp ht
    subst d
    refine ⟨s,hs,(bpAcceptList_mem B s).mp ?_⟩
    by_contra hn
    change (if (0 : BpPhase) = 0 ∧ s ∈ bpAcceptList B then 4 else 0) = 4 at ha
    rw [if_neg (fun h => hn h.2)] at ha
    exact (by decide : (0 : BpPhase) ≠ 4) ha
  · rintro ⟨s,hs,hf⟩
    have hm := (bpAcceptList_mem B s).mpr hf
    refine ⟨bpAt e 4 s, (hprefix _).mpr ?_, rfl⟩
    apply (bpExec_append w _ _ _ _).mpr
    refine ⟨bpAt e 0 s, (bpLayers_correct w B head e B.depth le_rfl _).mpr ⟨s,hs,rfl⟩, ?_⟩
    apply (bpTerminal_correct w e (bpAcceptList B) s 0 _).mpr
    simp [hm]

/-! Polynomial accounting. No time bound is inferred from merely
the number of available slots: the actual scheduled walks are counted. -/

private theorem bp_time_bound (n k C D e b d : ℕ)
    (hb : 0 < b) (hw : b ≤ C*(n+2)^k) (hd : d ≤ D*(n+1)^e) :
    (n+2) + (d*(b*(4*(n+1)+3)+1) + b*(2*(n+1)+1)) ≤
      (2 + 8*D*(C*2^k) + 3*(C*2^k))*(n+1)^(e+k+1) := by
  let m := n+1
  let A := C*2^k
  let Z := m^(e+k+1)
  have hm : 0 < m := by dsimp [m]; omega
  have hpow : (n+2)^k ≤ (2*m)^k := Nat.pow_le_pow_left (by dsimp [m]; omega) k
  have hw' : b ≤ A*m^k := by
    calc
      b ≤ C*(n+2)^k := hw
      _ ≤ C*(2*m)^k := Nat.mul_le_mul_left _ hpow
      _ = A*m^k := by rw [mul_pow]; simp [A, Nat.mul_assoc]
  have hd' : d ≤ D*m^e := hd
  have hbm : 0 < b*m := Nat.mul_pos hb hm
  have hmac : 4*m+3 ≤ 7*m := by omega
  have hlayer : b*(4*m+3)+1 ≤ 8*b*m := by
    calc
      b*(4*m+3)+1 ≤ b*(7*m)+1 := add_le_add (Nat.mul_le_mul_left _ hmac) le_rfl
      _ = 7*(b*m)+1 := by ring
      _ ≤ 8*(b*m) := by omega
      _ = 8*b*m := by ring
  have hterm : b*(2*m+1) ≤ 3*b*m := by
    calc
      b*(2*m+1) ≤ b*(3*m) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*b*m := by ring
  have hlayer' : b*(4*m+3)+1 ≤ 8*A*m^k*m := by
    apply hlayer.trans
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 hw')
  have hterm' : b*(2*m+1) ≤ 3*A*m^(k+1) := by
    apply hterm.trans
    calc
      3*b*m ≤ 3*(A*m^k)*m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hw')
      _ = 3*A*m^(k+1) := by rw [pow_succ]; ring
  have hepos : 1 ≤ m^e := Nat.succ_le_of_lt (Nat.pow_pos hm)
  have hkpos : 1 ≤ m^(e+k) := Nat.succ_le_of_lt (Nat.pow_pos hm)
  have hsmall : m^(k+1) ≤ Z := by
    calc
      m^(k+1) = 1*m^(k+1) := by simp
      _ ≤ m^e*m^(k+1) := Nat.mul_le_mul_right _ hepos
      _ = Z := by
        change m^e*m^(k+1) = m^(e+k+1)
        rw [← pow_add]
        congr 1
  have hbase : m ≤ Z := by
    calc
      m = 1*m := by simp
      _ ≤ m^(e+k)*m := Nat.mul_le_mul_right _ hkpos
      _ = Z := (pow_succ m (e+k)).symm
  have hrun : d*(b*(4*m+3)+1) ≤ 8*D*A*Z := by
    calc
      d*(b*(4*m+3)+1) ≤ (D*m^e)*(8*A*m^k*m) := Nat.mul_le_mul hd' hlayer'
      _ = 8*D*A*Z := by change _ = 8*D*A*m^(e+k+1)
                        rw [pow_succ, pow_add]
                        ring
  have htail : b*(2*m+1) ≤ 3*A*Z :=
    hterm'.trans (Nat.mul_le_mul_left _ hsmall)
  have hinit : n+2 ≤ 2*Z := by
    have hnm : n+2 ≤ 2*m := by dsimp [m]; omega
    exact hnm.trans (Nat.mul_le_mul_left _ hbase)
  calc
    (n+2) + (d*(b*(4*(n+1)+3)+1) + b*(2*(n+1)+1))
        ≤ 2*Z + (8*D*A*Z + 3*A*Z) := add_le_add hinit (add_le_add hrun htail)
    _ = (2+8*D*A+3*A)*Z := by ring
    _ = _ := rfl

/-- Lemma 12, converse: the constant block and k physical head
positions represent any bounded-width branching-program slot.
All scans, including the query and the address rewrite, use
only the existing heads and a length-independent finite control. -/
theorem holzerBP_subset_nu (k : ℕ) (hk : 0 < k) (det : Bool) :
    HolzerBPClass k det ⊆ HolzerNuClass Bool k det false := by
  classical
  intro L hL
  obtain ⟨_,B,C,D,e,hC,_hD,hB,hL⟩ := hL
  let emb (n : ℕ) : Fin (B n).width ↪ ProgramSlot k C n :=
    Classical.choice (bp_address_embedding k C n (B n).width (hB n).1)
  let head : Fin k := ⟨0,hk⟩
  let P (n : ℕ) := bpSimProgram (B n) head (emb n)
  have hp : ∃ A d : ℕ, 0 < A ∧ ∀ n, (P n).length ≤ A*(n+1)^d := by
    refine ⟨2+8*D*(C*2^k)+3*(C*2^k), e+k+1, by omega, ?_⟩
    intro n
    exact (bpSim_length (B n) head (emb n)).trans
      (bp_time_bound n k C D e (B n).width (B n).depth
        (Nat.zero_lt_of_lt (B n).start.isLt) (hB n).1 (hB n).2.1)
  let c : Fin C := ⟨0,hC⟩
  let M := bpMachine P (bpStatus k c 0) (fun s => s.1.2 = 4) hp
  refine ⟨inferInstance,inferInstance,hk,_,M,?_,?_,?_⟩
  · intro hdet
    apply bpMachine_det
    intro n δ hδ
    exact bpSim_functional (B n) head (emb n) ((hB n).2.2 hdet) δ hδ
  · intro h
    cases h
  · ext w
    change HolzerNonuniformAccepts M w ↔ w ∈ L
    rw [hL w]
    exact (bpMachine_accepts P (bpStatus k c 0) (fun s => s.1.2 = 4) hp w).trans
      (bpSim_correct w (B w.length) head (emb w.length) c)

end Agafonov.Holzer

#print axioms Agafonov.Holzer.bpSweep_length
#print axioms Agafonov.Holzer.bpSweep_functional
#print axioms Agafonov.Holzer.bpSweep_done
#print axioms Agafonov.Holzer.bpSweep_hit
#print axioms Agafonov.Holzer.bpLayer_length
#print axioms Agafonov.Holzer.bpLayer_functional
#print axioms Agafonov.Holzer.bpLayer_correct
#print axioms Agafonov.Holzer.bpLayers_length
#print axioms Agafonov.Holzer.bpLayers_functional
#print axioms Agafonov.Holzer.bpLayers_correct
#print axioms Agafonov.Holzer.bpTerminal_length
#print axioms Agafonov.Holzer.bpTerminal_functional
#print axioms Agafonov.Holzer.bpTerminal_correct
#print axioms Agafonov.Holzer.bpAcceptList_mem
#print axioms Agafonov.Holzer.bpAcceptList_bound
#print axioms Agafonov.Holzer.bpInitialize_length
#print axioms Agafonov.Holzer.bpInitialize_functional
#print axioms Agafonov.Holzer.bpInitialize_correct
#print axioms Agafonov.Holzer.bpSim_length
#print axioms Agafonov.Holzer.bpSim_functional
#print axioms Agafonov.Holzer.bpSim_correct
#print axioms Agafonov.Holzer.holzerBP_subset_nu
