import Agafonov.Holzer.HolzerGenSource
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# General-alphabet branching programs as nonuniform multi-head machines

Holzer (2002), Lemma 12, converse. The source sweep, layer reset,
initialization and terminal scan preserve the binary proof's
address encoding and exact instruction counts. The private time
bound is reproduced because the binary module does not export it.
-/

namespace Agafonov.Holzer

section
variable {α : Type} [DecidableEq α]

noncomputable def holzerGenSweep {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth) :
    List (Fin B.width) → List (HolzerGenTable α (HolzerGenControl α C k) k)
  | [] => []
  | u :: us => holzerGenSource head e u (B.nodes t u) ++ holzerGenSweep B head e t us

theorem holzerGenSweep_length {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth)
    (us : List (Fin B.width)) :
    (holzerGenSweep B head e t us).length = us.length * (4*(n+1)+3) := by
  induction us with
  | nil => simp [holzerGenSweep]
  | cons u us ih =>
      simp only [holzerGenSweep, List.length_append, holzerGenSource_length, List.length_cons, ih]
      ring

theorem holzerGenSweep_functional {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth)
    (h : HolzerGenBPDeterministic B) (us : List (Fin B.width)) :
    ∀ δ ∈ holzerGenSweep B head e t us, HolzerGenFunctional δ := by
  induction us with
  | nil => intro δ hd; cases hd
  | cons u us ih =>
      intro δ hd
      change δ ∈ holzerGenSource head e u (B.nodes t u) ++ holzerGenSweep B head e t us at hd
      rcases List.mem_append.mp hd with hm | hm
      · have hns : HolzerGenNoSplit (B.nodes t u) := by
          have h' := h t u
          cases hv : B.nodes t u <;> simp_all [HolzerGenNoSplit]
        exact holzerGenSource_functional head e u (B.nodes t u) hns δ hm
      · exact ih δ hm

theorem holzerGenSweep_done {k C : ℕ} (w : List α) (B : HolzerGenProgram α w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length)
    (t : Fin B.depth) (us : List (Fin B.width)) (s : Fin B.width)
    (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenSweep B head e t us) (holzerGenAt e holzerGenDone s) d ↔ d = holzerGenAt e holzerGenDone s := by
  induction us generalizing d with
  | nil => rfl
  | cons u us ih =>
      change HolzerGenExec w (holzerGenSource head e u (B.nodes t u) ++ holzerGenSweep B head e t us)
        (holzerGenAt e holzerGenDone s) d ↔ _
      rw [holzerGenExec_prefix_eq w _ _ _ _ _ (fun r =>
        holzerGenSource_inactive w head e u s (B.nodes t u) holzerGenDone (Or.inr rfl)
          (fun h => holzerGenDone_ne_pending h.1) r)]
      exact ih d

/-- Exactly one source operation executes on a pending branch
whose slot occurs in the scheduled list. Repeated addresses are
harmless because the completed tag is persistent within a layer. -/
theorem holzerGenSweep_hit {k C : ℕ} (w : List α) (B : HolzerGenProgram α w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length)
    (t : Fin B.depth) (us : List (Fin B.width)) (s : Fin B.width)
    (hs : s ∈ us) (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenSweep B head e t us) (holzerGenAt e holzerGenPending s) d ↔
      ∃ r, HolzerGenBranchStep (HolzerGenBPInput w) (B.nodes t s) r ∧ d = holzerGenAt e holzerGenDone r := by
  induction us generalizing d with
  | nil => cases hs
  | cons u us ih =>
      change HolzerGenExec w (holzerGenSource head e u (B.nodes t u) ++ holzerGenSweep B head e t us)
        (holzerGenAt e holzerGenPending s) d ↔ _
      by_cases he : s = u
      · subst u
        rw [holzerGenExec_append]
        constructor
        · rintro ⟨c,hc,hd⟩
          obtain ⟨r,hr,rfl⟩ := (holzerGenSource_active w head e s (B.nodes t s) c).mp hc
          exact ⟨r,hr,(holzerGenSweep_done w B head e t us r d).mp hd⟩
        · rintro ⟨r,hr,hd⟩
          exact ⟨holzerGenAt e holzerGenDone r,
            (holzerGenSource_active w head e s (B.nodes t s) _).mpr ⟨r,hr,rfl⟩,
            (holzerGenSweep_done w B head e t us r d).mpr hd⟩
      · have hm : s ∈ us := (List.mem_cons.mp hs).resolve_left he
        rw [holzerGenExec_prefix_eq w _ _ _ _ _ (fun r =>
          holzerGenSource_inactive w head e u s (B.nodes t u) holzerGenPending (Or.inl rfl)
            (fun h => he h.2) r)]
        exact ih (d := d) hm

def holzerGenReset {C k : ℕ} (s : HolzerGenControl α C k) : HolzerGenControl α C k :=
  ((s.1.1,holzerGenPending),s.2)

noncomputable def holzerGenLayer {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth) :
    List (HolzerGenTable α (HolzerGenControl α C k) k) :=
  holzerGenSweep B head e t (List.finRange B.width) ++ [holzerGenUpdate holzerGenReset]

theorem holzerGenLayer_length {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth) :
    (holzerGenLayer B head e t).length = B.width*(4*(n+1)+3)+1 := by
  simp [holzerGenLayer, holzerGenSweep_length]

theorem holzerGenLayer_functional {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : Fin B.depth)
    (h : HolzerGenBPDeterministic B) :
    ∀ δ ∈ holzerGenLayer B head e t, HolzerGenFunctional δ := by
  intro δ hd
  change δ ∈ holzerGenSweep B head e t (List.finRange B.width) ++ [holzerGenUpdate holzerGenReset] at hd
  rcases List.mem_append.mp hd with hm | hm
  · exact holzerGenSweep_functional B head e t h _ δ hm
  · have he := List.mem_singleton.mp hm
    subst δ
    exact holzerGenUpdate_functional _

theorem holzerGenLayer_correct {k C : ℕ} (w : List α) (B : HolzerGenProgram α w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length)
    (t : Fin B.depth) (s : Fin B.width)
    (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenLayer B head e t) (holzerGenAt e holzerGenPending s) d ↔
      ∃ r, HolzerGenBranchStep (HolzerGenBPInput w) (B.nodes t s) r ∧ d = holzerGenAt e holzerGenPending r := by
  unfold holzerGenLayer
  rw [holzerGenExec_append]
  constructor
  · rintro ⟨c,hc,hd⟩
    obtain ⟨r,hr,rfl⟩ :=
      (holzerGenSweep_hit w B head e t _ s (List.mem_finRange s) c).mp hc
    exact ⟨r,hr,(holzerGenUpdate_correct w holzerGenReset _ _).mp hd⟩
  · rintro ⟨r,hr,hd⟩
    exact ⟨holzerGenAt e holzerGenDone r,
      (holzerGenSweep_hit w B head e t _ s (List.mem_finRange s) _).mpr ⟨r,hr,rfl⟩,
      (holzerGenUpdate_correct w holzerGenReset _ _).mpr hd⟩

noncomputable def holzerGenLayers {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) :
    ℕ → List (HolzerGenTable α (HolzerGenControl α C k) k)
  | 0 => []
  | t+1 => holzerGenLayers B head e t ++
      (if ht : t < B.depth then holzerGenLayer B head e ⟨t,ht⟩ else [])

theorem holzerGenLayers_length {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (t : ℕ)
    (ht : t ≤ B.depth) :
    (holzerGenLayers B head e t).length = t*(B.width*(4*(n+1)+3)+1) := by
  induction t with
  | zero => simp [holzerGenLayers]
  | succ t ih =>
      have hlt : t < B.depth := by omega
      rw [holzerGenLayers, dif_pos hlt, List.length_append, holzerGenLayer_length, ih hlt.le]
      ring

theorem holzerGenLayers_functional {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n)
    (h : HolzerGenBPDeterministic B) (t : ℕ) :
    ∀ δ ∈ holzerGenLayers B head e t, HolzerGenFunctional δ := by
  induction t with
  | zero => intro δ hd; cases hd
  | succ t ih =>
      intro δ hd
      rw [holzerGenLayers] at hd
      rcases List.mem_append.mp hd with hm | hm
      · exact ih δ hm
      · by_cases ht : t < B.depth
        · rw [dif_pos ht] at hm
          exact holzerGenLayer_functional B head e ⟨t,ht⟩ h δ hm
        · rw [dif_neg ht] at hm
          cases hm

theorem holzerGenLayers_correct {k C : ℕ} (w : List α) (B : HolzerGenProgram α w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length) (t : ℕ)
    (ht : t ≤ B.depth) (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenLayers B head e t) (holzerGenAt e holzerGenPending B.start) d ↔
      ∃ s, HolzerGenBPReach B (HolzerGenBPInput w) t s ∧ d = holzerGenAt e holzerGenPending s := by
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
      rw [holzerGenLayers, dif_pos hlt, holzerGenExec_append]
      constructor
      · rintro ⟨c,hc,hd⟩
        obtain ⟨s,hs,rfl⟩ := (ih (d := c) hlt.le).mp hc
        obtain ⟨r,hr,he⟩ := (holzerGenLayer_correct w B head e ⟨t,hlt⟩ s d).mp hd
        exact ⟨r,⟨hlt,s,hs,hr⟩,he⟩
      · rintro ⟨r,⟨h,s,hs,hr⟩,hd⟩
        exact ⟨holzerGenAt e holzerGenPending s,(ih (d := holzerGenAt e holzerGenPending s) hlt.le).mpr ⟨s,hs,rfl⟩,
          (holzerGenLayer_correct w B head e ⟨t,h⟩ s d).mpr ⟨r,hr,hd⟩⟩

noncomputable def holzerGenTerminal {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n) :
    List (Fin b) → List (HolzerGenTable α (HolzerGenControl α C k) k)
  | [] => []
  | u :: us => holzerGenSelect (e u) holzerGenDone ++ holzerGenTerminal e us

theorem holzerGenTerminal_length {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (us : List (Fin b)) :
    (holzerGenTerminal (α := α) e us).length = us.length*(2*(n+1)+1) := by
  induction us with
  | nil => simp [holzerGenTerminal]
  | cons u us ih =>
      simp only [holzerGenTerminal, List.length_append, holzerGenSelect, holzerGenProbe_length, List.length_cons, ih]
      ring

theorem holzerGenTerminal_functional {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (us : List (Fin b)) : ∀ δ ∈ holzerGenTerminal (α := α) e us, HolzerGenFunctional δ := by
  induction us with
  | nil => intro δ hd; cases hd
  | cons u us ih =>
      intro δ hd
      change δ ∈ holzerGenSelect (e u) holzerGenDone ++ holzerGenTerminal e us at hd
      rcases List.mem_append.mp hd with hm | hm
      · exact holzerGenProbe_functional _ _ δ hm
      · exact ih δ hm

theorem holzerGenTerminal_correct {k C b : ℕ} (w : List α)
    (e : Fin b ↪ ProgramSlot k C w.length) (us : List (Fin b)) (s : Fin b)
    (ph : HolzerGenPhase α) (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenTerminal e us) (holzerGenAt e ph s) d ↔
      d = holzerGenAt e (if ph = holzerGenPending ∧ s ∈ us then holzerGenDone else ph) s := by
  induction us generalizing ph d with
  | nil =>
      change d = holzerGenAt e ph s ↔ d = holzerGenAt e (if ph = holzerGenPending ∧ s ∈ ([] : List (Fin b))
        then holzerGenDone else ph) s
      simp
  | cons u us ih =>
      change HolzerGenExec w (holzerGenSelect (e u) holzerGenDone ++ holzerGenTerminal e us) (holzerGenAt e ph s) d ↔ _
      rw [holzerGenExec_prefix_eq w _ _ _ _ _ (fun r => holzerGenSelect_correct w e u s ph holzerGenDone r), ih]
      by_cases hp : ph = holzerGenPending
      · by_cases he : s = u
        · subst u
          simp [hp]
        · by_cases hm : s ∈ us <;> simp [hp,he,hm]
      · simp [hp]

def holzerGenAcceptList {n : ℕ} (B : HolzerGenProgram α n) : List (Fin B.width) :=
  (List.finRange B.width).filter (fun s => decide (s ∈ B.final))

omit [DecidableEq α] in
theorem holzerGenAcceptList_mem {n : ℕ} (B : HolzerGenProgram α n) (s : Fin B.width) :
    s ∈ holzerGenAcceptList B ↔ s ∈ B.final := by
  simp [holzerGenAcceptList]

omit [DecidableEq α] in
theorem holzerGenAcceptList_bound {n : ℕ} (B : HolzerGenProgram α n) :
    (holzerGenAcceptList B).length ≤ B.width := by
  calc
    (holzerGenAcceptList B).length ≤ (List.finRange B.width).length := List.length_filter_le _ _
    _ = B.width := List.length_finRange

noncomputable def holzerGenInitialize {k C n : ℕ} (B : HolzerGenProgram α n)
    (e : Fin B.width ↪ ProgramSlot k C n) : List (HolzerGenTable α (HolzerGenControl α C k) k) :=
  [holzerGenUpdate (fun _ => holzerGenStatus k (e B.start).1 holzerGenPending)] ++
    holzerGenWalk (fun _ => some (bpInitialPos k n,(e B.start).2))

omit [DecidableEq α] in
theorem holzerGenInitialize_length {k C n : ℕ} (B : HolzerGenProgram α n)
    (e : Fin B.width ↪ ProgramSlot k C n) :
    (holzerGenInitialize B e).length = n+2 := by
  simp [holzerGenInitialize, holzerGenWalk_length]

omit [DecidableEq α] in
theorem holzerGenInitialize_functional {k C n : ℕ} (B : HolzerGenProgram α n)
    (e : Fin B.width ↪ ProgramSlot k C n) :
    ∀ δ ∈ holzerGenInitialize B e, HolzerGenFunctional δ := by
  intro δ hd
  unfold holzerGenInitialize at hd
  rcases List.mem_append.mp hd with hm | hm
  · have he := List.mem_singleton.mp hm
    subst δ
    exact holzerGenUpdate_functional _
  · exact holzerGenWalk_functional _ δ hm

omit [DecidableEq α] in
theorem holzerGenInitialize_correct {k C : ℕ} (w : List α) (B : HolzerGenProgram α w.length)
    (e : Fin B.width ↪ ProgramSlot k C w.length) (c : Fin C)
    (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenInitialize B e) (holzerGenStatus k c holzerGenPending,bpInitialPos k w.length) d ↔
      d = holzerGenAt e holzerGenPending B.start := by
  unfold holzerGenInitialize
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ (fun r => holzerGenUpdate_correct w _ _ r)]
  exact holzerGenWalk_some w _ (holzerGenStatus k (e B.start).1 holzerGenPending) (bpInitialPos k w.length)
    (e B.start).2 rfl d

noncomputable def holzerGenSimProgram {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) :
    List (HolzerGenTable α (HolzerGenControl α C k) k) :=
  holzerGenInitialize B e ++ (holzerGenLayers B head e B.depth ++ holzerGenTerminal (α := α) e (holzerGenAcceptList B))

theorem holzerGenSim_length {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) :
    (holzerGenSimProgram B head e).length ≤
      (n+2) + (B.depth*(B.width*(4*(n+1)+3)+1) + B.width*(2*(n+1)+1)) := by
  unfold holzerGenSimProgram
  rw [List.length_append, List.length_append, holzerGenInitialize_length,
    holzerGenLayers_length B head e B.depth le_rfl, holzerGenTerminal_length]
  exact add_le_add le_rfl
    (add_le_add le_rfl (Nat.mul_le_mul_right _ (holzerGenAcceptList_bound B)))

theorem holzerGenSim_functional {k C n : ℕ} (B : HolzerGenProgram α n)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C n) (h : HolzerGenBPDeterministic B) :
    ∀ δ ∈ holzerGenSimProgram B head e, HolzerGenFunctional δ := by
  intro δ hd
  unfold holzerGenSimProgram at hd
  rcases List.mem_append.mp hd with hm | hm
  · exact holzerGenInitialize_functional B e δ hm
  · rcases List.mem_append.mp hm with hl | ht
    · exact holzerGenLayers_functional B head e h B.depth δ hl
    · exact holzerGenTerminal_functional e (holzerGenAcceptList B) δ ht

/-- Lemma 12: the scheduled local program accepts exactly at a
reachable accepting slot of the last branching-program layer. -/
theorem holzerGenSim_correct {k C : ℕ} (w : List α) (B : HolzerGenProgram α w.length)
    (head : Fin k) (e : Fin B.width ↪ ProgramSlot k C w.length) (c : Fin C) :
    (∃ d, HolzerGenExec w (holzerGenSimProgram B head e)
      (holzerGenStatus k c holzerGenPending,bpInitialPos k w.length) d ∧ d.1.1.2 = holzerGenDone) ↔
      HolzerGenBPAccepts B (HolzerGenBPInput w) := by
  classical
  have hprefix (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
      HolzerGenExec w (holzerGenSimProgram B head e)
        (holzerGenStatus k c holzerGenPending,bpInitialPos k w.length) d ↔
      HolzerGenExec w (holzerGenLayers B head e B.depth ++ holzerGenTerminal e (holzerGenAcceptList B))
        (holzerGenAt e holzerGenPending B.start) d := by
    unfold holzerGenSimProgram
    exact holzerGenExec_prefix_eq w _ _ _ _ d (fun r => holzerGenInitialize_correct w B e c r)
  constructor
  · rintro ⟨d,hd,ha⟩
    obtain ⟨z,hz,ht⟩ := (holzerGenExec_append w _ _ _ _).mp ((hprefix d).mp hd)
    obtain ⟨s,hs,rfl⟩ := (holzerGenLayers_correct w B head e B.depth le_rfl z).mp hz
    have he := (holzerGenTerminal_correct w e (holzerGenAcceptList B) s holzerGenPending d).mp ht
    subst d
    refine ⟨s,hs,(holzerGenAcceptList_mem B s).mp ?_⟩
    by_contra hn
    change (if (holzerGenPending : HolzerGenPhase α) = holzerGenPending ∧ s ∈ holzerGenAcceptList B then holzerGenDone else holzerGenPending) = holzerGenDone at ha
    rw [if_neg (fun h => hn h.2)] at ha
    exact holzerGenPending_ne_done ha
  · rintro ⟨s,hs,hf⟩
    have hm := (holzerGenAcceptList_mem B s).mpr hf
    refine ⟨holzerGenAt e holzerGenDone s, (hprefix _).mpr ?_, rfl⟩
    apply (holzerGenExec_append w _ _ _ _).mpr
    refine ⟨holzerGenAt e holzerGenPending s, (holzerGenLayers_correct w B head e B.depth le_rfl _).mpr ⟨s,hs,rfl⟩, ?_⟩
    apply (holzerGenTerminal_correct w e (holzerGenAcceptList B) s holzerGenPending _).mpr
    simp [hm]

/-! Polynomial accounting. No time bound is inferred from merely
the number of available slots: the actual scheduled walks are counted. -/

private theorem holzerGen_time_bound (n k C D e b d : ℕ)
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

end

/-- Lemma 12, converse: the constant block and k physical head
positions represent any bounded-width branching-program slot.
All scans, including the query and the address rewrite, use
only the existing heads and a length-independent finite control. -/
theorem holzerGenBP_subset_nu (α : Type) [Finite α] [Nonempty α] (k : ℕ) (hk : 0 < k) (det : Bool) :
    HolzerGenBPClass α k det ⊆ HolzerNuClass α k det false := by
  classical
  intro L hL
  letI : Fintype α := Fintype.ofFinite α
  obtain ⟨_,_,_,B,C,D,e,hC,_hD,hB,hL⟩ := hL
  let emb (n : ℕ) : Fin (B n).width ↪ ProgramSlot k C n :=
    Classical.choice (bp_address_embedding k C n (B n).width (hB n).1)
  let head : Fin k := ⟨0,hk⟩
  let P (n : ℕ) := holzerGenSimProgram (B n) head (emb n)
  have hp : ∃ A d : ℕ, 0 < A ∧ ∀ n, (P n).length ≤ A*(n+1)^d := by
    refine ⟨2+8*D*(C*2^k)+3*(C*2^k), e+k+1, by omega, ?_⟩
    intro n
    exact (holzerGenSim_length (B n) head (emb n)).trans
      (holzerGen_time_bound n k C D e (B n).width (B n).depth
        (Nat.zero_lt_of_lt (B n).start.isLt) (hB n).1 (hB n).2.1)
  let c : Fin C := ⟨0,hC⟩
  let M := holzerGenMachine P (holzerGenStatus k c holzerGenPending) (fun s => s.1.2 = holzerGenDone) hp
  refine ⟨inferInstance,inferInstance,hk,_,M,?_,?_,?_⟩
  · intro hdet
    apply holzerGenMachine_det
    intro n δ hδ
    exact holzerGenSim_functional (B n) head (emb n) ((hB n).2.2 hdet) δ hδ
  · intro h
    cases h
  · ext w
    change HolzerNonuniformAccepts M w ↔ w ∈ L
    rw [hL w]
    exact (holzerGenMachine_accepts P (holzerGenStatus k c holzerGenPending) (fun s => s.1.2 = holzerGenDone) hp w).trans
      (holzerGenSim_correct w (B w.length) head (emb w.length) c)

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGenSweep_length
#print axioms Agafonov.Holzer.holzerGenSweep_functional
#print axioms Agafonov.Holzer.holzerGenSweep_done
#print axioms Agafonov.Holzer.holzerGenSweep_hit
#print axioms Agafonov.Holzer.holzerGenLayer_length
#print axioms Agafonov.Holzer.holzerGenLayer_functional
#print axioms Agafonov.Holzer.holzerGenLayer_correct
#print axioms Agafonov.Holzer.holzerGenLayers_length
#print axioms Agafonov.Holzer.holzerGenLayers_functional
#print axioms Agafonov.Holzer.holzerGenLayers_correct
#print axioms Agafonov.Holzer.holzerGenTerminal_length
#print axioms Agafonov.Holzer.holzerGenTerminal_functional
#print axioms Agafonov.Holzer.holzerGenTerminal_correct
#print axioms Agafonov.Holzer.holzerGenAcceptList_mem
#print axioms Agafonov.Holzer.holzerGenAcceptList_bound
#print axioms Agafonov.Holzer.holzerGenInitialize_length
#print axioms Agafonov.Holzer.holzerGenInitialize_functional
#print axioms Agafonov.Holzer.holzerGenInitialize_correct
#print axioms Agafonov.Holzer.holzerGenSim_length
#print axioms Agafonov.Holzer.holzerGenSim_functional
#print axioms Agafonov.Holzer.holzerGenSim_correct
#print axioms Agafonov.Holzer.holzerGenBP_subset_nu
