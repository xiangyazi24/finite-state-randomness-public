import Agafonov.Holzer.LemmaTwelveRouting
import Agafonov.Holzer.GeneralProgramStatement

/-!
Holzer (2002), Lemma 12, alphabet-general local routing.
The binary routing module provides the alphabet-independent position,
address, fold-coordinate, and state-enumeration definitions. The local
table, finite-list execution, and marker-reading arguments below are
parametric in the input alphabet. In a folded probe the only inspected
symbol predicate is equality with the left marker.
-/

namespace Agafonov.Holzer

variable {α : Type}

abbrev HolzerGenTable (α σ : Type) (k : ℕ) :=
  σ → HolzerView α k → List (σ × BpMotion k)

def holzerGenSingle {σ : Type} {k : ℕ}
    (f : σ → HolzerView α k → σ × BpMotion k) : HolzerGenTable α σ k :=
  fun s v => [f s v]

def HolzerGenFunctional {σ : Type} {k : ℕ} (δ : HolzerGenTable α σ k) : Prop :=
  ∀ s v a b, a ∈ δ s v → b ∈ δ s v → a = b

def HolzerGenStep {σ : Type} {k : ℕ} (w : List α) (δ : HolzerGenTable α σ k)
    (c d : BpConfiguration σ k w.length) : Prop :=
  ∃ m : BpMotion k,
    (d.1, m) ∈ δ c.1 (fun i => HolzerRead w (c.2 i)) ∧
    ∀ i, ((d.2 i).val : ℤ) = ((c.2 i).val : ℤ) + HolzerOffset (m i)

def HolzerGenExec {σ : Type} {k : ℕ} (w : List α) :
    List (HolzerGenTable α σ k) →
      BpConfiguration σ k w.length → BpConfiguration σ k w.length → Prop
  | [], c, d => d = c
  | δ :: P, c, d => ∃ r, HolzerGenStep w δ c r ∧ HolzerGenExec w P r d

theorem holzerGenSingle_functional {σ : Type} {k : ℕ}
    (f : σ → HolzerView α k → σ × BpMotion k) :
    HolzerGenFunctional (holzerGenSingle f) := by
  intro s v a b ha hb
  exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

theorem holzerGenStep_single {σ : Type} {k : ℕ} (w : List α)
    (f : σ → HolzerView α k → σ × BpMotion k)
    (c d : BpConfiguration σ k w.length)
    (hs : d.1 = (f c.1 (fun i => HolzerRead w (c.2 i))).1)
    (hm : ∀ i, ((d.2 i).val : ℤ) = ((c.2 i).val : ℤ) +
      HolzerOffset ((f c.1 (fun j => HolzerRead w (c.2 j))).2 i)) :
    HolzerGenStep w (holzerGenSingle f) c d := by
  refine ⟨(f c.1 (fun j => HolzerRead w (c.2 j))).2, ?_, hm⟩
  change (d.1, (f c.1 (fun j => HolzerRead w (c.2 j))).2) ∈
    [f c.1 (fun j => HolzerRead w (c.2 j))]
  exact List.mem_singleton.mpr (Prod.ext hs rfl)

theorem holzerGenStep_unique {σ : Type} {k : ℕ} (w : List α)
    {δ : HolzerGenTable α σ k} (h : HolzerGenFunctional δ)
    {c d e : BpConfiguration σ k w.length}
    (hd : HolzerGenStep w δ c d) (he : HolzerGenStep w δ c e) : d = e := by
  obtain ⟨m, hm, hp⟩ := hd
  obtain ⟨l, hl, hq⟩ := he
  have hab := h _ _ _ _ hm hl
  have hst : d.1 = e.1 := congrArg (fun a : σ × BpMotion k => a.1) hab
  have hml : m = l := congrArg (fun a : σ × BpMotion k => a.2) hab
  subst l
  apply Prod.ext
  · exact hst
  · funext i
    apply Fin.ext
    have hp' := hp i
    have hq' := hq i
    omega

theorem holzerGenExec_single {σ : Type} {k : ℕ} (w : List α)
    (δ : HolzerGenTable α σ k) (c d : BpConfiguration σ k w.length) :
    HolzerGenExec w [δ] c d ↔ HolzerGenStep w δ c d := by
  constructor
  · rintro ⟨e, he, hde⟩
    change d = e at hde
    subst d
    exact he
  · intro h
    exact ⟨d, h, rfl⟩

theorem holzerGenExec_append {σ : Type} {k : ℕ} (w : List α)
    (P Q : List (HolzerGenTable α σ k)) (c d : BpConfiguration σ k w.length) :
    HolzerGenExec w (P ++ Q) c d ↔
      ∃ r, HolzerGenExec w P c r ∧ HolzerGenExec w Q r d := by
  induction P generalizing c with
  | nil =>
      constructor
      · intro h
        exact ⟨c, rfl, h⟩
      · rintro ⟨r, hr, hd⟩
        change r = c at hr
        subst r
        exact hd
  | cons δ P ih =>
      constructor
      · rintro ⟨s, hs, htail⟩
        obtain ⟨r, hr, hd⟩ := (ih s).mp htail
        exact ⟨r, ⟨s, hs, hr⟩, hd⟩
      · rintro ⟨r, ⟨s, hs, hr⟩, hd⟩
        exact ⟨s, hs, (ih s).mpr ⟨r, hr, hd⟩⟩

theorem holzerGenExec_unique {σ : Type} {k : ℕ} (w : List α)
    (P : List (HolzerGenTable α σ k))
    (h : ∀ δ ∈ P, HolzerGenFunctional δ)
    {c d e : BpConfiguration σ k w.length}
    (hd : HolzerGenExec w P c d) (he : HolzerGenExec w P c e) : d = e := by
  induction P generalizing c d e with
  | nil =>
      change d = c at hd
      change e = c at he
      exact hd.trans he.symm
  | cons δ P ih =>
      obtain ⟨r, hr, hd'⟩ := hd
      obtain ⟨s, hs, he'⟩ := he
      have hrs := holzerGenStep_unique w (h δ (List.mem_cons_self)) hr hs
      subst s
      exact ih (fun η hη => h η (List.mem_cons_of_mem _ hη)) hd' he'

theorem holzerGenExec_range {σ : Type} {k : ℕ} (w : List α)
    (f : ℕ → HolzerGenTable α σ k) (c : ℕ → BpConfiguration σ k w.length)
    (N : ℕ) (h : ∀ t < N, HolzerGenStep w (f t) (c t) (c (t + 1))) :
    HolzerGenExec w ((List.range N).map f) (c 0) (c N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [List.range_succ, List.map_append]
      exact (holzerGenExec_append w _ _ _ _).mpr
        ⟨c N, ih (fun t ht => h t (by omega)),
          (holzerGenExec_single w _ _ _).mpr (h N (by omega))⟩

theorem holzerGenExec_range_reverse {σ : Type} {k : ℕ} (w : List α)
    (f : ℕ → HolzerGenTable α σ k) (c : ℕ → BpConfiguration σ k w.length)
    (N : ℕ) (h : ∀ t < N, HolzerGenStep w (f t) (c (t + 1)) (c t)) :
    HolzerGenExec w ((List.range N).reverse.map f) (c N) (c 0) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [List.range_succ, List.reverse_append, List.map_append]
      exact (holzerGenExec_append w _ _ _ _).mpr
        ⟨c N, (holzerGenExec_single w _ _ _).mpr (h N (by omega)),
          ih (fun t ht => h t (by omega))⟩

theorem holzerGen_read_left (w : List α) (p : Fin (w.length + 2)) :
    HolzerRead w p = .left ↔ p.val = 0 := by
  by_cases hl : p.val = 0
  · simp [HolzerRead, hl]
  · by_cases hr : p.val = w.length + 1
    · simp [HolzerRead, hr]
    · simp [HolzerRead, hl, hr]

theorem holzerGen_read_right (w : List α) (p : Fin (w.length + 2)) :
    HolzerRead w p = .right ↔ p.val = w.length + 1 := by
  by_cases hl : p.val = 0
  · simp [HolzerRead, hl]
  · by_cases hr : p.val = w.length + 1
    · simp [HolzerRead, hr]
    · simp [HolzerRead, hl, hr]

theorem holzerGen_motion_legal {k : ℕ} (w : List α)
    (p q : BpPositions k w.length) (m : BpMotion k)
    (h : ∀ i, ((q i).val : ℤ) = ((p i).val : ℤ) + HolzerOffset (m i)) :
    HolzerLegal (fun i => HolzerRead w (p i)) m := by
  intro i
  constructor
  · intro hl hm
    have hz := (holzerGen_read_left w (p i)).mp hl
    have hd := h i
    rw [hm, HolzerOffset] at hd
    omega
  · intro hr hm
    have hz := (holzerGen_read_right w (p i)).mp hr
    have hq := (q i).isLt
    have hd := h i
    rw [hm, HolzerOffset] at hd
    omega

noncomputable def holzerGenInstruction {σ : Type} [Fintype σ] {k : ℕ}
    (δ : HolzerGenTable α σ k) : HolzerInstruction α k (Fintype.card σ) := by
  classical
  exact fun s v => ((δ ((bpCode σ).symm s) v).map
    (fun a => (bpCode σ a.1, a.2))).toFinset

theorem holzerGenInstruction_mem {σ : Type} [Fintype σ] {k : ℕ}
    (δ : HolzerGenTable α σ k) (s : σ) (v : HolzerView α k)
    (a : σ × BpMotion k) :
    (bpCode σ a.1, a.2) ∈ holzerGenInstruction δ (bpCode σ s) v ↔ a ∈ δ s v := by
  classical
  unfold holzerGenInstruction
  rw [(bpCode σ).symm_apply_apply]
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    have hstate := (bpCode σ).injective (congrArg Prod.fst he)
    have hmove := congrArg Prod.snd he
    have hab : b = a := Prod.ext hstate hmove
    exact hab ▸ hb
  · intro h
    exact ⟨a, h, rfl⟩

theorem holzerGenInstruction_det {σ : Type} [Fintype σ] {k : ℕ}
    (δ : HolzerGenTable α σ k) (h : HolzerGenFunctional δ) :
    HolzerDeterministic (holzerGenInstruction δ) := by
  intro s v a b ha hb
  let r := (bpCode σ).symm s
  let u : σ × BpMotion k := ((bpCode σ).symm a.1, a.2)
  let z : σ × BpMotion k := ((bpCode σ).symm b.1, b.2)
  have hs : bpCode σ r = s := (bpCode σ).apply_symm_apply _
  have hu : (bpCode σ u.1, u.2) = a :=
    Prod.ext ((bpCode σ).apply_symm_apply _) rfl
  have hz : (bpCode σ z.1, z.2) = b :=
    Prod.ext ((bpCode σ).apply_symm_apply _) rfl
  have hm : u ∈ δ r v := (holzerGenInstruction_mem δ r v u).mp
    (by rw [hs, hu]; exact ha.1)
  have hn : z ∈ δ r v := (holzerGenInstruction_mem δ r v z).mp
    (by rw [hs, hz]; exact hb.1)
  have he := h r v u z hm hn
  exact hu.symm.trans ((congrArg (fun p : σ × BpMotion k =>
    (bpCode σ p.1, p.2)) he).trans hz)

theorem holzerGenStep_instruction {σ : Type} [Fintype σ] {k : ℕ}
    (w : List α) (δ : HolzerGenTable α σ k)
    (c d : BpConfiguration σ k w.length) :
    HolzerGenStep w δ c d ↔
      ∃ a, HolzerLocalStep (holzerGenInstruction δ) w (bpConfig c) a (bpConfig d) := by
  constructor
  · rintro ⟨m, hm, hp⟩
    refine ⟨(bpCode σ d.1, m), ⟨?_, holzerGen_motion_legal w c.2 d.2 m hp⟩, rfl, ?_⟩
    · exact (holzerGenInstruction_mem δ c.1 _ (d.1,m)).mpr hm
    · intro i
      exact hp i
  · rintro ⟨a, ha, hs, hp⟩
    refine ⟨a.2, ?_, fun i => hp i⟩
    change bpCode σ d.1 = a.1 at hs
    apply (holzerGenInstruction_mem δ c.1 _ (d.1,a.2)).mp
    rw [hs]
    exact ha.1

variable [DecidableEq α]

def holzerGenAdvance (t a : ℕ) (b : Bool) (v : HolzerTapeSym α) :
    Bool × HolzerDir :=
  if t < a then
    if b then (true, .right)
    else if v = .left then (true, .stay) else (false, .left)
  else (b, .stay)

def holzerGenRetreat (t a : ℕ) (b : Bool) (v : HolzerTapeSym α) :
    Bool × HolzerDir :=
  if t < a then
    if b then
      if v = .left then (false, .stay) else (true, .left)
    else (false, .right)
  else (b, .stay)

theorem holzerGen_fold_coordinate (w : List α)
    (p a : Fin (w.length + 2)) (t : ℕ) :
    (holzerGenAdvance t a.val (bpFoldFlag p a t) (HolzerRead w (bpFoldCell p a t))).1 =
        bpFoldFlag p a (t+1) ∧
    ((bpFoldCell p a (t+1)).val : ℤ) = ((bpFoldCell p a t).val : ℤ) +
        HolzerOffset (holzerGenAdvance t a.val (bpFoldFlag p a t)
          (HolzerRead w (bpFoldCell p a t))).2 ∧
    (holzerGenRetreat t a.val (bpFoldFlag p a (t+1))
        (HolzerRead w (bpFoldCell p a (t+1)))).1 = bpFoldFlag p a t ∧
    ((bpFoldCell p a t).val : ℤ) = ((bpFoldCell p a (t+1)).val : ℤ) +
        HolzerOffset (holzerGenRetreat t a.val (bpFoldFlag p a (t+1))
          (HolzerRead w (bpFoldCell p a (t+1)))).2 := by
  by_cases h : t < a.val
  · have hm : min t a.val = t := Nat.min_eq_left h.le
    have hms : min (t+1) a.val = t+1 := Nat.min_eq_left (Nat.succ_le_of_lt h)
    have hc : (bpFoldCell p a t).val =
        (if t ≤ p.val then p.val-t else t-p.val-1) := by
      change (if min t a.val ≤ p.val then p.val-min t a.val
        else min t a.val-p.val-1) = _
      rw [hm]
    have hcs : (bpFoldCell p a (t+1)).val =
        (if t+1 ≤ p.val then p.val-(t+1) else t+1-p.val-1) := by
      change (if min (t+1) a.val ≤ p.val then p.val-min (t+1) a.val
        else min (t+1) a.val-p.val-1) = _
      rw [hms]
    by_cases hlt : t < p.val
    · have hle : t+1 ≤ p.val := Nat.succ_le_of_lt hlt
      have hf : bpFoldFlag p a t = false := by
        simp [bpFoldFlag, hm, show ¬ p.val < t by omega]
      have hfs : bpFoldFlag p a (t+1) = false := by
        simp [bpFoldFlag, hms, show ¬ p.val < t+1 by omega]
      rw [if_pos hlt.le] at hc
      rw [if_pos hle] at hcs
      have hr : HolzerRead w (bpFoldCell p a t) ≠ .left := by
        intro hz
        have hz' := (holzerGen_read_left w _).mp hz
        rw [hc] at hz'
        omega
      rw [hf, hfs, hc, hcs]
      simp [holzerGenAdvance, holzerGenRetreat, h, hr, HolzerOffset]
      omega
    · by_cases he : t = p.val
      · have hf : bpFoldFlag p a t = false := by
          simp [bpFoldFlag, hm, show ¬ p.val < t by omega]
        have hfs : bpFoldFlag p a (t+1) = true := by
          simp [bpFoldFlag, hms, show p.val < t+1 by omega]
        have hc' : (bpFoldCell p a t).val = 0 := by
          rw [hc, if_pos (by omega : t ≤ p.val)]
          omega
        have hcs' : (bpFoldCell p a (t+1)).val = 0 := by
          rw [hcs, if_neg (by omega : ¬ t+1 ≤ p.val)]
          omega
        have hr := (holzerGen_read_left w (bpFoldCell p a t)).mpr hc'
        have hrs := (holzerGen_read_left w (bpFoldCell p a (t+1))).mpr hcs'
        rw [hf, hfs, hc', hcs']
        simp [holzerGenAdvance, holzerGenRetreat, h, hr, hrs, HolzerOffset]
      · have hp : p.val < t := by omega
        have hf : bpFoldFlag p a t = true := by simp [bpFoldFlag, hm, hp]
        have hfs : bpFoldFlag p a (t+1) = true := by
          simp [bpFoldFlag, hms, show p.val < t+1 by omega]
        rw [if_neg (by omega : ¬ t ≤ p.val)] at hc
        rw [if_neg (by omega : ¬ t+1 ≤ p.val)] at hcs
        have hr : HolzerRead w (bpFoldCell p a (t+1)) ≠ .left := by
          intro hz
          have hz' := (holzerGen_read_left w _).mp hz
          rw [hcs] at hz'
          omega
        rw [hf, hfs, hc, hcs]
        simp [holzerGenAdvance, holzerGenRetreat, h, hr, HolzerOffset]
        omega
  · have hm : min t a.val = a.val := Nat.min_eq_right (by omega)
    have hms : min (t+1) a.val = a.val := Nat.min_eq_right (by omega)
    have hc : bpFoldCell p a (t+1) = bpFoldCell p a t := by
      apply Fin.ext
      simp [bpFoldCell, hm, hms]
    have hf : bpFoldFlag p a (t+1) = bpFoldFlag p a t := by
      simp [bpFoldFlag, hm, hms]
    rw [hc, hf]
    simp [holzerGenAdvance, holzerGenRetreat, h, HolzerOffset]

def holzerGenFoldTable {σ : Type} {k n : ℕ} (a : BpPositions k n) (t : ℕ) :
    HolzerGenTable α (BpProbeState σ k) k :=
  holzerGenSingle (fun s v =>
    ((s.1, fun i => (holzerGenAdvance t (a i).val (s.2 i) (v i)).1),
      fun i => (holzerGenAdvance t (a i).val (s.2 i) (v i)).2))

def holzerGenUnfoldTable {σ : Type} {k n : ℕ} (a : BpPositions k n) (t : ℕ) :
    HolzerGenTable α (BpProbeState σ k) k :=
  holzerGenSingle (fun s v =>
    ((s.1, fun i => (holzerGenRetreat t (a i).val (s.2 i) (v i)).1),
      fun i => (holzerGenRetreat t (a i).val (s.2 i) (v i)).2))

theorem holzerGenFold_step {σ : Type} {k : ℕ} (w : List α) (s : σ)
    (p a : BpPositions k w.length) (t : ℕ) :
    HolzerGenStep w (holzerGenFoldTable a t) (bpFoldAt s p a t) (bpFoldAt s p a (t+1)) := by
  apply holzerGenStep_single
  · apply Prod.ext
    · rfl
    · funext i
      exact (holzerGen_fold_coordinate w (p i) (a i) t).1.symm
  · intro i
    exact (holzerGen_fold_coordinate w (p i) (a i) t).2.1

theorem holzerGenUnfold_step {σ : Type} {k : ℕ} (w : List α) (s : σ)
    (p a : BpPositions k w.length) (t : ℕ) :
    HolzerGenStep w (holzerGenUnfoldTable a t) (bpFoldAt s p a (t+1)) (bpFoldAt s p a t) := by
  apply holzerGenStep_single
  · apply Prod.ext
    · rfl
    · funext i
      exact (holzerGen_fold_coordinate w (p i) (a i) t).2.2.1.symm
  · intro i
    exact (holzerGen_fold_coordinate w (p i) (a i) t).2.2.2

omit [DecidableEq α] in
theorem holzerGen_fold_match (w : List α) {k : ℕ}
    (p a : BpPositions k w.length) :
    (∀ i, bpFoldFlag (p i) (a i) (w.length+1) = false ∧
      HolzerRead w (bpFoldCell (p i) (a i) (w.length+1)) = .left) ↔ p = a := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    have ha := (a i).isLt
    have hmin : min (w.length+1) (a i).val = (a i).val :=
      Nat.min_eq_right (by omega)
    obtain ⟨hf, hz⟩ := h i
    have hp : (a i).val ≤ (p i).val := by
      simpa [bpFoldFlag, hmin] using hf
    have hcell := (holzerGen_read_left w _).mp hz
    change (if min (w.length+1) (a i).val ≤ (p i).val then
      (p i).val - min (w.length+1) (a i).val
      else min (w.length+1) (a i).val - (p i).val - 1) = 0 at hcell
    rw [hmin, if_pos hp] at hcell
    omega
  · rintro rfl i
    have ha := (p i).isLt
    have hmin : min (w.length+1) (p i).val = (p i).val :=
      Nat.min_eq_right (by omega)
    simp [bpFoldFlag, bpFoldCell, holzerGen_read_left, hmin]

noncomputable def holzerGenProbeMiddle {σ : Type} {k : ℕ}
    (f : σ → Bool → σ) : HolzerGenTable α (BpProbeState σ k) k := by
  classical
  exact holzerGenSingle (fun s v =>
    ((f s.1 (decide (∀ i, s.2 i = false ∧ v i = .left)), s.2), bpStay k))

noncomputable def holzerGenProbe {σ : Type} {k n : ℕ}
    (a : BpPositions k n) (f : σ → Bool → σ) :
    List (HolzerGenTable α (BpProbeState σ k) k) :=
  (((List.range (n+1)).map (holzerGenFoldTable a)) ++ [holzerGenProbeMiddle f]) ++
    ((List.range (n+1)).reverse.map (holzerGenUnfoldTable a))

theorem holzerGenProbe_length {σ : Type} {k n : ℕ}
    (a : BpPositions k n) (f : σ → Bool → σ) :
    (holzerGenProbe (α := α) a f).length = 2*(n+1)+1 := by
  simp [holzerGenProbe]
  omega

theorem holzerGenProbe_functional {σ : Type} {k n : ℕ}
    (a : BpPositions k n) (f : σ → Bool → σ) :
    ∀ δ ∈ holzerGenProbe (α := α) a f, HolzerGenFunctional δ := by
  intro δ h
  simp only [holzerGenProbe, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with (⟨t, _, rfl⟩ | rfl) | ⟨t, _, rfl⟩
  · exact holzerGenSingle_functional _
  · unfold holzerGenProbeMiddle
    exact holzerGenSingle_functional _
  · exact holzerGenSingle_functional _

theorem holzerGenProbe_correct {σ : Type} {k : ℕ} (w : List α)
    (a p : BpPositions k w.length) (f : σ → Bool → σ) (s : σ)
    (d : BpConfiguration (BpProbeState σ k) k w.length) :
    HolzerGenExec w (holzerGenProbe a f) ((s, bpClear k),p) d ↔
      d = ((f s (by classical exact decide (p = a)), bpClear k), p) := by
  classical
  let N := w.length+1
  let z := f s (decide (p = a))
  have hf := holzerGenExec_range w (holzerGenFoldTable a) (bpFoldAt s p a) N
    (fun t _ => holzerGenFold_step w s p a t)
  have hb := holzerGenExec_range_reverse w (holzerGenUnfoldTable a) (bpFoldAt z p a) N
    (fun t _ => holzerGenUnfold_step w z p a t)
  rw [bpFoldAt_zero] at hf hb
  have htest :
      (decide (∀ i, bpFoldFlag (p i) (a i) N = false ∧
        HolzerRead w (bpFoldCell (p i) (a i) N) = .left)) =
        decide (p = a) := by
    change (decide (∀ i, bpFoldFlag (p i) (a i) (w.length+1) = false ∧
      HolzerRead w (bpFoldCell (p i) (a i) (w.length+1)) = .left)) = decide (p = a)
    by_cases h : p = a
    · have hm := (holzerGen_fold_match w p a).mpr h
      exact (decide_eq_true hm).trans (decide_eq_true h).symm
    · have hm : ¬ (∀ i, bpFoldFlag (p i) (a i) (w.length+1) = false ∧
          HolzerRead w (bpFoldCell (p i) (a i) (w.length+1)) = .left) :=
        fun he => h ((holzerGen_fold_match w p a).mp he)
      exact (decide_eq_false hm).trans (decide_eq_false h).symm
  have hm : HolzerGenStep w (holzerGenProbeMiddle f) (bpFoldAt s p a N) (bpFoldAt z p a N) := by
    unfold holzerGenProbeMiddle
    apply holzerGenStep_single
    · apply Prod.ext
      · change z = f s (decide (∀ i, bpFoldFlag (p i) (a i) N = false ∧
          HolzerRead w (bpFoldCell (p i) (a i) N) = .left))
        rw [htest]
      · rfl
    · intro i
      change ((bpFoldCell (p i) (a i) N).val : ℤ) =
        ((bpFoldCell (p i) (a i) N).val : ℤ) + 0
      exact (add_zero _).symm
  have hex : HolzerGenExec w (holzerGenProbe a f) ((s,bpClear k),p) ((z,bpClear k),p) := by
    unfold holzerGenProbe
    apply (holzerGenExec_append w _ _ _ _).mpr
    refine ⟨bpFoldAt z p a N, ?_, hb⟩
    exact (holzerGenExec_append w _ _ _ _).mpr
      ⟨bpFoldAt s p a N, hf, (holzerGenExec_single w _ _ _).mpr hm⟩
  constructor
  · intro hd
    exact holzerGenExec_unique w _ (holzerGenProbe_functional a f) hd hex
  · intro hd
    change d = ((z,bpClear k),p) at hd
    subst d
    exact hex

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGenSingle_functional
#print axioms Agafonov.Holzer.holzerGenStep_single
#print axioms Agafonov.Holzer.holzerGenStep_unique
#print axioms Agafonov.Holzer.holzerGenExec_single
#print axioms Agafonov.Holzer.holzerGenExec_append
#print axioms Agafonov.Holzer.holzerGenExec_unique
#print axioms Agafonov.Holzer.holzerGenExec_range
#print axioms Agafonov.Holzer.holzerGenExec_range_reverse
#print axioms Agafonov.Holzer.holzerGen_read_left
#print axioms Agafonov.Holzer.holzerGen_read_right
#print axioms Agafonov.Holzer.holzerGen_motion_legal
#print axioms Agafonov.Holzer.holzerGenInstruction_mem
#print axioms Agafonov.Holzer.holzerGenInstruction_det
#print axioms Agafonov.Holzer.holzerGenStep_instruction
#print axioms Agafonov.Holzer.holzerGen_fold_coordinate
#print axioms Agafonov.Holzer.holzerGenFold_step
#print axioms Agafonov.Holzer.holzerGenUnfold_step
#print axioms Agafonov.Holzer.holzerGen_fold_match
#print axioms Agafonov.Holzer.holzerGenProbe_length
#print axioms Agafonov.Holzer.holzerGenProbe_functional
#print axioms Agafonov.Holzer.holzerGenProbe_correct
