module
public import Agafonov.Closing.Holzer3.LiveScheduleCorrectness
public import Agafonov.Holzer.UniformRefReg
@[expose] public section

/-!
# Syntactic head-position frontiers

Holzer (2002), Theorem 8. A syntactic run allows arbitrary data
symbols at interior head positions but preserves the instruction table
and endmarker positions. If all syntactic runs at a given time share
head positions, only a finite mask of control states and one position
tuple are needed.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section
open scoped BigOperators
variable {k q : ℕ}

/-- Marker compatibility for a numerical symbol code at a tape position. -/
def syntacticSymbol (n p c : ℕ) : ℕ :=
  if c = 0 then (if p = 0 then 1 else 0)
  else if c = 3 then (if p = n+1 then 1 else 0)
  else (1 - (if p = 0 then 1 else 0)) * (1 - (if p = n+1 then 1 else 0))

private theorem syntacticSymbol_le (n p c : ℕ) : syntacticSymbol n p c ≤ 1 := by
  unfold syntacticSymbol
  split_ifs <;> omega

private theorem marker_right_of_symbol {n p : ℕ} {s : HolzerTapeSym Bool}
    (hp : p = n+1) (h : syntacticSymbol n p (symCode s) = 1) : s = .right := by
  subst p
  cases s with
  | left => simp [syntacticSymbol, symCode] at h
  | right => rfl
  | letter b => cases b <;> simp [syntacticSymbol, symCode] at h

private theorem word_symbol_ok (w : List Bool) (c : HolzerConfig k q w.length)
    (j : Fin k) : syntacticSymbol w.length (HolzerPositions c j)
      (symCode (HolzerObserve w c j)) = 1 := by
  unfold HolzerObserve HolzerRead HolzerPositions
  by_cases h0 : (c.pos j).val = 0
  · simp [h0, syntacticSymbol, symCode]
  · by_cases he : (c.pos j).val = w.length+1
    · simp [he, syntacticSymbol, symCode]
    · simp only [dite_eq_right h0, dite_eq_right he]
      cases w[(c.pos j).val-1]'(by have := (c.pos j).isLt; omega) <;>
        simp [syntacticSymbol, symCode, h0, he]

/-- A numerical state/view tag with an effective action and mutually
independent locally admissible observations. -/
def SyntacticTag (M : HolzerMachine Bool k q) (n : ℕ) (p : Fin k → ℕ)
    (u : Fin (q*4^k)) : Prop :=
  (∀ j, syntacticSymbol n (p j) (symCode (viewOfCode q u.val j)) = 1) ∧
    (∃ a, actN M (u.val % q) (viewOfCode q u.val) = some a)

/-- Syntactic steps have legal local observations but need not come
from a single input assignment. -/
def SyntacticStep (M : HolzerMachine Bool k q) (n : ℕ)
    (c d : HolzerConfig k q n) : Prop :=
  ∃ u : Fin (q*4^k), u.val % q = c.state.val ∧
    SyntacticTag M n (HolzerPositions c) u ∧ d.state.val = tabS M u.val ∧
    ∀ j, HolzerPositions d j =
      HolzerPositions c j + tabD M j u.val - 1

/-- Exact-length reachability in the syntactic configuration graph. -/
def SyntacticRun (M : HolzerMachine Bool k q) (n : ℕ) :
    ℕ → HolzerConfig k q n → Prop
  | 0, c => c = HolzerInitial M.start
  | t+1, d => ∃ c, SyntacticRun M n t c ∧ SyntacticStep M n c d

/-- The sufficient positional-agreement condition on the syntactic
run relation, stronger than agreement on runs of actual words. -/
def SyntacticAgreement (M : HolzerMachine Bool k q) : Prop :=
  ∀ n t (c d : HolzerConfig k q n), SyntacticRun M n t c →
    SyntacticRun M n t d → HolzerPositions c = HolzerPositions d

private theorem realStep_syntactic (M : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic M.instruction) (w : List Bool) (t : ℕ)
    (c d : HolzerConfig k q w.length)
    (hs : HolzerStep (HolzerUniformExecution M) w t c d) :
    SyntacticStep M w.length c d := by
  obtain ⟨a,δ,hδ,hls⟩ := hs
  change some M.instruction = some δ at hδ
  have he : M.instruction = δ := Option.some.inj hδ
  subst δ
  let u : Fin (q*4^k) := ⟨uCode q c.state (HolzerObserve w c),
    state_pack_lt _ _ _ c.state.isLt (packDigits_lt _ (fun j => symCode_lt _))⟩
  have hu : u.val % q = c.state.val := uCode_mod _ _
  have hv : viewOfCode q u.val = HolzerObserve w c := uCode_view _ _
  have ha : act0 M c.state (HolzerObserve w c) = some a :=
    act0_eq_some M hdet hls.1
  refine ⟨u,hu,⟨fun j => ?_,⟨a,?_⟩⟩,?_,fun j => ?_⟩
  · rw [hv]
    exact word_symbol_ok w c j
  · rw [hu,hv,actN_eq]
    exact ha
  · change d.state.val = tabS M (uCode q c.state (HolzerObserve w c))
    rw [tabS_some M _ _ a ha, hls.2.1]
  · change HolzerPositions d j = HolzerPositions c j +
      tabD M j (uCode q c.state (HolzerObserve w c)) - 1
    rw [tabD_some M _ _ a ha]
    have h := hls.2.2 j
    change ((d.pos j).val : ℤ) = ((c.pos j).val : ℤ) + HolzerOffset (a.2 j) at h
    change (d.pos j).val = (c.pos j).val + dirCode (a.2 j) - 1
    cases hd : a.2 j <;> simp only [hd,HolzerOffset] at h <;> simp only [dirCode] <;> omega

/-- Real deterministic prefixes are included in the syntactic frontier. -/
theorem realRun_syntactic (M : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic M.instruction) (w : List Bool) (t : ℕ)
    (c : HolzerConfig k q w.length)
    (hr : HolzerRun (HolzerUniformExecution M) w t c) :
    SyntacticRun M w.length t c := by
  induction t generalizing c with
  | zero => exact hr
  | succ t ih =>
    obtain ⟨d,hd,hs⟩ := hr
    exact ⟨d,ih d hd,realStep_syntactic M hdet w t d c hs⟩

private theorem SyntacticTag_successor (M : HolzerMachine Bool k q)
    (n : ℕ) (c : HolzerConfig k q n) (u : Fin (q*4^k))
    (hu : u.val % q = c.state.val)
    (htag : SyntacticTag M n (HolzerPositions c) u) :
    ∃ d, SyntacticStep M n c d ∧ d.state.val = tabS M u.val ∧
      ∀ j, HolzerPositions d j = HolzerPositions c j + tabD M j u.val - 1 := by
  obtain ⟨hm,a,ha⟩ := htag
  have ha' : act0 M c.state (viewOfCode q u.val) = some a := by
    rw [hu,actN_eq] at ha
    exact ha
  have hS : tabS M u.val = a.1.val := by simp [tabS,hu,actN_eq,ha']
  have hD (j : Fin k) : tabD M j u.val = dirCode (a.2 j) := by
    simp [tabD,hu,actN_eq,ha']
  have hlegal := (act0_enabled M ha').2
  have hpos (j : Fin k) : HolzerPositions c j + tabD M j u.val - 1 < n+2 := by
    rw [hD]
    have hp := (c.pos j).isLt
    change HolzerPositions c j < n+2 at hp
    cases hd : a.2 j with
    | left => simp only [dirCode]; omega
    | stay => simp only [dirCode]; omega
    | right =>
      have hn : HolzerPositions c j ≠ n+1 := fun h =>
        (hlegal j).2 (marker_right_of_symbol h (hm j)) hd
      simp only [dirCode]
      omega
  let d : HolzerConfig k q n :=
    ⟨a.1,fun j => ⟨HolzerPositions c j + tabD M j u.val - 1,hpos j⟩⟩
  have hs : d.state.val = tabS M u.val := hS.symm
  have hp : ∀ j, HolzerPositions d j = HolzerPositions c j + tabD M j u.val - 1 :=
    fun _ => rfl
  exact ⟨d,⟨u,hu,⟨hm,a,ha⟩,hs,hp⟩,hs,hp⟩

/-- Packed frontier mask: the low digit is a q-bit set of control states. -/
def frontierMaskBit (q X s : ℕ) : ℕ := X % 2^q / 2^s % 2

/-- A numerical tag is enabled in the packed frontier exactly when
its state is active and its symbol tuple admits an effective action. -/
def frontierTagValue (M : HolzerMachine Bool k q) (n X : ℕ)
    (u : Fin (q*4^k)) : ℕ := by
  classical
  exact frontierMaskBit q X (u.val % q) *
    (if (∑ j : Fin k, (1 - syntacticSymbol n (curN (2^q) n X j.val)
      (symCode (viewOfCode q u.val j)))) = 0 then 1 else 0) *
    (if ∃ a, actN M (u.val % q) (viewOfCode q u.val) = some a then 1 else 0)

private theorem frontierTagValue_pos (M : HolzerMachine Bool k q) (n X : ℕ)
    (u : Fin (q*4^k)) :
    0 < frontierTagValue M n X u ↔
      frontierMaskBit q X (u.val % q) = 1 ∧
      SyntacticTag M n (fun j => curN (2^q) n X j.val) u := by
  classical
  have hm : frontierMaskBit q X (u.val%q) < 2 := Nat.mod_lt _ (by omega)
  have hmask : 0 < frontierMaskBit q X (u.val%q) ↔
      frontierMaskBit q X (u.val%q) = 1 := by
    generalize frontierMaskBit q X (u.val%q) = z at hm ⊢
    constructor <;> intro h <;> omega
  have hsum : (∑ j : Fin k, (1 - syntacticSymbol n (curN (2^q) n X j.val)
      (symCode (viewOfCode q u.val j)))) = 0 ↔
      ∀ j : Fin k, syntacticSymbol n (curN (2^q) n X j.val)
        (symCode (viewOfCode q u.val j)) = 1 := by
    constructor
    · intro h j
      have hle := syntacticSymbol_le n (curN (2^q) n X j.val)
        (symCode (viewOfCode q u.val j))
      have hh := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
      omega
    · intro h
      apply Finset.sum_eq_zero
      intro j _
      rw [h j]
      omega
  unfold frontierTagValue SyntacticTag
  by_cases htag : ∀ j : Fin k, syntacticSymbol n (curN (2^q) n X j.val)
    (symCode (viewOfCode q u.val j)) = 1
  · have he := hsum.mpr htag
    rw [ite_eq_left he]
    by_cases ha : ∃ a, actN M (u.val%q) (viewOfCode q u.val) = some a
    · rw [ite_eq_left ha]
      simp only [Nat.mul_one]
      constructor
      · intro h
        exact ⟨hmask.mp h,htag,ha⟩
      · intro h
        exact hmask.mpr h.1
    · simp [htag,ha]
  · have he : ¬ (∑ j : Fin k, (1 - syntacticSymbol n (curN (2^q) n X j.val)
        (symCode (viewOfCode q u.val j)))) = 0 := fun h => htag (hsum.mp h)
    rw [ite_eq_right he]
    simp [htag]

/-- The indicator that at least one summand is positive. -/
def frontierSeen {m : ℕ} (f : Fin m → ℕ) : ℕ := if 0 < ∑ i, f i then 1 else 0

private theorem frontierSeen_le {m : ℕ} (f : Fin m → ℕ) : frontierSeen f ≤ 1 := by
  unfold frontierSeen
  split <;> omega

private theorem frontierSeen_one {m : ℕ} (f : Fin m → ℕ) :
    frontierSeen f = 1 ↔ ∃ i, 0 < f i := by
  classical
  unfold frontierSeen
  by_cases h : 0 < ∑ i, f i
  · rw [ite_eq_left h]
    constructor
    · intro _
      by_contra hn
      have hz : ∀ i, f i = 0 := fun i => by
        have : ¬ 0 < f i := fun hi => hn ⟨i,hi⟩
        omega
      simp [hz] at h
    · intro _
      rfl
  · rw [ite_eq_right h]
    constructor
    · omega
    · rintro ⟨i,hi⟩
      have hle : f i ≤ ∑ j, f j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega

/-- The bit for a state in the next frontier, computed from all eligible tags. -/
def frontierNextBit (M : HolzerMachine Bool k q) (n X : ℕ) (s : Fin q) : ℕ :=
  frontierSeen fun u : Fin (q*4^k) =>
    frontierTagValue M n X u * (if tabS M u.val = s.val then 1 else 0)

/-- Whether any eligible tag moves a head in the given direction. -/
def frontierDirFlag (M : HolzerMachine Bool k q) (n X : ℕ) (j : Fin k) (d : ℕ) : ℕ :=
  frontierSeen fun u : Fin (q*4^k) =>
    frontierTagValue M n X u * (if tabD M j u.val = d then 1 else 0)

private theorem frontierNextBit_one (M : HolzerMachine Bool k q) (n X : ℕ) (s : Fin q) :
    frontierNextBit M n X s = 1 ↔ ∃ u : Fin (q*4^k),
      0 < frontierTagValue M n X u ∧ tabS M u.val = s.val := by
  unfold frontierNextBit
  rw [frontierSeen_one]
  constructor
  · rintro ⟨u,hu⟩
    by_cases h : tabS M u.val = s.val
    · exact ⟨u,by simpa [h] using hu,h⟩
    · simp [h] at hu
  · rintro ⟨u,hu,hs⟩
    exact ⟨u,by simpa [hs] using hu⟩

private theorem frontierDirFlag_one (M : HolzerMachine Bool k q) (n X : ℕ)
    (j : Fin k) (d : ℕ) :
    frontierDirFlag M n X j d = 1 ↔ ∃ u : Fin (q*4^k),
      0 < frontierTagValue M n X u ∧ tabD M j u.val = d := by
  unfold frontierDirFlag
  rw [frontierSeen_one]
  constructor
  · rintro ⟨u,hu⟩
    by_cases h : tabD M j u.val = d
    · exact ⟨u,by simpa [h] using hu,h⟩
    · simp [h] at hu
  · rintro ⟨u,hu,hs⟩
    exact ⟨u,by simpa [hs] using hu⟩

/-- Choose the per-head displacement computed from possible tags. A
left displacement has priority; when no tag requests a move, stay. -/
def frontierDirection (M : HolzerMachine Bool k q) (n X : ℕ) (j : Fin k) : ℕ :=
  (1 - frontierDirFlag M n X j 0) * (1 + frontierDirFlag M n X j 2)

/-- One step of the packed syntactic frontier. The modular reduction
bounds all digits even when the supplied agreement condition fails. -/
def frontierStepCode (M : HolzerMachine Bool k q) (n X : ℕ) : ℕ :=
  packDigits 2 (frontierNextBit M n X) +
    2^q * packDigits (n+2) (fun j : Fin k =>
      (curN (2^q) n X j.val + frontierDirection M n X j - 1) % (n+2))

/-- Packed initial state mask and the initial head positions. -/
def frontierStartCode (M : HolzerMachine Bool k q) (n : ℕ) : ℕ :=
  packDigits 2 (fun s : Fin q => if s = M.start then 1 else 0) +
    2^q * packDigits (n+2) (fun _ : Fin k => 1)

private theorem frontierStepCode_lt (M : HolzerMachine Bool k q) (n X : ℕ) :
    frontierStepCode M n X < 2^q * (n+2)^k := by
  unfold frontierStepCode
  exact state_pack_lt _ _ _ (packDigits_lt _ (fun s => by
    have := frontierSeen_le (fun u : Fin (q*4^k) =>
      frontierTagValue M n X u * (if tabS M u.val = s.val then 1 else 0))
    exact Nat.lt_succ_of_le this)) (packDigits_lt _ (fun _ => Nat.mod_lt _ (by omega)))

private theorem frontierStartCode_lt (M : HolzerMachine Bool k q) (n : ℕ) :
    frontierStartCode M n < 2^q * (n+2)^k := by
  unfold frontierStartCode
  exact state_pack_lt _ _ _ (packDigits_lt _ (fun _ => by split <;> omega))
    (packDigits_lt _ (fun _ => by omega))

/-- Packed frontier at time t. -/
def frontierIterCode (M : HolzerMachine Bool k q) (n t : ℕ) : ℕ :=
  (frontierStepCode M n)^[t] (frontierStartCode M n)

/-- Iterates remain within the polynomial-size packing bound. -/
theorem frontierIterCode_lt (M : HolzerMachine Bool k q) (n t : ℕ) :
    frontierIterCode M n t < 2^q * (n+2)^k := by
  cases t with
  | zero => exact frontierStartCode_lt M n
  | succ t =>
    unfold frontierIterCode
    rw [Function.iterate_succ_apply']
    exact frontierStepCode_lt M _ _

private theorem packed_mask_digit (b : Fin q → ℕ) (p : Fin k → ℕ) (n : ℕ)
    (hb : ∀ s, b s < 2) (s : Fin q) :
    frontierMaskBit q (packDigits 2 b + 2^q * packDigits (n+2) p) s.val = b s := by
  unfold frontierMaskBit
  rw [state_pack_mod _ _ (packDigits_lt _ hb)]
  exact packDigits_digit (by omega) b hb s

private theorem packed_position_digit (b : Fin q → ℕ) (p : Fin k → ℕ) (n : ℕ)
    (hb : ∀ s, b s < 2) (hp : ∀ j, p j < n+2) (j : Fin k) :
    curN (2^q) n (packDigits 2 b + 2^q * packDigits (n+2) p) j.val = p j := by
  unfold curN
  rw [state_pack_div (by positivity) _ _ (packDigits_lt _ hb)]
  exact packDigits_digit (by omega) p hp j

/-- A numerical frontier represents exactly the reachable control
states and agrees with every syntactic coordinate tuple. -/
def FrontierInvariant (M : HolzerMachine Bool k q) (n t X : ℕ) : Prop :=
  (∀ s : Fin q, frontierMaskBit q X s.val = 1 ↔
    ∃ c : HolzerConfig k q n, SyntacticRun M n t c ∧ c.state = s) ∧
  ∀ c : HolzerConfig k q n, SyntacticRun M n t c → ∀ j,
    curN (2^q) n X j.val = HolzerPositions c j

private theorem frontierStart_invariant (M : HolzerMachine Bool k q) (n : ℕ) :
    FrontierInvariant M n 0 (frontierStartCode M n) := by
  classical
  have hb (s : Fin q) : (if s = M.start then 1 else 0) < 2 := by split <;> omega
  constructor
  · intro s
    unfold frontierStartCode
    rw [packed_mask_digit _ _ _ hb s]
    constructor
    · intro hs
      have he : s = M.start := by
        by_contra hn
        simp [hn] at hs
      exact ⟨HolzerInitial M.start,rfl,he.symm⟩
    · rintro ⟨c,hc,hs⟩
      change c = HolzerInitial M.start at hc
      subst c
      have he : M.start = s := hs
      simp [he]
  · intro c hc j
    change c = HolzerInitial M.start at hc
    subst c
    unfold frontierStartCode
    rw [packed_position_digit _ _ _ hb (fun _ => by omega) j]
    rfl

private theorem frontierTag_realized (M : HolzerMachine Bool k q) (n t X : ℕ)
    (hi : FrontierInvariant M n t X) (u : Fin (q*4^k))
    (hu : 0 < frontierTagValue M n X u) :
    ∃ c d : HolzerConfig k q n, SyntacticRun M n t c ∧
      SyntacticStep M n c d ∧ d.state.val = tabS M u.val ∧
      ∀ j, HolzerPositions d j = HolzerPositions c j + tabD M j u.val - 1 := by
  have h := (frontierTagValue_pos M n X u).mp hu
  let s : Fin q := ⟨u.val%q,Nat.mod_lt _ (fin_pos' M.start)⟩
  obtain ⟨c,hc,hs⟩ := (hi.1 s).mp h.1
  have hpos : (fun j : Fin k => curN (2^q) n X j.val) = HolzerPositions c :=
    funext (hi.2 c hc)
  have htag := h.2
  rw [hpos] at htag
  have he : u.val%q = c.state.val := (congrArg Fin.val hs).symm
  obtain ⟨d,hd,hs',hp⟩ := SyntacticTag_successor M n c u he htag
  exact ⟨c,d,hc,hd,hs',hp⟩

private theorem frontierTag_of_step (M : HolzerMachine Bool k q) (n t X : ℕ)
    (hi : FrontierInvariant M n t X) (c d : HolzerConfig k q n)
    (hc : SyntacticRun M n t c) (hd : SyntacticStep M n c d) :
    ∃ u : Fin (q*4^k), 0 < frontierTagValue M n X u ∧
      d.state.val = tabS M u.val ∧ ∀ j,
        HolzerPositions d j = curN (2^q) n X j.val + tabD M j u.val - 1 := by
  obtain ⟨u,hu,htag,hs,hp⟩ := hd
  have hpos : (fun j : Fin k => curN (2^q) n X j.val) = HolzerPositions c :=
    funext (hi.2 c hc)
  have hbit := (hi.1 c.state).mpr ⟨c,hc,rfl⟩
  refine ⟨u,(frontierTagValue_pos M n X u).mpr ⟨?_,?_⟩,hs,?_⟩
  · rwa [hu]
  · rwa [hpos]
  · intro j
    rw [hi.2 c hc j]
    exact hp j

private theorem frontierStep_invariant (M : HolzerMachine Bool k q)
    (ha : SyntacticAgreement M) (n t X : ℕ) (hi : FrontierInvariant M n t X) :
    FrontierInvariant M n (t+1) (frontierStepCode M n X) := by
  have hb (s : Fin q) : frontierNextBit M n X s < 2 :=
    Nat.lt_succ_of_le (frontierSeen_le _)
  constructor
  · intro s
    unfold frontierStepCode
    rw [packed_mask_digit _ _ _ hb s, frontierNextBit_one]
    constructor
    · rintro ⟨u,hu,hs⟩
      obtain ⟨c,d,hc,hd,hds,_⟩ := frontierTag_realized M n t X hi u hu
      exact ⟨d,⟨c,hc,hd⟩,Fin.ext (hds.trans hs)⟩
    · rintro ⟨d,⟨c,hc,hd⟩,hs⟩
      obtain ⟨u,hu,hds,_⟩ := frontierTag_of_step M n t X hi c d hc hd
      exact ⟨u,hu,hds.symm.trans (congrArg Fin.val hs)⟩
  · intro d hr j
    obtain ⟨c,hc,hd⟩ := hr
    have hcoord (v : Fin (q*4^k)) (hv : 0 < frontierTagValue M n X v) :
        HolzerPositions d j = curN (2^q) n X j.val + tabD M j v.val - 1 := by
      obtain ⟨c',d',hc',hd',_,hp⟩ := frontierTag_realized M n t X hi v hv
      have he := congrFun (ha n (t+1) d d' ⟨c,hc,hd⟩ ⟨c',hc',hd'⟩) j
      rw [he,hp j,← hi.2 c' hc' j]
    unfold frontierStepCode
    rw [packed_position_digit _ _ _ hb (fun _ => Nat.mod_lt _ (by omega)) j]
    have hL : frontierDirFlag M n X j 0 ≤ 1 := frontierSeen_le _
    have hR : frontierDirFlag M n X j 2 ≤ 1 := frontierSeen_le _
    have hp : HolzerPositions d j < n+2 := (d.pos j).isLt
    rw [frontierDirection]
    by_cases hl : frontierDirFlag M n X j 0 = 1
    · obtain ⟨v,hv,he⟩ := (frontierDirFlag_one M n X j 0).mp hl
      have hx := hcoord v hv
      rw [he] at hx
      rw [hl]
      simp only [Nat.sub_self, Nat.zero_mul]
      rw [← hx, Nat.mod_eq_of_lt hp]
    · have hl0 : frontierDirFlag M n X j 0 = 0 := by omega
      by_cases hrr : frontierDirFlag M n X j 2 = 1
      · obtain ⟨v,hv,he⟩ := (frontierDirFlag_one M n X j 2).mp hrr
        have hx := hcoord v hv
        rw [he] at hx
        rw [hl0,hrr]
        simp only [Nat.sub_zero, Nat.one_mul]
        rw [← hx, Nat.mod_eq_of_lt hp]
      · have hr0 : frontierDirFlag M n X j 2 = 0 := by omega
        obtain ⟨u,hu,_,hcdu⟩ := frontierTag_of_step M n t X hi c d hc hd
        have h0 : tabD M j u.val ≠ 0 := fun he => hl
          ((frontierDirFlag_one M n X j 0).mpr ⟨u,hu,he⟩)
        have h2 : tabD M j u.val ≠ 2 := fun he => hrr
          ((frontierDirFlag_one M n X j 2).mpr ⟨u,hu,he⟩)
        have hle : tabD M j u.val ≤ 2 := by
          unfold tabD
          split
          · omega
          · rename_i a _
            cases a.2 j <;> simp [dirCode]
        have h1 : tabD M j u.val = 1 := by omega
        have hx := hcdu j
        rw [h1] at hx
        rw [hl0,hr0]
        simp only [Nat.sub_zero,Nat.add_zero,Nat.one_mul]
        rw [← hx,Nat.mod_eq_of_lt hp]

/-- Under syntactic agreement the packed iteration tracks every
reachable control state and the common actual head positions. -/
theorem frontierIter_invariant (M : HolzerMachine Bool k q)
    (ha : SyntacticAgreement M) (n t : ℕ) :
    FrontierInvariant M n t (frontierIterCode M n t) := by
  induction t with
  | zero => exact frontierStart_invariant M n
  | succ t ih =>
    unfold frontierIterCode at ih ⊢
    rw [Function.iterate_succ_apply']
    exact frontierStep_invariant M ha _ _ _ ih

end

end Agafonov.Closing.Holzer3
