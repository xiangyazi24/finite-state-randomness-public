import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Range
import Agafonov.Algthermo.PushdownEntropy

/-! Stack residues and paid reads in the equality case of the half-barrier inequality.
Block indices start at zero. Owner zero denotes the initial stack, and positive owner
j denotes the residue left by block j-1. Stack positions are numbered from one at the bottom. -/

namespace Agafonov.Algthermo.Storage
open Filter
open scoped BigOperators Classical
noncomputable section

def snapshotClock (G : PushdownGambler) (w : Word) (r : ℕ) : ℕ :=
  (G.toPushdown.control.time G.timing w r).getD 0

def stackAt (G : PushdownGambler) (w : Word) (t : ℕ) : List (Fin G.symbols) :=
  match G.toPushdown.control.trace w t with
  | none => []
  | some (c,_) => (c.top :: c.tail).reverse

def cursorAt (G : PushdownGambler) (w : Word) (t : ℕ) : ℕ :=
  ((G.toPushdown.control.trace w t).map Prod.snd).getD 0

def blockTimes (G : PushdownGambler) (w : Word) (k i : ℕ) : List ℕ :=
  let s := snapshotClock G w (i*k)
  let e := snapshotClock G w ((i+1)*k)
  List.range' s (e+1-s)

def minHeight (G : PushdownGambler) (w : Word) (k i : ℕ) : ℕ :=
  ((blockTimes G w k i).map (fun t => (stackAt G w t).length)).foldl min
    (stackAt G w (snapshotClock G w (i*k))).length

def consumedSegment (G : PushdownGambler) (w : Word) (k i : ℕ) : List (Fin G.symbols) :=
  (stackAt G w (snapshotClock G w (i*k))).drop (minHeight G w k i - 1)

/-- The last residue to write a surviving cell at bottom-based position p. -/
def owner (G : PushdownGambler) (w : Word) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, p => if p < minHeight G w k i then owner G w k i p else i+1

def slicePositions (G : PushdownGambler) (w : Word) (k i j : ℕ) : List ℕ :=
  let m := minHeight G w k i
  let h := (stackAt G w (snapshotClock G w (i*k))).length
  (List.range' m (h+1-m)).filter (fun p => decide (owner G w k i p = j))

/-- The last time of a block at which the stack height is at most p. -/
def lastVisit (G : PushdownGambler) (w : Word) (k i p : ℕ) : ℕ :=
  ((blockTimes G w k i).filter (fun t => decide ((stackAt G w t).length ≤ p))).getLast?.getD 0

def readCost (G : PushdownGambler) (w : Word) (r : ℕ) : ℝ :=
  match G.toPushdown.control.snapshot G.timing w r, w[r]? with
  | some c, some b => logBits (1 / ((G.bet c.state c.top).weight b : ℝ))
  | _, _ => 0

/-- The cost from positive owner j+1 omits the first read in its interval.
The initial stack contributes no cost. -/
def sliceCost (G : PushdownGambler) (w : Word) (k i j : ℕ) : ℝ :=
  let ps := slicePositions G w k i (j+1)
  match ps.head?, ps.getLast? with
  | some a, some b =>
    let t₁ := lastVisit G w k j a
    let t₂ := min (lastVisit G w k j b + 1) (snapshotClock G w ((j+1)*k))
    let lo := cursorAt G w t₁ + 1
    let hi := cursorAt G w t₂
    ∑ r ∈ Finset.Ico lo hi, readCost G w r
  | _, _ => 0

def pushCost (G : PushdownGambler) (w : Word) (k N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, sliceCost G w k i j

/-- Entropy of a uniformly sampled entry of a finite list, grouped by equality
of values. Summing over the sample indices incorporates each atom's multiplicity. -/
def segmentEntropy (G : PushdownGambler) (w : Word) (k N : ℕ) : ℝ :=
  let segments := (List.range N).map (consumedSegment G w k)
  (∑ i ∈ Finset.range N, logBits ((N : ℝ) / segments.count (consumedSegment G w k i))) / N

namespace Control

variable {C : Type} (M : Control C) (w : Word)

/-- A failed transition leaves the trace undefined at the following step. -/
theorem trace_none_succ {t : ℕ} (h : M.trace w t = none) :
    M.trace w (t + 1) = none := by
  simp [Control.trace, h]

/-- A failed transition precludes all later snapshots of this run. -/
theorem trace_none_add {t n : ℕ} (h : M.trace w t = none) :
    M.trace w (t + n) = none := by
  induction n with
  | zero => exact h
  | succ n ih => exact trace_none_succ M w ih

end Control

def linearTimeStatement : Prop :=
  ∀ G : PushdownGambler, ∃ c : ℕ, ∀ w : Word, G.toPushdown.control.Defined G.timing w →
    snapshotClock G w w.length ≤ c * (w.length+1)

def sliceCountStatement : Prop :=
  ∀ (G : PushdownGambler) (k N : ℕ) (w : Word), 1 ≤ k → 1 ≤ N → w.length = N*k →
    G.toPushdown.control.Defined G.timing w →
    (∑ i ∈ Finset.range N, ((List.range (i+1)).filter fun j =>
      !(slicePositions G w k i j).isEmpty).length) ≤ 2*N ∧
    ∀ i i' j p : ℕ, i < i' → i' < N → p ∈ slicePositions G w k i j →
      p ∉ slicePositions G w k i' j

def equalityCostStatement : Prop :=
  ∀ (τ : Timing) (x : Tape) (d ε : ℝ), fsDim false x = d →
    pdDim τ false false x = d/2 → 0 < d → 0 < ε → ε < d/4 →
    ∃ (G : PushdownGambler) (k₀ : ℕ), G.InClass τ false ∧ 2 ≤ k₀ ∧
      ∀ k ≥ k₀, ∃ᶠ N : ℕ in atTop,
        let w := prefixList x (N*k)
        0 < G.wordMass w ∧ logBits (1/G.wordMass w) ≤ (d/2+ε)*N*k ∧
        logBits (1/G.wordMass w) - pushCost G w k N ≤ 4*ε*N*k ∧
        (d/2-2*ε)*k ≤ segmentEntropy G w k N

/-- The control started from a single stack cell. -/
def localControl (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) :
    Control M.Config :=
  { M.control with initial := ⟨q,a,[]⟩ }

/-- A local silent run has reached a stable state or is about to pop its base cell. -/
def localTerminalAt (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols)
    (t : ℕ) : Prop :=
  ∃ c, (localControl M q a).trace [] t = some (c,0) ∧
    (M.control.silent c = false ∨ M.control.advance c none = none)

/-- A local terminal configuration has no successor on the empty input. -/
theorem localTerminal_trace_none_succ
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) {t : ℕ}
    (h : localTerminalAt M q a t) :
    (localControl M q a).trace [] (t+1) = none := by
  rcases h with ⟨c,htrace,hstop⟩
  rw [Control.trace, htrace]
  rcases hstop with hstable | hpop
  · simp [localControl, hstable]
  · cases hs : M.control.silent c <;> simp [localControl, hs, hpop]

/-- The first local terminal time, with zero as the value for a nonterminating pair. -/
def localTerminalTime (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) : ℕ :=
  if h : ∃ t, localTerminalAt M q a t then Nat.find h else 0

/-- A terminating one-cell computation is terminal at its selected time. -/
theorem localTerminalTime_spec
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols)
    (h : ∃ t, localTerminalAt M q a t) :
    localTerminalAt M q a (localTerminalTime M q a) := by
  unfold localTerminalTime
  rw [dif_pos h]
  exact Nat.find_spec h

/-- The selected terminal time is no later than any terminal time. -/
theorem localTerminalTime_le
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) {t : ℕ}
    (h : localTerminalAt M q a t) :
    localTerminalTime M q a ≤ t := by
  have hex : ∃ s, localTerminalAt M q a s := ⟨t,h⟩
  unfold localTerminalTime
  rw [dif_pos hex]
  exact Nat.find_min' hex h

/-- The first terminal time is unique: trace persistence rules out a later
defined local configuration after an earlier terminal one. -/
theorem localTerminalTime_eq
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) {t : ℕ}
    (h : localTerminalAt M q a t) :
    localTerminalTime M q a = t := by
  apply Nat.le_antisymm
  · exact localTerminalTime_le M q a h
  · by_cases hle : t ≤ localTerminalTime M q a
    · exact hle
    · have hlt : localTerminalTime M q a < t := by omega
      have hex : ∃ s, localTerminalAt M q a s := ⟨t,h⟩
      have hspec := localTerminalTime_spec M q a hex
      have hnone := localTerminal_trace_none_succ M q a hspec
      obtain ⟨d, hd⟩ :=
        Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hfail : (localControl M q a).trace [] t = none := by
        rw [hd]
        exact Control.trace_none_add (localControl M q a) [] (n := d) hnone
      rcases h with ⟨c,htrace,_⟩
      rw [hfail] at htrace
      cases htrace

/-- A machine-wide bound on all terminating one-cell silent runs. -/
def localTimeBound (M : Pushdown) : ℕ :=
  (Finset.univ : Finset (Fin M.states × Fin M.symbols)).sup
    (fun p => localTerminalTime M p.1 p.2)

/-- The finite supremum bounds each selected one-cell terminal time. -/
theorem localTerminalTime_le_bound
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) :
    localTerminalTime M q a ≤ localTimeBound M := by
  unfold localTimeBound
  exact Finset.le_sup
    (f := fun p : Fin M.states × Fin M.symbols => localTerminalTime M p.1 p.2)
    (Finset.mem_univ (q,a))

/-- Every terminal one-cell computation ends within the machine-wide time bound. -/
theorem localTerminalAt_time_le_bound
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) {t : ℕ}
    (h : localTerminalAt M q a t) :
    t ≤ localTimeBound M := by
  rw [← localTerminalTime_eq M q a h]
  exact localTerminalTime_le_bound M q a

/-- Replacement length for a transition, with zero for an absent transition. -/
def replacementLength (M : Pushdown) (q : Fin M.states)
    (a : Fin M.symbols) (e : Option Bit) : ℕ :=
  (((M.table q a e).map Prod.snd).getD []).length

/-- A machine-wide bound on the number of cells written by one transition. -/
def replacementBound (M : Pushdown) : ℕ :=
  (Finset.univ :
    Finset ((Fin M.states × Fin M.symbols) × Option Bit)).sup
      (fun x => replacementLength M x.1.1 x.1.2 x.2)

/-- Every transition replacement satisfies the uniform length bound. -/
theorem replacementLength_le_bound
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols) (e : Option Bit) :
    replacementLength M q a e ≤ replacementBound M := by
  unfold replacementBound
  exact Finset.le_sup
    (f := fun x : (Fin M.states × Fin M.symbols) × Option Bit =>
      replacementLength M x.1.1 x.1.2 x.2)
    (Finset.mem_univ ((q,a),e))

/-- A successful pushdown transition increases height by at most the uniform
replacement length bound. -/
theorem advance_height_le (M : Pushdown) (c c' : M.Config) (e : Option Bit)
    (h : M.control.advance c e = some c') :
    c'.tail.length + 1 ≤ c.tail.length + 1 + replacementBound M := by
  cases htable : M.table c.state c.top e with
  | none => simp [Pushdown.control, htable] at h
  | some output =>
      rcases output with ⟨q, replacement⟩
      have hreplacement : replacement.length ≤ replacementBound M := by
        simpa [replacementLength, htable] using
          replacementLength_le_bound M c.state c.top e
      cases hstack : replacement ++ c.tail with
      | nil => simp [Pushdown.control, htable, hstack] at h
      | cons a tail =>
          have hc : (⟨q, a, tail⟩ : M.Config) = c' := by
            simpa [Pushdown.control, htable, hstack] using h
          subst c'
          change tail.length + 1 ≤ c.tail.length + 1 + replacementBound M
          have hlength := congrArg List.length hstack
          simp only [List.length_append, List.length_cons] at hlength
          omega

/-- Every defined one-cell silent trace has height at most its initial height
plus the elapsed time times the transition replacement bound. -/
theorem localControl_trace_height_le
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols)
    {t : ℕ} {c : M.Config} {r : ℕ}
    (h : (localControl M q a).trace [] t = some (c, r)) :
    c.tail.length + 1 ≤ 1 + t * replacementBound M := by
  induction t generalizing c r with
  | zero =>
      have hc : (⟨q, a, []⟩ : M.Config) = c := by
        have hp : ((⟨q, a, []⟩ : M.Config), 0) = (c, r) := by
          simpa [Control.trace, localControl] using h
        exact congrArg Prod.fst hp
      subst c
      simp
  | succ t ih =>
      cases htrace : (localControl M q a).trace [] t with
      | none => simp [Control.trace, htrace] at h
      | some previous =>
          rcases previous with ⟨d, s⟩
          rw [Control.trace, htrace] at h
          cases hsilent : M.control.silent d with
          | false => simp [localControl, hsilent] at h
          | true =>
              cases hadvance : M.control.advance d none with
              | none =>
                  simp [localControl, hsilent, hadvance] at h
              | some d' =>
                  have hp : (d', s) = (c, r) := by
                    simpa [localControl, hsilent, hadvance] using h
                  have hc : d' = c := congrArg Prod.fst hp
                  subst d'
                  calc
                    c.tail.length + 1 ≤ d.tail.length + 1 + replacementBound M :=
                      advance_height_le M d c none hadvance
                    _ ≤ (1 + t * replacementBound M) + replacementBound M :=
                      Nat.add_le_add_right (ih htrace) _
                    _ = 1 + (t + 1) * replacementBound M := by
                      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- Uniform terminal height for one-cell silent computations. -/
def localHeightBound (M : Pushdown) : ℕ :=
  1 + localTimeBound M * replacementBound M

/-- Every terminal configuration of a one-cell silent computation satisfies
the uniform terminal height bound, including stable and local-pop terminals. -/
theorem localTerminal_height_le_bound
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols)
    {t : ℕ} {c : M.Config}
    (htrace : (localControl M q a).trace [] t = some (c, 0))
    (hterminal : M.control.silent c = false ∨ M.control.advance c none = none) :
    c.tail.length + 1 ≤ localHeightBound M := by
  have ht := localTerminalAt_time_le_bound M q a ⟨c, htrace, hterminal⟩
  calc
    c.tail.length + 1 ≤ 1 + t * replacementBound M :=
      localControl_trace_height_le M q a htrace
    _ ≤ 1 + localTimeBound M * replacementBound M :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (replacementBound M) ht) 1
    _ = localHeightBound M := rfl

/-- The amortized snapshot estimate implies the advertised linear-time statement.
The coefficient is obtained by replacing each occurrence of n by n+1. -/
theorem linearTime_of_snapshotClock_bound
    (h : ∀ G : PushdownGambler, ∃ T L H : ℕ, ∀ w : Word,
      G.toPushdown.control.Defined G.timing w →
        snapshotClock G w w.length ≤ w.length + (T+1) *
          (G.start.tail.length + 1 + w.length*L + (w.length+1)*(H+1))) :
    linearTimeStatement := by
  intro G
  rcases h G with ⟨T,L,H,hbound⟩
  refine ⟨1+(T+1)*(G.start.tail.length+1+L+(H+1)), ?_⟩
  intro w hDefined
  let n := w.length
  have hn : n ≤ n+1 := Nat.le_succ n
  have hstart :
      G.start.tail.length+1 ≤ (n+1)*(G.start.tail.length+1) := by
    simp
  have hread : n*L ≤ (n+1)*L := Nat.mul_le_mul_right L hn
  have hsum :
      G.start.tail.length+1+n*L+(n+1)*(H+1) ≤
        (n+1)*(G.start.tail.length+1)+(n+1)*L+(n+1)*(H+1) :=
    Nat.add_le_add (Nat.add_le_add hstart hread) le_rfl
  calc
    snapshotClock G w w.length ≤
        n+(T+1)*(G.start.tail.length+1+n*L+(n+1)*(H+1)) := by
      simpa [n] using hbound w hDefined
    _ ≤ (n+1)+(T+1)*
        ((n+1)*(G.start.tail.length+1)+(n+1)*L+(n+1)*(H+1)) :=
      Nat.add_le_add hn (Nat.mul_le_mul_left (T+1) hsum)
    _ = (1+(T+1)*(G.start.tail.length+1+L+(H+1)))*(n+1) := by
      ring

/-! A cut can touch at most one owner that survives below it. Every other
owner it touches can be charged only once, because that owner disappears. -/

private def cutOwner (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, p => if p < m i then cutOwner m i p else i+1

private theorem cutOwner_le (m : ℕ → ℕ) (i p : ℕ) : cutOwner m i p ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cutOwner]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_refl _

private theorem cutOwner_mono (m : ℕ → ℕ) (i : ℕ) : Monotone (cutOwner m i) := by
  induction i with
  | zero => intro p q h; exact Nat.le_refl _
  | succ i ih =>
    intro p q hpq
    simp only [cutOwner]
    split <;> split
    · exact ih hpq
    · exact Nat.le_succ_of_le (cutOwner_le m i p)
    · omega
    · exact Nat.le_refl _

private theorem cutOwner_absent (m : ℕ → ℕ) {i j : ℕ} (hj : j ≤ i)
    (absent : ∀ p, p < m i → cutOwner m i p ≠ j) :
    ∀ d p, cutOwner m (i+1+d) p ≠ j := by
  intro d
  induction d with
  | zero =>
    intro p
    rw [show i+1+0=i+1 by rfl,cutOwner]
    split
    · exact absent p ‹p<m i›
    · omega
  | succ d ih =>
    intro p
    rw [Nat.add_succ,cutOwner]
    split
    · exact ih p
    · omega

private theorem cutOwners_sum (m : ℕ → ℕ) (hit : ℕ → ℕ → Prop)
    (H : ∀ i j, hit i j → ∃ p ≥ m i, cutOwner m i p=j)
    (N : ℕ) : (∑ i ∈ Finset.range N, (∑ j ∈ Finset.range (i+1),
      if hit i j then 1 else 0 : ℕ)) ≤ 2*N := by
  classical
  let dead (i j : ℕ) : ℕ := if hit i j ∧ (∀ p, p<m i → cutOwner m i p≠j) then 1 else 0
  have hrow (i : ℕ) (hi : i ∈ Finset.range N) :
      (∑ j ∈ Finset.range (i+1), if hit i j then 1 else 0 : ℕ) ≤
        (∑ j ∈ Finset.range N, dead i j)+1 := by
    let touch (j : ℕ) : ℕ := if j=cutOwner m i (m i) then 1 else 0
    have hpoint (j : ℕ) (_ : j ∈ Finset.range (i+1)) :
        (if hit i j then 1 else 0 : ℕ) ≤ dead i j+touch j := by
      by_cases h : hit i j
      · by_cases a : ∀ p, p<m i → cutOwner m i p≠j
        · have D : dead i j=1 := if_pos ⟨h,a⟩
          rw [if_pos h,D]
          exact Nat.le_add_right 1 _
        · have eq : j=cutOwner m i (m i) := by
            obtain ⟨p, hp⟩ := H i j h
            apply Nat.le_antisymm
            · by_cases hh : j≤cutOwner m i (m i)
              · exact hh
              · exact False.elim (a fun q hq ne => hh (ne ▸ cutOwner_mono m i hq.le))
            · exact hp.2 ▸ cutOwner_mono m i hp.1
          have T : touch j=1 := if_pos eq
          rw [if_pos h,T]
          exact Nat.le_add_left 1 _
      · simp [h]
    calc
      _ ≤ ∑ j ∈ Finset.range (i+1), (dead i j+touch j) := Finset.sum_le_sum hpoint
      _ = (∑ j ∈ Finset.range (i+1), dead i j)+(∑ j ∈ Finset.range (i+1), touch j) := Finset.sum_add_distrib
      _ ≤ _ := by
        have ht : (∑ j ∈ Finset.range (i+1), touch j)=1 := by
          rw [Finset.sum_eq_single (cutOwner m i (m i))]
          · exact if_pos rfl
          · intro a _ ne; exact if_neg ne
          · intro no; exact False.elim (no (Finset.mem_range.mpr (Nat.lt_succ_of_le (cutOwner_le m i (m i)))))
        rw [ht]
        exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))) _
  have hcol (j : ℕ) : (∑ i ∈ Finset.range N, dead i j) ≤ 1 := by
    apply Finset.sum_le_one_iff.mpr
    intro i x _ _ hi hx
    have hitDead {u} (hu : dead u j≠0) :
        hit u j ∧ ∀ p, p<m u → cutOwner m u p≠j := by
      by_cases a : hit u j ∧ (∀ p, p<m u → cutOwner m u p≠j)
      · exact a
      · exact False.elim (hu (by simp [dead,a]))
    have a := hitDead hi
    have e := hitDead hx
    refine ⟨?_, if_pos a⟩
    by_cases ne : i=x
    · exact ne
    · obtain ⟨p, _, P⟩ := H i j a.1
      obtain ⟨q, _, Q⟩ := H x j e.1
      have ji : j ≤ i := P ▸ cutOwner_le m i p
      have jx : j ≤ x := Q ▸ cutOwner_le m x q
      rcases lt_or_gt_of_ne ne with lt | gt
      · have bad := cutOwner_absent m ji a.2 (x-(i+1)) q
        rw [show i+1+(x-(i+1))=x by omega] at bad
        exact False.elim (bad Q)
      · have bad := cutOwner_absent m jx e.2 (i-(x+1)) p
        rw [show x+1+(i-(x+1))=i by omega] at bad
        exact False.elim (bad P)
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((∑ j ∈ Finset.range N, dead i j)+1) := Finset.sum_le_sum hrow
    _ = (∑ j ∈ Finset.range N, (∑ i ∈ Finset.range N, dead i j))+N := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp
    _ ≤ (∑ j ∈ Finset.range N, 1)+N := Nat.add_le_add_right (Finset.sum_le_sum (fun j _ => hcol j)) _
    _ = _ := by simp; omega
private theorem filtered_range_count (f : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter f).length = ∑ j ∈ Finset.range n, if f j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,Finset.sum_range_succ]
    cases H : f n <;> simp [H]

private theorem owner_eq_cutOwner (G : PushdownGambler) (w : Word) (k i p : ℕ) :
    owner G w k i p = cutOwner (minHeight G w k) i p := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [owner, cutOwner, ih]

/-- Nonempty owner slices have at most one surviving owner per cut, and all
remaining slices can be charged once each to disappearing owners. -/
theorem slice_count_bound (G : PushdownGambler) (w : Word) (k N : ℕ) :
    (∑ i ∈ Finset.range N, ((List.range (i+1)).filter fun j =>
      !(slicePositions G w k i j).isEmpty).length) ≤ 2*N := by
  classical
  simp only [filtered_range_count]
  let hit (i j : ℕ) := (!(slicePositions G w k i j).isEmpty) = true
  have witness (i j : ℕ) (h : hit i j) : ∃ p ≥ minHeight G w k i,
      cutOwner (minHeight G w k) i p=j := by
    cases E : slicePositions G w k i j with
    | nil => simp [hit,E] at h
    | cons p ps =>
      have mem : p ∈ slicePositions G w k i j := by simp [E]
      have M := List.mem_filter.mp mem
      obtain ⟨s, _, T⟩ := List.mem_range'.mp M.1
      exact ⟨p, by omega, (owner_eq_cutOwner G w k i p).symm.trans (of_decide_eq_true M.2)⟩
  refine le_trans (le_of_eq ?_) (cutOwners_sum (minHeight G w k) hit witness N)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : hit i j
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

private theorem owner_le_block (G : PushdownGambler) (w : Word) (k i p : ℕ) :
    owner G w k i p ≤ i := by
  induction i with
  | zero => simp [owner]
  | succ i ih =>
      rw [owner]
      split
      · exact ih.trans (Nat.le_succ i)
      · exact le_rfl

private theorem owner_ne_prior (G : PushdownGambler) (w : Word) (k i j p : ℕ)
    (hj : j ≤ i) (hp : minHeight G w k i ≤ p) (s : ℕ) :
    j < owner G w k (i + 1 + s) p := by
  induction s with
  | zero =>
      rw [Nat.add_zero, owner, if_neg (Nat.not_lt.mpr hp)]
      exact Nat.lt_succ_of_le hj
  | succ s ih =>
      rw [Nat.add_succ, owner]
      split
      · exact ih
      · exact lt_of_le_of_lt hj (by omega)

/-- Once a position belongs to a slice, the block assigns it a strictly
later owner. The former owner can never reappear at that position. -/
theorem slice_positions_disjoint (G : PushdownGambler) (w : Word) (k i i' j p : ℕ)
    (hlt : i < i') (hit : p ∈ slicePositions G w k i j) :
    p ∉ slicePositions G w k i' j := by
  intro hhit
  have H := (List.mem_filter.mp hit)
  have H' := (List.mem_filter.mp hhit)
  have hj : owner G w k i p = j := of_decide_eq_true H.2
  have hj' : owner G w k i' p = j := of_decide_eq_true H'.2
  have jm : j ≤ i := hj ▸ owner_le_block G w k i p
  have hp : minHeight G w k i ≤ p := by
    obtain ⟨s, _, E⟩ := List.mem_range'.mp H.1
    omega
  obtain ⟨s, E⟩ : ∃ s, i' = i + 1 + s := ⟨i' - (i + 1), by omega⟩
  rw [E] at hj'
  exact (Nat.ne_of_lt (owner_ne_prior G w k i j p jm hp s)) hj'.symm

/-- The number of nonempty slices is at most twice the block count;
later slices of the same owner use disjoint positions. -/
theorem sliceCount : sliceCountStatement := by
  intro G k N w _ _ _ _
  exact ⟨slice_count_bound G w k N, fun i i' j p h _ hp =>
    slice_positions_disjoint G w k i i' j p h hp⟩

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.Control.trace_none_succ

#print axioms Agafonov.Algthermo.Storage.Control.trace_none_add

#print axioms Agafonov.Algthermo.Storage.slice_count_bound
#print axioms Agafonov.Algthermo.Storage.slice_positions_disjoint
#print axioms Agafonov.Algthermo.Storage.sliceCount

#print axioms Agafonov.Algthermo.Storage.localTerminal_trace_none_succ
#print axioms Agafonov.Algthermo.Storage.localTerminalTime_spec
#print axioms Agafonov.Algthermo.Storage.localTerminalTime_le
#print axioms Agafonov.Algthermo.Storage.localTerminalTime_eq
#print axioms Agafonov.Algthermo.Storage.localTerminalTime_le_bound
#print axioms Agafonov.Algthermo.Storage.localTerminalAt_time_le_bound
#print axioms Agafonov.Algthermo.Storage.replacementLength_le_bound
#print axioms Agafonov.Algthermo.Storage.linearTime_of_snapshotClock_bound

#print axioms Agafonov.Algthermo.Storage.advance_height_le
#print axioms Agafonov.Algthermo.Storage.localControl_trace_height_le
#print axioms Agafonov.Algthermo.Storage.localTerminal_height_le_bound
