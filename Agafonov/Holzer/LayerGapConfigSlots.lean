import Agafonov.Holzer.LayerGapEncoding
import Agafonov.Holzer.HeadRadix
import Agafonov.Holzer.IndexedProjection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Numerical configuration slots and literal micro-edges

Holzer (2002), Lemma 7. A read phase changes just one buffered bit.
A fixed finite comb-shaped binary choice tree selects a source action.
A successful selection is held until the commit phase; a blocked final
configuration enters an absorbing accepting slot. Invalid choices have
no outgoing commit edge. The first layer is a separate initialization
layer, so its row zero can use the same numerical name as the accepting
slot without introducing an accepting path that bypasses initialization.
-/

namespace Agafonov.Holzer

noncomputable section

/-- Little-endian radix enumeration with explicit division/remainder
inverse (Holzer, Lemma 7). -/
def layerGapDigitsEquiv (b d : ℕ) (hb : 0 < b) :
    (Fin d → Fin b) ≃ Fin (b^d) where
  toFun v := ⟨headRadixValue b v, headRadixValue_bound hb v⟩
  invFun x i := ⟨(x.val / b^i.val) % b, Nat.mod_lt _ hb⟩
  left_inv v := by
    funext i
    exact Fin.ext (headRadixValue_digit hb v i)
  right_inv x := by
    obtain ⟨v,hv⟩ := headRadixValue_exists hb d x.val x.isLt
    apply Fin.ext
    change headRadixValue b (fun i : Fin d =>
      (⟨(x.val / b^i.val) % b, Nat.mod_lt _ hb⟩ : Fin b)) = x.val
    have he : (fun i : Fin d =>
        (⟨(x.val / b^i.val) % b, Nat.mod_lt _ hb⟩ : Fin b)) = v := by
      funext i
      apply Fin.ext
      change (x.val / b^i.val) % b = (v i).val
      rw [← hv]
      exact headRadixValue_digit hb v i
    rw [he,hv]

/-- Number of source configurations at length n (Holzer, Lemma 7). -/
def layerGapConfigCount (k q n : ℕ) : ℕ := q * (n+2)^k

/-- State followed by the little-endian position digits, with no
arbitrary length-dependent finite-type enumeration. -/
def layerGapConfigEquiv (k q n : ℕ) :
    HolzerConfig k q n ≃ Fin (layerGapConfigCount k q n) :=
  let e : HolzerConfig k q n ≃ Fin q × (Fin k → Fin (n+2)) :=
    { toFun := fun c => (c.state,c.pos)
      invFun := fun p => ⟨p.1,p.2⟩
      left_inv := fun c => by cases c; rfl
      right_inv := fun p => by cases p; rfl }
  e.trans ((Equiv.prodCongr (Equiv.refl _)
    (layerGapDigitsEquiv (n+2) k (by omega))).trans finProdFinEquiv)

/-- Closed numerical encoding of a configuration (Holzer, Lemma 7). -/
theorem layerGapConfigEquiv_val {k q n : ℕ} (c : HolzerConfig k q n) :
    (layerGapConfigEquiv k q n c).val =
      headRadixValue (n+2) c.pos + (n+2)^k*c.state.val := rfl

/-- The state digit is the quotient by the position capacity. -/
theorem layerGapConfigEquiv_state {k q n : ℕ}
    (j : Fin (layerGapConfigCount k q n)) :
    ((layerGapConfigEquiv k q n).symm j).state.val =
      j.val / (n+2)^k := rfl

/-- Position digits are division/remainder of the low part. -/
theorem layerGapConfigEquiv_pos {k q n : ℕ}
    (j : Fin (layerGapConfigCount k q n)) (i : Fin k) :
    (((layerGapConfigEquiv k q n).symm j).pos i).val =
      ((j.val % (n+2)^k) / (n+2)^i.val) % (n+2) := rfl

private def layerGapDirEquiv : HolzerDir ≃ Fin 3 where
  toFun
    | .left => 0
    | .stay => 1
    | .right => 2
  invFun i := if i.val = 0 then .left else if i.val = 1 then .stay else .right
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Enumerate all actions by a state digit and ternary motion digits;
the action count is constant in the input length. -/
def layerGapActionEquiv (k q : ℕ) :
    HolzerAction k q ≃ Fin (q*3^k) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.piCongrRight
    (fun _ : Fin k => layerGapDirEquiv)).trans
    (layerGapDigitsEquiv 3 k (by decide)))).trans finProdFinEquiv

def layerGapAllActions (k q : ℕ) : List (HolzerAction k q) :=
  List.ofFn (layerGapActionEquiv k q).symm

/-- Every source action appears in the finite choice tree. -/
theorem layerGapAllActions_mem {k q : ℕ} (a : HolzerAction k q) :
    a ∈ layerGapAllActions k q := by
  exact List.mem_ofFn.mpr ⟨layerGapActionEquiv k q a,
    (layerGapActionEquiv k q).symm_apply_apply a⟩

/-- The buffer stores only ordinary bits; markers are reconstructed
from the actual bounded positions. Mode zero is pending, mode one
has already selected its successor. -/
abbrev LayerGapConfigSlot (k q n : ℕ) :=
  Fin 1 ⊕ (HolzerConfig k q n × (Fin k → Fin 2) × Fin 2)

def layerGapConfigWidth (k q n : ℕ) : ℕ :=
  1 + layerGapConfigCount k q n * (2^k*2)

def layerGapSlotEquiv (k q n : ℕ) :
    LayerGapConfigSlot k q n ≃ Fin (layerGapConfigWidth k q n) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr
    (layerGapConfigEquiv k q n)
    ((Equiv.prodCongr (layerGapDigitsEquiv 2 k (by decide))
      (Equiv.refl _)).trans finProdFinEquiv)).trans finProdFinEquiv)).trans
    finSumFinEquiv

def layerGapAcceptSlot {k q n : ℕ} : LayerGapConfigSlot k q n := .inl 0

def layerGapPending {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) : LayerGapConfigSlot k q n :=
  .inr (c,v,0)

def layerGapLive {k q n : ℕ} (c : HolzerConfig k q n) :
    LayerGapConfigSlot k q n :=
  layerGapPending c (fun _ => 0)

def layerGapSelected {k q n : ℕ} (c : HolzerConfig k q n) :
    LayerGapConfigSlot k q n :=
  .inr (c,fun _ => 0,1)

def layerGapZeroIndex (k q n : ℕ) : Fin (layerGapConfigWidth k q n) :=
  ⟨0,by unfold layerGapConfigWidth; omega⟩

/-- Row zero is reserved for the initial relay in layer zero
and is the sticky accepting row in subsequent layers. -/
theorem layerGapSlot_zero (k q n : ℕ) :
    (layerGapSlotEquiv k q n).symm (layerGapZeroIndex k q n) =
      layerGapAcceptSlot := by
  apply (layerGapSlotEquiv k q n).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- Ordinary cells have zero-based input coordinates; markers
have no input coordinate, including at the empty word. -/
def layerGapPositionQuery {n : ℕ} (p : Fin (n+2)) : Option (Fin n) :=
  if h : 0 < p.val ∧ p.val < n+1 then
    some ⟨p.val-1,by omega⟩
  else none

def layerGapReadBit {k q n : ℕ} (x : Fin n → Bool)
    (c : HolzerConfig k q n) (i : Fin k) : Bool :=
  ((layerGapPositionQuery (c.pos i)).map x).getD false

def layerGapReadDigit {k q n : ℕ} (x : Fin n → Bool)
    (c : HolzerConfig k q n) (i : Fin k) : Fin 2 :=
  if layerGapReadBit x c i then 1 else 0

def layerGapBufferedView {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) : HolzerView Bool k :=
  fun i =>
    if (c.pos i).val = 0 then .left
    else if (c.pos i).val = n+1 then .right
    else .letter (decide ((v i).val = 1))

/-- A completely sampled buffer is the frozen machine observation. -/
theorem layerGapBufferedView_observe {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) :
    layerGapBufferedView c (layerGapReadDigit (HolzerBPInput w) c) =
      HolzerObserve w c := by
  funext i
  have hp := (c.pos i).isLt
  by_cases hl : (c.pos i).val = 0
  · simp [layerGapBufferedView,HolzerObserve,HolzerRead,hl]
  by_cases hr : (c.pos i).val = w.length+1
  · simp [layerGapBufferedView,HolzerObserve,HolzerRead,hr]
  have hi : 0 < (c.pos i).val ∧ (c.pos i).val < w.length+1 := by omega
  simp only [layerGapBufferedView,HolzerObserve,HolzerRead,hl,hr,
    if_false,layerGapReadDigit,layerGapReadBit,layerGapPositionQuery,
    dif_pos hi,Option.map_some,Option.getD_some,HolzerBPInput]
  split <;> simp_all

/-- Total coordinate update. The exceptional right fallback is never
used by an enabled action; the analogous left boundary is also disabled.
Thus the following signed-step theorem is not a clipping semantics. -/
def layerGapMovePosition {n : ℕ} (p : Fin (n+2)) :
    HolzerDir → Fin (n+2)
  | .left => ⟨p.val-1,by have h := p.isLt; omega⟩
  | .stay => p
  | .right => if h : p.val+1 < n+2 then ⟨p.val+1,h⟩ else p

def layerGapMoveConfig {k q n : ℕ} (c : HolzerConfig k q n)
    (a : HolzerAction k q) : HolzerConfig k q n :=
  ⟨a.1,fun i => layerGapMovePosition (c.pos i) (a.2 i)⟩

/-- Legality of even a fabricated buffer implies signed movement,
because its marker positions are not fabricated. -/
theorem layerGapMoveConfig_signed {k q n : ℕ}
    (M : HolzerMachine Bool k q) (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (a : HolzerAction k q)
    (ha : HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a)
    (i : Fin k) :
    Int.ofNat ((layerGapMoveConfig c a).pos i).val =
      Int.ofNat (c.pos i).val + HolzerOffset (a.2 i) := by
  have hp := (c.pos i).isLt
  cases hd : a.2 i with
  | left =>
      have hn : (c.pos i).val ≠ 0 := by
        intro hz
        exact (ha.2 i).1 (by simp [layerGapBufferedView,hz]) hd
      simp only [layerGapMoveConfig,hd,layerGapMovePosition,HolzerOffset,Int.ofNat_eq_natCast]
      omega
  | stay =>
      simp [layerGapMoveConfig,hd,layerGapMovePosition,HolzerOffset]
  | right =>
      have hn : (c.pos i).val ≠ n+1 := by
        intro hz
        have hl : (c.pos i).val ≠ 0 := by omega
        exact (ha.2 i).2 (by simp [layerGapBufferedView,hz]) hd
      have hr : (c.pos i).val+1 < n+2 := by omega
      simp only [layerGapMoveConfig,hd,layerGapMovePosition,dif_pos hr,HolzerOffset,Int.ofNat_eq_natCast]
      omega

private theorem layerGapConfig_eq {k q n : ℕ} {c d : HolzerConfig k q n}
    (hs : c.state = d.state) (hp : c.pos = d.pos) : c = d := by
  cases c
  cases d
  simp_all

/-- The computed target is exactly the target of the frozen local
step relation on a fully read buffer (Holzer, Lemma 7). -/
theorem layerGapLocalStep_iff {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (c d : HolzerConfig k q w.length) (a : HolzerAction k q) :
    HolzerLocalStep M.instruction w c a d ↔
      HolzerEnabled M.instruction c.state
        (layerGapBufferedView c (layerGapReadDigit (HolzerBPInput w) c)) a ∧
      d = layerGapMoveConfig c a := by
  constructor
  · rintro ⟨he,hs,hp⟩
    have he' : HolzerEnabled M.instruction c.state
        (layerGapBufferedView c (layerGapReadDigit (HolzerBPInput w) c)) a := by
      rw [layerGapBufferedView_observe]
      exact he
    refine ⟨he',layerGapConfig_eq hs ?_⟩
    funext i
    apply Fin.ext
    have hm := layerGapMoveConfig_signed M c _ a he' i
    have hdi := hp i
    simp only [Int.ofNat_eq_natCast] at hm hdi
    omega
  · rintro ⟨he,rfl⟩
    refine ⟨?_,rfl,layerGapMoveConfig_signed M c _ a he⟩
    rw [← layerGapBufferedView_observe w c]
    exact he

/-- The finite schedule of micro-instructions (Holzer, Lemma 7).
The choice tree is a comb: taking an action goes to a selected
slot, and skipping continues along the spine. Selected slots relay. -/
inductive LayerGapConfigPhase (k q : ℕ) where
  | init
  | read (i : Fin k)
  | choose (a : HolzerAction k q)
  | finish

/-- The only data-dependent edge phases are individual head reads. -/
def layerGapPhaseQuery {k q n : ℕ} :
    LayerGapConfigPhase k q → LayerGapConfigSlot k q n → Option (Fin n)
  | .read i, .inr (c,_,_) => layerGapPositionQuery (c.pos i)
  | _, _ => none

/-- Complete micro-edge table, including unreachable rows.
In deterministic mode an enabled action is taken instead of offering
a skip edge. In nondeterministic mode each choice has at most two edges.
An active configuration that skipped every action dies at commit. -/
def layerGapSuccessors {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (p : LayerGapConfigPhase k q) (s : LayerGapConfigSlot k q n)
    (b : Bool) : List (LayerGapConfigSlot k q n) := by
  classical
  exact match p,s with
  | .init,.inl _ => [layerGapLive (HolzerInitial M.start)]
  | .init,.inr _ => []
  | _,.inl j => [.inl j]
  | .read i,.inr (c,v,m) =>
      if m = 0 then
        [layerGapPending c (Function.update v i (if b then 1 else 0))]
      else [.inr (c,v,m)]
  | .choose a,.inr (c,v,m) =>
      if m = 0 then
        if HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a then
          if det then [layerGapSelected (layerGapMoveConfig c a)]
          else [layerGapPending c v,layerGapSelected (layerGapMoveConfig c a)]
        else [layerGapPending c v]
      else [.inr (c,v,m)]
  | .finish,.inr (c,v,m) =>
      if m = 0 then
        if (¬ ∃ a, HolzerEnabled M.instruction c.state
            (layerGapBufferedView c v) a) ∧ c.state ∈ M.final then
          [layerGapAcceptSlot]
        else []
      else [layerGapLive c]

/-- All rows, including unreachable ones, obey the chosen degree cap. -/
theorem layerGapSuccessors_bound {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (p : LayerGapConfigPhase k q) (s : LayerGapConfigSlot k q n)
    (b : Bool) :
    (layerGapSuccessors M det p s b).length ≤ layerGapDegreeCap det := by
  classical
  cases p with
  | init =>
      cases s <;> cases det <;> simp [layerGapSuccessors,layerGapDegreeCap]
  | read i =>
      rcases s with j | ⟨c,v,m⟩
      · cases det <;> simp [layerGapSuccessors,layerGapDegreeCap]
      · by_cases hm : m = 0 <;> cases det <;>
          simp [layerGapSuccessors,hm,layerGapDegreeCap]
  | choose a =>
      rcases s with j | ⟨c,v,m⟩
      · cases det <;> simp [layerGapSuccessors,layerGapDegreeCap]
      · by_cases hm : m = 0
        · by_cases he : HolzerEnabled M.instruction c.state
              (layerGapBufferedView c v) a <;> cases det <;>
            simp [layerGapSuccessors,hm,he,layerGapDegreeCap]
        · cases det <;> simp [layerGapSuccessors,hm,layerGapDegreeCap]
  | finish =>
      rcases s with j | ⟨c,v,m⟩
      · cases det <;> simp [layerGapSuccessors,layerGapDegreeCap]
      · by_cases hm : m = 0
        · by_cases he : (¬ ∃ a, HolzerEnabled M.instruction c.state
              (layerGapBufferedView c v) a) ∧ c.state ∈ M.final <;>
            cases det <;> (simp [layerGapSuccessors,hm,he,layerGapDegreeCap] <;>
              split <;> simp)
        · cases det <;> simp [layerGapSuccessors,hm,layerGapDegreeCap]

/-- Substitute the one query, if any, into the micro-edge table. -/
def layerGapActualSuccessors {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q)
    (s : LayerGapConfigSlot k q n) : List (LayerGapConfigSlot k q n) :=
  layerGapSuccessors M det p s (((layerGapPhaseQuery p s).map x).getD false)

/-- A truth table of one Boolean argument is a constant or a literal.
The no-query case always uses the false entry. -/
def layerGapTableLiteral {n : ℕ} (i : Option (Fin n))
    (f : Bool → Bool) : HolzerGapLiteral n :=
  match i with
  | none => .const (f false)
  | some j =>
      if f false = f true then .const (f false) else .literal j (f true)

/-- The truth-table literal gives the actual Boolean result. -/
theorem layerGapTableLiteral_eval {n : ℕ} (x : Fin n → Bool)
    (i : Option (Fin n)) (f : Bool → Bool) :
    (layerGapTableLiteral i f).eval x = f ((i.map x).getD false) := by
  cases i with
  | none => rfl
  | some j =>
      cases hf : f false <;> cases ht : f true <;> cases hx : x j <;>
        simp_all [layerGapTableLiteral,HolzerGapLiteral.eval]

/-- Each adjacency coordinate is a literal selected using only the
length, phase, and the two mixed-radix row numbers. -/
def layerGapConfigEdgeLiteral {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (p : LayerGapConfigPhase k q)
    (i j : Fin (layerGapConfigWidth k q n)) : HolzerGapLiteral n := by
  classical
  let e := layerGapSlotEquiv k q n
  exact layerGapTableLiteral (layerGapPhaseQuery p (e.symm i))
    (fun b => decide (e.symm j ∈ layerGapSuccessors M det p (e.symm i) b))

/-- An evaluated edge literal is true exactly for a genuine
micro-successor. -/
theorem layerGapConfigEdgeLiteral_present {k q n : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (p : LayerGapConfigPhase k q) (i j : Fin (layerGapConfigWidth k q n)) :
    (layerGapConfigEdgeLiteral M det p i j).eval x = true ↔
      (layerGapSlotEquiv k q n).symm j ∈
        layerGapActualSuccessors M det x p ((layerGapSlotEquiv k q n).symm i) := by
  classical
  unfold layerGapConfigEdgeLiteral layerGapActualSuccessors
  rw [layerGapTableLiteral_eval]
  exact decide_eq_true_iff

/-- Full rectangular rows and layers, in the frozen closing-row
encoding. -/
def layerGapConfigRow {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q)
    (i : Fin (layerGapConfigWidth k q n)) : LayerGapRow :=
  List.ofFn (fun j => (layerGapConfigEdgeLiteral M det p i j).eval x)

def layerGapConfigLayer {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q) : LayerGapLayer :=
  List.ofFn (layerGapConfigRow M det x p)

def layerGapConfigTerminal (k q n : ℕ) : List Bool := by
  classical
  exact List.ofFn (fun i : Fin (layerGapConfigWidth k q n) =>
    decide ((layerGapSlotEquiv k q n).symm i = layerGapAcceptSlot))

/-- The syntactic row degree counts indicators rather than just
distinct successors. The enumeration is injective, so the count
is bounded by the successor list length. -/
theorem layerGapConfigRow_degree {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q)
    (i : Fin (layerGapConfigWidth k q n)) :
    ((layerGapConfigRow M det x p i).filter id).length ≤ layerGapDegreeCap det := by
  classical
  let e := layerGapSlotEquiv k q n
  let f := fun j => (layerGapConfigEdgeLiteral M det p i j).eval x
  let l := (List.finRange (layerGapConfigWidth k q n)).filter f
  let S := layerGapActualSuccessors M det x p (e.symm i)
  rw [layerGapConfigRow,List.ofFn_eq_map,List.filter_map,List.length_map]
  change l.length ≤ layerGapDegreeCap det
  have hn : (l.map e.symm).Nodup :=
    ((List.nodup_finRange _).filter _).map e.symm.injective
  have hs : (l.map e.symm).toFinset ⊆ S.toFinset := by
    intro s h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hb := (List.mem_filter.mp hj).2
    change (layerGapConfigEdgeLiteral M det p i j).eval x = true at hb
    exact List.mem_toFinset.mpr ((layerGapConfigEdgeLiteral_present M det x p i j).mp hb)
  calc
    l.length = (l.map e.symm).length := (List.length_map _).symm
    _ = (l.map e.symm).toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ S.toFinset.card := Finset.card_le_card hs
    _ ≤ S.length := List.toFinset_card_le _
    _ ≤ layerGapDegreeCap det := layerGapSuccessors_bound M det p (e.symm i) _

/-- Fixed macro schedule: all head reads, the finite binary comb,
then a commit. Its length does not depend on the input. -/
def layerGapMacroPhases (k q : ℕ) : List (LayerGapConfigPhase k q) :=
  (List.finRange k).map LayerGapConfigPhase.read ++
    ((layerGapAllActions k q).map LayerGapConfigPhase.choose ++ [.finish])

def layerGapMacroLength (k q : ℕ) : ℕ := k + q*3^k + 1

theorem layerGapMacroPhases_length (k q : ℕ) :
    (layerGapMacroPhases k q).length = layerGapMacroLength k q := by
  simp [layerGapMacroPhases,layerGapAllActions,layerGapMacroLength,Nat.add_assoc]

def layerGapRounds (k q : ℕ) : ℕ → List (LayerGapConfigPhase k q)
  | 0 => []
  | t+1 => layerGapRounds k q t ++ layerGapMacroPhases k q

theorem layerGapRounds_length (k q t : ℕ) :
    (layerGapRounds k q t).length = t*layerGapMacroLength k q := by
  induction t with
  | zero => simp [layerGapRounds]
  | succ t ih => simp [layerGapRounds,ih,layerGapMacroPhases_length,Nat.succ_mul]

def layerGapConfigPhases (k q n : ℕ) : List (LayerGapConfigPhase k q) :=
  .init :: layerGapRounds k q (layerGapConfigCount k q n)

def layerGapConfigDepth (k q n : ℕ) : ℕ :=
  1 + layerGapConfigCount k q n * layerGapMacroLength k q

/-- Number of nonterminal layers, including the initial relay. -/
theorem layerGapConfigPhases_length (k q n : ℕ) :
    (layerGapConfigPhases k q n).length = layerGapConfigDepth k q n := by
  simp [layerGapConfigPhases,layerGapRounds_length,layerGapConfigDepth,Nat.add_comm]

private theorem layerGap_count_bound (k q n : ℕ) :
    layerGapConfigCount k q n ≤ q*2^k*(n+1)^k := by
  unfold layerGapConfigCount
  calc
    _ ≤ q*(2*(n+1))^k :=
      Nat.mul_le_mul_left q (Nat.pow_le_pow_left (by omega) k)
    _ = _ := by rw [mul_pow]; ring

private theorem layerGap_scaled_bound (Q C a P : ℕ)
    (hQ : Q ≤ C*P) (hP : 1 ≤ P) :
    1+Q*a ≤ (1+C*a)*P := by
  calc
    _ ≤ P+(C*P)*a := Nat.add_le_add hP (Nat.mul_le_mul_right a hQ)
    _ = _ := by ring

/-- Width and depth are bounded by fixed polynomials for the source
machine. No one-way hypothesis is needed for this count. -/
theorem layerGapConfig_polynomial (k q n : ℕ) :
    layerGapConfigWidth k q n ≤ (1+q*2^k*(2^k*2))*(n+1)^k ∧
    layerGapConfigDepth k q n ≤ (1+q*2^k*layerGapMacroLength k q)*(n+1)^k := by
  have hp : 0 < (n+1)^k := Nat.pow_pos (by omega)
  exact ⟨layerGap_scaled_bound _ _ _ _ (layerGap_count_bound k q n) hp,
    layerGap_scaled_bound _ _ _ _ (layerGap_count_bound k q n) hp⟩

end


end Agafonov.Holzer
