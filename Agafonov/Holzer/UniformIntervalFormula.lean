module
public import Agafonov.Holzer.UniformCWStream
public import Agafonov.Holzer.UniformFormulaLabels
public import Agafonov.Holzer.BarringtonBackward
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
@[expose] public section
/-!
# Midpoint formulas and their structural address decoder
Holzer (2002), Theorem 8, §6 V3. A fixed-width interval formula
uses a right-associated binary disjunction, ending in false.
The decoder retains only a current subtree descriptor and the
unconsumed heap-address bits, never a recursively expanded formula.
-/
namespace Agafonov.Holzer
noncomputable section
def cwFormulaOr {n : ℕ} {ι : Type} (f : ι → HolzerFormula n) :
    List ι → HolzerFormula n
  | [] => .const false
  | i::is => .disj (f i) (cwFormulaOr f is)
private theorem cwFormulaOr_eval {n : ℕ} {ι : Type} (x : Fin n → Bool)
    (f : ι → HolzerFormula n) (is : List ι) :
    (cwFormulaOr f is).eval x=true ↔ ∃ i∈is, (f i).eval x=true := by
  induction is with
  | nil => simp [cwFormulaOr,HolzerFormula.eval]
  | cons i is ih =>
    change ((f i).eval x || (cwFormulaOr f is).eval x)=true ↔
      ∃ j∈i::is, (f j).eval x=true
    rw [Bool.or_eq_true_iff,ih]
    constructor
    · rintro (hi | ⟨j,hj,hv⟩)
      · exact ⟨i,by simp,hi⟩
      · exact ⟨j,List.mem_cons_of_mem _ hj,hv⟩
    · rintro ⟨j,hj,hv⟩
      rcases List.mem_cons.mp hj with he | he
      · subst j; exact Or.inl hv
      · exact Or.inr ⟨j,he,hv⟩
private theorem cwFormulaOr_depth {n : ℕ} {ι : Type}
    (f : ι → HolzerFormula n) (is : List ι) (K : ℕ)
    (hf : ∀ i∈is, (f i).depth≤K) :
    (cwFormulaOr f is).depth≤K+is.length := by
  induction is with
  | nil => simp [cwFormulaOr,HolzerFormula.depth]
  | cons i is ih =>
    have hi := hf i (by simp)
    have hs := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    have hm : max (f i).depth (cwFormulaOr f is).depth≤K+is.length :=
      max_le (by omega) hs
    change max (f i).depth (cwFormulaOr f is).depth+1≤K+(i::is).length
    rw [List.length_cons]
    omega
/-- The fixed enumeration of the states of a stream. -/
def cwSlots (b : ℕ) : List (Fin b) := List.ofFn id
private theorem cwSlots_mem {b : ℕ} (i : Fin b) : i∈cwSlots b :=
  List.mem_ofFn.mpr ⟨i,rfl⟩
/-- The finitely many nodes of the single-instruction leaf template.
Only a variable address is input-length dependent (Theorem 8, V3). -/
inductive CWIntervalAtom (n : ℕ) where
  | constant (v : Bool)
  | variable (j : Fin n)
  | negVariable (j : Fin n)
  | zeroTerm (j : Fin n) (ok : Bool)
  | oneTerm (j : Fin n) (ok : Bool)
  | queryTest (j : Fin n) (z o : Bool)
def cwAtomFormula {n : ℕ} : CWIntervalAtom n → HolzerFormula n
  | .constant v => .const v
  | .«variable» j => .var j
  | .negVariable j => .neg (.var j)
  | .zeroTerm j ok => .conj (.const ok) (.neg (.var j))
  | .oneTerm j ok => .conj (.const ok) (.var j)
  | .queryTest j z o =>
    .disj (.conj (.const z) (.neg (.var j))) (.conj (.const o) (.var j))
/-- The label of a leaf template node. -/
def cwAtomLabel {n : ℕ} : CWIntervalAtom n → ℕ
  | .constant false => 1
  | .constant true => 2
  | .«variable» j => 6+j.val
  | .negVariable _ => 3
  | .zeroTerm _ _ => 4
  | .oneTerm _ _ => 4
  | .queryTest _ _ _ => 5
/-- The child of a leaf template node. -/
def cwAtomChild {n : ℕ} : CWIntervalAtom n → Bool → Option (CWIntervalAtom n)
  | .negVariable j,false => some (.«variable» j)
  | .zeroTerm _ z,false => some (.constant z)
  | .zeroTerm j _,true => some (.negVariable j)
  | .oneTerm _ o,false => some (.constant o)
  | .oneTerm j _,true => some (.«variable» j)
  | .queryTest j z _,false => some (.zeroTerm j z)
  | .queryTest j _ o,true => some (.oneTerm j o)
  | _,_ => none
private theorem cwAtomLabel_correct {n : ℕ} (c : CWIntervalAtom n) :
    cwAtomLabel c=holzerFormulaRootLabel (cwAtomFormula c) := by
  cases c with
  | constant b => cases b <;> rfl
  | «variable» _ => rfl
  | negVariable _ => rfl
  | zeroTerm _ _ => rfl
  | oneTerm _ _ => rfl
  | queryTest _ _ _ => rfl
private theorem cwAtomChild_correct {n : ℕ} (c : CWIntervalAtom n) (bit : Bool) :
    (cwAtomChild c bit).map cwAtomFormula =
      holzerFormulaChild (cwAtomFormula c) bit := by
  cases c <;> cases bit <;> rfl
/-- The template of an interval of at most one instruction. -/
def cwLeafAtom (S : CWStreamSpec) (n a len : ℕ) (s r : Fin S.b) :
    CWIntervalAtom n :=
  if len=0 then .constant (decide (r=s))
  else match cwStreamInstruction S n a with
    | .constMap f => .constant (decide (r=f s))
    | .queryMap j f₀ f₁ => .queryTest j (decide (r=f₀ s)) (decide (r=f₁ s))
private theorem cwLeafAtom_eval (S : CWStreamSpec) {n : ℕ} (x : Fin n → Bool)
    (a len : ℕ) (s r : Fin S.b) (hs : len≤1) :
    (cwAtomFormula (cwLeafAtom S n a len s r)).eval x=true ↔
      r=cwStreamFoldInterval S x a len s := by
  cases len with
  | zero => simp [cwLeafAtom,cwAtomFormula,HolzerFormula.eval,cwStreamFoldInterval]
  | succ len =>
    have he : len=0 := by omega
    subst len
    cases h : cwStreamInstruction S n a with
    | constMap f =>
      simp [cwLeafAtom,cwAtomFormula,HolzerFormula.eval,cwStreamFoldInterval,h,cwStreamApply]
    | queryMap j f₀ f₁ =>
      cases hx : x j <;>
        simp [cwLeafAtom,cwAtomFormula,HolzerFormula.eval,cwStreamFoldInterval,h,cwStreamApply,hx]
private theorem cwLeafAtom_depth (S : CWStreamSpec) (n a len : ℕ) (s r : Fin S.b) :
    (cwAtomFormula (cwLeafAtom S n a len s r)).depth≤3 := by
  unfold cwLeafAtom
  split
  · exact Nat.zero_le _
  · cases cwStreamInstruction S n a with
    | constMap _ => exact Nat.zero_le _
    | queryMap _ _ _ => exact le_rfl
/-- Midpoint recursion with structural height fuel. In the intended
call len≤2^h; the fuel-zero fallback is used only for len≤1
(Holzer, Theorem 8, V3). -/
def cwIntervalFormulaFuel (S : CWStreamSpec) (n : ℕ) :
    ℕ → ℕ → ℕ → Fin S.b → Fin S.b → HolzerFormula n
  | 0,a,len,s,r => cwAtomFormula (cwLeafAtom S n a len s r)
  | h+1,a,len,s,r =>
    if len≤1 then cwAtomFormula (cwLeafAtom S n a len s r)
    else cwFormulaOr (fun u => .conj
      (cwIntervalFormulaFuel S n h a (len/2) s u)
      (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r)) (cwSlots S.b)
/-- Exact interval evaluation, including identity-padded intervals.
The consumed length need not be even (Holzer, Theorem 8, V3). -/
theorem cwIntervalFormulaFuel_eval (S : CWStreamSpec) {n : ℕ} (x : Fin n → Bool)
    (h a len : ℕ) (s r : Fin S.b) (hc : len≤2^h) :
    (cwIntervalFormulaFuel S n h a len s r).eval x=true ↔
      r=cwStreamFoldInterval S x a len s := by
  induction h generalizing a len s r with
  | zero =>
    change (cwAtomFormula (cwLeafAtom S n a len s r)).eval x=true ↔ _
    exact cwLeafAtom_eval S x a len s r (by simpa only [pow_zero] using hc)
  | succ h ih =>
    by_cases hs : len≤1
    · rw [cwIntervalFormulaFuel,ite_eq_left hs]
      exact cwLeafAtom_eval S x a len s r hs
    · rw [cwIntervalFormulaFuel,ite_eq_right hs,cwFormulaOr_eval]
      have hp : len≤2^h*2 := by simpa only [pow_succ] using hc
      have hl : len/2≤2^h := by omega
      have hr : len-len/2≤2^h := by omega
      have hf : cwStreamFoldInterval S x a len s =
          cwStreamFoldInterval S x (a+len/2) (len-len/2)
            (cwStreamFoldInterval S x a (len/2) s) := by
        calc
          _ = cwStreamFoldInterval S x a (len/2+(len-len/2)) s :=
            congrArg (fun l => cwStreamFoldInterval S x a l s) (by omega)
          _ = _ := cwStreamFoldInterval_append S x a _ _ s
      have ht (u : Fin S.b) :
          (HolzerFormula.conj (cwIntervalFormulaFuel S n h a (len/2) s u)
            (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r)).eval x=true ↔
          u=cwStreamFoldInterval S x a (len/2) s ∧
            r=cwStreamFoldInterval S x (a+len/2) (len-len/2) u := by
        change ((cwIntervalFormulaFuel S n h a (len/2) s u).eval x &&
          (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r).eval x)=true ↔ _
        rw [Bool.and_eq_true_iff,ih a (len/2) s u hl,ih (a+len/2) (len-len/2) u r hr]
      rw [hf]
      constructor
      · rintro ⟨u,_hu,he⟩
        obtain ⟨hleft,hright⟩ := (ht u).mp he
        rw [hleft] at hright
        exact hright
      · intro he
        let u := cwStreamFoldInterval S x a (len/2) s
        exact ⟨u,cwSlots_mem u,(ht u).mpr ⟨rfl,he⟩⟩
/-- Every midpoint recursion level adds at most width plus one gates
to depth (Holzer, Theorem 8, V3). -/
theorem cwIntervalFormulaFuel_depth (S : CWStreamSpec) (n h a len : ℕ)
    (s r : Fin S.b) :
    (cwIntervalFormulaFuel S n h a len s r).depth≤3+(S.b+1)*h := by
  induction h generalizing a len s r with
  | zero =>
    change (cwAtomFormula (cwLeafAtom S n a len s r)).depth≤3
    exact cwLeafAtom_depth S n a len s r
  | succ h ih =>
    by_cases hs : len≤1
    · rw [cwIntervalFormulaFuel,ite_eq_left hs]
      exact (cwLeafAtom_depth S n a len s r).trans (by omega)
    · rw [cwIntervalFormulaFuel,ite_eq_right hs]
      have ht (u : Fin S.b) :
          (HolzerFormula.conj (cwIntervalFormulaFuel S n h a (len/2) s u)
            (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r)).depth≤3+(S.b+1)*h+1 := by
        change max _ _+1≤3+(S.b+1)*h+1
        exact Nat.add_le_add (max_le (ih a (len/2) s u)
          (ih (a+len/2) (len-len/2) u r)) le_rfl
      have hd := cwFormulaOr_depth (fun u => .conj
        (cwIntervalFormulaFuel S n h a (len/2) s u)
        (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r))
        (cwSlots S.b) (3+(S.b+1)*h+1) (fun u _ => ht u)
      simp only [cwSlots,List.length_ofFn] at hd
      calc
        _ ≤ 3+(S.b+1)*h+1+S.b := hd
        _ = _ := by rw [Nat.mul_succ]; omega
/-- The midpoint formula with enough fuel for any interval length
(Holzer, Theorem 8, V3). -/
def cwIntervalFormula (S : CWStreamSpec) (n a len : ℕ) (s r : Fin S.b) :
    HolzerFormula n := cwIntervalFormulaFuel S n (Nat.log 2 len+1) a len s r
/-- The formula recognizes the exact endpoint of the stream fold (Theorem 8). -/
theorem cwIntervalFormula_eval (S : CWStreamSpec) {n : ℕ} (x : Fin n → Bool)
    (a len : ℕ) (s r : Fin S.b) :
    (cwIntervalFormula S n a len s r).eval x=true ↔
      r=cwStreamFoldInterval S x a len s :=
  cwIntervalFormulaFuel_eval S x _ a len s r (Nat.lt_pow_succ_log_self Nat.one_lt_two len).le
/-- Interval depth with the same explicit fuel convention (Theorem 8). -/
theorem cwIntervalFormula_depth (S : CWStreamSpec) (n a len : ℕ) (s r : Fin S.b) :
    (cwIntervalFormula S n a len s r).depth≤3+(S.b+1)*(Nat.log 2 len+1) :=
  cwIntervalFormulaFuel_depth S n _ a len s r
/-- The outer accepting filter uses every slot in the fixed enumeration,
with an explicit Boolean constant for membership in the accepting set. -/
def cwStreamFormula (S : CWStreamSpec) (n : ℕ) : HolzerFormula n :=
  cwFormulaOr (fun r => .conj (.const (decide (r∈S.accepting)))
    (cwIntervalFormula S n 0 (S.depth n) S.start r)) (cwSlots S.b)
/-- Exhaustion acceptance equals evaluation of the constructed formula
(Holzer, Theorem 8, V3), also for depth zero and empty accepting set. -/
theorem cwStreamFormula_eval (S : CWStreamSpec) (w : List Bool) :
    (cwStreamFormula S w.length).eval (HolzerBPInput w)=true ↔ cwStreamAccepts S w := by
  rw [cwStreamFormula,cwFormulaOr_eval]
  have ht (r : Fin S.b) :
      (HolzerFormula.conj (.const (decide (r∈S.accepting)))
        (cwIntervalFormula S w.length 0 (S.depth w.length) S.start r)).eval
        (HolzerBPInput w)=true ↔
      r∈S.accepting ∧ r=cwStreamFoldInterval S (HolzerBPInput w) 0 (S.depth w.length) S.start := by
    change (decide (r∈S.accepting) &&
      (cwIntervalFormula S w.length 0 (S.depth w.length) S.start r).eval (HolzerBPInput w))=true ↔ _
    rw [Bool.and_eq_true_iff,decide_eq_true_iff,cwIntervalFormula_eval]
  constructor
  · rintro ⟨r,_hm,he⟩
    obtain ⟨ha,hr⟩ := (ht r).mp he
    rw [hr] at ha
    exact ha
  · intro ha
    let r := cwStreamFoldInterval S (HolzerBPInput w) 0 (S.depth w.length) S.start
    exact ⟨r,cwSlots_mem r,(ht r).mpr ⟨ha,rfl⟩⟩
/-- The outer fixed filter adds at most b+1 to the interval depth (Theorem 8). -/
theorem cwStreamFormula_depth (S : CWStreamSpec) (n : ℕ) :
    (cwStreamFormula S n).depth≤(2*S.b+5)*(Nat.log 2 (S.depth n)+1) := by
  let H := Nat.log 2 (S.depth n)+1
  have hH : 1≤H := by dsimp only [H]; omega
  have ht (r : Fin S.b) :
      (HolzerFormula.conj (.const (decide (r∈S.accepting)))
        (cwIntervalFormula S n 0 (S.depth n) S.start r)).depth≤3+(S.b+1)*H+1 := by
    change max 0 _+1≤3+(S.b+1)*H+1
    rw [zero_max]
    exact Nat.add_le_add (cwIntervalFormula_depth S n _ _ _ _) le_rfl
  have hd := cwFormulaOr_depth
    (fun r => .conj (.const (decide (r∈S.accepting)))
      (cwIntervalFormula S n 0 (S.depth n) S.start r))
    (cwSlots S.b) (3+(S.b+1)*H+1) (fun r _ => ht r)
  simp only [cwSlots,List.length_ofFn] at hd
  have hm := Nat.mul_le_mul_left (S.b+4) hH
  rw [Nat.mul_one] at hm
  change (cwStreamFormula S n).depth≤(2*S.b+5)*H
  calc
    _ ≤ 3+(S.b+1)*H+1+S.b := hd
    _ = (S.b+1)*H+(S.b+4) := by omega
    _ ≤ (S.b+1)*H+(S.b+4)*H := Nat.add_le_add le_rfl hm
    _ = _ := by ring
/-- A polynomial stream depth yields a common logarithmic formula-depth
bound, independently of the label-indexability obligation (Theorem 8). -/
theorem cwStreamFormula_logDepth (S : CWStreamSpec) (hS : CWStreamIndexable S) :
    ∃ C : ℕ, ∀ n, (cwStreamFormula S n).depth≤C*(Nat.log 2 (n+1)+1) := by
  obtain ⟨D,e,_hD,hp⟩ := holzerIndexedUnary_polynomial hS.1
  refine ⟨(2*S.b+5)*(Nat.log 2 D+e+1),fun n => ?_⟩
  let H := Nat.log 2 (n+1)+1
  have hH : 1≤H := by dsimp only [H]; omega
  have hlog := holzerBarrington_log_bound (S.depth n) D n e (hp n)
  have hm := Nat.mul_le_mul_left (Nat.log 2 D+1) hH
  rw [Nat.mul_one] at hm
  have hh : Nat.log 2 (S.depth n)+1≤(Nat.log 2 D+e+1)*H := by
    calc
      _ ≤ (Nat.log 2 D+1)+e*H := by change Nat.log 2 (S.depth n)≤Nat.log 2 D+e*H at hlog; omega
      _ ≤ (Nat.log 2 D+1)*H+e*H := Nat.add_le_add hm le_rfl
      _ = _ := by ring
  exact (cwStreamFormula_depth S n).trans
    ((Nat.mul_le_mul_left (2*S.b+5) hh).trans (le_of_eq (Nat.mul_assoc _ _ _).symm))
/-- A descriptor of one current formula subtree. The list is always a
suffix of the fixed slot list in reachable cursors; it can be encoded
as a finite counter. The height stored at a midpoint chain is the
fuel of its children, not of its own interval (Theorem 8, V3). -/
inductive CWFormulaCursor (b n : ℕ) where
  | atom (c : CWIntervalAtom n)
  | topChain (rs : List (Fin b))
  | topTerm (r : Fin b)
  | midChain (h a len : ℕ) (s r : Fin b) (us : List (Fin b))
  | midTerm (h a len : ℕ) (s r u : Fin b)
/-- Normalize an interval descriptor to its root kind (Theorem 8). -/
def cwIntervalCursor (S : CWStreamSpec) (n : ℕ) :
    ℕ → ℕ → ℕ → Fin S.b → Fin S.b → CWFormulaCursor S.b n
  | 0,a,len,s,r => .atom (cwLeafAtom S n a len s r)
  | h+1,a,len,s,r =>
    if len≤1 then .atom (cwLeafAtom S n a len s r)
    else .midChain h a len s r (cwSlots S.b)
/-- Mathematical interpretation of a descriptor. This full expansion
is used only to prove decoder correctness, not by the decoder. -/
def cwCursorFormula (S : CWStreamSpec) (n : ℕ) : CWFormulaCursor S.b n → HolzerFormula n
  | .atom c => cwAtomFormula c
  | .topChain rs => cwFormulaOr (fun r => .conj (.const (decide (r∈S.accepting)))
      (cwIntervalFormula S n 0 (S.depth n) S.start r)) rs
  | .topTerm r => .conj (.const (decide (r∈S.accepting)))
      (cwIntervalFormula S n 0 (S.depth n) S.start r)
  | .midChain h a len s r us => cwFormulaOr (fun u => .conj
      (cwIntervalFormulaFuel S n h a (len/2) s u)
      (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r)) us
  | .midTerm h a len s r u => .conj
      (cwIntervalFormulaFuel S n h a (len/2) s u)
      (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r)
/-- Normalization preserves exactly the represented formula (Theorem 8). -/
theorem cwIntervalCursor_formula (S : CWStreamSpec) (n h a len : ℕ) (s r : Fin S.b) :
    cwCursorFormula S n (cwIntervalCursor S n h a len s r)=cwIntervalFormulaFuel S n h a len s r := by
  cases h with
  | zero => rfl
  | succ h =>
    by_cases hs : len≤1
    · simp only [cwIntervalCursor,cwIntervalFormulaFuel,ite_eq_left hs,cwCursorFormula]
    · simp only [cwIntervalCursor,cwIntervalFormulaFuel,ite_eq_right hs,cwCursorFormula]
/-- Read the current node label without expanding either child (Theorem 8). -/
def cwCursorLabel {b n : ℕ} : CWFormulaCursor b n → ℕ
  | .atom c => cwAtomLabel c
  | .topChain [] => 1
  | .topChain (_::_) => 5
  | .topTerm _ => 4
  | .midChain _ _ _ _ _ [] => 1
  | .midChain _ _ _ _ _ (_::_) => 5
  | .midTerm _ _ _ _ _ _ => 4
/-- Move along one heap-path bit, retaining only the new descriptor. -/
def cwCursorChild (S : CWStreamSpec) (n : ℕ) :
    CWFormulaCursor S.b n → Bool → Option (CWFormulaCursor S.b n)
  | .atom c,bit => (cwAtomChild c bit).map CWFormulaCursor.atom
  | .topChain [],_ => none
  | .topChain (r::_),false => some (.topTerm r)
  | .topChain (_::rs),true => some (.topChain rs)
  | .topTerm r,false => some (.atom (.constant (decide (r∈S.accepting))))
  | .topTerm r,true => some (cwIntervalCursor S n (Nat.log 2 (S.depth n)+1) 0 (S.depth n) S.start r)
  | .midChain _ _ _ _ _ [],_ => none
  | .midChain h a len s r (u::_),false => some (.midTerm h a len s r u)
  | .midChain h a len s r (_::us),true => some (.midChain h a len s r us)
  | .midTerm h a len s _ u,false => some (cwIntervalCursor S n h a (len/2) s u)
  | .midTerm h a len _ r u,true => some (cwIntervalCursor S n h (a+len/2) (len-len/2) u r)
/-- The numerical descriptor label is the exact root label (Theorem 8). -/
theorem cwCursorLabel_correct (S : CWStreamSpec) (n : ℕ) (c : CWFormulaCursor S.b n) :
    cwCursorLabel c=holzerFormulaRootLabel (cwCursorFormula S n c) := by
  cases c with
  | atom c => exact cwAtomLabel_correct c
  | topChain rs => cases rs <;> rfl
  | topTerm _ => rfl
  | midChain _ _ _ _ _ us => cases us <;> rfl
  | midTerm _ _ _ _ _ _ => rfl
/-- One cursor step is exactly the frozen formula-child operation,
including absent children and exhausted chains (Theorem 8). -/
theorem cwCursorChild_correct (S : CWStreamSpec) (n : ℕ) (c : CWFormulaCursor S.b n) (bit : Bool) :
    (cwCursorChild S n c bit).map (cwCursorFormula S n)=
      holzerFormulaChild (cwCursorFormula S n c) bit := by
  cases c with
  | atom c =>
    change ((cwAtomChild c bit).map CWFormulaCursor.atom).map (cwCursorFormula S n)=_
    rw [Option.map_map]; change (cwAtomChild c bit).map cwAtomFormula = holzerFormulaChild (cwAtomFormula c) bit; exact cwAtomChild_correct c bit
  | topChain rs => cases rs <;> cases bit <;> rfl
  | topTerm r =>
    cases bit
    · rfl
    · change some (cwCursorFormula S n (cwIntervalCursor S n _ _ _ _ _))=
        some (cwIntervalFormula S n 0 (S.depth n) S.start r)
      rw [cwIntervalCursor_formula,cwIntervalFormula]
  | midChain _ _ _ _ _ us => cases us <;> cases bit <;> rfl
  | midTerm h a len s r u =>
    cases bit
    · change some (cwCursorFormula S n (cwIntervalCursor S n h a (len/2) s u))=
        some (cwIntervalFormulaFuel S n h a (len/2) s u)
      rw [cwIntervalCursor_formula]
    · change some (cwCursorFormula S n (cwIntervalCursor S n h (a+len/2) (len-len/2) u r))=
        some (cwIntervalFormulaFuel S n h (a+len/2) (len-len/2) u r)
      rw [cwIntervalCursor_formula]
/-- Binary path after the leading one, in root-to-leaf order.
Address zero is handled separately by the decoder (Theorem 8). -/
def cwHeapPath (p : ℕ) : List Bool :=
  if p<2 then [] else cwHeapPath (p/2) ++ [decide (p%2=1)]
termination_by p
decreasing_by omega
/-- The path occupies only logarithmically many bits (Theorem 8). -/
theorem cwHeapPath_length (p : ℕ) : (cwHeapPath p).length=Nat.log 2 p := by
  refine Nat.strong_induction_on p ?_
  intro p ih
  by_cases hp : p<2
  · rw [cwHeapPath,ite_eq_left hp,Nat.log_of_lt hp]; simp
  · rw [cwHeapPath,ite_eq_right hp,List.length_append,ih (p/2) (by omega)]
    exact (Nat.log_of_one_lt_of_le (by decide : 1<2) (by omega : 2≤p)).symm
/-- Follow the path with one optional current descriptor; absent is absorbing.
The fold scans bits in the order in which the decoder consumes them. -/
def cwCursorAt (S : CWStreamSpec) (n p : ℕ) : Option (CWFormulaCursor S.b n) :=
  if p=0 then none else (cwHeapPath p).foldl
    (fun c bit => c.bind (fun v => cwCursorChild S n v bit))
    (some (.topChain (cwSlots S.b)))
/-- The cursor at an address is the child of the cursor at the parent address. -/
theorem cwCursorAt_step (S : CWStreamSpec) (n p : ℕ) (hp : 2≤p) :
    cwCursorAt S n p=(cwCursorAt S n (p/2)).bind
      (fun v => cwCursorChild S n v (decide (p%2=1))) := by
  simp only [cwCursorAt,ite_eq_right (show p≠0 by omega),ite_eq_right (show p/2≠0 by omega)]
  rw [cwHeapPath,ite_eq_right (show ¬p<2 by omega),List.foldl_append]; simp
/-- The path decoder selects exactly the frozen heap subtree on every
address, including zero and descendants of leaves (Theorem 8, V3). -/
theorem cwCursorAt_correct (S : CWStreamSpec) (n p : ℕ) :
    (cwCursorAt S n p).map (cwCursorFormula S n)=holzerFormulaAt (cwStreamFormula S n) p := by
  refine Nat.strong_induction_on p ?_
  intro p ih
  by_cases hz : p=0
  · subst p; exact (holzerFormulaAt_zero (cwStreamFormula S n)).symm
  by_cases ho : p=1
  · subst p
    rw [holzerFormulaAt_one,cwCursorAt,ite_eq_right (by decide : (1:ℕ)≠0),cwHeapPath,ite_eq_left (by decide : (1:ℕ)<2)]; simp [cwCursorFormula,cwStreamFormula]
  have hp : 2≤p := by omega
  rw [cwCursorAt_step S n p hp,holzerFormulaAt_step _ p hp,← ih (p/2) (by omega)]
  cases cwCursorAt S n (p/2) with
  | none => rfl
  | some c => exact cwCursorChild_correct S n c _
/-- All reachable descriptors use in-range intervals, bounded height
and at most width many finite chain entries (Holzer, Theorem 8, V3). -/
def CWCursorBound (S : CWStreamSpec) (n : ℕ) : CWFormulaCursor S.b n → Prop
  | .atom _ => True
  | .topChain rs => rs.length≤S.b
  | .topTerm _ => True
  | .midChain h a len _ _ us =>
    a+len≤S.depth n ∧ h≤Nat.log 2 (S.depth n)+1 ∧ us.length≤S.b
  | .midTerm h a len _ _ _ => a+len≤S.depth n ∧ h≤Nat.log 2 (S.depth n)+1
private theorem intervalCursor_bound (S : CWStreamSpec) (n h a len : ℕ)
    (s r : Fin S.b) (ha : a+len≤S.depth n) (hh : h≤Nat.log 2 (S.depth n)+1) :
    CWCursorBound S n (cwIntervalCursor S n h a len s r) := by
  cases h with
  | zero => exact True.intro
  | succ h =>
    by_cases hs : len≤1
    · simp [cwIntervalCursor,hs,CWCursorBound]
    · simp only [cwIntervalCursor,ite_eq_right hs,CWCursorBound]
      exact ⟨ha,by omega,by simp [cwSlots]⟩
private theorem cursorChild_bound (S : CWStreamSpec) (n : ℕ)
    (c v : CWFormulaCursor S.b n) (bit : Bool)
    (hb : CWCursorBound S n c) (hc : cwCursorChild S n c bit=some v) :
    CWCursorBound S n v := by
  cases c with
  | atom a =>
    change (cwAtomChild a bit).map CWFormulaCursor.atom=some v at hc
    generalize cwAtomChild a bit=o at hc
    cases o with
    | none => cases hc
    | some c =>
      have he : CWFormulaCursor.atom c=v := Option.some.inj hc
      subst v; exact True.intro
  | topChain rs =>
    cases rs with
    | nil => cases bit <;> cases hc
    | cons r rs =>
      cases bit
      · have he : CWFormulaCursor.topTerm r=v := Option.some.inj hc
        subst v; exact True.intro
      · have he : CWFormulaCursor.topChain rs=v := Option.some.inj hc
        subst v
        change (r::rs).length≤S.b at hb
        exact (Nat.le_succ rs.length).trans hb
  | topTerm r =>
    cases bit
    · have he : CWFormulaCursor.atom (.constant (decide (r∈S.accepting)))=v := Option.some.inj hc
      subst v; exact True.intro
    · have he : cwIntervalCursor S n (Nat.log 2 (S.depth n)+1) 0 (S.depth n) S.start r=v :=
        Option.some.inj hc
      subst v; exact intervalCursor_bound S n _ _ _ _ _ (by omega) le_rfl
  | midChain h a len s r us =>
    obtain ⟨ha,hh,hus⟩ := hb
    cases us with
    | nil => cases bit <;> cases hc
    | cons u us =>
      cases bit
      · have he : CWFormulaCursor.midTerm h a len s r u=v := Option.some.inj hc
        subst v; exact ⟨ha,hh⟩
      · have he : CWFormulaCursor.midChain h a len s r us=v := Option.some.inj hc
        subst v; exact ⟨ha,hh,(Nat.le_succ us.length).trans hus⟩
  | midTerm h a len s r u =>
    obtain ⟨ha,hh⟩ := hb
    cases bit
    · have he : cwIntervalCursor S n h a (len/2) s u=v := Option.some.inj hc
      subst v; exact intervalCursor_bound S n _ _ _ _ _ (by omega) hh
    · have he : cwIntervalCursor S n h (a+len/2) (len-len/2) u r=v := Option.some.inj hc
      subst v; exact intervalCursor_bound S n _ _ _ _ _ (by omega) hh
/-- Every surviving cursor at any heap address satisfies the bounded
register invariant, not just the cursor at a valid output node. -/
theorem cwCursorAt_bound (S : CWStreamSpec) (n p : ℕ) :
    ∀ c, cwCursorAt S n p=some c → CWCursorBound S n c := by
  refine Nat.strong_induction_on p ?_
  intro p ih c hc
  by_cases hz : p=0
  · subst p; change none=some c at hc; cases hc
  by_cases ho : p=1
  · subst p
    have hr : cwCursorAt S n 1=some (.topChain (cwSlots S.b)) := by
      simp [cwCursorAt,cwHeapPath]
    have he := Option.some.inj (hr.symm.trans hc)
    subst c
    change (cwSlots S.b).length≤S.b
    rw [cwSlots,List.length_ofFn]
  rw [cwCursorAt_step S n p (by omega)] at hc
  generalize hpar : cwCursorAt S n (p/2)=o at hc
  cases o with
  | none => cases hc
  | some v =>
    exact cursorChild_bound S n v c _ (ih (p/2) (by omega) v hpar) hc
/-- Total numerical label readout, with zero for an absent address.
Only the small descriptor is inspected after the path fold. -/
def cwStreamFormulaLabel (S : CWStreamSpec) (n p : ℕ) : ℕ :=
  match cwCursorAt S n p with
  | none => 0
  | some c => cwCursorLabel c
/-- The readout is exactly the frozen formula label, not just a label
of some equivalent formula (Holzer, Theorem 8, V3). -/
theorem cwStreamFormulaLabel_correct (S : CWStreamSpec) (n p : ℕ) :
    cwStreamFormulaLabel S n p=holzerFormulaLabel (cwStreamFormula S n) p := by
  unfold holzerFormulaLabel
  rw [← cwCursorAt_correct S n p]
  unfold cwStreamFormulaLabel
  cases cwCursorAt S n p with
  | none => rfl
  | some c => exact cwCursorLabel_correct S n c
/-- Every numerical label is at most n+5, including malformed addresses. -/
theorem cwStreamFormulaLabel_bound (S : CWStreamSpec) (n p : ℕ) :
    cwStreamFormulaLabel S n p≤n+5 := by
  rw [cwStreamFormulaLabel_correct]
  exact holzerFormulaLabel_bound _ _
/-- Polynomial output size of the exact path decoder (Theorem 8). -/
theorem cwStreamFormulaLabel_polyBound (S : CWStreamSpec) :
    HolzerPolyBound 2 (fun a => cwStreamFormulaLabel S (a 0) (a 1)) := by
  apply holzerPolyBound_mono (holzerPolyBound_add (holzerPolyBound_coordinate (r := 2) 0)
    (holzerPolyBound_const 2 5))
  intro a
  exact cwStreamFormulaLabel_bound S (a 0) (a 1)
/-- Present heap addresses of the constructed family are polynomially
bounded whenever the stream depth is indexed (Theorem 8). -/
theorem cwStreamFormula_polynomial_addresses (S : CWStreamSpec) (hS : CWStreamIndexable S) :
    ∃ C : ℕ, ∀ n p, cwStreamFormulaLabel S n p≠0 → p<2^(C+1)*(n+1)^C := by
  obtain ⟨C,hC⟩ := cwStreamFormula_logDepth S hS
  refine ⟨C,fun n p hp => ?_⟩
  exact holzerFormulaLabel_polynomial_address (cwStreamFormula S) C hC n p
    (by rw [← cwStreamFormulaLabel_correct]; exact hp)
/-- Remaining graph-decider supplier for the explicit numerical
path decoder. The output bound is already proved separately. -/
def CWStreamFormulaGraphStatement : Prop :=
  ∀ S : CWStreamSpec, CWStreamIndexable S →
    HolzerIndexGraph 2 (fun a => cwStreamFormulaLabel S (a 0) (a 1)) ∈ Logspace.LogspaceL
/-- The uniform backward inclusion follows from the actual graph
decider for the decoder, rather than from a nonuniform existence result. -/
theorem uniformBarrington_backward_of_graph (h : CWStreamFormulaGraphStatement) :
    UniformCWStream ⊆ HolzerUniformNCClass := by
  intro A hA
  obtain ⟨S,hS,hLang⟩ := hA
  obtain ⟨C,hC⟩ := cwStreamFormula_logDepth S hS
  refine ⟨cwStreamFormula S,C,hC,?_,fun w => (hLang w).trans (cwStreamFormula_eval S w).symm⟩
  have hindex : HolzerIndexedBinary (cwStreamFormulaLabel S) :=
    ⟨cwStreamFormulaLabel_polyBound S,h S hS⟩
  have he : cwStreamFormulaLabel S=(fun n p => holzerFormulaLabel (cwStreamFormula S n) p) :=
    funext (fun n => funext (cwStreamFormulaLabel_correct S n))
  rw [← he]
  exact hindex
end
end Agafonov.Holzer
