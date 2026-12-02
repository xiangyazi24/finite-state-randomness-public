import Agafonov.Holzer.ComplexityStatement
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Logarithmic-depth formulas from bounded-width branching programs

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, Theorem 5(2)
and the backward direction of the cited branching-program
characterization [2].

Reachability through an interval is composed at its midpoint.
A list disjunction ranges over all possible intermediate slots;
each term is the conjunction of the two interval formulas.
The recursion uses a structural height parameter h, with the
invariant len ≤ 2^h. This accommodates the larger half of an
odd-length interval without any rounding assumption on floor logs.
-/

namespace Agafonov.Holzer

/-- Holzer, Theorem 5(2): reachability from a specified slot at
layer a through exactly len adjacent-layer edges. The zero-length
relation is equality; the successor case consumes one actual layer. -/
def HolzerIntervalReach {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (a : ℕ) (s : Fin B.width) :
    ℕ → Fin B.width → Prop
  | 0,r => r = s
  | len+1,r =>
      ∃ (h : a+len < B.depth) (u : Fin B.width),
        HolzerIntervalReach B x a s len u ∧
          HolzerBranchStep x (B.nodes ⟨a+len,h⟩ u) r

/-- Holzer, Theorem 5(2): interval reachability is relational
composition at every intermediate layer. -/
theorem holzerIntervalReach_append {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (a m j : ℕ) (s r : Fin B.width) :
    HolzerIntervalReach B x a s (m+j) r ↔
      ∃ u, HolzerIntervalReach B x a s m u ∧
        HolzerIntervalReach B x (a+m) u j r := by
  induction j generalizing r with
  | zero =>
      constructor
      · intro h
        exact ⟨r,h,rfl⟩
      · rintro ⟨u,hu,he⟩
        change r = u at he
        subst r
        exact hu
  | succ j ih =>
      constructor
      · rintro ⟨h0,v,hv,hs0⟩
        obtain ⟨u,hu,hvu⟩ := (ih v).mp hv
        have h : a+(m+j) < B.depth := h0
        have hs : HolzerBranchStep x (B.nodes ⟨a+(m+j),h⟩ v) r := hs0
        have hh : a+m+j < B.depth := by omega
        have he : (⟨a+(m+j),h⟩ : Fin B.depth) = ⟨a+m+j,hh⟩ :=
          Fin.ext (Nat.add_assoc a m j).symm
        rw [he] at hs
        exact ⟨u,hu,hh,v,hvu,hs⟩
      · rintro ⟨u,hu,h,v,hv,hs⟩
        have hh : a+(m+j) < B.depth := by omega
        have he : (⟨a+m+j,h⟩ : Fin B.depth) = ⟨a+(m+j),hh⟩ :=
          Fin.ext (Nat.add_assoc a m j)
        rw [he] at hs
        exact ⟨hh,v,(ih v).mpr ⟨u,hu,hv⟩,hs⟩

/-- Holzer, Theorem 5(2): at the start layer, interval reachability
is exactly the existing layered-program reachability predicate. -/
theorem holzerIntervalReach_start {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (t : ℕ) (r : Fin B.width) :
    HolzerIntervalReach B x 0 B.start t r ↔ HolzerBPReach B x t r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
      constructor
      · rintro ⟨h,u,hu,hs⟩
        have ht : t < B.depth := by omega
        have he : (⟨0+t,h⟩ : Fin B.depth) = ⟨t,ht⟩ :=
          Fin.ext (Nat.zero_add t)
        rw [he] at hs
        exact ⟨ht,u,(ih u).mp hu,hs⟩
      · rintro ⟨h,u,hu,hs⟩
        have ht : 0+t < B.depth := by omega
        have he : (⟨t,h⟩ : Fin B.depth) = ⟨0+t,ht⟩ :=
          Fin.ext (Nat.zero_add t).symm
        rw [he] at hs
        exact ⟨ht,u,(ih u).mpr hu,hs⟩

private def backwardOr {n : ℕ} {ι : Type} (f : ι → HolzerFormula n) :
    List ι → HolzerFormula n
  | [] => .const false
  | i::is => .disj (f i) (backwardOr f is)

private theorem backwardOr_eval {n : ℕ} {ι : Type}
    (x : Fin n → Bool) (f : ι → HolzerFormula n) (is : List ι) :
    (backwardOr f is).eval x = true ↔ ∃ i ∈ is, (f i).eval x = true := by
  induction is with
  | nil => simp [backwardOr,HolzerFormula.eval]
  | cons i is ih =>
      change ((f i).eval x || (backwardOr f is).eval x) = true ↔
        ∃ j ∈ i::is, (f j).eval x = true
      rw [Bool.or_eq_true_iff,ih]
      constructor
      · rintro (hi | ⟨j,hj,hv⟩)
        · exact ⟨i,by simp,hi⟩
        · exact ⟨j,List.mem_cons_of_mem _ hj,hv⟩
      · rintro ⟨j,hj,hv⟩
        rcases List.mem_cons.mp hj with h | h
        · subst j
          exact Or.inl hv
        · exact Or.inr ⟨j,h,hv⟩

private theorem backwardOr_depth {n : ℕ} {ι : Type}
    (f : ι → HolzerFormula n) (is : List ι) (K : ℕ)
    (h : ∀ i ∈ is, (f i).depth ≤ K) :
    (backwardOr f is).depth ≤ K+is.length := by
  induction is with
  | nil => simp [backwardOr,HolzerFormula.depth]
  | cons i is ih =>
      have hi := h i (by simp)
      have hs := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      have hm : max (f i).depth (backwardOr f is).depth ≤ K+is.length :=
        max_le (by omega) hs
      change max (f i).depth (backwardOr f is).depth+1 ≤ K+(i::is).length
      rw [List.length_cons]
      omega

private def backwardSlots (b : ℕ) : List (Fin b) :=
  List.ofFn id

private theorem backwardSlots_mem (b : ℕ) (i : Fin b) :
    i ∈ backwardSlots b :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

private def backwardEdge {n b : ℕ} (v : HolzerBranchNode n b)
    (r : Fin b) : HolzerFormula n :=
  match v with
  | .query i l u =>
      .disj (.conj (.const (decide (r=l))) (.neg (.var i)))
        (.conj (.const (decide (r=u))) (.var i))
  | .split l u => .const (decide (r=l ∨ r=u))
  | .relay u => .const (decide (r=u))

private theorem backwardEdge_eval {n b : ℕ} (x : Fin n → Bool)
    (v : HolzerBranchNode n b) (r : Fin b) :
    (backwardEdge v r).eval x = true ↔ HolzerBranchStep x v r := by
  cases v with
  | query i l u =>
      cases hx : x i <;>
        simp [backwardEdge,HolzerFormula.eval,HolzerBranchStep,hx]
  | split l u => simp [backwardEdge,HolzerFormula.eval,HolzerBranchStep]
  | relay u => simp [backwardEdge,HolzerFormula.eval,HolzerBranchStep]

private theorem backwardEdge_depth {n b : ℕ}
    (v : HolzerBranchNode n b) (r : Fin b) :
    (backwardEdge v r).depth ≤ 3 := by
  cases v <;> simp [backwardEdge, HolzerFormula.depth]

private def backwardLeaf {n : ℕ} (B : HolzerLayeredProgram n)
    (a len : ℕ) (s r : Fin B.width) : HolzerFormula n :=
  if len=0 then .const (decide (r=s))
  else if h : a < B.depth then backwardEdge (B.nodes ⟨a,h⟩ s) r
  else .const false

private theorem backwardLeaf_depth {n : ℕ} (B : HolzerLayeredProgram n)
    (a len : ℕ) (s r : Fin B.width) :
    (backwardLeaf B a len s r).depth ≤ 3 := by
  unfold backwardLeaf
  split
  · exact Nat.zero_le _
  · split
    · exact backwardEdge_depth _ _
    · exact Nat.zero_le _

private theorem backwardLeaf_eval {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (a len : ℕ) (s r : Fin B.width)
    (hsmall : len ≤ 1) (hbound : a+len ≤ B.depth) :
    (backwardLeaf B a len s r).eval x = true ↔
      HolzerIntervalReach B x a s len r := by
  cases len with
  | zero => simp [backwardLeaf,HolzerFormula.eval,HolzerIntervalReach]
  | succ len =>
      have he : len = 0 := by omega
      subst len
      have ha : a < B.depth := by omega
      rw [backwardLeaf,if_neg (by decide : (1 : ℕ) ≠ 0),dif_pos ha,
        backwardEdge_eval]
      constructor
      · intro hs
        exact ⟨ha,s,rfl,hs⟩
      · rintro ⟨_h,u,hu,hs⟩
        change u = s at hu
        subst u
        exact hs

private def backwardFuel {n : ℕ} (B : HolzerLayeredProgram n) :
    ℕ → ℕ → ℕ → Fin B.width → Fin B.width → HolzerFormula n
  | 0,a,len,s,r => backwardLeaf B a len s r
  | h+1,a,len,s,r =>
      if len ≤ 1 then backwardLeaf B a len s r
      else backwardOr (fun u =>
        .conj (backwardFuel B h a (len/2) s u)
          (backwardFuel B h (a+len/2) (len-len/2) u r))
        (backwardSlots B.width)

private theorem backwardFuel_eval {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (h a len : ℕ) (s r : Fin B.width)
    (hcap : len ≤ 2^h) (hbound : a+len ≤ B.depth) :
    (backwardFuel B h a len s r).eval x = true ↔
      HolzerIntervalReach B x a s len r := by
  induction h generalizing a len s r with
  | zero =>
      have hsmall : len ≤ 1 := by simpa only [pow_zero] using hcap
      exact backwardLeaf_eval B x a len s r hsmall hbound
  | succ h ih =>
      by_cases hsmall : len ≤ 1
      · rw [backwardFuel,if_pos hsmall]
        exact backwardLeaf_eval B x a len s r hsmall hbound
      · rw [backwardFuel,if_neg hsmall,backwardOr_eval]
        have hp : len ≤ 2^h*2 := by simpa only [pow_succ] using hcap
        have hm : len/2 ≤ 2^h := by omega
        have hr : len-len/2 ≤ 2^h := by omega
        have hleft : a+len/2 ≤ B.depth := by omega
        have hright : a+len/2+(len-len/2) ≤ B.depth := by omega
        have hsum : len/2+(len-len/2) = len := by omega
        have hterm (u : Fin B.width) :
            (HolzerFormula.conj (backwardFuel B h a (len/2) s u)
              (backwardFuel B h (a+len/2) (len-len/2) u r)).eval x = true ↔
              HolzerIntervalReach B x a s (len/2) u ∧
                HolzerIntervalReach B x (a+len/2) u (len-len/2) r := by
          change ((backwardFuel B h a (len/2) s u).eval x &&
            (backwardFuel B h (a+len/2) (len-len/2) u r).eval x) = true ↔ _
          rw [Bool.and_eq_true_iff,ih a (len/2) s u hm hleft,
            ih (a+len/2) (len-len/2) u r hr hright]
        constructor
        · rintro ⟨u,_,hu⟩
          have he := (holzerIntervalReach_append B x a (len/2) (len-len/2) s r).mpr
            ⟨u,(hterm u).mp hu⟩
          rwa [hsum] at he
        · intro he
          have he' : HolzerIntervalReach B x a s (len/2+(len-len/2)) r := by
            rw [hsum]
            exact he
          obtain ⟨u,hu,hv⟩ :=
            (holzerIntervalReach_append B x a (len/2) (len-len/2) s r).mp he'
          exact ⟨u,backwardSlots_mem B.width u,(hterm u).mpr ⟨hu,hv⟩⟩

private theorem backwardFuel_depth {n : ℕ} (B : HolzerLayeredProgram n)
    (h a len : ℕ) (s r : Fin B.width) :
    (backwardFuel B h a len s r).depth ≤ 3+(B.width+1)*h := by
  induction h generalizing a len s r with
  | zero =>
      change (backwardLeaf B a len s r).depth ≤ 3
      exact backwardLeaf_depth B a len s r
  | succ h ih =>
      by_cases hsmall : len ≤ 1
      · rw [backwardFuel,if_pos hsmall]
        exact (backwardLeaf_depth B a len s r).trans (by omega)
      · rw [backwardFuel,if_neg hsmall]
        have hterm (u : Fin B.width) :
            (HolzerFormula.conj (backwardFuel B h a (len/2) s u)
              (backwardFuel B h (a+len/2) (len-len/2) u r)).depth ≤
              3+(B.width+1)*h+1 := by
          change max _ _ + 1 ≤ 3+(B.width+1)*h+1
          exact Nat.add_le_add (max_le (ih a (len/2) s u)
            (ih (a+len/2) (len-len/2) u r)) le_rfl
        have hd := backwardOr_depth
          (fun u => .conj (backwardFuel B h a (len/2) s u)
            (backwardFuel B h (a+len/2) (len-len/2) u r))
          (backwardSlots B.width) (3+(B.width+1)*h+1)
          (fun u _ => hterm u)
        simp only [backwardSlots,List.length_ofFn] at hd
        calc
          _ ≤ 3+(B.width+1)*h+1+B.width := hd
          _ = _ := by rw [Nat.mul_succ]; omega

/-- Holzer, Theorem 5(2): the interval formula with enough midpoint
recursion levels for its length, including intervals of length zero. -/
def holzerIntervalFormula {n : ℕ} (B : HolzerLayeredProgram n)
    (a len : ℕ) (s r : Fin B.width) : HolzerFormula n :=
  backwardFuel B (Nat.log 2 len+1) a len s r

/-- Holzer, Theorem 5(2): the interval formula decides exactly
the interval reachability relation on every assignment. -/
theorem holzerIntervalFormula_eval {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (a len : ℕ) (s r : Fin B.width)
    (hbound : a+len ≤ B.depth) :
    (holzerIntervalFormula B a len s r).eval x = true ↔
      HolzerIntervalReach B x a s len r :=
  backwardFuel_eval B x (Nat.log 2 len+1) a len s r
    (Nat.lt_pow_succ_log_self Nat.one_lt_two len).le hbound

/-- Holzer, Theorem 5(2): formula depth is logarithmic in the
interval length, with coefficient depending only on program width. -/
theorem holzerIntervalFormula_depth {n : ℕ} (B : HolzerLayeredProgram n)
    (a len : ℕ) (s r : Fin B.width) :
    (holzerIntervalFormula B a len s r).depth ≤
      (B.width+4)*(Nat.log 2 len+1) := by
  calc
    _ ≤ 3+(B.width+1)*(Nat.log 2 len+1) :=
      backwardFuel_depth B (Nat.log 2 len+1) a len s r
    _ ≤ 3*(Nat.log 2 len+1)+(B.width+1)*(Nat.log 2 len+1) :=
      Nat.add_le_add (by omega) le_rfl
    _ = _ := by ring

noncomputable section

/-- Holzer, Theorem 5(2): the disjunction of reachability formulas
for the accepting slots at depth exhaustion. An empty accepting
set gives the constant false formula. -/
def holzerBPFormula {n : ℕ} (B : HolzerLayeredProgram n) : HolzerFormula n :=
  backwardOr (fun s => holzerIntervalFormula B 0 B.depth B.start s) B.final.toList

/-- Holzer, Theorem 5(2): the compiled formula and branching program
accept exactly the same assignments, including existential splits. -/
theorem holzerBPFormula_eval {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) :
    (holzerBPFormula B).eval x = true ↔ HolzerBPAccepts B x := by
  rw [holzerBPFormula,backwardOr_eval]
  constructor
  · rintro ⟨s,hs,he⟩
    have hr := (holzerIntervalFormula_eval B x 0 B.depth B.start s (by omega)).mp he
    exact ⟨s,(holzerIntervalReach_start B x B.depth s).mp hr,
      Finset.mem_toList.mp hs⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨s,Finset.mem_toList.mpr hf,
      (holzerIntervalFormula_eval B x 0 B.depth B.start s (by omega)).mpr
        ((holzerIntervalReach_start B x B.depth s).mpr hs)⟩

/-- Holzer, Theorem 5(2): the disjunction over accepting slots adds
at most the width to the interval depth bound. -/
theorem holzerBPFormula_depth {n : ℕ} (B : HolzerLayeredProgram n) :
    (holzerBPFormula B).depth ≤ (2*B.width+4)*(Nat.log 2 B.depth+1) := by
  let A := Nat.log 2 B.depth+1
  have hA : 1 ≤ A := by dsimp [A]; omega
  have h := backwardOr_depth (fun s => holzerIntervalFormula B 0 B.depth B.start s)
    B.final.toList ((B.width+4)*A)
    (fun s _ => holzerIntervalFormula_depth B 0 B.depth B.start s)
  have hcard : B.final.toList.length ≤ B.width := by
    rw [Finset.length_toList]
    have hc := Finset.card_le_univ B.final
    rw [Fintype.card_fin] at hc
    exact hc
  have hmul := Nat.mul_le_mul_left B.width hA
  rw [Nat.mul_one] at hmul
  change (holzerBPFormula B).depth ≤ (2*B.width+4)*A
  calc
    _ ≤ (B.width+4)*A+B.final.toList.length := h
    _ ≤ (B.width+4)*A+B.width := Nat.add_le_add le_rfl hcard
    _ ≤ (B.width+4)*A+B.width*A := Nat.add_le_add le_rfl hmul
    _ = _ := by ring

/-- Holzer, Theorem 5(2): a polynomial depth bound yields a
logarithmic bound on the number of midpoint recursion levels.
The estimate also holds when the actual depth is zero. -/
theorem holzerBarrington_log_bound (d D n e : ℕ)
    (hd : d ≤ D*(n+1)^e) :
    Nat.log 2 d ≤ Nat.log 2 D+e*(Nat.log 2 (n+1)+1) := by
  let A := Nat.log 2 (n+1)+1
  let H := Nat.log 2 D+1
  have hD : D < 2^H := Nat.lt_pow_succ_log_self Nat.one_lt_two D
  have hX : n+1 < 2^A := Nat.lt_pow_succ_log_self Nat.one_lt_two (n+1)
  have hp : (n+1)^e ≤ (2^A)^e := Nat.pow_le_pow_left hX.le e
  have hlt : d < 2^(H+A*e) := by
    calc
      d ≤ D*(n+1)^e := hd
      _ < 2^H*(n+1)^e :=
        Nat.mul_lt_mul_of_pos_right hD (Nat.pow_pos (Nat.succ_pos n))
      _ ≤ 2^H*(2^A)^e := Nat.mul_le_mul_left _ hp
      _ = _ := by rw [← pow_mul,← pow_add]
  have hne : H+A*e ≠ 0 := by dsimp [H]; omega
  have hlog := Nat.log_lt_of_lt_pow' hne hlt
  change Nat.log 2 d < Nat.log 2 D+1+A*e at hlog
  change Nat.log 2 d ≤ Nat.log 2 D+e*A
  rw [Nat.mul_comm e A]
  omega

private theorem backwardFamily_log (d D n e : ℕ)
    (hd : d ≤ D*(n+1)^e) :
    Nat.log 2 d+1 ≤ (Nat.log 2 D+e+1)*(Nat.log 2 (n+1)+1) := by
  let A := Nat.log 2 (n+1)+1
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hlog := holzerBarrington_log_bound d D n e hd
  have hmul := Nat.mul_le_mul_left (Nat.log 2 D+1) hA
  rw [Nat.mul_one] at hmul
  change Nat.log 2 d+1 ≤ (Nat.log 2 D+e+1)*A
  calc
    _ ≤ (Nat.log 2 D+1)+e*A := by
      change Nat.log 2 d ≤ Nat.log 2 D+e*A at hlog
      omega
    _ ≤ (Nat.log 2 D+1)*A+e*A := Nat.add_le_add hmul le_rfl
    _ = _ := by ring

/-- Holzer, Theorem 5(2), backward half of the cited Barrington
characterization: every constant-width, polynomial-depth layered
branching-program family admits logarithmic-depth Boolean formulas.
The proof applies to nondeterministic programs directly. -/
theorem HolzerBarringtonBackwardStatement_holds : HolzerBarringtonBackwardStatement := by
  intro L hL
  obtain ⟨B,C,D,e,_hC,_hD,hB,hLang⟩ := hL
  refine ⟨fun n => holzerBPFormula (B n),
    (2*C+4)*(Nat.log 2 D+e+1),?_,?_⟩
  · intro n
    have hw : 2*(B n).width+4 ≤ 2*C+4 := by
      have h := (hB n).1
      omega
    have ht := backwardFamily_log (B n).depth D n e (hB n).2.1
    calc
      _ ≤ (2*(B n).width+4)*(Nat.log 2 (B n).depth+1) :=
        holzerBPFormula_depth (B n)
      _ ≤ (2*C+4)*((Nat.log 2 D+e+1)*(Nat.log 2 (n+1)+1)) :=
        Nat.mul_le_mul hw ht
      _ = _ := (Nat.mul_assoc _ _ _).symm
  · intro w
    exact (hLang w).trans (holzerBPFormula_eval (B w.length) (HolzerBPInput w)).symm

end

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerIntervalReach_append
#print axioms Agafonov.Holzer.holzerIntervalReach_start
#print axioms Agafonov.Holzer.holzerIntervalFormula_eval
#print axioms Agafonov.Holzer.holzerIntervalFormula_depth
#print axioms Agafonov.Holzer.holzerBPFormula_eval
#print axioms Agafonov.Holzer.holzerBPFormula_depth
#print axioms Agafonov.Holzer.holzerBarrington_log_bound
#print axioms Agafonov.Holzer.HolzerBarringtonBackwardStatement_holds
