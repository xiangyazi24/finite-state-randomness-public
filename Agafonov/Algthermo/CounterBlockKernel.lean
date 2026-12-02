import Agafonov.Algthermo.CounterBlockTrace
import Agafonov.Algthermo.FiniteTurnControl
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Local block prediction by bounded counters

A block starts at the actual betting snapshot. Restarting there and
clipping at the decrement budget preserves every later betting snapshot
within the block, for either timing convention.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

/-- The configuration at a specified betting snapshot. -/
def counterReadState {m : ℕ} (G : CounterGambler m) (w : Word) (r : ℕ) :
    Fin G.states × (Fin m → ℕ) :=
  (G.toCounterMachine.control.snapshot G.timing w r).getD
    G.toCounterMachine.control.initial

/-- The machine time of the specified betting snapshot. -/
def counterReadTime {m : ℕ} (G : CounterGambler m) (w : Word) (r : ℕ) : ℕ :=
  (G.toCounterMachine.control.time G.timing w r).getD 0

/-- A positive mass entails defined betting snapshots at every rank. -/
theorem counterMass_defined {m : ℕ} (G : CounterGambler m) (w : Word)
    (h : 0 < G.wordMass w) : G.toCounterMachine.control.Defined G.timing w := by
  by_cases hd : G.toCounterMachine.control.Defined G.timing w
  · exact hd
  · unfold CounterGambler.wordMass mass at h
    rw [if_neg hd] at h
    exact (lt_irrefl _ h).elim

/-- Defined betting snapshots are their earliest eligible traces. -/
theorem counterRead_data {m : ℕ} (G : CounterGambler m) (w : Word)
    (hd : G.toCounterMachine.control.Defined G.timing w)
    (r : ℕ) (hr : r ≤ w.length) :
    let M := G.toCounterMachine.control
    M.snapshot G.timing w r = some (counterReadState G w r) ∧
      M.trace w (counterReadTime G w r) = some (counterReadState G w r,r) ∧
      (G.timing = .late → M.silent (counterReadState G w r) = false) ∧
      ∀ t, M.atSnapshot G.timing w r t → counterReadTime G w r ≤ t := by
  let M := G.toCounterMachine.control
  obtain ⟨t,_,ht⟩ := Control.time_spec_of_snapshot_some M G.timing w r (hd r hr)
  have he : ∃ u, M.atSnapshot G.timing w r u := ⟨t,ht⟩
  obtain ⟨z,hz,hs⟩ := Nat.find_spec he
  have hmin (u : ℕ) (hu : M.atSnapshot G.timing w r u) : Nat.find he ≤ u :=
    Nat.find_min' he hu
  have htime : M.time G.timing w r = some (Nat.find he) := by
    unfold Control.time
    rw [dif_pos he]
  have hsnap : M.snapshot G.timing w r = some z :=
    Control.snapshot_eq_first_candidate M G.timing w r (Nat.find he)
      z hz hs hmin
  have hc : counterReadState G w r = z :=
    congrArg (fun o : Option (Fin G.states × (Fin m → ℕ)) => o.getD M.initial) hsnap
  have ht' : counterReadTime G w r = Nat.find he :=
    congrArg (fun o : Option ℕ => o.getD 0) htime
  change M.snapshot G.timing w r = some (counterReadState G w r) ∧
    M.trace w (counterReadTime G w r) = some (counterReadState G w r,r) ∧
    (G.timing = .late → M.silent (counterReadState G w r) = false) ∧
    ∀ u, M.atSnapshot G.timing w r u → counterReadTime G w r ≤ u
  rw [hc,ht']
  exact ⟨hsnap,hz,hs,hmin⟩

private theorem restarted_trace_segment {m : ℕ} (M : CounterMachine m)
    (x : Tape) (n a k t d : ℕ) (hn : a+k ≤ n)
    (q : Fin M.states) (v : Fin m → ℕ)
    (p : Fin M.states) (u : Fin m → ℕ)
    (ht : M.control.trace (prefixList x n) t = some ((q,v),a))
    (hd : M.control.trace (prefixList x n) (t+d) = some ((p,u),a+k)) :
    ∀ j ≤ d, ∃ z : Fin M.states × (Fin m → ℕ), ∃ r : ℕ,
      M.control.trace (prefixList x n) (t+j) = some (z,r) ∧
      (counterStartControl M q v).trace (prefixList (fun i => x (a+i)) k) j =
        some (z,r-a) := by
  let W := prefixList x n
  let V := prefixList (fun i => x (a+i)) k
  let R := counterStartControl M q v
  change ∀ j ≤ d, ∃ z : Fin M.states × (Fin m → ℕ), ∃ r : ℕ,
    M.control.trace W (t+j) = some (z,r) ∧
      R.trace V j = some (z,r-a)
  intro j
  induction j with
  | zero =>
      intro _
      refine ⟨(q,v),a,?_,?_⟩
      · simpa only [Nat.add_zero] using ht
      · change some ((q,v),0) = some ((q,v),a-a)
        rw [Nat.sub_self]
  | succ j ih =>
      intro hj
      obtain ⟨z,r,hz,hlocal⟩ := ih (by omega)
      obtain ⟨z',r',hz'⟩ := Control.trace_exists_before M.control W
        (show t+(j+1) ≤ t+d by omega) hd
      have hlo : a ≤ r := Control.trace_rank_order M.control W
        (show t ≤ t+j by omega) ht hz
      have hhi : r' ≤ a+k := Control.trace_rank_order M.control W
        (show t+(j+1) ≤ t+d by omega) hz' hd
      refine ⟨z',r',hz',?_⟩
      have hnext : M.control.trace W (t+j+1) = some (z',r') := by
        simpa only [Nat.add_assoc] using hz'
      rcases Control.trace_adjacent_cases M.control W (t+j) z z' r r'
        hz hnext with H | H
      · obtain ⟨hs,ha,hr⟩ := H
        have hsil : R.silent z = true := hs
        have hadv : R.advance z none = some z' := ha
        rw [hr]
        simp [Control.trace,hlocal,hsil,hadv]
      · obtain ⟨hs,b,hb,ha,hr⟩ := H
        have hrn : r < n := by omega
        have hrk : r-a < k := by omega
        have hread : W[r]? = some (x r) := by
          simp [W,prefixList,hrn]
        have he : x r = b := Option.some.inj (hread.symm.trans hb)
        have hread' : V[r-a]? = some b := by
          have h : V[r-a]? = some (x (a+(r-a))) := by
            simp [V,prefixList,hrk]
          rw [Nat.add_sub_of_le hlo,he] at h
          exact h
        have hsil : R.silent z = false := hs
        have hadv : R.advance z (some b) = some z' := ha
        rw [hr,show r+1-a = r-a+1 by omega]
        simp [Control.trace,hlocal,hsil,hread',hadv]

/-- A block wager uses the entire consumed local word, not the
unread part of the block. An undefined local snapshot receives a
legal default wager; this completes the probability tree. -/
def counterBlockWager {m D : ℕ} (G : CounterGambler m)
    (z : Fin G.states × (Fin m → Fin (D+2))) (w : Word) : Wager :=
  match (counterStartControl G.toCounterMachine z.1
      (fun i => (z.2 i).val)).snapshot G.timing w w.length with
  | some c => G.bet c.1 (signs c.2)
  | none => G.bet G.start (fun _ => false)

/-- On a defined block, the clipped local prediction is exactly the
actual wager at every pre-read rank, including rank zero. -/
theorem counterBlockWager_agrees {m : ℕ} (G : CounterGambler m)
    (c : ℕ) (hc : G.toCounterMachine.control.Bounded c)
    (x : Tape) (n a k j : ℕ) (hblock : a+k ≤ n) (hj : j ≤ k)
    (hd : G.toCounterMachine.control.Defined G.timing (prefixList x n)) :
    let W := prefixList x n
    let z := counterReadState G W a
    let D := G.bound*((c+1)*(k+1))
    counterBlockWager G (D:=D) (z.1,finiteCounterClip D z.2)
        (prefixList (fun i => x (a+i)) j) =
      G.bet (counterReadState G W (a+j)).1
        (signs (counterReadState G W (a+j)).2) := by
  let M := G.toCounterMachine
  let W := prefixList x n
  let V := prefixList (fun i => x (a+i)) j
  let T := (c+1)*(k+1)
  let D := G.bound*T
  let z := counterReadState G W a
  let y := counterReadState G W (a+j)
  let t := counterReadTime G W a
  let u := counterReadTime G W (a+j)
  obtain ⟨_,ht,hs,_⟩ := counterRead_data G W hd a (by
    rw [show W.length = n from prefix_length x n]
    omega)
  obtain ⟨_,hu,hsu,humin⟩ := counterRead_data G W hd (a+j) (by
    rw [show W.length = n from prefix_length x n]
    omega)
  change M.control.trace W t = some (z,a) at ht
  change M.control.trace W u = some (y,a+j) at hu
  have htu : t ≤ u ∧ u-t ≤ T := by
    by_cases hjz : j = 0
    · have h : u = t := by
        dsimp only [u,t]
        rw [hjz,Nat.add_zero]
      rw [h]
      exact ⟨le_rfl,by omega⟩
    · have h := Control.bounded_snapshot_gap M.control c hc W G.timing a j t u
        (Nat.pos_of_ne_zero hjz) ⟨z,ht,hs⟩ ⟨y,hu,hsu⟩
      exact ⟨h.1,h.2.trans (Nat.mul_le_mul_left (c+1) (by omega))⟩
  have hut : M.control.trace W (t+(u-t)) = some (y,a+j) := by
    rwa [Nat.add_sub_of_le htu.1]
  let R := counterStartControl M z.1 (counterClip D z.2)
  have hsim (l : ℕ) (hl : l ≤ u-t) :
      ∃ p : Fin M.states, ∃ v v' : Fin m → ℕ, ∃ r : ℕ,
        M.control.trace W (t+l) = some ((p,v),r) ∧
        R.trace V l = some ((p,v'),r-a) ∧ signs v = signs v' := by
    obtain ⟨s,r,hs',hlocal⟩ := restarted_trace_segment M x n a j t (u-t)
      (by omega) z.1 z.2 y.1 y.2 ht hut l hl
    obtain ⟨v',hv',hsg⟩ := counterStartTrace_clip M T z.1 z.2 V l
      (hl.trans htu.2) s.1 s.2 (r-a) hlocal
    exact ⟨s.1,s.2,v',r,hs',hv',hsg⟩
  obtain ⟨p,v,v',r,hend,hlocal,hsg⟩ := hsim (u-t) le_rfl
  have he : ((p,v),r) = (y,a+j) := Option.some.inj (hend.symm.trans hut)
  have hpv : (p,v) = y := congrArg Prod.fst he
  have hr : r = a+j := congrArg Prod.snd he
  have hp : p = y.1 := congrArg Prod.fst hpv
  have hv : v = y.2 := congrArg Prod.snd hpv
  subst r
  subst p
  subst v
  rw [show a+j-a = j by omega] at hlocal
  have hsnap : R.snapshot G.timing V j = some (y.1,v') := by
    apply Control.snapshot_eq_first_candidate R G.timing V j (u-t)
      (y.1,v') hlocal
    · intro hτ
      have heq : R.silent (y.1,v') = M.control.silent y := by
        change (M.table y.1 (signs v') none).isSome =
          (M.table y.1 (signs y.2) none).isSome
        rw [← hsg]
      exact heq.trans (hsu hτ)
    · intro l hl
      by_cases hlt : l ≤ u-t
      · obtain ⟨p',v₀,v₁,r',hglob,hloc,hsg'⟩ := hsim l hlt
        obtain ⟨b,hb,hbτ⟩ := hl
        have E : ((p',v₁),r'-a) = (b,j) := Option.some.inj (hloc.symm.trans hb)
        have hrl : a ≤ r' := Control.trace_rank_order M.control W
          (show t ≤ t+l by omega) ht hglob
        have hrr : r' = a+j := by
          have h := congrArg Prod.snd E
          omega
        have hstate : (p',v₁) = b := congrArg Prod.fst E
        have hactual : M.control.atSnapshot G.timing W (a+j) (t+l) := by
          refine ⟨(p',v₀),?_,?_⟩
          · simpa only [hrr] using hglob
          · intro hτ
            have hsil : M.control.silent (p',v₀) = R.silent (p',v₁) := by
              change (M.table p' (signs v₀) none).isSome =
                (M.table p' (signs v₁) none).isSome
              rw [hsg']
            rw [hsil,hstate]
            exact hbτ hτ
        have hle := humin (t+l) hactual
        change u ≤ t+l at hle
        omega
      · omega
  change counterBlockWager G (D:=D) (z.1,finiteCounterClip D z.2) V =
    G.bet y.1 (signs y.2)
  have hclip : (fun i : Fin m => (finiteCounterClip D z.2 i).val) =
      counterClip D z.2 :=
    funext (finiteCounterClip_value D z.2)
  have hrestart :
      counterStartControl G.toCounterMachine (z.1,finiteCounterClip D z.2).1
        (fun i => ((z.1,finiteCounterClip D z.2).2 i).val) = R := by
    change counterStartControl M z.1
      (fun i : Fin m => (finiteCounterClip D z.2 i).val) = R
    exact congrArg (counterStartControl M z.1) hclip
  unfold counterBlockWager
  rw [hrestart,show V.length = j from prefix_length _ _,hsnap]
  exact congrArg (G.bet y.1) hsg.symm

/-- A causal probability tree can be evaluated from any history. -/
def causalWagerMass (B : Word → Wager) (w : Word) : Word → ℝ
  | [] => 1
  | a::v => ((B w).weight a : ℝ) * causalWagerMass B (w++[a]) v

theorem causalWagerMass_nonneg (B : Word → Wager) (w v : Word) :
    0 ≤ causalWagerMass B w v := by
  induction v generalizing w with
  | nil => exact zero_le_one
  | cons a v ih =>
      exact mul_nonneg (by exact_mod_cast (B w).nonneg a) (ih (w++[a]))

/-- Completing undefined histories with legal wagers makes the
finite probability tree normalized, rather than merely subnormalized. -/
theorem causalWagerMass_sum (B : Word → Wager) (w : Word) (k : ℕ) :
    (∑ v : Fin k → Bit, causalWagerMass B w (List.ofFn v)) = 1 := by
  induction k generalizing w with
  | zero => simp [causalWagerMass]
  | succ k ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bit)).sum_comp]
      simp only [Fintype.sum_prod_type,Fin.consEquiv,Equiv.coe_fn_mk,
        List.ofFn_cons,causalWagerMass]
      simp_rw [← Finset.mul_sum,ih,mul_one]
      exact_mod_cast (B w).total

private theorem causalWagerMass_append (B : Word → Wager) (w u v : Word) :
    causalWagerMass B w (u++v) =
      causalWagerMass B w u * causalWagerMass B (w++u) v := by
  induction u generalizing w with
  | nil => simp [causalWagerMass]
  | cons a u ih =>
      change ((B w).weight a : ℝ) * causalWagerMass B (w++[a]) (u++v) =
        (((B w).weight a : ℝ) * causalWagerMass B (w++[a]) u) *
          causalWagerMass B (w++(a::u)) v
      rw [ih (w++[a]), show (w++[a])++u = w++(a::u) from List.append_assoc w [a] u,
        mul_assoc]

/-- The probability of a block is the product of its causal wagers. -/
theorem causalWagerMass_prefix (B : Word → Wager) (x : Tape) (k : ℕ) :
    causalWagerMass B [] (prefixList x k) =
      ∏ j : Fin k, ((B (prefixList x j.val)).weight (x j.val) : ℝ) := by
  induction k with
  | zero => simp [causalWagerMass]
  | succ k ih =>
      have he : prefixList x (k+1) = prefixList x k ++ [x k] := by
        calc
          _ = prefixList x k ++ prefixList (fun j => x (k+j)) 1 :=
            prefix_add x k 1
          _ = _ := by simp [prefixList]
      rw [he,causalWagerMass_append,ih,Fin.prod_univ_castSucc]
      change (∏ j : Fin k, ((B (prefixList x j.val)).weight (x j.val) : ℝ)) *
        (((B (prefixList x k)).weight (x k) : ℝ) * 1) =
        (∏ j : Fin k, ((B (prefixList x j.val)).weight (x j.val) : ℝ)) *
          ((B (prefixList x k)).weight (x k) : ℝ)
      rw [mul_one]

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.counterMass_defined
#print axioms Agafonov.Algthermo.Storage.counterRead_data
#print axioms Agafonov.Algthermo.Storage.counterBlockWager_agrees
#print axioms Agafonov.Algthermo.Storage.causalWagerMass_nonneg
#print axioms Agafonov.Algthermo.Storage.causalWagerMass_sum
#print axioms Agafonov.Algthermo.Storage.causalWagerMass_prefix
