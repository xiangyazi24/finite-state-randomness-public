import Agafonov.Holzer.UnaryDiag
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Numerical codes and view indices for unary tables

The code of a unary table starts with a state-count field. The other results
relate view indices and decoded tables to the runs used in Holzer's Theorem 17.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

private theorem pow_ones_sub_one_le (x : ℕ) : 2 ^ ones x - 1 ≤ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [ones]
    by_cases hx : x % 2 = 1
    · rw [dif_pos hx, pow_succ]
      have h := ih (x / 2) (by omega)
      have hp : 1 ≤ (2 : ℕ) ^ ones (x / 2) := Nat.one_le_two_pow
      omega
    · rw [dif_neg hx]
      simp

/-- An odd code has `codeQ e + 1` consecutive one bits at its low end. -/
theorem pow_codeQ_succ_sub_one_le {e : ℕ} (he : Odd e) : 2 ^ (codeQ e + 1) - 1 ≤ e := by
  have h : 2 ^ codeQ e - 1 ≤ e / 2 := pow_ones_sub_one_le (e / 2)
  have hp : 1 ≤ (2 : ℕ) ^ codeQ e := Nat.one_le_two_pow
  obtain ⟨j, hj⟩ := he
  rw [pow_succ]
  omega

/-- A positive code bounds the binary range of its decoded state field. -/
theorem pow_codeQ_le {e : ℕ} (he : 0 < e) : 2 ^ codeQ e ≤ e := by
  have h : 2 ^ codeQ e - 1 ≤ e / 2 := pow_ones_sub_one_le (e / 2)
  omega

/-- Splitting off the least significant trit of a view index
(Holzer, 2002, Theorem 17). -/
private theorem viewIdx_succ {k : ℕ} (v : Fin (k + 1) → Fin 3) :
    viewIdx v =
      (v 0).val + 3 * viewIdx (fun i : Fin k => v i.succ) := by
  simp only [viewIdx, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Every k-trit view has an index in the prescribed range
(Holzer, 2002, Theorem 17). -/
theorem viewIdx_lt (k : ℕ) (v : Fin k → Fin 3) :
    viewIdx v < 3 ^ k := by
  induction k with
  | zero =>
      simp [viewIdx]
  | succ k ih =>
      rw [viewIdx_succ]
      have hfirst : (v 0).val < 3 := (v 0).isLt
      have htail := ih (fun i : Fin k => v i.succ)
      rw [pow_succ]
      omega

/-- The base-three view index determines every head's view
(Holzer, 2002, Theorem 17). -/
theorem viewIdx_inj (k : ℕ) {v w : Fin k → Fin 3}
    (h : viewIdx v = viewIdx w) : v = w := by
  induction k with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      rw [viewIdx_succ, viewIdx_succ] at h
      have hfirst : (v 0).val = (w 0).val := by
        have hv := (v 0).isLt
        have hw := (w 0).isLt
        omega
      have htail :
          viewIdx (fun i : Fin k => v i.succ) =
            viewIdx (fun i : Fin k => w i.succ) := by
        omega
      have hzero : v 0 = w 0 := Fin.ext hfirst
      have hrest := ih htail
      funext i
      refine Fin.cases ?_ ?_ i
      · exact hzero
      · intro j
        exact congrFun hrest j

/-- The table step depends only on its action function, not on its
final-state bits or state-count metadata. -/
private theorem stepS_congr {k : ℕ} (N : ℕ) (t t' : Sim.Tab k)
    (ha : ∀ s v, t.act s v = t'.act s v) (c : Sim.Cfg k) :
    Sim.stepS N t c = Sim.stepS N t' c := by
  cases c with
  | mk s x =>
      simp [Sim.stepS, ha]

/-- Runs with identical action functions agree at every time
(Holzer, 2002, §2). -/
private theorem runS_congr {k : ℕ} (N : ℕ) (t t' : Sim.Tab k)
    (ha : ∀ s v, t.act s v = t'.act s v) :
    ∀ n c, Sim.runS N t c n = Sim.runS N t' c n := by
  have hs : Sim.stepS N t = Sim.stepS N t' := by
    funext c
    exact stepS_congr N t t' ha c
  intro n
  induction n with
  | zero =>
      intro c
      rfl
  | succ n ih =>
      intro c
      change (Sim.runS N t c n).bind (Sim.stepS N t) =
        (Sim.runS N t' c n).bind (Sim.stepS N t')
      rw [ih c, hs]

/-- A run value at a fixed time is unique because the run evaluator
is a function (Holzer, 2002, §2). -/
theorem runS_unique {k : ℕ} (N : ℕ) (t : Sim.Tab k)
    (c : Sim.Cfg k) (n : ℕ) {d e : Sim.Cfg k}
    (hd : Sim.runS N t c n = some d)
    (he : Sim.runS N t c n = some e) : d = e := by
  rw [hd] at he
  exact Option.some.inj he

/-- A blocked configuration cannot have a positive-length run
(Holzer, 2002, §2). -/
private theorem runS_blocked_pos {k : ℕ} (N : ℕ) (t : Sim.Tab k)
    (c : Sim.Cfg k) (hstop : Sim.stepS N t c = none) :
    ∀ n, 0 < n → Sim.runS N t c n = none := by
  have key : ∀ n, Sim.runS N t c (n + 1) = none := by
    intro n
    induction n with
    | zero =>
        show (some c).bind (Sim.stepS N t) = none
        exact hstop
    | succ n ih =>
        show (Sim.runS N t c (n + 1)).bind (Sim.stepS N t) = none
        rw [ih]
        rfl
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact key m

/-- Splitting a run into two consecutive time intervals
(Holzer, 2002, §2). -/
private theorem runS_add {k : ℕ} (N : ℕ) (t : Sim.Tab k)
    (c : Sim.Cfg k) (m n : ℕ) :
    Sim.runS N t c (m + n) =
      (Sim.runS N t c m).bind
        (fun d => Sim.runS N t d n) := by
  induction n with
  | zero =>
      simp [Sim.runS]
  | succ n ih =>
      rw [Nat.add_succ]
      simp only [Sim.runS, ih, Option.bind_assoc]

/-- A blocked endpoint prevents every strictly later run from
starting at the same initial configuration (Holzer, 2002, §2). -/
theorem runS_blocked_no_later {k : ℕ} (N : ℕ) (t : Sim.Tab k)
    (c₀ c : Sim.Cfg k) (n m : ℕ)
    (hrun : Sim.runS N t c₀ n = some c)
    (hstop : Sim.stepS N t c = none) (hnm : n < m) :
    Sim.runS N t c₀ m = none := by
  rw [show m = n + (m - n) by omega, runS_add, hrun]
  simp only [Option.bind_some]
  exact runS_blocked_pos N t c hstop (m - n) (by omega)

/-- Every state reached by a table satisfying TabOk is in range
(Holzer, 2002, Theorem 17). -/
private theorem runS_state_lt {k : ℕ} (N : ℕ) (t : Sim.Tab k)
    (ht : TabOk t) :
    ∀ n c, Sim.runS N t (0, fun _ => 1) n = some c → c.1 < t.q := by
  intro n
  induction n with
  | zero =>
      intro c hc
      have hcfg : c = (0, fun _ : Fin k => 1) := (Option.some.inj hc).symm
      rw [hcfg]
      exact ht.1
  | succ n ih =>
      intro c hc
      change
        (Sim.runS N t (0, fun _ => 1) n).bind (Sim.stepS N t) = some c
        at hc
      cases hprev : Sim.runS N t (0, fun _ => 1) n with
      | none =>
          simp [hprev] at hc
      | some d =>
          have hstep : Sim.stepS N t d = some c := by
            simpa [hprev] using hc
          unfold Sim.stepS at hstep
          cases hact : t.act d.1 (fun i => vw N (d.2 i)) with
          | none =>
              simp [hact] at hstep
          | some a =>
              rcases a with ⟨s', mv⟩
              by_cases hlegal : Legal N mv d.2
              · simp [hact, hlegal] at hstep
                have hstate : c.1 = s' := by rw [← hstep]
                rw [hstate]
                exact ht.2.1 d.1 (fun i => vw N (d.2 i)) s' mv hact
              · simp [hact, hlegal] at hstep

/-- Runs and deadlock configurations are invariant under equality
of the pure action functions (Holzer, 2002, §2). -/
theorem blocksNon_congr {k : ℕ} (N : ℕ) {t t' : Sim.Tab k}
    (ht : TabOk t) (_hq : t.q = t'.q)
    (ha : ∀ s v, t.act s v = t'.act s v)
    (hf : ∀ s, s < t.q → t.fin s = t'.fin s) :
    BlocksNon N t ↔ BlocksNon N t' := by
  constructor
  · rintro ⟨n, c, hrun, hstop, hfin⟩
    have hstate := runS_state_lt N t ht n c hrun
    have hrun' :
        Sim.runS N t' (0, fun _ => 1) n = some c := by
      rw [← runS_congr N t t' ha n (0, fun _ => 1)]
      exact hrun
    have hstop' : Sim.stepS N t' c = none := by
      rw [← stepS_congr N t t' ha c]
      exact hstop
    have hfin' : t'.fin c.1 = false := by
      rw [← hf c.1 hstate]
      exact hfin
    exact ⟨n, c, hrun', hstop', hfin'⟩
  · rintro ⟨n, c, hrun, hstop, hfin⟩
    have hrunT :
        Sim.runS N t (0, fun _ => 1) n = some c := by
      rw [runS_congr N t t' ha n (0, fun _ => 1)]
      exact hrun
    have hstate := runS_state_lt N t ht n c hrunT
    have hstopT : Sim.stepS N t c = none := by
      rw [stepS_congr N t t' ha c]
      exact hstop
    have hfinT : t.fin c.1 = false := by
      rw [hf c.1 hstate]
      exact hfin
    exact ⟨n, c, hrunT, hstopT, hfinT⟩

/-- Final-state deadlock acceptance is invariant under equality of
the action functions and valid-state final bits
(Holzer, 2002, §2). -/
theorem accTab_congr {k : ℕ} (N : ℕ) {t t' : Sim.Tab k}
    (ht : TabOk t) (_hq : t.q = t'.q)
    (ha : ∀ s v, t.act s v = t'.act s v)
    (hf : ∀ s, s < t.q → t.fin s = t'.fin s) :
    AccTab N t ↔ AccTab N t' := by
  constructor
  · rintro ⟨n, c, hrun, hstop, hfin⟩
    have hstate := runS_state_lt N t ht n c hrun
    have hrun' :
        Sim.runS N t' (0, fun _ => 1) n = some c := by
      rw [← runS_congr N t t' ha n (0, fun _ => 1)]
      exact hrun
    have hstop' : Sim.stepS N t' c = none := by
      rw [← stepS_congr N t t' ha c]
      exact hstop
    have hfin' : t'.fin c.1 = true := by
      rw [← hf c.1 hstate]
      exact hfin
    exact ⟨n, c, hrun', hstop', hfin'⟩
  · rintro ⟨n, c, hrun, hstop, hfin⟩
    have hrunT :
        Sim.runS N t (0, fun _ => 1) n = some c := by
      rw [runS_congr N t t' ha n (0, fun _ => 1)]
      exact hrun
    have hstate := runS_state_lt N t ht n c hrunT
    have hstopT : Sim.stepS N t c = none := by
      rw [stepS_congr N t t' ha c]
      exact hstop
    have hfinT : t.fin c.1 = true := by
      rw [hf c.1 hstate]
      exact hfin
    exact ⟨n, c, hrunT, hstopT, hfinT⟩

/-- A halting table run ends either in a final or in a nonfinal state
(Holzer, 2002, Theorem 17). -/
theorem accTab_or_blocks {k : ℕ} (N : ℕ) (t : Sim.Tab k)
    (_ht : TabOk t)
    (hhalt : ∃ n c, Sim.runS N t (0, fun _ => 1) n = some c ∧
      Sim.stepS N t c = none) :
    AccTab N t ∨ BlocksNon N t := by
  rcases hhalt with ⟨n, c, hrun, hstop⟩
  cases hfin : t.fin c.1 with
  | false =>
      exact Or.inr ⟨n, c, hrun, hstop, hfin⟩
  | true =>
      exact Or.inl ⟨n, c, hrun, hstop, hfin⟩

/-- A deterministic table run cannot be both final-blocked and
nonfinal-blocked (Holzer, 2002, §2). -/
theorem accTab_not_blocks {k : ℕ} (N : ℕ) (t : Sim.Tab k) :
    ¬ (AccTab N t ∧ BlocksNon N t) := by
  rintro ⟨⟨n, c, hrun, hstop, hfin⟩, ⟨m, d, hrun', hstop', hfin'⟩⟩
  by_cases hnm : n = m
  · subst m
    have hcd := runS_unique N t (0, fun _ => 1) n hrun hrun'
    subst d
    rw [hfin] at hfin'
    cases hfin'
  · rcases lt_or_gt_of_ne hnm with hlt | hlt
    · have hnone := runS_blocked_no_later N t
        (0, fun _ => 1) c n m hrun hstop hlt
      rw [hrun'] at hnone
      cases hnone
    · have hnone := runS_blocked_no_later N t
        (0, fun _ => 1) d m n hrun' hstop' hlt
      rw [hrun] at hnone
      cases hnone

#print axioms pow_codeQ_succ_sub_one_le
#print axioms pow_codeQ_le

end Agafonov.Holzer.Diag
