module
public import Agafonov.Holzer.UnaryDiag
@[expose] public section

/-!
# The drained table (Holzer 2002, Theorem 17, totalization)

`tbar t` adds one state `drain` to a table `t`.  A blocked final configuration of `t` steps
(without moving) into `drain`; in `drain` every head that is not at the left marker moves one
cell left, and the table blocks when all heads sit at the left marker.  Hence `t` accepts iff
`tbar t` reaches the configuration `(drain, 0, ..., 0)`.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

variable {k : ℕ}

/-- A move vector is legal for a view vector. -/
def viewLegal (v m : Fin k → Fin 3) : Prop :=
  ∀ i, (v i = 0 → m i ≠ 0) ∧ (v i = 2 → m i ≠ 2)

instance (v m : Fin k → Fin 3) : Decidable (viewLegal v m) := by
  unfold viewLegal
  infer_instance

/-- The action of `t`, kept only when it is legal for the view. -/
def legalAct (t : Tab k) (s : ℕ) (v : Fin k → Fin 3) : Option (ℕ × (Fin k → Fin 3)) :=
  match t.act s v with
  | none => none
  | some (s', m) => if viewLegal v m then some (s', m) else none

/-- Entering the draining state from a final state. -/
def enterDrain (t : Tab k) (s : ℕ) : Option (ℕ × (Fin k → Fin 3)) :=
  if t.fin s = true then some (t.q, fun _ => 1) else none

/-- The sweeping action of the draining state. -/
def sweepAct (q : ℕ) (v : Fin k → Fin 3) : Option (ℕ × (Fin k → Fin 3)) :=
  if ∀ i, v i = 0 then none else some (q, fun i => if v i = 0 then 1 else 0)

/-- The drained table. -/
def tbar (t : Tab k) : Tab k where
  q := t.q + 1
  act s v :=
    if s < t.q then (legalAct t s v).or (enterDrain t s)
    else if s = t.q then sweepAct t.q v else none
  fin s := decide (s = t.q)

theorem vw_eq_zero_iff (N x : ℕ) : vw N x = 0 ↔ x = 0 := by
  unfold vw
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

theorem vw_eq_two_iff {N : ℕ} (hN : 1 ≤ N) (x : ℕ) : vw N x = 2 ↔ x = N := by
  unfold vw
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · simp [h2]
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

theorem legal_iff_viewLegal {N : ℕ} (hN : 1 ≤ N) (m : Fin k → Fin 3) (x : Fin k → ℕ) :
    Legal N m x ↔ viewLegal (fun i => vw N (x i)) m := by
  unfold Legal viewLegal
  refine forall_congr' fun i => and_congr ?_ ?_
  · rw [vw_eq_zero_iff]
    exact ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩
  · rw [vw_eq_two_iff hN]
    exact ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩

theorem legal_stay (N : ℕ) (x : Fin k → ℕ) : Legal N (fun _ => (1 : Fin 3)) x :=
  fun _ => ⟨fun h => by
    have h' : (1 : Fin 3) = 0 := h
    exact absurd h' (by decide), fun h => by
    have h' : (1 : Fin 3) = 2 := h
    exact absurd h' (by decide)⟩

theorem mvp_stay (x : ℕ) : mvp (1 : Fin 3) x = x := by
  unfold mvp
  have h : (1 : Fin 3).val = 1 := rfl
  omega

theorem stepS_enter (N : ℕ) (t : Tab k) (c : Cfg k) :
    (match enterDrain t c.1 with
      | none => none
      | some (s', m) => if Legal N m c.2 then some (s', fun i => mvp (m i) (c.2 i)) else none) =
      if t.fin c.1 = true then some (t.q, c.2) else none := by
  unfold enterDrain
  by_cases hf : t.fin c.1 = true
  · simp only [hf, ite_true, legal_stay, mvp_stay]
  · simp [hf]

/-- Away from `drain`, the drained table acts as `t` and otherwise drains a final blocked
configuration. -/
theorem stepS_tbar_lt {N : ℕ} (hN : 1 ≤ N) (t : Tab k) (c : Cfg k) (hs : c.1 < t.q) :
    stepS N (tbar t) c =
      (stepS N t c).or (if t.fin c.1 = true then some (t.q, c.2) else none) := by
  have hact : (tbar t).act c.1 (fun i => vw N (c.2 i)) =
      (legalAct t c.1 (fun i => vw N (c.2 i))).or (enterDrain t c.1) := by
    simp only [tbar, ite_eq_left hs]
  unfold stepS
  rw [hact]
  unfold legalAct
  cases h : t.act c.1 (fun i => vw N (c.2 i)) with
  | none =>
      simp only [Option.none_or]
      exact stepS_enter N t c
  | some a =>
      obtain ⟨s', m⟩ := a
      by_cases hL : Legal N m c.2
      · have hv := (legal_iff_viewLegal hN m c.2).1 hL
        simp only [hv, hL, ite_true, Option.some_or]
      · have hv : ¬ viewLegal (fun i => vw N (c.2 i)) m :=
          fun h => hL ((legal_iff_viewLegal hN m c.2).2 h)
        simp only [hv, hL, ite_false, Option.none_or]
        exact stepS_enter N t c

theorem sweep_legal (N : ℕ) (x : Fin k → ℕ) :
    Legal N (fun i => if vw N (x i) = 0 then (1 : Fin 3) else 0) x := by
  intro i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h0 : vw N (x i) = 0
    · simp only [h0, ite_true] at h
      exact absurd h (by decide)
    · exact fun hx => h0 ((vw_eq_zero_iff N _).2 hx)
  · by_cases h0 : vw N (x i) = 0
    · simp only [h0, ite_true] at h
      exact absurd h (by decide)
    · simp only [h0, ite_false] at h
      exact absurd h (by decide)

theorem sweep_mvp (N x : ℕ) :
    mvp (if vw N x = 0 then (1 : Fin 3) else 0) x = x - 1 := by
  by_cases h0 : vw N x = 0
  · have hx := (vw_eq_zero_iff N x).1 h0
    simp only [h0, ite_true]
    rw [mvp_stay]
    omega
  · simp only [h0, ite_false]
    unfold mvp
    have h : (0 : Fin 3).val = 0 := rfl
    omega

/-- The draining state moves every head not at the left marker one cell to the left. -/
theorem stepS_tbar_drain (N : ℕ) (t : Tab k) (x : Fin k → ℕ) :
    stepS N (tbar t) (t.q, x) =
      if ∀ i, x i = 0 then none else some (t.q, fun i => x i - 1) := by
  have hact : (tbar t).act t.q (fun i => vw N (x i)) = sweepAct t.q (fun i => vw N (x i)) := by
    simp only [tbar, lt_irrefl, ite_false, ite_true]
  unfold stepS
  rw [hact]
  unfold sweepAct
  by_cases hz : ∀ i, x i = 0
  · have hz' : ∀ i, vw N (x i) = 0 := fun i => (vw_eq_zero_iff N _).2 (hz i)
    simp only [ite_eq_left hz', ite_eq_left hz]
  · have hz' : ¬ ∀ i, vw N (x i) = 0 := fun h => hz fun i => (vw_eq_zero_iff N _).1 (h i)
    simp only [hz', hz, ite_false]
    simp only [sweep_legal, ite_true, sweep_mvp]

theorem stepS_tbar_big (N : ℕ) (t : Tab k) (c : Cfg k) (hs : t.q < c.1) :
    stepS N (tbar t) c = none := by
  have hact : (tbar t).act c.1 (fun i => vw N (c.2 i)) = none := by
    have h1 : ¬ c.1 < t.q := by omega
    have h2 : c.1 ≠ t.q := by omega
    simp only [tbar, h1, h2, ite_false]
  unfold stepS
  rw [hact]

/-- The drained table is admissible. -/
theorem tbar_ok {t : Tab k} (ht : TabOk t) : TabOk (tbar t) := by
  refine ⟨by simp [tbar], ?_, ?_⟩
  · intro s v s' m h
    simp only [tbar] at h ⊢
    by_cases hs : s < t.q
    · rw [ite_eq_left hs] at h
      cases hl : legalAct t s v with
      | none =>
          rw [hl, Option.none_or] at h
          unfold enterDrain at h
          split_ifs at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          omega
      | some a =>
          rw [hl, Option.some_or] at h
          unfold legalAct at hl
          cases ha : t.act s v with
          | none => rw [ha] at hl; cases hl
          | some b =>
              obtain ⟨b1, b2⟩ := b
              rw [ha] at hl
              by_cases hv : viewLegal v b2
              · dsimp only at hl
                rw [ite_eq_left hv] at hl
                simp only [Option.some.injEq] at hl h
                subst hl
                simp only [Prod.mk.injEq] at h
                have := ht.2.1 s v b1 b2 ha
                omega
              · dsimp only at hl
                rw [ite_eq_right hv] at hl
                cases hl
    · rw [ite_eq_right hs] at h
      by_cases hq : s = t.q
      · rw [ite_eq_left hq] at h
        unfold sweepAct at h
        split_ifs at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · rw [ite_eq_right hq] at h
        cases h
  · intro s hs v
    have h1 : ¬ s < t.q := by simp only [tbar] at hs; omega
    have h2 : s ≠ t.q := by simp only [tbar] at hs; omega
    simp only [tbar, h1, h2, ite_false]

/-- Appending runs. -/
theorem runS_append (N : ℕ) (t : Tab k) (c : Cfg k) (m n : ℕ) :
    runS N t c (m + n) = (runS N t c m).bind (fun c' => runS N t c' n) := by
  induction n with
  | zero =>
      cases h : runS N t c m <;> simp [runS]
  | succ n ih =>
      rw [← Nat.add_assoc]
      show (runS N t c (m + n)).bind (stepS N t) = _
      rw [ih]
      cases h : runS N t c m with
      | none => rfl
      | some c' =>
          simp only [Option.bind_some]
          rfl

end Agafonov.Holzer.Diag
