module
public import Agafonov.Holzer.MarkerSquareRootRounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Global odd-sum square-root contract

Holzer (2002), Theorem 26; Petersen (1998), Lemma 1.
The precheck excludes lengths zero and one. The first arithmetic
round starts with base and sum equal to one; the first completed
odd increment reaches the square four.
-/

namespace Agafonov.Holzer

private theorem marker_square_start_eq (n : ℕ) :
    markerStart markerSquareTable n =
      markerSquareState .precheck n n n n n := by
  apply Prod.ext
  · rfl
  · funext j
    fin_cases j <;> rfl

private theorem marker_square_precheck_path {n : ℕ} (hn : 2 ≤ n) :
    MarkerTimed (MarkerStep n markerSquarePlan)
      (markerStart markerSquareTable n) 2
      (markerSquareState .resetM (n-2) n n n n) := by
  have ha : MarkerStep n markerSquarePlan
      (markerSquareState .precheck n n n n n)
      (markerSquareState .precheckOne (n-1) n n n n) := by
    apply marker_square_m_step (d := .right)
    · change (if markerStatusAt n n = .right then _ else _) = _
      have hr : markerStatusAt n n ≠ .right := fun h => by
        have hz := (marker_status_right n n).mp h
        omega
      rw [ite_eq_right hr]
    · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
    · omega
    · omega
    · omega
    · omega
  have hb : MarkerStep n markerSquarePlan
      (markerSquareState .precheckOne (n-1) n n n n)
      (markerSquareState .resetM (n-2) n n n n) := by
    apply marker_square_m_step (d := .right)
    · change (if markerStatusAt n (n-1) = .right then _ else _) = _
      have hr : markerStatusAt n (n-1) ≠ .right := fun h => by
        have hz := (marker_status_right n (n-1)).mp h
        omega
      rw [ite_eq_right hr]
    · exact ⟨by omega,by simp only [HolzerOffset]; omega⟩
    · omega
    · omega
    · omega
    · omega
  rw [marker_square_start_eq]
  exact marker_timed_append (marker_timed_single ha) (marker_timed_single hb)

private theorem marker_square_reset_path {n : ℕ} (hn : 2 ≤ n) :
    MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .resetM (n-2) n n n n) (4*n+2)
      (markerSquareState .initializeM 0 0 0 0 n) := by
  have hm := marker_square_sweep_right_path markerSquarePlan .resetM .resetT 0
    (fun _ => rfl) (n := n) (d := n-2) (by omega)
    (markerArrange false (n-2) n n n n) rfl
    (marker_square_bound (n := n) (m := n-2) (t := n) (x := n)
      (y := n) (s := n) (by omega) (by omega) (by omega) (by omega) (by omega))
  have em : Function.update (markerArrange false (n-2) n n n n) 0 0 =
      markerArrange false 0 n n n n := by
    funext j
    fin_cases j <;> rfl
  rw [em] at hm
  have ht := marker_square_sweep_right_path markerSquarePlan .resetT .resetX 1
    (fun _ => rfl) (n := n) (d := n) (Nat.le_refl n)
    (markerArrange false 0 n n n n) rfl
    (marker_square_bound (n := n) (m := 0) (t := n) (x := n)
      (y := n) (s := n) (by omega) (by omega) (by omega) (by omega) (by omega))
  have et : Function.update (markerArrange false 0 n n n n) 1 0 =
      markerArrange false 0 0 n n n := by
    funext j
    fin_cases j <;> rfl
  rw [et] at ht
  have hx := marker_square_sweep_right_path markerSquarePlan .resetX .resetY 2
    (fun _ => rfl) (n := n) (d := n) (Nat.le_refl n)
    (markerArrange false 0 0 n n n) rfl
    (marker_square_bound (n := n) (m := 0) (t := 0) (x := n)
      (y := n) (s := n) (by omega) (by omega) (by omega) (by omega) (by omega))
  have ex : Function.update (markerArrange false 0 0 n n n) 2 0 =
      markerArrange false 0 0 0 n n := by
    funext j
    fin_cases j <;> rfl
  rw [ex] at hx
  have hy := marker_square_sweep_right_path markerSquarePlan .resetY .initializeM 3
    (fun _ => rfl) (n := n) (d := n) (Nat.le_refl n)
    (markerArrange false 0 0 0 n n) rfl
    (marker_square_bound (n := n) (m := 0) (t := 0) (x := 0)
      (y := n) (s := n) (by omega) (by omega) (by omega) (by omega) (by omega))
  have ey : Function.update (markerArrange false 0 0 0 n n) 3 0 =
      markerArrange false 0 0 0 0 n := by
    funext j
    fin_cases j <;> rfl
  rw [ey] at hy
  have hp := marker_timed_append
    (marker_timed_append (marker_timed_append hm ht) hx) hy
  have he : (n-2+1)+(n+1)+(n+1)+(n+1) = 4*n+2 := by omega
  rw [he] at hp
  exact hp

private theorem marker_square_seed_path (n : ℕ) :
    MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .initializeM 0 0 0 0 n) 2
      (markerSquareState .round 1 0 0 1 n) := by
  have hm : MarkerStep n markerSquarePlan
      (markerSquareState .initializeM 0 0 0 0 n)
      (markerSquareState .initializeY 1 0 0 0 n) := by
    apply marker_square_m_step (d := .left)
    · rfl
    · exact ⟨by omega,by decide⟩
    · omega
    · omega
    · omega
    · omega
  have hy : MarkerStep n markerSquarePlan
      (markerSquareState .initializeY 1 0 0 0 n)
      (markerSquareState .round 1 0 0 1 n) := by
    apply marker_square_y_step (d := .left)
    · rfl
    · omega
    · omega
    · omega
    · exact ⟨by omega,by decide⟩
    · omega
  exact marker_timed_append (marker_timed_single hm) (marker_timed_single hy)

/-- The real start reaches the first square in exactly four sweeps,
two precheck steps and two seed steps (Holzer, Theorem 26). -/
theorem marker_square_initialize {n : ℕ} (hn : 2 ≤ n) :
    MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) (4*n+6)
      (markerSquareState .round 1 0 0 1 n) := by
  rw [markerSquare_rule_eq]
  have hp := marker_timed_append
    (marker_timed_append (marker_square_precheck_path hn)
      (marker_square_reset_path hn)) (marker_square_seed_path n)
  have he : 2+(4*n+2)+2 = 4*n+6 := by omega
  rw [he] at hp
  exact hp

/-- The first usable square of a root at least two is reached after
the initial odd-sum round (Holzer, Theorem 26). -/
theorem marker_square_initialize_two {n : ℕ} (hn : 4 ≤ n) :
    MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) (4*n+18)
      (markerSquareState .round 2 0 0 4 n) := by
  have hp := marker_square_initialize (n := n) (by omega)
  rw [markerSquare_rule_eq] at hp ⊢
  have hnext := marker_square_round_continue (n := n) (i := 1) (s := n)
    (by decide) (by omega) (by omega)
  have h := marker_timed_append hp hnext
  have he : (4*n+6)+(4*1+8) = 4*n+18 := by omega
  rw [he] at h
  exact h

/-- The empty input fails at the first precheck (Holzer, Theorem 26). -/
theorem marker_square_failure_zero :
    MarkerTimed (MarkerStep 0 markerSquareTable.rule)
      (markerStart markerSquareTable 0) 1
      (markerSquareState .failure 0 0 0 0 0) := by
  rw [markerSquare_rule_eq,marker_square_start_eq]
  apply marker_timed_single
  apply marker_square_stay_step <;> first | rfl | decide

/-- A one-letter input fails at the second precheck (Holzer, Theorem 26). -/
theorem marker_square_failure_one :
    MarkerTimed (MarkerStep 1 markerSquareTable.rule)
      (markerStart markerSquareTable 1) 2
      (markerSquareState .failure 0 1 1 1 1) := by
  rw [markerSquare_rule_eq,marker_square_start_eq]
  have ha : MarkerStep 1 markerSquarePlan
      (markerSquareState .precheck 1 1 1 1 1)
      (markerSquareState .precheckOne 0 1 1 1 1) := by
    apply marker_square_m_step (d := .right) <;> first | rfl | decide
  have hb : MarkerStep 1 markerSquarePlan
      (markerSquareState .precheckOne 0 1 1 1 1)
      (markerSquareState .failure 0 1 1 1 1) := by
    apply marker_square_stay_step <;> first | rfl | decide
  exact marker_timed_append (marker_timed_single ha) (marker_timed_single hb)

private theorem marker_square_first_probe {n : ℕ} (hn : 2 ≤ n) :
    MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round 1 0 0 1 n) 2
      (markerSquareState .addOneConsume 1 0 0 1 n) := by
  rcases marker_square_round_probe (n := n) (i := 1) (s := n)
    (by omega) (by omega) (by omega) with ⟨he,_⟩ | ⟨_,hp⟩
  · omega
  · exact hp

/-- Length two overflows on the second addition of the first round
(Holzer, Theorem 26). -/
theorem marker_square_failure_two :
    MarkerTimed (MarkerStep 2 markerSquareTable.rule)
      (markerStart markerSquareTable 2) 22
      (markerSquareState .failure 0 1 0 3 2) := by
  have hp := marker_square_initialize (n := 2) (by decide)
  rw [markerSquare_rule_eq] at hp ⊢
  have ha := marker_addBase_success markerSquare_addOne_spec
    (n := 2) (m := 1) (x := 0) (y := 1) (s := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hb := marker_addBase_overflow markerSquare_addTwo_spec
    (n := 2) (m := 1) (x := 0) (y := 2) (s := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact marker_timed_append
    (marker_timed_append
      (marker_timed_append hp (marker_square_first_probe (n := 2) (by decide))) ha) hb

/-- Length three overflows on the final unit of the first odd sum
(Holzer, Theorem 26). -/
theorem marker_square_failure_three :
    MarkerTimed (MarkerStep 3 markerSquareTable.rule)
      (markerStart markerSquareTable 3) 30
      (markerSquareState .failure 1 0 0 4 3) := by
  have hp := marker_square_initialize (n := 3) (by decide)
  rw [markerSquare_rule_eq] at hp ⊢
  have ha := marker_addBase_success markerSquare_addOne_spec
    (n := 3) (m := 1) (x := 0) (y := 1) (s := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hb := marker_addBase_success markerSquare_addTwo_spec
    (n := 3) (m := 1) (x := 0) (y := 2) (s := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hc : MarkerStep 3 markerSquarePlan
      (markerSquareState .incrementY 1 0 0 3 3)
      (markerSquareState .incrementYCheck 1 0 0 4 3) := by
    apply marker_square_y_step (d := .left) <;> first | rfl | decide
  have hd : MarkerStep 3 markerSquarePlan
      (markerSquareState .incrementYCheck 1 0 0 4 3)
      (markerSquareState .failure 1 0 0 4 3) := by
    apply marker_square_stay_step <;> first | rfl | decide
  exact marker_timed_append
    (marker_timed_append
      (marker_timed_append
        (marker_timed_append
          (marker_timed_append hp (marker_square_first_probe (n := 3) (by decide))) ha) hb)
      (marker_timed_single hc)) (marker_timed_single hd)

/-- All lengths below four reach a failure phase (Holzer, Theorem 26). -/
theorem marker_square_small_failure {n : ℕ} (hn : n < 4) :
    ∃ T z, MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) T z ∧ z.1 = .failure := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with h | h | h | h
  · subst n
    exact ⟨_,_,marker_square_failure_zero,rfl⟩
  · subst n
    exact ⟨_,_,marker_square_failure_one,rfl⟩
  · subst n
    exact ⟨_,_,marker_square_failure_two,rfl⟩
  · subst n
    exact ⟨_,_,marker_square_failure_three,rfl⟩

private theorem marker_square_nat_le_square {i : ℕ} (hi : 1 ≤ i) :
    i ≤ i*i := by
  have h := Nat.mul_le_mul_left i hi
  rw [Nat.mul_one] at h
  exact h

private theorem marker_square_nat_strict {a b : ℕ} (hab : a < b) :
    a*a < b*b := by
  have hb : a+1 ≤ b := by omega
  have hl : (a+1)*(a+1) ≤ b*b := Nat.mul_le_mul hb hb
  have he : (a+1)*(a+1) = a*a+2*a+1 := by ring
  omega

private theorem marker_square_nat_root_unique {a b : ℕ} (h : a*a = b*b) :
    a = b := by
  by_contra hn
  by_cases hab : a < b
  · have hs := marker_square_nat_strict hab
    omega
  · have hba : b < a := by omega
    have hs := marker_square_nat_strict hba
    omega

private theorem marker_square_equal_round {n i : ℕ}
    (hi : 1 ≤ i) (he : i*i = n) :
    MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) n) 2
      (markerSquareState .success i 0 0 (i*i) n) := by
  have hsq : i*i ≤ n := by omega
  have hin : i ≤ n := (marker_square_nat_le_square hi).trans hsq
  rcases marker_square_round_probe hin hsq (show n ≤ n+1 by omega) with
    ⟨_,hp⟩ | ⟨hlt,_⟩
  · exact hp
  · omega

private theorem marker_square_round_outcome (n : ℕ) :
    ∀ fuel i : ℕ, n-i ≤ fuel → 2 ≤ i → i*i ≤ n →
    ∃ T z, MarkerTimed (MarkerStep n markerSquarePlan)
      (markerSquareState .round i 0 0 (i*i) n) T z ∧
      ((∃ m : ℕ, 2 ≤ m ∧ n = m*m ∧
          z = markerSquareState .success m 0 0 (m*m) n) ∨
        (z.1 = .failure ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ n = m*m)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hf hi hsq
      have hself := marker_square_nat_le_square (show 1 ≤ i by omega)
      have he : i*i = n := by omega
      exact ⟨2,_,marker_square_equal_round (by omega) he,
        Or.inl ⟨i,hi,he.symm,rfl⟩⟩
  | succ fuel ih =>
      intro i hf hi hsq
      have hin : i ≤ n :=
        (marker_square_nat_le_square (show 1 ≤ i by omega)).trans hsq
      by_cases he : i*i = n
      · exact ⟨2,_,marker_square_equal_round (by omega) he,
          Or.inl ⟨i,hi,he.symm,rfl⟩⟩
      · have hlt : i*i < n := by omega
        rcases marker_square_round_cases (show 1 ≤ i by omega) hin hsq
          (show n ≤ n+1 by omega) with
          ⟨heq,_⟩ | ⟨hnext,hp⟩ | ⟨hnext,t,z,hp,hphase⟩
        · exact (he heq).elim
        · obtain ⟨T,z,hrec,hout⟩ := ih (i+1) (by omega) (by omega) hnext
          exact ⟨_,z,marker_timed_append hp hrec,hout⟩
        · exact ⟨t,z,hp,Or.inr ⟨hphase,
            marker_square_no_root_of_gap (by omega) hlt hnext⟩⟩

private theorem marker_square_outcome_contract {n : ℕ}
    {z : MarkerState MarkerSquarePhase 5}
    (h : (∃ m : ℕ, 2 ≤ m ∧ n = m*m ∧
          z = markerSquareState .success m 0 0 (m*m) n) ∨
        (z.1 = .failure ∧ ¬ ∃ m : ℕ, 2 ≤ m ∧ n = m*m)) :
    markerSquareTable.terminal z.1 = true ∧
      (z.1 = .success ↔ ∃ m : ℕ, 2 ≤ m ∧ n = m*m) ∧
      (∀ m : ℕ, 2 ≤ m → n = m*m →
        z = markerSquareState .success m 0 0 (m*m) n) := by
  rcases h with ⟨m,hm,hn,hz⟩ | ⟨hf,hn⟩
  · subst z
    refine ⟨rfl,?_,?_⟩
    · constructor
      · intro _
        exact ⟨m,hm,hn⟩
      · intro _
        rfl
    · intro k _hk hnk
      have he := marker_square_nat_root_unique (hn.symm.trans hnk)
      subst k
      rfl
  · refine ⟨?_,?_,?_⟩
    · change decide (z.1 = .success ∨ z.1 = .failure) = true
      simp [hf]
    · constructor
      · intro hs
        cases (hf.symm.trans hs)
      · intro hs
        exact (hn hs).elim
    · intro m hm he
      exact (hn ⟨m,hm,he⟩).elim

/-- Every valid square-round invariant with base at least two has
a finite terminal continuation, with the correct root and registers
on success (Holzer, Theorem 26). -/
theorem marker_square_round_terminal {n i : ℕ}
    (hi : 2 ≤ i) (hsq : i*i ≤ n) :
    ∃ T z, MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerSquareState .round i 0 0 (i*i) n) T z ∧
      markerSquareTable.terminal z.1 = true ∧
      (z.1 = .success ↔ ∃ m : ℕ, 2 ≤ m ∧ n = m*m) ∧
      (∀ m : ℕ, 2 ≤ m → n = m*m →
        z = markerSquareState .success m 0 0 (m*m) n) := by
  obtain ⟨T,z,hp,hout⟩ := marker_square_round_outcome n (n-i) i
    (Nat.le_refl _) hi hsq
  rw [markerSquare_rule_eq]
  exact ⟨T,z,hp,marker_square_outcome_contract hout⟩

/-- The real start has a finite terminal run at every length.
Success is equivalent to being a square of a root at least two,
and the terminal registers identify that root (Holzer, Theorem 26). -/
theorem marker_square_terminal_run (n : ℕ) :
    ∃ T z, MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) T z ∧
      markerSquareTable.terminal z.1 = true ∧
      (z.1 = .success ↔ ∃ m : ℕ, 2 ≤ m ∧ n = m*m) ∧
      (∀ m : ℕ, 2 ≤ m → n = m*m →
        z = markerSquareState .success m 0 0 (m*m) n) := by
  by_cases hn : 4 ≤ n
  · have hp := marker_square_initialize_two hn
    obtain ⟨T,z,hrec,hout⟩ := marker_square_round_terminal (n := n) (i := 2)
      (by decide) (by omega)
    exact ⟨_,z,marker_timed_append hp hrec,hout⟩
  · obtain ⟨T,z,hp,hf⟩ := marker_square_small_failure (n := n) (by omega)
    have hnr : ¬ ∃ m : ℕ, 2 ≤ m ∧ n = m*m := by
      rintro ⟨m,hm,he⟩
      have hl : 2*2 ≤ m*m := Nat.mul_le_mul hm hm
      omega
    exact ⟨T,z,hp,marker_square_outcome_contract (Or.inr ⟨hf,hnr⟩)⟩

private theorem marker_square_advance {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) (hk : (k+1)*(k+1) ≤ n) :
    MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) (4*n+6+2*k*(k+5))
      (markerSquareState .round (k+1) 0 0 ((k+1)*(k+1)) n) := by
  induction k with
  | zero =>
      exact marker_square_initialize hn
  | succ k ih =>
      have hle : k+1 ≤ (k+1)+1 := by omega
      have hprev : (k+1)*(k+1) ≤ n := (Nat.mul_le_mul hle hle).trans hk
      have hstep := marker_square_round_continue (n := n) (i := k+1) (s := n)
        (by omega) hk (by omega)
      rw [← markerSquare_rule_eq] at hstep
      have hp := marker_timed_append (ih hprev) hstep
      have ht : (4*n+6+2*k*(k+5))+(4*(k+1)+8) =
          4*n+6+2*(k+1)*(k+1+5) := by ring
      rw [ht] at hp
      exact hp

/-- On a square of root at least two the exact success duration is
six times the length plus six times the root (Holzer, Theorem 26). -/
theorem marker_square_success_run {n m : ℕ}
    (hm : 2 ≤ m) (hn : n = m*m) :
    MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) (6*n+6*m)
      (markerSquareState .success m 0 0 (m*m) n) := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, m = k+1 := ⟨m-1,by omega⟩
  subst m
  have hnlarge : 2 ≤ n := by
    have hl : 2*2 ≤ (k+1)*(k+1) := Nat.mul_le_mul hm hm
    omega
  have hp := marker_square_advance hnlarge k (by omega)
  have hprobe := marker_square_equal_round (n := n) (i := k+1)
    (by omega) hn.symm
  rw [← markerSquare_rule_eq] at hprobe
  have h := marker_timed_append hp hprobe
  have ht : (4*n+6+2*k*(k+5))+2 = 6*n+6*(k+1) := by
    rw [hn]
    ring
  rw [ht] at h
  exact h

/-- At any common time the abstract run is unique (Holzer, Lemma 2). -/
theorem marker_square_timed_unique {n T : ℕ}
    {z u : MarkerState MarkerSquarePhase 5}
    (hz : MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) T z)
    (hu : MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) T u) : z = u :=
  marker_timed_unique (marker_step_unique n markerSquareTable.rule) hz hu

/-- Both time and state of a terminal run are unique
(Holzer, Definition 1 and Lemma 2). -/
theorem marker_square_terminal_unique {n T t : ℕ}
    {z u : MarkerState MarkerSquarePhase 5}
    (hz : MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) T z)
    (hzt : markerSquareTable.terminal z.1 = true)
    (hu : MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) t u)
    (hut : markerSquareTable.terminal u.1 = true) :
    T = t ∧ z = u := by
  have hh := marker_timed_halt (marker_step_unique n markerSquareTable.rule)
    hz (marker_terminal_blocked markerSquareTable z hzt) hu
  have he := hh.2.mp (marker_terminal_blocked markerSquareTable u hut)
  subst t
  exact ⟨rfl,marker_square_timed_unique hz hu⟩

/-- Every terminal run on a square has the specified success time
and all five specified registers (Holzer, Theorem 26). -/
theorem marker_square_success_endpoint {n m t : ℕ}
    {z : MarkerState MarkerSquarePhase 5}
    (hm : 2 ≤ m) (hn : n = m*m)
    (hz : MarkerTimed (MarkerStep n markerSquareTable.rule)
      (markerStart markerSquareTable n) t z)
    (ht : markerSquareTable.terminal z.1 = true) :
    t = 6*n+6*m ∧ z = markerSquareState .success m 0 0 (m*m) n :=
  marker_square_terminal_unique hz ht (marker_square_success_run hm hn) rfl

/-- The numbered machine is deterministic and satisfies both uniform
synchronization properties (Holzer, Definition 1 and Theorem 26). -/
theorem marker_square_machine_holds :
    HolzerDeterministic markerSquareTable.machine.instruction ∧
    HolzerU (HolzerUniformExecution markerSquareTable.machine) ∧
    HolzerF (HolzerUniformExecution markerSquareTable.machine) := by
  apply marker_phase_holds
  intro n
  obtain ⟨T,z,hp,ht,_,_⟩ := marker_square_terminal_run n
  exact ⟨T,z,hp,ht⟩

/-- Uniform acceptance is exactly the square-length language with roots
at least two, independent of the input letters (Holzer, Theorem 26). -/
theorem marker_square_accepts (w : List Bool) :
    HolzerUniformAccepts markerSquareTable.machine w ↔
      ∃ m : ℕ, 2 ≤ m ∧ w.length = m*m := by
  obtain ⟨T,z,hp,ht,hiff,_⟩ := marker_square_terminal_run w.length
  obtain ⟨c,hc,he⟩ := marker_run_lift markerSquareTable w T z hp
  have hphase : (markerDecode MarkerSquarePhase Unit c).1.1 = z.1 :=
    congrArg Prod.fst he
  have hterminal : markerSquareTable.terminal (markerDecode MarkerSquarePhase Unit c).1.1 =
      true := by
    rw [hphase]
    exact ht
  refine (marker_accept_terminal markerSquareTable w T c hc hterminal).trans ?_
  change (decide ((markerDecode MarkerSquarePhase Unit c).1.1 = .success) = true) ↔ _
  rw [hphase]
  constructor
  · intro h
    exact hiff.mp (of_decide_eq_true h)
  · intro h
    exact decide_eq_true (hiff.mpr h)

/-- The physical run on each fixed word has a unique numbered
configuration at every defined time (Holzer, Lemma 2). -/
theorem marker_square_machine_run_unique (w : List Bool) (t : ℕ)
    (c d : HolzerConfig 5 (Fintype.card (MarkerSquarePhase × Unit)) w.length)
    (hc : HolzerRun (HolzerUniformExecution markerSquareTable.machine) w t c)
    (hd : HolzerRun (HolzerUniformExecution markerSquareTable.machine) w t d) :
    c = d :=
  marker_machine_run_unique markerSquareTable w t c d hc hd

/-- The exact successful abstract endpoint is realized by a blocked
physical configuration on every word of that length (Holzer, Theorem 26). -/
theorem marker_square_machine_success (w : List Bool) {m : ℕ}
    (hm : 2 ≤ m) (hn : w.length = m*m) :
    ∃ c : HolzerConfig 5 (Fintype.card (MarkerSquarePhase × Unit)) w.length,
      HolzerRun (HolzerUniformExecution markerSquareTable.machine) w (6*w.length+6*m) c ∧
      markerAbstract (E := MarkerSquarePhase) (D := Unit) c =
        markerSquareState .success m 0 0 (m*m) w.length ∧
      HolzerBlocked (HolzerUniformExecution markerSquareTable.machine) w (6*w.length+6*m) c := by
  have hp := marker_square_success_run hm hn
  obtain ⟨c,hc,he⟩ := marker_run_lift markerSquareTable w _ _ hp
  refine ⟨c,hc,he,(marker_blocked_iff markerSquareTable w _ c).mpr ?_⟩
  rw [he]
  exact marker_terminal_blocked markerSquareTable _ rfl

end Agafonov.Holzer

