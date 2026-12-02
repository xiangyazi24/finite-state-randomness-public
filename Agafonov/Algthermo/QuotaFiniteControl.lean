import Agafonov.Algthermo.QuotaSelection
import Agafonov.Algthermo.SelectionRanks
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Finite control along a run of positive quota

A positive quota bounds the distance to an earlier acceptance. Since the
observation alphabet is finite, the finite set of accepting states generates
only finitely many states within that distance. The initial segment is finite
as well. A restriction to this finite bank preserves the actual movements;
an autonomous clock can be retained even on histories leaving the bank.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped Classical

noncomputable section

private theorem selectionVirtual_snoc {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (w : List (View b k)) (a : View b k) :
    R.virtualState (w ++ [a]) = (R.step (R.virtualState w) a).1 := by
  simp only [SelectionRule.virtualState, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- The observation used at a physical transition. -/
def selectionObservation {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (n : ℕ) : View b k :=
  (fun i => x ((R.run x n).2 i), x n)

/-- Folding the actual observation history recovers the physical state. -/
theorem selectionVirtual_run {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (n : ℕ) :
    R.virtualState (prefixList (selectionObservation R x) n) =
      (R.run x n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc', selectionVirtual_snoc, ih]
      rfl

/-- A strict increase of the count gives a selection in the intervening
half-open interval. -/
theorem retainedIncrease_hasSelection (P : ℕ → Prop) (a d : ℕ)
    (h : retained P a < retained P (a + d)) :
    ∃ t, a ≤ t ∧ t < a + d ∧ P t := by
  induction d with
  | zero => simp at h
  | succ d ih =>
      by_cases hp : P (a + d)
      · exact ⟨a + d, by omega, by omega, hp⟩
      · have hs : retained P (a + (d + 1)) = retained P (a + d) := by
          rw [show a + (d + 1) = (a + d) + 1 by omega,
            retained_succ, if_neg hp, add_zero]
        rw [hs] at h
        obtain ⟨t, hta, ht, hP⟩ := ih h
        exact ⟨t, hta, by omega, hP⟩

/-- After the first complete quota block there is an earlier selected
position within two block lengths. -/
theorem quotaRecentSelection (P : ℕ → Prop) (N L k : ℕ)
    (hk : 0 < k) (hL : 0 < L)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k)
    (n : ℕ) (hn : N + L ≤ n) :
    ∃ t, t ≤ n ∧ P t ∧ n - t ≤ 2 * L := by
  let j := (n - (N + L)) / L
  let a := N + j * L
  have hlo : j * L ≤ n - (N + L) := Nat.div_mul_le_self _ _
  have hhi : n - (N + L) < (j + 1) * L := by
    simpa [j, Nat.mul_comm] using (Nat.lt_mul_div_succ (n - (N + L)) hL)
  have hmul : (j + 1) * L = j * L + L := Nat.succ_mul j L
  have ha : a + L ≤ n := by
    dsimp only [a]
    omega
  have hb : n < a + 2 * L := by
    dsimp only [a]
    omega
  have he : retained P (a + L) = retained P a + k := by
    simpa only [a, Nat.succ_mul, Nat.add_assoc] using hq j
  have hinc : retained P a < retained P (a + L) := by
    rw [he]
    omega
  obtain ⟨t, hta, ht, hP⟩ := retainedIncrease_hasSelection P a L hinc
  exact ⟨t, by omega, hP, by omega⟩

private def quotaReachBank {b k : ℕ} {Q : Type} [DecidableEq Q]
    (R : SelectionRule b k Q) (F : Finset Q) : ℕ → Finset Q
  | 0 => F
  | d + 1 =>
      (quotaReachBank R F d).biUnion
        (fun q => (Finset.univ : Finset (View b k)).image
          (fun a => (R.step q a).1))

private theorem run_mem_quotaReachBank {b k : ℕ} {Q : Type} [DecidableEq Q]
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (F : Finset Q)
    (t d : ℕ) (ht : (R.run x t).1 ∈ F) :
    (R.run x (t + d)).1 ∈ quotaReachBank R F d := by
  classical
  induction d with
  | zero => simpa only [Nat.add_zero, quotaReachBank] using ht
  | succ d ih =>
      rw [show t + (d + 1) = (t + d) + 1 by omega]
      change (R.step (R.run x (t + d)).1
        (selectionObservation R x (t + d))).1 ∈
        (quotaReachBank R F d).biUnion
          (fun q => (Finset.univ : Finset (View b k)).image
            (fun a => (R.step q a).1))
      exact Finset.mem_biUnion.mpr
        ⟨(R.run x (t + d)).1, ih, Finset.mem_image.mpr
          ⟨selectionObservation R x (t + d), Finset.mem_univ _, rfl⟩⟩

/-- Only finitely many control states occur on a tested run of positive quota. -/
theorem quotaRunStateBank {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (hF : R.finiteFlags) (x : ℕ → Fin b)
    (hq : HasQuota (fun n => R.accepts (R.run x n).1 = true)) :
    ∃ F : Finset Q, ∀ n, (R.run x n).1 ∈ F := by
  classical
  obtain ⟨N, L, c, hc, hL, hquota⟩ := hq
  let A := hF.toFinset
  let F : Finset Q :=
    ((Finset.range (N + L)).image (fun n => (R.run x n).1)) ∪
      ((Finset.range (2 * L + 1)).biUnion (quotaReachBank R A))
  refine ⟨F, ?_⟩
  intro n
  by_cases hn : n < N + L
  · exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
  · obtain ⟨t, htn, hP, hdist⟩ := quotaRecentSelection
      (fun n => R.accepts (R.run x n).1 = true)
      N L c hc hL hquota n (Nat.le_of_not_lt hn)
    have htA : (R.run x t).1 ∈ A := by
      change (R.run x t).1 ∈ hF.toFinset
      exact (Set.Finite.mem_toFinset hF).2
        ⟨hP, ⟨prefixList (selectionObservation R x) t, selectionVirtual_run R x t⟩⟩
    have hreach := run_mem_quotaReachBank R x A t (n - t) htA
    rw [show t + (n - t) = n by omega] at hreach
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨n - t, Finset.mem_range.mpr (by omega), hreach⟩))

/-- Restrict the control to a finite bank with a rejecting fallback. -/
private def bankRule {b k : ℕ} {Q : Type} (R : SelectionRule b k Q)
    (F : Finset Q) (hstart : R.start ∈ F) :
    SelectionRule b k (Option ↥F) := by
  classical
  exact {
    start := some ⟨R.start, hstart⟩
    accepts := fun
      | none => false
      | some q => R.accepts q.val
    step := fun
      | none, _ => (none, fun _ => false)
      | some q, a =>
        let z := R.step q.val a
        (if h : z.1 ∈ F then some ⟨z.1, h⟩ else none, z.2) }

private theorem bankRule_run {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (F : Finset Q)
    (hF : ∀ n, (R.run x n).1 ∈ F) (n : ℕ) :
    (bankRule R F (hF 0)).run x n =
      (some ⟨(R.run x n).1, hF n⟩, (R.run x n).2) := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (let s := (bankRule R F (hF 0)).run x n
         let a := (bankRule R F (hF 0)).step s.1
           (fun i => x (s.2 i), x n)
         (a.1, fun i => s.2 i + (a.2 i).toNat)) = _
      rw [ih]
      let z := R.step (R.run x n).1 (selectionObservation R x n)
      have hz : z.1 ∈ F := hF (n + 1)
      change
        ((if h : z.1 ∈ F then some (⟨z.1, h⟩ : ↥F) else none),
          fun i => (R.run x n).2 i + (z.2 i).toNat) =
        (some ⟨z.1, hz⟩, fun i => (R.run x n).2 i + (z.2 i).toNat)
      rw [dif_pos hz]

/-- A finite autonomous clock can be represented by its possible future
output streams. Equality of streams makes shifting a well-defined update. -/
abbrev PeriodicTrack {A : Type} (m : ℕ → A) :=
  {s : ℕ → A // s ∈ Set.range (fun n : ℕ => fun d : ℕ => m (n + d))}

/-- The clock track at a specified time. -/
def periodicTrackAt {A : Type} (m : ℕ → A) (n : ℕ) : PeriodicTrack m :=
  ⟨fun d => m (n + d), ⟨n, rfl⟩⟩

/-- Shift a clock track by one time. -/
def periodicTrackNext {A : Type} (m : ℕ → A) (s : PeriodicTrack m) :
    PeriodicTrack m :=
  ⟨fun d => s.val (d + 1), by
    obtain ⟨n, hn⟩ := s.property
    refine ⟨n + 1, ?_⟩
    funext d
    calc
      m ((n + 1) + d) = m (n + (d + 1)) := congrArg m (by omega)
      _ = s.val (d + 1) := congrFun hn (d + 1)⟩

/-- Shifting the actual track advances the clock by one. -/
theorem periodicTrackNext_at {A : Type} (m : ℕ → A) (n : ℕ) :
    periodicTrackNext m (periodicTrackAt m n) = periodicTrackAt m (n + 1) := by
  apply Subtype.ext
  funext d
  change m (n + (d + 1)) = m ((n + 1) + d)
  exact congrArg m (by omega)

/-- Reading the current track gives the clock output at that time. -/
theorem periodicTrackAt_read {A : Type} (m : ℕ → A) (n : ℕ) :
    (periodicTrackAt m n).val 0 = m n := rfl

private theorem periodic_iterate {A : Type} (m : ℕ → A) (N T : ℕ)
    (hp : ∀ n ≥ N, m (n + T) = m n)
    (a : ℕ) (ha : N ≤ a) (j : ℕ) :
    m (a + j * T) = m a := by
  induction j with
  | zero => simp
  | succ j ih =>
      have he : a + (j + 1) * T = (a + j * T) + T := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [he, hp _ (by omega), ih]

/-- Eventual periodicity gives a finite set of clock tracks, including
the entire initial segment. -/
theorem periodicTrack_finite {A : Type} (m : ℕ → A) (N T : ℕ)
    (hT : 0 < T) (hp : ∀ n ≥ N, m (n + T) = m n) :
    (Set.range (fun n : ℕ => fun d : ℕ => m (n + d))).Finite := by
  classical
  let F := (Finset.range (N + T)).image (fun n => fun d : ℕ => m (n + d))
  apply F.finite_toSet.subset
  rintro _ ⟨n, rfl⟩
  change (fun d : ℕ => m (n + d)) ∈ F
  by_cases hn : n < N
  · exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
  · let a := (n - N) % T
    let j := (n - N) / T
    have ha : a < T := Nat.mod_lt _ hT
    have hd : T * j + a = n - N := Nat.div_add_mod _ _
    have hmul : j * T = T * j := Nat.mul_comm _ _
    refine Finset.mem_image.mpr ⟨N + a, Finset.mem_range.mpr (by omega), ?_⟩
    funext d
    have he : n + d = (N + a + d) + j * T := by omega
    calc
      m (N + a + d) = m ((N + a + d) + j * T) :=
        (periodic_iterate m N T hp (N + a + d) (by omega) j).symm
      _ = m (n + d) := congrArg m he.symm

private def clockOverlay {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (m : ℕ → Fin k → Bool) :
    SelectionRule b k (Q × PeriodicTrack m) where
  start := (R.start, periodicTrackAt m 0)
  accepts s := R.accepts s.1
  step s a := (((R.step s.1 a).1, periodicTrackNext m s.2), s.2.val 0)

private theorem clockOverlay_run {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (m : ℕ → Fin k → Bool) (x : ℕ → Fin b)
    (hm : ∀ n, (R.step (R.run x n).1 (selectionObservation R x n)).2 = m n)
    (n : ℕ) :
    (clockOverlay R m).run x n =
      (((R.run x n).1, periodicTrackAt m n), (R.run x n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (let s := (clockOverlay R m).run x n
         let a := (clockOverlay R m).step s.1
           (fun i => x (s.2 i), x n)
         (a.1, fun i => s.2 i + (a.2 i).toNat)) = _
      rw [ih]
      let z := R.step (R.run x n).1 (selectionObservation R x n)
      change
        ((z.1, periodicTrackNext m (periodicTrackAt m n)),
          fun i => (R.run x n).2 i + ((periodicTrackAt m n).val 0 i).toNat) =
        ((z.1, periodicTrackAt m (n + 1)),
          fun i => (R.run x n).2 i + (z.2 i).toNat)
      have hz : z.2 = m n := hm n
      rw [periodicTrackNext_at, periodicTrackAt_read, hz]

private theorem clockOverlay_virtual {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (m : ℕ → Fin k → Bool) (w : List (View b k)) :
    ((clockOverlay R m).virtualState w).2 = periodicTrackAt m w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [selectionVirtual_snoc]
      change periodicTrackNext m ((clockOverlay R m).virtualState w).2 =
        periodicTrackAt m (w ++ [a]).length
      rw [ih, periodicTrackNext_at]
      simp

private theorem clockOverlay_clocked {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (m : ℕ → Fin k → Bool)
    (N T : ℕ) (hT : 0 < T) (hp : ∀ n ≥ N, m (n + T) = m n) :
    (clockOverlay R m).clocked := by
  refine ⟨m, ⟨N, T, hT, hp⟩, ?_⟩
  intro w a
  change ((clockOverlay R m).virtualState w).2.val 0 = m w.length
  rw [clockOverlay_virtual, periodicTrackAt_read]

/-- The movement word of a clocked selector also governs its physical run. -/
theorem clockedMove_run {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (m : ℕ → Fin k → Bool)
    (hm : ∀ w a, (R.step (R.virtualState w) a).2 = m w.length)
    (x : ℕ → Fin b) (n : ℕ) :
    (R.step (R.run x n).1 (selectionObservation R x n)).2 = m n := by
  have h := hm (prefixList (selectionObservation R x) n)
    (selectionObservation R x n)
  rw [selectionVirtual_run, prefix_length] at h
  exact h

/-- A positive-quota run admits a finite-state simulator with the same
pre-read acceptance flags and all trailing positions. If the original
selector is clocked the simulator is clocked on every virtual history. -/
theorem quotaFiniteSimulation {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (hF : R.finiteFlags) (x : ℕ → Fin b)
    (hq : HasQuota (fun n => R.accepts (R.run x n).1 = true)) :
    ∃ (A : Type) (_ : Fintype A) (S : SelectionRule b k A),
      (∀ n, S.accepts (S.run x n).1 = R.accepts (R.run x n).1 ∧
        (S.run x n).2 = (R.run x n).2) ∧ (R.clocked → S.clocked) := by
  classical
  obtain ⟨F, hbank⟩ := quotaRunStateBank R hF x hq
  let B := bankRule R F (hbank 0)
  have hB (n : ℕ) : B.run x n =
      (some ⟨(R.run x n).1, hbank n⟩, (R.run x n).2) :=
    bankRule_run R x F hbank n
  by_cases hc : R.clocked
  · obtain ⟨m, ⟨N, T, hT, hp⟩, hm⟩ := hc
    letI : Fintype (PeriodicTrack m) := (periodicTrack_finite m N T hT hp).fintype
    have hmove (n : ℕ) :
        (B.step (B.run x n).1 (selectionObservation B x n)).2 = m n := by
      unfold selectionObservation
      rw [hB n]
      exact clockedMove_run R m hm x n
    refine ⟨(Option ↥F) × PeriodicTrack m, inferInstance, clockOverlay B m, ?_, ?_⟩
    · intro n
      rw [clockOverlay_run B m x hmove n, hB n]
      exact ⟨rfl, rfl⟩
    · intro _
      exact clockOverlay_clocked B m N T hT hp
  · refine ⟨Option ↥F, inferInstance, B, ?_, ?_⟩
    · intro n
      rw [hB n]
      exact ⟨rfl, rfl⟩
    · intro h
      exact (hc h).elim

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectionVirtual_run
#print axioms Agafonov.Algthermo.retainedIncrease_hasSelection
#print axioms Agafonov.Algthermo.quotaRecentSelection
#print axioms Agafonov.Algthermo.quotaRunStateBank
#print axioms Agafonov.Algthermo.periodicTrackNext_at
#print axioms Agafonov.Algthermo.periodicTrackAt_read
#print axioms Agafonov.Algthermo.periodicTrack_finite
#print axioms Agafonov.Algthermo.clockedMove_run
#print axioms Agafonov.Algthermo.quotaFiniteSimulation
