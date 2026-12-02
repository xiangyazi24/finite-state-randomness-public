import Agafonov.Algthermo.QuotaFiniteControl
import Agafonov.Algthermo.QuotaTiming
import Agafonov.Algthermo.AffineCycleBuffers
import Agafonov.Algthermo.AffineMacroNormality
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

namespace Agafonov.Algthermo

open scoped BigOperators Classical

noncomputable section

/-- A physical trailing head advances by at most the elapsed time. -/
private theorem quotaLayout_position_interval {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (i : Fin k) (n d : ℕ) :
    (R.run x n).2 i ≤ (R.run x (n + d)).2 i ∧
      (R.run x (n + d)).2 i ≤ (R.run x n).2 i + d := by
  induction d with
  | zero => simp
  | succ d ih =>
      obtain ⟨hlo, hhi⟩ := ih
      have hstep : (R.run x (n + d + 1)).2 i =
          (R.run x (n + d)).2 i +
            ((R.step (R.run x (n + d)).1
              (selectionObservation R x (n + d))).2 i).toNat := rfl
      have hbit : ((R.step (R.run x (n + d)).1
          (selectionObservation R x (n + d))).2 i).toNat ≤ 1 := by
        cases (R.step (R.run x (n + d)).1
          (selectionObservation R x (n + d))).2 i <;> decide
      rw [show n + (d + 1) = n + d + 1 by omega, hstep]
      omega

/-- The physical position of every trailer is at most leader time. -/
theorem quotaLayout_position_le {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (i : Fin k) (n : ℕ) :
    (R.run x n).2 i ≤ n := by
  have H := (quotaLayout_position_interval R x i 0 n).2
  change (R.run x (0 + n)).2 i ≤ 0 + n at H
  simpa only [Nat.zero_add] using H

private theorem quotaLayout_position_mono {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (i : Fin k) :
    Monotone (fun n => (R.run x n).2 i) := by
  intro n t hnt
  have H := (quotaLayout_position_interval R x i n (t - n)).1
  rw [show n + (t - n) = t by omega] at H
  exact H

/-- A common positive period for the quota boundaries and the eventual
movement word, with alignment beyond one further complete period.
Every strictly slower trailer then has strict lag at the alignment. -/
theorem clockedQuota_layout {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b)
    (hc : R.clocked)
    (hq : HasQuota (fun n => R.accepts (R.run x n).1 = true)) :
    ∃ N L K : ℕ, ∃ D : Fin k → ℕ,
      0 < K ∧ 0 < L ∧ K ≤ L ∧
      (∀ j, retained (fun n => R.accepts (R.run x n).1 = true)
          (N + (j + 1) * L) =
        retained (fun n => R.accepts (R.run x n).1 = true)
          (N + j * L) + K) ∧
      (∀ i, D i ≤ L) ∧
      (∀ i, D i < L → (R.run x N).2 i < N) ∧
      ∀ v u i, (R.run x (N + v * L + u)).2 i =
        (R.run x (N + u)).2 i + v * D i := by
  let P : ℕ → Prop := fun n => R.accepts (R.run x n).1 = true
  change HasQuota P at hq
  obtain ⟨N₀, L₀, K₀, hK₀, hL₀, hquota⟩ := hq
  obtain ⟨m, ⟨N₁, T, hT, hperiod⟩, hm⟩ := hc
  have hKle : K₀ ≤ L₀ := by
    have H := (retainedIntervalBound P N₀ L₀).2
    have E : retained P (N₀ + L₀) = retained P N₀ + K₀ := by
      simpa using hquota 0
    omega
  let L := T * L₀
  let K := T * K₀
  let B := N₀ + N₁ * L₀
  let N := B + L
  have hL : 0 < L := Nat.mul_pos hT hL₀
  have hK : 0 < K := Nat.mul_pos hT hK₀
  have hKL : K ≤ L := Nat.mul_le_mul_left T hKle
  have hB : N₁ ≤ B := by
    have H := Nat.mul_le_mul_left N₁ (show 1 ≤ L₀ by omega)
    rw [Nat.mul_one] at H
    dsimp only [B]
    omega
  have hperiodL (n : ℕ) (hn : N₁ ≤ n) : m (n + L) = m n := by
    have hiter (j : ℕ) : m (n + j * T) = m n := by
      induction j with
      | zero => simp
      | succ j ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc,
            hperiod (n + j * T) (by omega), ih]
    change m (n + T * L₀) = m n
    rw [Nat.mul_comm T L₀]
    exact hiter L₀
  have hstep (n : ℕ) (i : Fin k) :
      (R.run x (n + 1)).2 i = (R.run x n).2 i + (m n i).toNat := by
    change (R.run x n).2 i +
      ((R.step (R.run x n).1 (selectionObservation R x n)).2 i).toNat = _
    rw [clockedMove_run R m hm x n]
  let D : Fin k → ℕ := fun i => (R.run x (B + L)).2 i - (R.run x B).2 i
  have hD (i : Fin k) : D i ≤ L := by
    have H := (quotaLayout_position_interval R x i B L).2
    dsimp only [D]
    omega
  have hone (u : ℕ) (i : Fin k) :
      (R.run x (B + u + L)).2 i =
        (R.run x (B + u)).2 i + D i := by
    induction u with
    | zero =>
        have H := (quotaLayout_position_interval R x i B L).1
        simp only [Nat.add_zero, D]
        omega
    | succ u ih =>
        rw [show B + (u + 1) + L = B + u + L + 1 by omega,
          show B + (u + 1) = B + u + 1 by omega,
          hstep (B + u + L) i, hstep (B + u) i,
          hperiodL (B + u) (by omega), ih]
        omega
  have hlag (i : Fin k) (hi : D i < L) : (R.run x N).2 i < N := by
    have H : (R.run x N).2 i = (R.run x B).2 i + D i := by
      simpa only [N, Nat.add_zero] using hone 0 i
    rw [H]
    have hb := quotaLayout_position_le R x i B
    change (R.run x B).2 i + D i < B + L
    omega
  have honeN (u : ℕ) (i : Fin k) :
      (R.run x (N + u + L)).2 i =
        (R.run x (N + u)).2 i + D i := by
    simpa only [N, Nat.add_assoc] using hone (L + u) i
  have hgeom (v u : ℕ) (i : Fin k) :
      (R.run x (N + v * L + u)).2 i =
        (R.run x (N + u)).2 i + v * D i := by
    induction v with
    | zero => simp
    | succ v ih =>
        have E : N + (v + 1) * L + u = N + (v * L + u) + L := by
          rw [Nat.succ_mul]
          omega
        rw [E, honeN (v * L + u) i, ← Nat.add_assoc N (v * L) u,
          ih, Nat.succ_mul]
        omega
  have hquotaN (j : ℕ) :
      retained P (N + (j + 1) * L) =
        retained P (N + j * L) + K := by
    have E (v : ℕ) : N + v * L =
        N₀ + ((N₁ + T) + v * T) * L₀ := by
      dsimp only [N, B, L]
      ring
    rw [E (j + 1), E j]
    simp_rw [quotaBoundaryCount P N₀ L₀ K₀ hquota]
    dsimp only [K]
    ring
  exact ⟨N, L, K, D, hK, hL, hKL, hquotaN, hD, hlag, hgeom⟩

/-- During a positive leader macro, a moving trailer is inside its old
buffer plus the fresh block on its own slope. A stationary trailer
does not change position. -/
theorem quotaLayout_macroOffset {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (N L : ℕ)
    (D : Fin k → ℕ) (hD : ∀ i, D i ≤ L)
    (hlag : ∀ i, D i < L → (R.run x N).2 i < N)
    (hgeom : ∀ (v u : ℕ) (i : Fin k),
      (R.run x (N + v * L + u)).2 i =
        (R.run x (N + u)).2 i + v * D i)
    (a u : ℕ) (hu : u < a * L) (i : Fin k) :
    (R.run x (N + u)).2 i < N + a * D i ∧
      (D i = 0 → (R.run x (N + u)).2 i = (R.run x N).2 i) := by
  have hend : (R.run x (N + a * L)).2 i = (R.run x N).2 i + a * D i := by
    simpa only [Nat.add_zero] using hgeom a 0 i
  have hupper := quotaLayout_position_mono R x i
    (show N + u ≤ N + a * L by omega)
  change (R.run x (N + u)).2 i ≤ (R.run x (N + a * L)).2 i at hupper
  rw [hend] at hupper
  constructor
  · by_cases he : D i = L
    · rw [he]
      have H := quotaLayout_position_le R x i (N + u)
      omega
    · have hlt : D i < L := lt_of_le_of_ne (hD i) he
      have H := hlag i hlt
      omega
  · intro hz
    have hlo := (quotaLayout_position_interval R x i N u).1
    rw [hz, Nat.mul_zero, Nat.add_zero] at hupper
    exact le_antisymm hupper hlo

/-- Merge equal physical slopes from all copies and omit stationary
tracks. One leader and at most k trailers are charged to each copy. -/
def quotaLayoutSlopes {s k : ℕ} (a : Fin s → ℕ) (L : ℕ) (D : Fin k → ℕ) :
    Finset ℕ :=
  ((Finset.univ : Finset (Fin s × Option (Fin k))).image
    (fun v => a v.1 * (match v.2 with | none => L | some i => D i))).filter
      (fun n => 0 < n)

theorem quotaLayoutSlope_mem {s k : ℕ} (a : Fin s → ℕ) (L : ℕ)
    (D : Fin k → ℕ) (i : Fin s) (o : Option (Fin k))
    (hp : 0 < a i * (match o with | none => L | some j => D j)) :
    a i * (match o with | none => L | some j => D j) ∈ quotaLayoutSlopes a L D := by
  cases o with
  | none =>
      unfold quotaLayoutSlopes
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, none), Finset.mem_univ _, rfl⟩, hp⟩
  | some j =>
      unfold quotaLayoutSlopes
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, some j), Finset.mem_univ _, rfl⟩, hp⟩

theorem quotaLayoutSlope_positive {s k : ℕ} (a : Fin s → ℕ) (L : ℕ)
    (D : Fin k → ℕ) {n : ℕ} (hn : n ∈ quotaLayoutSlopes a L D) : 0 < n := by
  unfold quotaLayoutSlopes at hn
  exact (Finset.mem_filter.mp hn).2

theorem quotaLayoutSlopes_card {s k : ℕ} (a : Fin s → ℕ) (L : ℕ)
    (D : Fin k → ℕ) : (quotaLayoutSlopes a L D).card ≤ s * (k + 1) := by
  let F := (Finset.univ : Finset (Fin s × Option (Fin k)))
  let f := fun v : Fin s × Option (Fin k) =>
    a v.1 * (match v.2 with | none => L | some i => D i)
  change ((F.image f).filter (fun n => 0 < n)).card ≤ s * (k + 1)
  calc
    _ ≤ (F.image f).card := Finset.card_filter_le _ _
    _ ≤ F.card := Finset.card_image_le
    _ = _ := by
      simp only [F, Finset.card_univ, Fintype.card_prod, Fintype.card_option,
        Fintype.card_fin]

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.quotaLayout_position_le
#print axioms Agafonov.Algthermo.clockedQuota_layout
#print axioms Agafonov.Algthermo.quotaLayout_macroOffset
#print axioms Agafonov.Algthermo.quotaLayoutSlope_mem
#print axioms Agafonov.Algthermo.quotaLayoutSlope_positive
#print axioms Agafonov.Algthermo.quotaLayoutSlopes_card
