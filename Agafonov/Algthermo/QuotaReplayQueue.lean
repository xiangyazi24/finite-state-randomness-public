import Agafonov.Algthermo.QuotaTiming
import Mathlib.Data.Fintype.Pi

namespace Agafonov.Algthermo

open Multihead
open scoped Classical

noncomputable section

/-- Moving an interval by a fixed raw offset changes its retained count
by at most that offset. -/
private theorem retainedInterval_shift (P : ℕ → Prop) (a d s : ℕ) :
    retained P (a + d) - retained P a ≤
      retained P (a + s + d) - retained P (a + s) + s ∧
    retained P (a + s + d) - retained P (a + s) ≤
      retained P (a + d) - retained P a + s := by
  have ha := retainedIntervalBound P a s
  have hb := retainedIntervalBound P (a + d) s
  have hc := retainedMonotone P (show a ≤ a + d by omega)
  have hd := retainedMonotone P (show a + s ≤ a + s + d by omega)
  rw [show a + d + s = a + s + d by omega] at hb
  omega

/-- Equal-duration intervals have comparable production counts,
including intervals intersecting the initial transient. -/
theorem quotaEqualIntervalBound (P : ℕ → Prop) (N L k : ℕ)
    (hL : 0 < L)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k)
    (a c d : ℕ) :
    retained P (c + d) - retained P c ≤
      retained P (a + d) - retained P a + (4 * k + 2 * N) := by
  have ha := (quotaScaledInterval P N L k hL hq
    (a + N) (a + N + d) (by omega) (by omega)).1
  have hc := (quotaScaledInterval P N L k hL hq
    (c + N) (c + N + d) (by omega) (by omega)).2
  rw [show a + N + d - (a + N) = d by omega] at ha
  rw [show c + N + d - (c + N) = d by omega] at hc
  let A := retained P (a + N + d) - retained P (a + N)
  let B := retained P (c + N + d) - retained P (c + N)
  change d * k ≤ A * L + L * k + L * k at ha
  change B * L ≤ d * k + L * k + L * k at hc
  have he : (4 * k) * L = L * k + L * k + L * k + L * k := by ring
  have hscaled : B * L ≤ (A + 4 * k) * L := by
    rw [Nat.add_mul, he]
    omega
  have hab : B ≤ A + 4 * k := by
    apply Nat.le_of_not_gt
    intro hn
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right hn hL)
  have hsa := (retainedInterval_shift P a d N).2
  have hsc := (retainedInterval_shift P c d N).1
  change A ≤ retained P (a + d) - retained P a + N at hsa
  change retained P (c + d) - retained P c ≤ B + N at hsc
  omega

/-- A consumer's rank advances only on retained leader letters, and
then by at most one. -/
def ReplayConsumption (P : ℕ → Prop) (D : ℕ → ℕ) : Prop :=
  D 0 = 0 ∧ ∀ n, D n ≤ D (n + 1) ∧
    D (n + 1) - D n ≤ (if P n then 1 else 0)

/-- The consumer's increase in any physical interval is bounded by
the number of main selections in that interval. -/
theorem replayConsumption_interval (P : ℕ → Prop) (D : ℕ → ℕ)
    (hD : ReplayConsumption P D) (a : ℕ) :
    ∀ d, D a ≤ D (a + d) ∧
      D (a + d) - D a ≤ retained P (a + d) - retained P a := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show a + (d + 1) = a + d + 1 by omega]
      have hs := hD.2 (a + d)
      have hr := retained_succ P (a + d)
      have hm := retainedMonotone P (show a ≤ a + d by omega)
      omega

/-- No output trailing head can be ahead of the output leader. -/
theorem replayConsumption_le (P : ℕ → Prop) (D : ℕ → ℕ)
    (hD : ReplayConsumption P D) (n : ℕ) : D n ≤ retained P n := by
  have h := replayConsumption_interval P D hD 0 n
  have hz : retained P 0 = 0 := by simp [retained]
  simp only [Nat.zero_add, hD.1, hz, Nat.sub_zero] at h
  exact h.2

private theorem replayPosition_step {b q h : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h)
    (y : ℕ → Fin b) (i : Fin h) (n : ℕ) :
    G.position y n i ≤ G.position y (n + 1) i ∧
      G.position y (n + 1) i - G.position y n i ≤ 1 := by
  let m := (G.step (G.run y n).1 (fun j => y ((G.run y n).2 j))
    (y n)).2 i
  have hm : m.toNat ≤ 1 := by cases m <;> decide
  have he : G.position y (n + 1) i = G.position y n i + m.toNat := rfl
  omega

/-- Actual output-gambler trailing positions satisfy the consumption
law in the raw clock. -/
theorem replayConsumption_adaptive {b q h : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h)
    (x : ℕ → Fin b) (P : ℕ → Prop) (i : Fin h) :
    ReplayConsumption P (fun n => G.position (output x P) (retained P n) i) := by
  constructor
  · change G.position (output x P) (retained P 0) i = 0
    have hz : retained P 0 = 0 := by simp [retained]
    calc
      G.position (output x P) (retained P 0) i =
          G.position (output x P) 0 i :=
        congrArg (fun t => G.position (output x P) t i) hz
      _ = 0 := rfl
  · intro n
    change G.position (output x P) (retained P n) i ≤
        G.position (output x P) (retained P (n + 1)) i ∧
      G.position (output x P) (retained P (n + 1)) i -
        G.position (output x P) (retained P n) i ≤ (if P n then 1 else 0)
    by_cases hp : P n
    · simp only [retained_succ, if_pos hp]
      exact replayPosition_step G (output x P) i (retained P n)
    · rw [retained_succ, if_neg hp, Nat.add_zero]
      exact ⟨le_rfl, by omega⟩

/-- A replay leader scans while its FIFO is not full. The raw cursor is
a mathematical description of the execution, not a stored register. -/
def quotaReplayCursor (P : ℕ → Prop) (D : ℕ → ℕ) (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let p := quotaReplayCursor P D C n
      if retained P p < D n + C then p + 1 else p

/-- A replay leader starts at zero and moves by zero or one per tick. -/
theorem quotaReplayCursor_step (P : ℕ → Prop) (D : ℕ → ℕ)
    (C n : ℕ) :
    quotaReplayCursor P D C n ≤ quotaReplayCursor P D C (n + 1) ∧
      quotaReplayCursor P D C (n + 1) ≤ quotaReplayCursor P D C n + 1 := by
  rw [quotaReplayCursor]
  split <;> omega

/-- No replay leader is ever physically ahead of the main leader. -/
theorem quotaReplayCursor_le (P : ℕ → Prop) (D : ℕ → ℕ) (C : ℕ) :
    ∀ n, quotaReplayCursor P D C n ≤ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hs := (quotaReplayCursor_step P D C n).2
      omega

/-- Either no freeze has occurred, or the cursor has scanned
continuously since a previous full-queue freeze. -/
private theorem quotaReplayCursor_history (P : ℕ → Prop) (D : ℕ → ℕ)
    (C : ℕ) (n : ℕ) :
    quotaReplayCursor P D C n = n ∨
      ∃ u < n, D u + C ≤ retained P (quotaReplayCursor P D C u) ∧
        quotaReplayCursor P D C n =
          quotaReplayCursor P D C u + (n - (u + 1)) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      by_cases hs : retained P (quotaReplayCursor P D C n) < D n + C
      · have he : quotaReplayCursor P D C (n + 1) =
            quotaReplayCursor P D C n + 1 := by
          rw [quotaReplayCursor, if_pos hs]
        rcases ih with h | ⟨u, hu, hf, hp⟩
        · exact Or.inl (by rw [he, h])
        · exact Or.inr ⟨u, by omega, hf, by omega⟩
      · refine Or.inr ⟨n, by omega, by omega, ?_⟩
        rw [quotaReplayCursor, if_neg hs]
        simp

/-- The demand rank never exceeds the produced rank. If the replay
leader is strictly behind the main leader, its FIFO is nonempty. -/
theorem quotaReplayCursor_ready (P : ℕ → Prop) (D : ℕ → ℕ)
    (hD : ReplayConsumption P D) (B C : ℕ) (hC : B + 2 ≤ C)
    (hcompare : ∀ a c d, retained P (c + d) - retained P c ≤
      retained P (a + d) - retained P a + B) (n : ℕ) :
    D n ≤ retained P (quotaReplayCursor P D C n) ∧
      (quotaReplayCursor P D C n < n →
        D n < retained P (quotaReplayCursor P D C n)) := by
  let p := quotaReplayCursor P D C
  change D n ≤ retained P (p n) ∧ (p n < n → D n < retained P (p n))
  have hh : p n = n ∨ ∃ u < n, D u + C ≤ retained P (p u) ∧
      p n = p u + (n - (u + 1)) :=
    quotaReplayCursor_history P D C n
  rcases hh with hp | ⟨u, hu, hf, hp⟩
  · rw [hp]
    exact ⟨replayConsumption_le P D hD n, fun hn => (Nat.lt_irrefl n hn).elim⟩
  · let d := n - (u + 1)
    have he : u + 1 + d = n := by dsimp only [d]; omega
    have hp' : p u + d = p n := hp.symm
    have hdem := replayConsumption_interval P D hD (u + 1) d
    have hc := hcompare (p u) (u + 1) d
    rw [he] at hdem
    rw [he, hp'] at hc
    have hs := hD.2 u
    have hb : (if P u then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    have hmain := retainedMonotone P (show u + 1 ≤ n by omega)
    have hprod := retainedMonotone P (show p u ≤ p n by omega)
    have hstrict : D n < retained P (p n) := by omega
    exact ⟨hstrict.le, fun _ => hstrict⟩

/-- The greedy producer never accumulates more than its finite capacity. -/
theorem quotaReplayCursor_capacity (P : ℕ → Prop) (D : ℕ → ℕ)
    (hD : ReplayConsumption P D) (C : ℕ) :
    ∀ n, retained P (quotaReplayCursor P D C n) ≤ D n + C := by
  intro n
  induction n with
  | zero =>
      change retained P 0 ≤ D 0 + C
      simp [retained]
  | succ n ih =>
      have hmono := (hD.2 n).1
      by_cases hs : retained P (quotaReplayCursor P D C n) < D n + C
      · rw [quotaReplayCursor, if_pos hs]
        have hinc := (retainedIntervalBound P (quotaReplayCursor P D C n) 1).2
        omega
      · rw [quotaReplayCursor, if_neg hs]
        omega

/-- The exact quota supplies a uniform finite capacity, including the
initial transient. -/
theorem quotaReplayCursor_invariant (P : ℕ → Prop) (D : ℕ → ℕ)
    (hD : ReplayConsumption P D) (N L k : ℕ) (hL : 0 < L)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) :
    let C := 4 * k + 2 * N + 2
    ∀ n, quotaReplayCursor P D C n ≤ n ∧
      D n ≤ retained P (quotaReplayCursor P D C n) ∧
      retained P (quotaReplayCursor P D C n) ≤ D n + C ∧
      (quotaReplayCursor P D C n < n →
        D n < retained P (quotaReplayCursor P D C n)) := by
  dsimp only
  intro n
  have hr := quotaReplayCursor_ready P D hD (4 * k + 2 * N)
    (4 * k + 2 * N + 2) le_rfl (quotaEqualIntervalBound P N L k hL hq) n
  exact ⟨quotaReplayCursor_le P D _ n, hr.1,
    quotaReplayCursor_capacity P D hD _ n, hr.2⟩

/-- The FIFO contains exactly the already scanned output letters
from the current demand rank onward. -/
def quotaReplayContents {b : ℕ} (x : ℕ → Fin b) (P : ℕ → Prop)
    (D : ℕ → ℕ) (C n : ℕ) : List (Fin b) :=
  (selectedWord x P (quotaReplayCursor P D C n)).drop (D n)

theorem quotaReplayContents_length {b : ℕ} (x : ℕ → Fin b) (P : ℕ → Prop)
    (D : ℕ → ℕ) (C n : ℕ) :
    (quotaReplayContents x P D C n).length =
      retained P (quotaReplayCursor P D C n) - D n := by
  rw [quotaReplayContents, List.length_drop, selectedWord_length]

/-- The scan decision can be made using only the finite FIFO length. -/
theorem quotaReplayContents_scan {b : ℕ} (x : ℕ → Fin b) (P : ℕ → Prop)
    (D : ℕ → ℕ) (C n : ℕ)
    (hready : D n ≤ retained P (quotaReplayCursor P D C n)) :
    (quotaReplayContents x P D C n).length < C ↔
      retained P (quotaReplayCursor P D C n) < D n + C := by
  rw [quotaReplayContents_length]
  omega

/-- A demand read at a retained leader position is available. The
empty-FIFO case uses the current leader letter, after the wager. -/
theorem quotaReplayContents_read {b : ℕ} (x : ℕ → Fin b) (P : ℕ → Prop)
    (D : ℕ → ℕ) (C n : ℕ) (hn : P n)
    (hready : D n ≤ retained P (quotaReplayCursor P D C n))
    (hlag : quotaReplayCursor P D C n < n →
      D n < retained P (quotaReplayCursor P D C n)) :
    (quotaReplayContents x P D C n).head?.getD (x n) =
      output x P (D n) := by
  by_cases hlt : D n < retained P (quotaReplayCursor P D C n)
  · unfold quotaReplayContents
    rw [selectedWord_eq_output]
    have hlen : D n < (prefixList (output x P)
        (retained P (quotaReplayCursor P D C n))).length := by
      rw [prefix_length]
      exact hlt
    rw [List.drop_eq_getElem_cons hlen]
    simp [prefixList]
  · have he : D n = retained P (quotaReplayCursor P D C n) := by omega
    have hp : quotaReplayCursor P D C n = n := by
      have hle := quotaReplayCursor_le P D C n
      apply Nat.le_antisymm hle
      apply Nat.le_of_not_gt
      intro h
      exact hlt (hlag h)
    have hempty : quotaReplayContents x P D C n = [] := by
      unfold quotaReplayContents
      apply List.drop_of_length_le
      rw [selectedWord_length]
      omega
    rw [hempty]
    change x n = output x P (D n)
    rw [he, hp, output_at_selected x P n hn]

/-- Appending a suffix commutes with dropping positions within the
original word. -/
private theorem replayDrop_append {α : Type} (u v : List α) (m : ℕ)
    (hm : m ≤ u.length) : (u ++ v).drop m = u.drop m ++ v := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
      cases u with
      | nil => simp at hm
      | cons a u =>
          change (u ++ v).drop m = u.drop m ++ v
          apply ih
          simp only [List.length_cons] at hm
          omega

/-- The optional new FIFO letter is supplied by the current replay
leader, never by a future raw address. -/
def quotaReplayArrival {b : ℕ} (x : ℕ → Fin b) (P : ℕ → Prop)
    (D : ℕ → ℕ) (C n : ℕ) : List (Fin b) :=
  if retained P (quotaReplayCursor P D C n) < D n + C then
    if P (quotaReplayCursor P D C n) then [x (quotaReplayCursor P D C n)] else []
  else []

/-- One FIFO step is append-if-scanning followed by drop-if-consuming.
Append must precede drop when the two leaders coincide. -/
theorem quotaReplayContents_step {b : ℕ} (x : ℕ → Fin b) (P : ℕ → Prop)
    (D : ℕ → ℕ) (C n : ℕ)
    (hready : D n ≤ retained P (quotaReplayCursor P D C n))
    (hmono : D n ≤ D (n + 1)) :
    quotaReplayContents x P D C (n + 1) =
      (quotaReplayContents x P D C n ++
        quotaReplayArrival x P D C n).drop (D (n + 1) - D n) := by
  have hs : selectedWord x P (quotaReplayCursor P D C (n + 1)) =
      selectedWord x P (quotaReplayCursor P D C n) ++
        quotaReplayArrival x P D C n := by
    by_cases h : retained P (quotaReplayCursor P D C n) < D n + C
    · rw [quotaReplayCursor, if_pos h, quotaReplayArrival, if_pos h]
      exact selectedWord_succ x P _
    · rw [quotaReplayCursor, if_neg h, quotaReplayArrival, if_neg h, List.append_nil]
  unfold quotaReplayContents
  rw [hs]
  have hd : D n ≤ (selectedWord x P (quotaReplayCursor P D C n)).length := by
    rw [selectedWord_length]
    exact hready
  rw [← replayDrop_append _ _ _ hd, List.drop_drop, Nat.add_sub_of_le hmono]

/-- Bounded FIFO words are genuinely finite registers. -/
abbrev ReplayRegister (α : Type) (C : ℕ) := {w : List α // w.length ≤ C}

noncomputable instance replayRegisterFintype {α : Type} [Fintype α] (C : ℕ) :
    Fintype (ReplayRegister α C) := by
  classical
  let f : ReplayRegister α C → (Fin C → Option α) :=
    fun w i => w.val[i.val]?
  apply Fintype.ofInjective f
  intro u v huv
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < C
  · exact congrFun huv ⟨i, hi⟩
  · have hu : u.val.length ≤ i := u.property.trans (Nat.le_of_not_lt hi)
    have hv : v.val.length ≤ i := v.property.trans (Nat.le_of_not_lt hi)
    rw [List.getElem?_eq_none hu, List.getElem?_eq_none hv]

/-- A total finite-state update; saturation is only a fallback on
histories where the queue invariant has not been established. -/
def replayRegisterStep {α : Type} (C : ℕ) (w : ReplayRegister α C)
    (scanning accepting consuming : Bool) (a : α) : ReplayRegister α C :=
  ⟨(((w.val ++ (if scanning && accepting then [a] else [])).drop
    consuming.toNat).take C), by simp⟩

/-- On the tested execution the bounded-register update is exact,
with no saturation and no hidden cursor arithmetic in the register. -/
theorem quotaReplayRegister_step {b : ℕ} (x : ℕ → Fin b) (P : ℕ → Prop)
    (D : ℕ → ℕ) (C n : ℕ)
    (hready : D n ≤ retained P (quotaReplayCursor P D C n))
    (hmono : D n ≤ D (n + 1))
    (hcur : (quotaReplayContents x P D C n).length ≤ C)
    (hnext : (quotaReplayContents x P D C (n + 1)).length ≤ C)
    (consume : Bool) (hconsume : consume.toNat = D (n + 1) - D n) :
    replayRegisterStep C ⟨quotaReplayContents x P D C n, hcur⟩
      (decide ((quotaReplayContents x P D C n).length < C))
      (decide (P (quotaReplayCursor P D C n))) consume
      (x (quotaReplayCursor P D C n)) =
        ⟨quotaReplayContents x P D C (n + 1), hnext⟩ := by
  classical
  apply Subtype.ext
  have ha :
      (if (decide ((quotaReplayContents x P D C n).length < C) &&
          decide (P (quotaReplayCursor P D C n))) then
          [x (quotaReplayCursor P D C n)] else []) =
        quotaReplayArrival x P D C n := by
    by_cases hs : (quotaReplayContents x P D C n).length < C
    · have hs' := (quotaReplayContents_scan x P D C n hready).1 hs
      by_cases hp : P (quotaReplayCursor P D C n)
      · simp [hs, hs', hp, quotaReplayArrival]
      · simp [hs, hs', hp, quotaReplayArrival]
    · have hs' : ¬ retained P (quotaReplayCursor P D C n) < D n + C :=
        fun h => hs ((quotaReplayContents_scan x P D C n hready).2 h)
      simp [hs, hs', quotaReplayArrival]
  change ((quotaReplayContents x P D C n ++
      (if (decide ((quotaReplayContents x P D C n).length < C) &&
          decide (P (quotaReplayCursor P D C n))) then
          [x (quotaReplayCursor P D C n)] else [])).drop
        consume.toNat).take C = _
  rw [ha, hconsume, ← quotaReplayContents_step x P D C n hready hmono]
  exact List.take_of_length_le hnext

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.quotaEqualIntervalBound
#print axioms Agafonov.Algthermo.replayConsumption_interval
#print axioms Agafonov.Algthermo.replayConsumption_le
#print axioms Agafonov.Algthermo.replayConsumption_adaptive
#print axioms Agafonov.Algthermo.quotaReplayCursor_step
#print axioms Agafonov.Algthermo.quotaReplayCursor_le
#print axioms Agafonov.Algthermo.quotaReplayCursor_ready
#print axioms Agafonov.Algthermo.quotaReplayCursor_capacity
#print axioms Agafonov.Algthermo.quotaReplayCursor_invariant
#print axioms Agafonov.Algthermo.quotaReplayContents_length
#print axioms Agafonov.Algthermo.quotaReplayContents_scan
#print axioms Agafonov.Algthermo.quotaReplayContents_read
#print axioms Agafonov.Algthermo.quotaReplayContents_step
#print axioms Agafonov.Algthermo.quotaReplayRegister_step
