module
public import Agafonov.Algthermo.Heads.PairingMaskTimes
public import Agafonov.NivenBlocking
public import Agafonov.NivenBlocking
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# Counting alarm opportunities by synchronized rank

In the three-head separation (§4), eligible masks occur exactly at
the completed pair ranks that are powers of two. At any physical
cutoff, the winning alarms are the one bits among the initial
segment of the sampled mask stream.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

private def powerRank (i : ℕ) : Prop := ∃ e : ℕ, i+1 = 2^e

private theorem powerRank_count (n : ℕ) :
    retained powerRank n = if n = 0 then 0 else Nat.log 2 n+1 := by
  rw [retained_eq_natCount, Nat.count_eq_card_filter_range]
  by_cases hn : n = 0
  · subst n
    simp
  rw [ite_eq_right hn]
  let S := (Finset.range n).filter powerRank
  change S.card = _
  let g (e : ℕ) := 2^e-1
  have hh : StrictMono (fun e : ℕ => (2 : ℕ)^e) := pow_right_strictMono₀ (by decide)
  have hpos (e : ℕ) : 0 < (2 : ℕ)^e := Nat.two_pow_pos _
  have hmem (e : ℕ) (he : e ∈ Finset.range (Nat.log 2 n+1)) : g e ∈ S := by
    have he' : e ≤ Nat.log 2 n := by have := Finset.mem_range.mp he; omega
    have hle := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).mp he'
    have hpositive := hpos e
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [g]; omega),
      ⟨e,by dsimp [g]; omega⟩⟩
  have hcard : (Finset.range (Nat.log 2 n+1)).card = S.card := by
    apply Finset.card_bij (fun e _ => g e) hmem
    · intro i _ j _ he
      apply hh.injective
      dsimp [g] at he
      have hi := hpos i
      have hj := hpos j
      change (2 : ℕ)^i = 2^j
      omega
    · intro j hj
      obtain ⟨hj',e,he⟩ := Finset.mem_filter.mp hj
      change j+1 = 2^e at he
      have hjn := Finset.mem_range.mp hj'
      have he' := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).mpr (show 2^e ≤ n by omega)
      exact ⟨e,Finset.mem_range.mpr (by omega),by dsimp [g]; omega⟩
  simpa only [Finset.card_range] using hcard.symm

private theorem pairingMaskTime_add_two (A B : ℕ → Fin 2) (j : ℕ) :
    pairingMaskTime A B (j+2) ↔ pairingSync A B j ∧
      ∃ e : ℕ, (pairingRun A B (j+1)).2.2 = 2^e := by
  constructor
  · rintro ⟨i,hi,hs,hp⟩
    have he : i = j := by omega
    subst i
    exact ⟨hs,hp⟩
  · rintro ⟨hs,hp⟩
    exact ⟨j,rfl,hs,hp⟩

/-- The number of eligible masks after the first `n` rounds is
one plus the binary logarithm of the completed pair count when positive. -/
theorem pairingMask_count_rounds (A B : ℕ → Fin 2) (n : ℕ) :
    let p := (pairingRun A B n).2.2
    retained (pairingMaskTime A B) (n+2) = if p = 0 then 0 else Nat.log 2 p+1 := by
  intro p
  rw [← powerRank_count]
  induction n with
  | zero =>
    have h₀ : ¬ pairingMaskTime A B 0 := by
      rintro ⟨j,hj,_,_⟩
      omega
    have h₁ : ¬ pairingMaskTime A B 1 := by
      rintro ⟨j,hj,_,_⟩
      omega
    change retained (pairingMaskTime A B) (1+1) = retained powerRank 0
    rw [retained_succ,retained_succ,ite_eq_right h₁,ite_eq_right h₀]
    simp [retained]
  | succ n ih =>
    change retained (pairingMaskTime A B) (n+2+1) =
      retained powerRank (pairingRun A B (n+1)).2.2
    change retained (pairingMaskTime A B) (n+2) =
      retained powerRank (pairingRun A B n).2.2 at ih
    rw [retained_succ, ih]
    by_cases hs : pairingSync A B n
    · rw [pairingMaskTime_add_two, pairingCount_succ, ite_eq_left hs, retained_succ]
      simp only [powerRank, hs, true_and]
      rfl
    · rw [pairingMaskTime_add_two, pairingCount_succ, ite_eq_right hs, Nat.add_zero]
      simp only [hs, false_and, ite_false, Nat.add_zero]

private theorem one_count_sample (A : ℕ → Fin 2) (P : ℕ → Prop) (n : ℕ) :
    retained (fun i => P i ∧ A i = 1) n =
      stepBlockCount (fun j => A (Nat.nth P j)) [1] 1 0 (retained P n) := by
  induction n with
  | zero => simp [retained, stepBlockCount]
  | succ n ih =>
    rw [retained_succ, retained_succ, ih]
    by_cases h : P n
    · rw [ite_eq_left h, stepBlockCount_succ]
      have he : Nat.nth P (retained P n) = n := by rw [retained_eq_natCount, Nat.nth_count h]
      simp [he,h,blockIndicator,prefixList]
    · simp [h]

private theorem physical_alarm_count (A B : ℕ → Fin 2) (n : ℕ) :
    retained (pairingAlarmAt A B) (4*n) =
      retained (fun i => pairingMaskTime A B i ∧ A i = 1) n := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [show 4*(n+1) = ((4*n+1)+1+1)+1 by omega]
    rw [retained_succ,retained_succ,retained_succ,retained_succ,ih,retained_succ]
    have h₁ : (4*n+1)%4 ≠ 0 := by omega
    have h₂ : (4*n+1+1)%4 ≠ 0 := by omega
    have h₃ : (4*n+1+1+1)%4 ≠ 0 := by omega
    have h₀ : (4*n)%4 = 0 := by omega
    have hdiv : (4*n)/4 = n := by omega
    simp only [pairingAlarmAt,h₀,h₁,h₂,h₃,hdiv,true_and,false_and,ite_false,Nat.add_zero]
    by_cases h : pairingMaskTime A B n ∧ A n = 1 <;> simp [h]

/-- Winning alarms at physical cutoff `4*n` are counted by the one
symbols in the sampled mask stream through the corresponding opportunity. -/
theorem pairingAlarm_count_sample (A B : ℕ → Fin 2) (n : ℕ) :
    retained (pairingAlarmAt A B) (4*n) =
      stepBlockCount (fun j => A (Nat.nth (pairingMaskTime A B) j)) [1] 1 0
        (retained (pairingMaskTime A B) n) := by
  rw [physical_alarm_count]
  exact one_count_sample A (pairingMaskTime A B) n

end Agafonov.Algthermo.Heads
