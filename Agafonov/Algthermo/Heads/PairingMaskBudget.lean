module
public import Agafonov.Algthermo.Heads.PairingReferenceTape
public import Agafonov.Algthermo.Heads.PairingClock
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# Polynomial prefix cost of the power-of-two masks

In the adaptive three-head separation (§7.2), each completed pair
uses a new second-column address. The power-of-two ranks before a
physical cutoff can therefore increase the reference prefix
likelihood by only a polynomial factor.
-/

namespace Agafonov.Algthermo.Heads

open scoped Classical

private theorem pairingCount_mono_for_budget (A B : ℕ → Fin 2) :
    Monotone (fun n => (pairingRun A B n).2.2) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pairingCount_succ]
  exact Nat.le_add_right _ _

private theorem pairingCount_le_second (A B : ℕ → Fin 2) (n : ℕ) :
    (pairingRun A B n).2.2 ≤ (pairingRun A B n).2.1 := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    by_cases h : pairingSync A B n
    · rw [pairingRun_sync A B n h]
      exact Nat.add_le_add_right ih 1
    · have hc := pairingCount_succ A B n
      rw [ite_eq_right h,Nat.add_zero] at hc
      rw [hc]
      exact ih.trans (pairingSecond_mono A B (Nat.le_succ n))

private theorem pairingCount_injective_on_sync {A B : ℕ → Fin 2} {i j : ℕ}
    (hi : pairingSync A B i) (hj : pairingSync A B j)
    (h : (pairingRun A B (i+1)).2.2 = (pairingRun A B (j+1)).2.2) : i = j := by
  rcases lt_trichotomy i j with hij | he | hji
  · have hmono := pairingCount_mono_for_budget A B (Nat.succ_le_of_lt hij)
    change (pairingRun A B (i+1)).2.2 ≤ (pairingRun A B j).2.2 at hmono
    rw [pairingCount_succ A B j,ite_eq_left hj] at h
    omega
  · exact he
  · have hmono := pairingCount_mono_for_budget A B (Nat.succ_le_of_lt hji)
    change (pairingRun A B (j+1)).2.2 ≤ (pairingRun A B i).2.2 at hmono
    rw [pairingCount_succ A B i,ite_eq_left hi] at h
    omega

/-- There are at most logarithmically many power-of-two copies in
any finite set of second-column indices below the physical cutoff. -/
theorem pairingPowerCopy_budget (A B : ℕ → Fin 2) (b : Finset ℕ) (N : ℕ)
    (hb : ∀ j ∈ b, j < N+1) :
    (2 : ℕ)^(b.filter (pairingPowerCopy A B)).card ≤ 2*(N+1) := by
  let C := b.filter (pairingPowerCopy A B)
  have hr (j : C) : ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j.val ∧
      ∃ e : ℕ, (pairingRun A B (r+1)).2.2 = 2^e := (Finset.mem_filter.mp j.property).2
  let r (j : C) := Classical.choose (hr j)
  have hs (j : C) := Classical.choose_spec (hr j)
  let e (j : C) := Classical.choose (hs j).2.2
  have he (j : C) : (pairingRun A B (r j+1)).2.2 = 2^e j :=
    Classical.choose_spec (hs j).2.2
  have hbound (j : C) : e j < Nat.log 2 (N+1)+1 := by
    have h := pairingCount_le_second A B (r j+1)
    rw [he j,(hs j).2.1] at h
    have hp := h.trans (hb j.val (Finset.mem_filter.mp j.property).1).le
    exact Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hp)
  let code (j : C) : Fin (Nat.log 2 (N+1)+1) := ⟨e j,hbound j⟩
  have hinj : Function.Injective code := by
    intro i j h
    have he' : e i = e j := congrArg Fin.val h
    have hh : (pairingRun A B (r i+1)).2.2 = (pairingRun A B (r j+1)).2.2 := by rw [he i,he j,he']
    have hr' : r i = r j := pairingCount_injective_on_sync (hs i).1 (hs j).1 hh
    apply Subtype.ext
    have hi : (pairingRun A B (r i+1)).2.1 = i.val := (hs i).2.1
    rw [hr'] at hi
    exact hi.symm.trans (hs j).2.1
  have hcard : C.card ≤ Nat.log 2 (N+1)+1 := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective code hinj
  calc
    _ ≤ (2 : ℕ)^(Nat.log 2 (N+1)+1) := Nat.pow_le_pow_right (by decide) hcard
    _ = 2*2^Nat.log 2 (N+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

end Agafonov.Algthermo.Heads
