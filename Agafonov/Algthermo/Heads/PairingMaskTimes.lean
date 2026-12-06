module
public import Agafonov.Algthermo.Heads.PairingClock
public import Agafonov.Algthermo.Heads.PairingPrefix
public import Agafonov.Algthermo.Heads.PairingMaskAddress
public import Agafonov.Algthermo.SelectionRanks
@[expose] public section

/-!
# Predictable power-of-two mask addresses

A power-of-two pair created in round `j` is masked by the flag at
address `j+2` in the first stream. The pair and its rank are already
determined by strictly earlier flag cells. This is the predictability
needed by the sampled-mask estimate in the three-head separation (§4).
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- All flags read to decide whether an address supplies a mask
lie strictly before that address. -/
theorem pairingMaskTime_prefix_eq (A B A' B' : ℕ → Fin 2) (n : ℕ)
    (hA : ∀ i < n, A i = A' i) (hB : ∀ i < n, B i = B' i) :
    pairingMaskTime A B n ↔ pairingMaskTime A' B' n := by
  have htransfer (X Y X' Y' : ℕ → Fin 2)
      (hx : ∀ i < n, X i = X' i) (hy : ∀ i < n, Y i = Y' i)
      (h : pairingMaskTime X Y n) : pairingMaskTime X' Y' n := by
    obtain ⟨j,hj,hs,e,he⟩ := h
    have hc := pairingClock_le X Y (j+1)
    have hmeta := pairingInternal_prefix_eq X Y X' Y' n j hx hy
      (hc.1.trans_lt (by omega)) (hc.2.1.trans_lt (by omega))
    refine ⟨j,hj,hmeta.1.mp hs,e,?_⟩
    rwa [← hmeta.2]
  exact ⟨htransfer A B A' B' hA hB,
    htransfer A' B' A B (fun i hi => (hA i hi).symm) (fun i hi => (hB i hi).symm)⟩

/-- Every positive count attained by a given horizon has a synchronized
round that creates the pair with that count. -/
theorem pairingCount_attains {A B : ℕ → Fin 2} (n r : ℕ) (hr : 0 < r)
    (h : r ≤ (pairingRun A B n).2.2) :
    ∃ j < n, pairingSync A B j ∧ (pairingRun A B (j+1)).2.2 = r := by
  induction n with
  | zero => simp only [pairingRun] at h; omega
  | succ n ih =>
    by_cases hprev : r ≤ (pairingRun A B n).2.2
    · obtain ⟨j,hj,hs,hr'⟩ := ih hprev
      exact ⟨j,hj.trans (Nat.lt_succ_self n),hs,hr'⟩
    · have he := pairingCount_succ A B n
      by_cases hs : pairingSync A B n
      · rw [ite_eq_left hs] at he
        exact ⟨n,Nat.lt_succ_self n,hs,by omega⟩
      · rw [ite_eq_right hs, Nat.add_zero] at he
        omega

/-- Every positive pair rank below an attained count has a physical
mask address if it is a power of two. In particular an unbounded pair
clock gives infinitely many available mask addresses. -/
theorem pairingMaskTime_infinite (A B : ℕ → Fin 2)
    (h : ∀ r, ∃ n, r ≤ (pairingRun A B n).2.2) : Set.Infinite {n | pairingMaskTime A B n} := by
  classical
  intro hfinite
  let e : ℕ := hfinite.toFinset.sup id
  have he : e < (2 : ℕ)^e := Nat.lt_two_pow_self
  obtain ⟨n,hn⟩ := h (2^e)
  obtain ⟨j,_,hj,hcount⟩ := pairingCount_attains n (2^e) (Nat.two_pow_pos _) hn
  have hmem : j+2 ∈ hfinite.toFinset :=
    hfinite.mem_toFinset.mpr ⟨j,rfl,hj,e,hcount⟩
  have hupper : j+2 ≤ e := Finset.le_sup (f := id) hmem
  have hle := (pairingClock_le A B (j+1)).2.2
  rw [hcount] at hle
  omega

end Agafonov.Algthermo.Heads
