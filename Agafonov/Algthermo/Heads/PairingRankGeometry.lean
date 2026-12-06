module
public import Agafonov.Algthermo.Heads.PairingMaskTimes
@[expose] public section

/-!
# Pair ranks and their physical endpoints

In the adaptive three-head separation (§§3.2 and 5.2), the
synchronization order agrees with the order of the later data
endpoints. A physical interval therefore cuts out a consecutive
interval of ranks of at most the same length.
-/

namespace Agafonov.Algthermo.Heads

/-- The available synchronized rounds reach arbitrarily large pair counts. -/
def pairingUnbounded (A B : ℕ → Fin 2) : Prop :=
  ∀ r, ∃ n, r ≤ (pairingRun A B n).2.2

theorem pairingRound_attains {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) :
    ∃ j, pairingSync A B j ∧ (pairingRun A B (j+1)).2.2 = r+1 := by
  obtain ⟨n,hn⟩ := h (r+1)
  obtain ⟨j,_,hj,he⟩ := pairingCount_attains n (r+1) (Nat.succ_pos _) hn
  exact ⟨j,hj,he⟩

/-- The synchronized round producing the pair of zero-based index `r`. -/
noncomputable def pairingProductionRound {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) : ℕ :=
  Classical.choose (pairingRound_attains h r)

/-- The chosen production round is synchronized and has the designated rank. -/
theorem pairingProductionRound_spec {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) :
    pairingSync A B (pairingProductionRound h r) ∧
      (pairingRun A B (pairingProductionRound h r+1)).2.2 = r+1 :=
  Classical.choose_spec (pairingRound_attains h r)

private theorem pairingRank_lt_of_round_lt {A B : ℕ → Fin 2} {i j : ℕ}
    (hij : i < j) (hs : pairingSync A B j) :
    (pairingRun A B (i+1)).2.2 < (pairingRun A B (j+1)).2.2 := by
  have H := pairingCount_mono A B (Nat.succ_le_of_lt hij)
  rw [pairingCount_succ A B j,ite_eq_left hs]
  exact Nat.lt_succ_of_le H

/-- Pair production rounds occur in strict rank order. -/
theorem pairingProductionRound_strictMono {A B : ℕ → Fin 2} (h : pairingUnbounded A B) :
    StrictMono (pairingProductionRound h) := by
  intro r s hrs
  have hr := pairingProductionRound_spec h r
  have hs := pairingProductionRound_spec h s
  by_contra! hsr
  have H := pairingCount_mono A B (Nat.succ_le_succ hsr)
  change (pairingRun A B (pairingProductionRound h s+1)).2.2 ≤
    (pairingRun A B (pairingProductionRound h r+1)).2.2 at H
  rw [hr.2,hs.2] at H
  omega

/-- Each synchronized round is the production round of its rank. -/
theorem pairingProductionRound_eq {A B : ℕ → Fin 2} (h : pairingUnbounded A B) {j r : ℕ}
    (hs : pairingSync A B j) (hr : (pairingRun A B (j+1)).2.2 = r+1) :
    pairingProductionRound h r = j := by
  have H := pairingProductionRound_spec h r
  rcases lt_trichotomy (pairingProductionRound h r) j with hlt | he | hgt
  · have hne := pairingRank_lt_of_round_lt hlt hs
    rw [H.2,hr] at hne
    exact (lt_irrefl _ hne).elim
  · exact he
  · have hne := pairingRank_lt_of_round_lt hgt H.1
    rw [H.2,hr] at hne
    exact (lt_irrefl _ hne).elim

/-- The first-column physical address of a pair. -/
noncomputable def pairingFirstCell {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) : ℕ :=
  4*(pairingRun A B (pairingProductionRound h r+1)).1+2

/-- The second-column physical address of a pair. -/
noncomputable def pairingSecondCell {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) : ℕ :=
  4*(pairingRun A B (pairingProductionRound h r+1)).2.1+3

/-- The later physical endpoint of a pair. -/
noncomputable def pairingLaterCell {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) : ℕ :=
  max (pairingFirstCell h r) (pairingSecondCell h r)

/-- The earlier physical endpoint of a pair. -/
noncomputable def pairingEarlierCell {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) : ℕ :=
  min (pairingFirstCell h r) (pairingSecondCell h r)

/-- The physical later endpoints increase strictly with pair rank. -/
theorem pairingLaterCell_strictMono {A B : ℕ → Fin 2} (h : pairingUnbounded A B) :
    StrictMono (pairingLaterCell h) := by
  intro r s hrs
  obtain ⟨h₁,h₂⟩ := pairingEndpoints_strict A B (pairingProductionRound_strictMono h hrs)
    (pairingProductionRound_spec h s).1
  unfold pairingLaterCell pairingFirstCell pairingSecondCell
  exact max_lt_max (by omega) (by omega)

/-- The gap of a physical pair is the absolute affine image of its
signed displacement in the two flag streams. -/
theorem pairingCellGap_eq {A B : ℕ → Fin 2} (h : pairingUnbounded A B) (r : ℕ) :
    pairingLaterCell h r-pairingEarlierCell h r =
      Int.natAbs (4 * (((pairingRun A B (pairingProductionRound h r+1)).2.1 : ℤ) -
        ((pairingRun A B (pairingProductionRound h r+1)).1 : ℤ)) + 1) := by
  let a := (pairingRun A B (pairingProductionRound h r+1)).1
  let b := (pairingRun A B (pairingProductionRound h r+1)).2.1
  change max (4*a+2) (4*b+3)-min (4*a+2) (4*b+3) =
    Int.natAbs (4*((b : ℤ) - (a : ℤ))+1)
  have H : (4 : ℤ)*((b : ℤ)-(a : ℤ))+1 = ((4*b+3 : ℕ) : ℤ)-((4*a+2 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [H]
  by_cases hle : 4*a+2 ≤ 4*b+3
  · rw [max_eq_right hle,min_eq_left hle]
    omega
  · have hle' : 4*b+3 ≤ 4*a+2 := by omega
    rw [max_eq_left hle',min_eq_right hle']
    omega

/-- Pulling back a physical interval along the increasing later endpoints
gives one rank interval whose length is at most the physical length. -/
theorem pairingRankInterval (τ : ℕ → ℕ) (hτ : StrictMono τ) {N a L : ℕ} (_hN : a+L ≤ N) :
    ∃ s m : ℕ, s+m ≤ N ∧ m ≤ L ∧
      (Finset.range N).filter (fun r => a ≤ τ r ∧ τ r < a+L) = Finset.Ico s (s+m) := by
  let S := (Finset.range N).filter (fun r => a ≤ τ r ∧ τ r < a+L)
  by_cases h : S.Nonempty
  · let s := S.min' h
    let t := S.max' h
    have hsm : s ∈ S := S.min'_mem h
    have htm : t ∈ S := S.max'_mem h
    have hst : s ≤ t := S.min'_le _ htm
    have hs := Finset.mem_filter.mp hsm
    have ht := Finset.mem_filter.mp htm
    have htN := Finset.mem_range.mp ht.1
    have hd : StrictMono (fun i => τ (s+i)-τ s) := by
      intro i j hij
      have hi := hτ.monotone (Nat.le_add_right s i)
      have hj := hτ (Nat.add_lt_add_left hij s)
      change τ (s+i)-τ s < τ (s+j)-τ s
      omega
    have hl := hd.id_le (t-s)
    change t-s ≤ τ (s+(t-s))-τ s at hl
    simp only [Nat.add_sub_of_le hst] at hl
    have hlen : t-s+1 ≤ L := by omega
    refine ⟨s,t-s+1,by omega,hlen,?_⟩
    change S = _
    rw [show s+(t-s+1) = t+1 by omega]
    ext r
    constructor
    · intro hr
      exact Finset.mem_Ico.mpr ⟨S.min'_le _ hr, Nat.lt_succ_of_le (S.le_max' _ hr)⟩
    · intro hr
      obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hr
      have huv : r ≤ t := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (huv.trans_lt htN),
        hs.2.1.trans (hτ.monotone hlo),(hτ.monotone huv).trans_lt ht.2.2⟩
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact ⟨0,0,by simp,by simp,by simpa only [Nat.add_zero,Finset.Ico_self] using he⟩

end Agafonov.Algthermo.Heads
