module
public import Agafonov.Algthermo.Heads.ToggleNeutrality
@[expose] public section

/-!
# Stopped transport and the source corridor

In the physical stage of the restricted blind separator (§2.2),
fair transport stops when the toggle reaches the first admissible
source center. Unit-speed motion keeps every possible later
radius-two source footprint within the already written corridor.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

private theorem togglePosition_span (x : ℕ → Fin 2) (n d : ℕ) :
    (toggleRun x n).2 ≤ (toggleRun x (n+d)).2 ∧
      (toggleRun x (n+d)).2 ≤ (toggleRun x n).2+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n+(d+1) = n+d+1 by omega,toggleRun]
    by_cases h : x (n+d) = 1
    · simp only [h,ite_true]
      omega
    · simp only [h,ite_false]
      have hb := Bool.toNat_le (!(toggleRun x (n+d)).1)
      omega

/-- The first transport hit of a level is exact, because the toggle
never advances by more than one cell per read. -/
theorem blindTransport_first_hit (x : ℕ → Fin 2) (start cap level : ℕ)
    (hstart : (toggleRun x start).2 < level) (hcap : level ≤ (toggleRun x (start+cap)).2) :
    ∃ t, 0 < t ∧ t ≤ cap ∧ (toggleRun x (start+t)).2 = level ∧
      ∀ s < t, (toggleRun x (start+s)).2 < level := by
  let P (t : ℕ) := level ≤ (toggleRun x (start+t)).2
  have hex : ∃ t, P t := ⟨cap,hcap⟩
  let t := Nat.find hex
  have ht : P t := Nat.find_spec hex
  have hbefore (s : ℕ) (hs : s < t) : (toggleRun x (start+s)).2 < level :=
    lt_of_not_ge (Nat.find_min hex hs)
  have htpos : 0 < t := by
    by_contra! h
    have he : t = 0 := by omega
    have hl : level ≤ (toggleRun x start).2 := by simpa [P,he] using ht
    exact hstart.not_ge hl
  have htcap : t ≤ cap := Nat.find_min' hex hcap
  have hnext := (togglePosition_span x (start+(t-1)) 1).2
  rw [show start+(t-1)+1 = start+t by omega] at hnext
  have hprev := hbefore (t-1) (by omega)
  change level ≤ (toggleRun x (start+t)).2 at ht
  exact ⟨t,htpos,htcap,by omega,hbefore⟩

/-- The first arrival at a strictly higher transport address ends in
phase zero. This makes the virtual target's entering phase fixed. -/
theorem blindTransport_first_hit_phase (x : ℕ → Fin 2) (start t level : ℕ) (ht : 0 < t)
    (hpos : (toggleRun x (start+t)).2 = level)
    (hbefore : ∀ s<t, (toggleRun x (start+s)).2 < level) :
    toggleRun x (start+t) = (false,level) := by
  have hn : start+t = (start+(t-1))+1 := by omega
  rw [hn,toggleRun]
  rw [hn,toggleRun] at hpos
  by_cases h : x (start+(t-1)) = 1
  · have H := hbefore (t-1) (by omega)
    simp only [h,ite_true] at hpos
    omega
  · simp only [h,ite_false] at hpos ⊢
    rw [hpos]

/-- During the target phase, the trailer and both flanks remain
inside the source corridor, regardless of the new target bits. -/
theorem blindTransport_corridor (x : ℕ → Fin 2) (N u start : ℕ) (hu : 5 ≤ u)
    (hstart : (toggleRun x start).2 = N+2) (r : ℕ) (hr : r ≤ u-5) :
    let p := (toggleRun x (start+r)).2
    N ≤ p-2 ∧ p+2 < N+u := by
  intro p
  have hspan := togglePosition_span x start r
  change (toggleRun x start).2 ≤ p ∧ p ≤ (toggleRun x start).2+r at hspan
  rw [hstart] at hspan
  omega

/-- Each disjoint double zero contributes at least one advance
to the transport clock, from any entering phase. -/
theorem blindTransport_doubleZeros (x : ℕ → Fin 2) (start m : ℕ) :
    (toggleRun x start).2 +
      ((Finset.range m).filter (fun i => x (start+2*i) = 0 ∧ x (start+2*i+1) = 0)).card ≤
        (toggleRun x (start+2*m)).2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let s := start+2*m
    have he : start+2*(m+1) = s+2 := by dsimp [s]; omega
    rw [he,Finset.card_filter]
    rw [Finset.card_filter] at ih
    rw [Finset.sum_range_succ]
    by_cases h : x s = 0 ∧ x (s+1) = 0
    · have hz : ∀ j ≤ 1, x (s+j) = 0 := by
        intro j hj
        interval_cases j
        · simpa using h.1
        · exact h.2
      have H := toggle_zeros_position x s 1 hz
      change toggleRun x (s+2) = _ at H
      rw [H]
      change (toggleRun x start).2 + _ ≤ _
      rw [ite_eq_left h]
      change _ ≤ (toggleRun x s).2 + (!(toggleRun x s).1).toNat + 1
      change _ ≤ (toggleRun x s).2 at ih
      omega
    · rw [ite_eq_right h,Nat.add_zero]
      exact ih.trans (togglePosition_span x s 2).1

/-- Conservative source, transport and target speed inequalities
give the prepared endpoint and the required stage length bounds.
The target bound can be checked on any neutral virtual target. -/
theorem blindTransport_prepared_endpoint (x : ℕ → Fin 2) (N : ℕ) (hN : 100 ≤ N)
    (hprepared : 5*(toggleRun x N).2 ≤ 3*N)
    (hsource : 5*(toggleRun x (N+N/2)).2 ≤ 5*(toggleRun x N).2+2*(N/2))
    (hcap : N+2 ≤ (toggleRun x (N+N/2+4*N)).2)
    (htarget : ∀ t ≤ 4*N, (toggleRun x (N+N/2+t)).2 = N+2 →
      5*(toggleRun x (N+N/2+t+(N/2-5))).2 ≤ 5*(N+2)+2*(N/2-5)) :
    ∃ t ≤ 4*N, (toggleRun x (N+N/2+t)).2 = N+2 ∧
      let L := N/2-5
      let E := N+N/2+t+L
      19*N ≤ 10*E ∧ 5*(toggleRun x E).2 ≤ 3*E ∧ E-N ≤ 13*L := by
  have hbefore : (toggleRun x (N+N/2)).2 < N+2 := by omega
  obtain ⟨t,_,ht,hreach,_⟩ := blindTransport_first_hit x (N+N/2) (4*N) (N+2) hbefore hcap
  have hshort := (togglePosition_span x (N+N/2) t).2
  rw [hreach] at hshort
  have hlast := htarget t ht hreach
  refine ⟨t,ht,hreach,?_⟩
  dsimp only
  omega

/-- One closing zero returns the toggle to the prepared phase while
preserving the physical endpoint bounds. -/
theorem blindTransport_closing_zero (x : ℕ → Fin 2) (N t : ℕ) (hN : 100 ≤ N)
    (ht : t ≤ 4*N)
    (hprepared : 5*(toggleRun x N).2 ≤ 3*N)
    (hsource : 5*(toggleRun x (N+N/2)).2 ≤ 5*(toggleRun x N).2+2*(N/2))
    (hreach : (toggleRun x (N+N/2+t)).2 = N+2)
    (htarget : 5*(toggleRun x (N+N/2+t+(N/2-5))).2 ≤ 5*(N+2)+2*(N/2-5))
    (hclose : x (N+N/2+t+(N/2-5)) = 0) :
    let L := N/2-5
    let E := N+N/2+t+L+1
    (toggleRun x E).1 = false ∧ 5*(toggleRun x E).2 ≤ 3*E ∧
      19*N ≤ 10*E ∧ E-N ≤ 13*L := by
  intro L E
  have htravel := (togglePosition_span x (N+N/2) t).2
  rw [hreach] at htravel
  let P := N+N/2+t+L
  change x P = 0 at hclose
  have hp : toggleRun x E = (false,(toggleRun x P).2+(!(toggleRun x P).1).toNat) := by
    change toggleRun x (P+1) = _
    rw [toggleRun]
    simp [hclose]
  rw [hp]
  have hmove := Bool.toNat_le (!(toggleRun x P).1)
  change 5*(toggleRun x P).2 ≤ 5*(N+2)+2*L at htarget
  dsimp only [E,P,L] at *
  exact ⟨rfl,by omega,by omega,by omega⟩

end Agafonov.Algthermo.Heads
