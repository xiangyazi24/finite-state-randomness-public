module
public import Agafonov.Algthermo.Heads.BlindReplayLeader
public import Agafonov.Algthermo.Heads.BlindVirtualSupply
public import Agafonov.Algthermo.Heads.BlindPhysicalStage
@[expose] public section

/-!
# Causal guarded writes on a neutral target schedule

The target phase of the restricted blind separator (§§2.2–2.4)
writes only guarded centers. Their virtual toggle locations are
fixed by the preceding target letters. The permitted writes
preserve the entire virtual guard and source schedule.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- The candidate source for a physical target read, if it is
the center of a guarded slot within the capped stage. -/
def blindTargetSourceAt (raw : ℕ → Fin 2) (m t : ℕ) : Option ℕ :=
  if t%16 = 7 ∧ t/16 < m ∧ blindSlotGuard raw 0 (t/16) then
    some (blindVirtualCenter raw (t/16)) else none

/-- A request identifies the exact guarded slot and its virtual
source address. -/
theorem blindTargetSourceAt_some (raw : ℕ → Fin 2) (m t c : ℕ)
    (h : blindTargetSourceAt raw m t = some c) :
    ∃ i < m, t = 16*i+7 ∧ blindSlotGuard raw 0 i ∧ c = blindVirtualCenter raw i := by
  unfold blindTargetSourceAt at h
  split at h
  next he =>
    obtain ⟨hr,hi,hg⟩ := he
    have ht : t = 16*(t/16)+7 := by omega
    exact ⟨t/16,hi,ht,hg,(Option.some.inj h).symm⟩
  next => contradiction

/-- The fixed raw guard schedule requests source coordinates
in increasing order, with room for the entire earlier flank. -/
theorem blindTargetSourceAt_order (raw : ℕ → Fin 2) (m t u c d : ℕ) (htu : t < u)
    (hc : blindTargetSourceAt raw m t = some c) (hd : blindTargetSourceAt raw m u = some d) : c+5 ≤ d := by
  obtain ⟨i,_,hi,_,rfl⟩ := blindTargetSourceAt_some raw m t c hc
  obtain ⟨j,_,hj,hguard,rfl⟩ := blindTargetSourceAt_some raw m u d hd
  have hsep := blindSlotSource_separated raw 0 i j (by omega) hguard
  unfold blindVirtualCenter
  omega

/-- The request for a source address is determined by the raw
target letters strictly before the requested write. -/
theorem blindTargetSourceAt_prefix_eq (x y : ℕ → Fin 2) (m t : ℕ)
    (h : ∀ n < t, x n = y n) : blindTargetSourceAt x m t = blindTargetSourceAt y m t := by
  by_cases ht : t%16 = 7
  · have he : t = 16*(t/16)+7 := by omega
    have hguard : blindSlotGuard x 0 (t/16) ↔ blindSlotGuard y 0 (t/16) := by
      unfold blindSlotGuard
      have H (j : ℕ) (hj : j ≤ 5) : x (0+16*(t/16)+j) = y (0+16*(t/16)+j) := h _ (by omega)
      have H₆ := h (0+16*(t/16)+6) (by omega)
      exact ⟨fun hx => ⟨fun j hj => (H j hj).symm.trans (hx.1 j hj),H₆.symm.trans hx.2⟩,
        fun hy => ⟨fun j hj => (H j hj).trans (hy.1 j hj),H₆.trans hy.2⟩⟩
    have hpos : blindVirtualCenter x (t/16) = blindVirtualCenter y (t/16) := by
      unfold blindVirtualCenter blindSlotSource
      rw [Nat.zero_add,← he,blindStage_toggle_eq x y t h]
    simp only [blindTargetSourceAt,hguard,hpos]
  · simp [blindTargetSourceAt,ht]

/-- Write the target with a pre-read permit. An independent
copy coin can be included in the permit, separately from the
raw target bit at the current write. -/
def blindTargetWrite (raw src : ℕ → Fin 2) (m : ℕ) (permit : List (Fin 2) → ℕ → Bool)
    (t : ℕ) : Fin 2 :=
  let u := blindReplayLeader (blindTargetSourceAt raw m) permit raw src t
  if permit u t then (blindTargetSourceAt raw m t).elim (raw t) src else raw t

/-- A copy can alter a leader cell only at a guarded target
center from the raw tape. -/
theorem blindTargetWrite_eq_outside (raw src : ℕ → Fin 2) (m t : ℕ)
    (permit : List (Fin 2) → ℕ → Bool)
    (h : ¬ ∃ i < m, t = 16*i+7 ∧ blindSlotGuard raw 0 i) :
    blindTargetWrite raw src m permit t = raw t := by
  have he : blindTargetSourceAt raw m t = none := by
    cases hAt : blindTargetSourceAt raw m t with
    | none => rfl
    | some c =>
        obtain ⟨i,hi,ht,hg,_⟩ := blindTargetSourceAt_some raw m t c hAt
        exact (h ⟨i,hi,ht,hg⟩).elim
  simp [blindTargetWrite,he]

/-- Filtering source-copy choices through the neutral guard
does not change the toggle's virtual path on the target. -/
theorem blindTargetWrite_toggle_eq (raw src : ℕ → Fin 2) (m : ℕ)
    (permit : List (Fin 2) → ℕ → Bool) (n : ℕ) :
    toggleRun (blindTargetWrite raw src m permit) n = toggleRun raw n := by
  let T := ((Finset.range m).filter (blindSlotGuard raw 0)).image (fun i => 16*i+7)
  symm
  apply toggle_neutral_centers T raw _ _ _ _ n
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_,hguard⟩ := Finset.mem_filter.mp hi
    refine ⟨by omega,?_,?_⟩
    · have H := hguard.1 5 le_rfl
      simpa only [Nat.zero_add,show 16*i+7-2 = 16*i+5 by omega] using H
    · simpa only [Nat.zero_add,show 16*i+7-1 = 16*i+6 by omega] using hguard.2
  · intro c hc d hd hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    omega
  · intro t ht
    symm
    apply blindTargetWrite_eq_outside raw src m t permit
    rintro ⟨i,hi,rfl,hg⟩
    exact ht (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hg⟩))

/-- Guard patterns are unchanged by the permitted target writes. -/
theorem blindTargetWrite_guard_eq (raw src : ℕ → Fin 2) (m : ℕ)
    (permit : List (Fin 2) → ℕ → Bool) (i : ℕ) :
    blindSlotGuard (blindTargetWrite raw src m permit) 0 i ↔ blindSlotGuard raw 0 i := by
  have H (j : ℕ) (hj : j ≤ 6) : blindTargetWrite raw src m permit (0+16*i+j) = raw (0+16*i+j) := by
    apply blindTargetWrite_eq_outside raw src m _ permit
    rintro ⟨l,_,he,_⟩
    omega
  unfold blindSlotGuard
  constructor
  · intro h
    exact ⟨fun j hj => (H j (hj.trans (by decide))).symm.trans (h.1 j hj),(H 6 le_rfl).symm.trans h.2⟩
  · intro h
    exact ⟨fun j hj => (H j (hj.trans (by decide))).trans (h.1 j hj),(H 6 le_rfl).trans h.2⟩

/-- The complete target prefix is exactly the finite leader
replay used by the short-block visibility estimate. -/
theorem blindTargetWrite_prefix (raw src : ℕ → Fin 2) (m : ℕ)
    (permit : List (Fin 2) → ℕ → Bool) (n : ℕ) :
    prefixList (blindTargetWrite raw src m permit) n =
      blindReplayLeader (blindTargetSourceAt raw m) permit raw src n := by
  induction n with
  | zero => exact prefix_zero _
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',ih,blindReplayLeader]
      rfl

/-- A raw guarded request is qualified by its source flanks
and a separate prefix-dependent radius and coin decision. -/
def blindQualifiedTargetPermit (raw src : ℕ → Fin 2) (m : ℕ)
    (allow : List (Fin 2) → ℕ → ℕ → Bool) (w : List (Fin 2)) (t : ℕ) : Bool :=
  (blindTargetSourceAt raw m t).any (fun c => blindFlankQualified src c && allow w t c)

/-- The copied prefix before a designated candidate uses only
source letters strictly below that candidate, even with the
flank qualification for each earlier write. -/
theorem blindTargetWrite_prefix_below (raw x y : ℕ → Fin 2) (m t c : ℕ)
    (allow : List (Fin 2) → ℕ → ℕ → Bool) (hc : blindTargetSourceAt raw m t = some c)
    (h : ∀ i < c, x i = y i) :
    prefixList (blindTargetWrite raw x m (blindQualifiedTargetPermit raw x m allow)) t =
      prefixList (blindTargetWrite raw y m (blindQualifiedTargetPermit raw y m allow)) t := by
  rw [blindTargetWrite_prefix,blindTargetWrite_prefix]
  apply blindReplayLeader_prefix_congr
  intro u hu d hd
  have hs := blindTargetSourceAt_order raw m u t d c hu hd hc
  refine ⟨h d (by omega),fun w => ?_⟩
  unfold blindQualifiedTargetPermit
  rw [hd]
  change (blindFlankQualified x d && allow w u d) = (blindFlankQualified y d && allow w u d)
  rw [blindFlankQualified_congr_below x y d c hs h]

end
end Agafonov.Algthermo.Heads
