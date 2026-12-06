module
public import Agafonov.Algthermo.Heads.CopyLagSchedule
public import Agafonov.Algthermo.Heads.FlagLagGeometry
public import Agafonov.Algthermo.Heads.FlagBlockGrid
@[expose] public section

/-!
# Physical extent of a copied-rank phase

The flag-and-copy construction of *Selection-based multi-head
Kamae–Weiss* (§3.7.2) changes the prescribed copying lag at dyadic
ranks. A flag density bound localizes each phase on the physical
grid and bounds the intervals where a block crosses a phase change.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology

private theorem flagPhase_ranks (i j : ℕ) (h : copyPhase i = j) :
    (2 : ℕ)^j-1 ≤ i ∧ i < 2^(j+1)-1 := by
  have H := copyPhase_bounds i
  rw [h] at H
  omega

private theorem copyPhase_of_interval (i j : ℕ) (lo : 2^j-1 ≤ i) (hi : i < 2^(j+1)-1) :
    copyPhase i = j := by
  unfold copyPhase
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

/-- A copied-rank phase with positive local flag density lies below a
fixed dyadic physical horizon. Its grid lengths are bounded by the
two corresponding logarithmic scales. -/
theorem flagPhase_physical_bounds (f : ℕ → Fin 2) (N j W : ℕ) (hW : 0 < W)
    (hphase : copyPhase (retained (fun i => f i = 1) N / 2) = j)
    (hden : ∀ i, i+W ≤ 2^(j+6) → W ≤
      4*(retained (fun t => f t = 1) (i+W)-retained (fun t => f t = 1) i))
    (hwidth : W ≤ 2^(j+5)) :
    2^j-1 ≤ N ∧ N < 2^(j+6) ∧
      (j+1)^2 ≤ flagBlockLength N ∧ flagBlockLength N ≤ (j+7)^2 := by
  let R := retained (fun i => f i = 1)
  have hn := retained_le (fun i => f i = 1) N
  obtain ⟨hlo,hhi⟩ := flagPhase_ranks _ _ hphase
  change R N ≤ N at hn
  change 2^j-1 ≤ R N/2 at hlo
  change R N/2 < 2^(j+1)-1 at hhi
  have hLo : 2^j-1 ≤ N := by omega
  have hHi : N < 2^(j+6) := by
    by_contra! hlarge
    have hr := flagRank_span f W (2^(j+6)) hW hden 0 (2^(j+6)) (by omega)
    simp only [Nat.zero_add] at hr
    change 2^(j+6) ≤ 4*R (2^(j+6))+W at hr
    have hm := (retainedIntervalBound (fun i => f i = 1) (2^(j+6)) (N-2^(j+6))).1
    rw [Nat.add_sub_of_le hlarge] at hm
    change R (2^(j+6)) ≤ R N at hm
    have hh : 2^j*64 ≤ 4*R (2^(j+6))+W := by
      calc
        _ = 2^(j+6) := by rw [pow_add]; norm_num
        _ ≤ _ := hr
    rw [pow_add] at hwidth hhi
    norm_num at hwidth hhi
    have hj := Nat.two_pow_pos j
    omega
  have jlo : j ≤ copyPhase N :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  have jhi : copyPhase N ≤ j+6 := by
    have hcopy := (copyPhase_bounds N).1
    by_contra! h
    have hpow : (2 : ℕ)^(j+6+1) ≤ 2^copyPhase N := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    have hbase := Nat.two_pow_pos (j+6)
    omega
  exact ⟨hLo,hHi,Nat.pow_le_pow_left (by omega) 2,Nat.pow_le_pow_left (by omega) 2⟩

/-- A block strictly beyond catch-up and before the right edge of its
copy phase has one constant prescribed lag throughout its rank window. -/
theorem flagPhase_clean {f : ℕ → Fin 2} {N j : ℕ}
    (hstart : (2^j-1)+(j+1)^6 < retained (fun i => f i = 1) N/2)
    (hend : retained (fun i => f i = 1) N/2+flagBlockLength N < 2^(j+1)-1) :
    let a := 2^j-1
    copyLagSchedule a = (j+1)^6 ∧
      a+copyLagSchedule a < retained (fun i => f i = 1) N/2 ∧
      ∀ i, a ≤ i → i ≤ retained (fun i => f i = 1) N/2+flagBlockLength N →
        copyLagSchedule i = copyLagSchedule a := by
  intro a
  have haHigh : a < 2^(j+1)-1 := by
    dsimp [a]
    rw [pow_succ]
    have h := Nat.two_pow_pos j
    omega
  have ha : copyPhase a = j := copyPhase_of_interval a j le_rfl haHigh
  have hlag : copyLagSchedule a = (j+1)^6 := by rw [copyLagSchedule,ha]
  refine ⟨hlag,by simpa only [hlag] using hstart,?_⟩
  intro i hlo hhi
  have hi : copyPhase i = j := copyPhase_of_interval i j hlo (hhi.trans_lt hend)
  rw [copyLagSchedule,hi,hlag]

/-- The physical distance between two entrances of nearly the same
retained pair rank is controlled by their rank distance. -/
theorem flagPhase_short_interval (f : ℕ → Fin 2) (W D u v q : ℕ) (hW : 0 < W)
    (huv : u ≤ v) (hv : v ≤ D)
    (hden : ∀ i, i+W ≤ D → W ≤
      4*(retained (fun t => f t = 1) (i+W)-retained (fun t => f t = 1) i))
    (hgap : retained (fun i => f i = 1) v / 2 ≤ retained (fun i => f i = 1) u / 2+q) :
    v-u ≤ 8*q+W+4 := by
  have h := flagRank_span f W D hW hden u (v-u) (by omega)
  rw [Nat.add_sub_of_le huv] at h
  omega

end Agafonov.Algthermo.Heads
