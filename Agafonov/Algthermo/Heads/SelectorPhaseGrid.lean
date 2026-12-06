module
public import Agafonov.Algthermo.Heads.SelectorCycleLag
public import Agafonov.Algthermo.Heads.FlagBlockGrid
@[expose] public section

/-!
# Regular blocks of the selected-pair grid

The unbalanced selector construction (§3.9) partitions selected
pairs into logarithmic-square blocks. Away from a catch-up and
terminal interval, both the source zone and the physical lag
window have one constant rank-copy lag.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- Prescribed pair lag on a dyadic selected-rank phase. -/
def selectorPhaseLag (j : ℕ) : ℕ := (j+1)^14

/-- Number of source even roots reserved for the finite target
test in a phase. -/
def selectorPhaseBudget (j : ℕ) : ℕ := (j+1)^4

/-- At a regular block the rank-copy law has caught up and the
entire target-fresh vector belongs to the same phase. -/
def selectorPhaseRegular (j k : ℕ) : Prop :=
  2^j-1+2*selectorPhaseLag j < flagBlockStart k ∧
    flagBlockStart k+selectorPhaseBudget j < 2^(j+1)-1

private theorem selectorCycle_phase_eq (j i : ℕ)
    (hl : 2^j-1 ≤ i) (hu : i < 2^(j+1)-1) :
    copyPhase i = j := by
  have hpos : 0 < (2 : ℕ)^j := by positivity
  apply le_antisymm
  · by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt h)
    have Hb := (copyPhase_bounds i).1
    have Hp : 0 < (2 : ℕ)^(j+1) := by positivity
    omega
  · by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt h)
    have Hb := (copyPhase_bounds i).2
    omega

/-- The phase's prescribed lag applies throughout its pair
interval, including its first pair. -/
theorem selectorCycleLag_on_phase (j i : ℕ)
    (hl : 2^j-1 ≤ i) (hu : i < 2^(j+1)-1) :
    selectorCycleLag i = selectorPhaseLag j := by
  unfold selectorCycleLag selectorPhaseLag
  rw [selectorCycle_phase_eq j i hl hu]

/-- The rank-copy amplitudes are constant up to the end of the
target budget for every regular block. -/
theorem selectorPhaseRegular_flat (j k : ℕ) (hk : selectorPhaseRegular j k) :
    let a := 2^j-1
    let R := flagBlockStart k
    let L := selectorPhaseBudget j
    selectorCycleLag a = selectorPhaseLag j ∧
      a+2*selectorCycleLag a < R ∧
      ∀ i, a ≤ i → i ≤ R+L → selectorCycleLag i = selectorCycleLag a := by
  intro a R L
  have hA : a < 2^(j+1)-1 := by
    have H := hk.1.trans_le (Nat.le_add_right R L)
    exact (lt_of_le_of_lt (Nat.le_add_right a _) H).trans hk.2
  have he := selectorCycleLag_on_phase j a le_rfl hA
  refine ⟨he,by rw [he]; exact hk.1,?_⟩
  intro i hi hh
  rw [he]
  exact selectorCycleLag_on_phase j i hi (hh.trans_lt hk.2)

/-- On a regular block, the delayed window consumes the previous
even roots in their order. -/
theorem selectorPhaseRegular_delay (j k : ℕ) (hk : selectorPhaseRegular j k) :
    ∀ i < selectorPhaseLag j,
      let a := flagBlockStart k-2*selectorPhaseLag j
      rankCopyRoot selectorCycleLag (2*(a+selectorPhaseLag j+i)+1) = .inl (a+i) := by
  intro i hi a
  let lag := selectorPhaseLag j
  let R := flagBlockStart k
  obtain ⟨he,hs,hflat⟩ := selectorPhaseRegular_flat j k hk
  let b := 2^j-1
  change selectorCycleLag b = lag at he
  change b+2*selectorCycleLag b < R at hs
  change ∀ i, b ≤ i → i ≤ R+selectorPhaseBudget j → selectorCycleLag i = selectorCycleLag b at hflat
  have H : b+selectorCycleLag b < a+lag+i := by
    dsimp only [a]
    omega
  have H' (r : ℕ) (hr : b ≤ r) (hr' : r ≤ a+lag+i) :
      selectorCycleLag r = selectorCycleLag b := by
    apply hflat r hr
    dsimp only [a] at hr'
    omega
  have H'' : a+lag+i-selectorCycleLag b = a+i := by omega
  exact (rankCopyRoot_plateau selectorCycleLag b (a+lag+i) H H').trans
    (congrArg Sum.inl H'')

end Agafonov.Algthermo.Heads
