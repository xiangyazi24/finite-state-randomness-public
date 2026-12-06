module
public import Agafonov.Closing.Holzer2.BussFieldCompare
public import Agafonov.Closing.Holzer2.BussTapeEmbed
@[expose] public section

/-!
# Comparing Buss fields on selected tapes

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The comparison needs no oracle queries, so its two field tapes may
occupy any two distinct ambient positions within a tape embedding.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

abbrev MountedComparisonCell := Option (Bool ⊕ Fin 1)

abbrev localComparison : BussRoutine 1 4 bussFieldCompare.control :=
  BussRoutine.ofMachine bussFieldCompare

/-- The field comparison routine on the six tapes selected by `E`. -/
abbrev bussMountedComparison {t : ℕ} (E : Fin 6 ↪ Fin (t + 2)) :
    BussRoutine 1 t bussFieldCompare.control :=
  localComparison.embedTapes E

/-- Enter the comparison with the given ambient tape placement. -/
def bussMountedComparisonEntry {t : ℕ} (E : Fin 6 ↪ Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MountedComparisonCell) :
    HolzerLogtimeConfig (bussMountedComparison E).toMachine :=
  ⟨(bussMountedComparison E).start none, heads, cells⟩

/-- The finite control returns the accumulated comparison when the scan ends. -/
def bussMountedComparisonRead (state : Fin bussFieldCompare.control) : Option BussComparison :=
  let (done, result) := (Fintype.equivFin (Bool × BussComparison)).symm state
  if done then some result else none

def mountedCompareIdle {t : ℕ} (E : Fin 6 ↪ Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MountedComparisonCell) :
    HolzerLogtimeConfig bussFieldCompare :=
  ⟨bussFieldCompare.start none, fun i => heads (E i), fun i => cells (E i)⟩

/-- The exit has the fold result in its control and the two scanning
heads at the first blank. -/
def bussMountedComparisonExit {t : ℕ} (E : Fin 6 ↪ Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MountedComparisonCell)
    (pairs : List (Bool × Bool)) : HolzerLogtimeConfig (bussMountedComparison E).toMachine :=
  let z := bussComparisonConfig (mountedCompareIdle E heads cells) pairs pairs.length true
    (pairs.foldl bussComparisonStep bussComparisonStart)
  ⟨z.state, fun j => if j = E 4 ∨ j = E 5 then pairs.length else heads j, cells⟩

private theorem mountedCompareEmbed_eq {t : ℕ} (E : Fin 6 ↪ Fin (t + 2))
    (z : HolzerLogtimeConfig bussFieldCompare)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MountedComparisonCell)
    (target : HolzerLogtimeConfig (bussMountedComparison E).toMachine)
    (hstate : z.state = target.state)
    (hheads : ∀ i, z.head i = target.head (E i))
    (hcells : ∀ i, z.cells i = target.cells (E i))
    (hframe : ∀ j, (¬ ∃ i, E i = j) → heads j = target.head j ∧ cells j = target.cells j) :
    bussTapeEmbedConfig localComparison E z heads cells = target := by
  apply bussConfig_eq hstate
  · funext j
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (bussTapeEmbedConfig_image localComparison E z heads cells i).1.trans (hheads i)
    · exact (bussTapeEmbedConfig_outside localComparison E z heads cells j hj).1.trans (hframe j hj).1
  · funext j
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (bussTapeEmbedConfig_image localComparison E z heads cells i).2.trans (hcells i)
    · exact (bussTapeEmbedConfig_outside localComparison E z heads cells j hj).2.trans (hframe j hj).2

/-- Starting at the first digits on the two selected tapes, the
mounted comparison consumes one step per pair and one step at the blanks. -/
theorem bussMountedComparison_run {t : ℕ} (E : Fin 6 ↪ Fin (t + 2))
    (w : List Bool) (time : ℕ)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MountedComparisonCell)
    (pairs : List (Bool × Bool)) (h₄ : heads (E 4) = 0) (h₅ : heads (E 5) = 0)
    (hc₄ : cells (E 4) = fun p => pairs[p]?.map (fun a => Sum.inl a.1))
    (hc₅ : cells (E 5) = fun p => pairs[p]?.map (fun a => Sum.inl a.2)) :
    bussContinue (bussMountedComparison E).toMachine w time
      (some (bussMountedComparisonEntry E heads cells)) (pairs.length + 1) =
      some (bussMountedComparisonExit E heads cells pairs) ∧
    holzerLogtimeAction (bussMountedComparison E).toMachine w (time + (pairs.length + 1))
      (bussMountedComparisonExit E heads cells pairs) = none := by
  let idle := mountedCompareIdle E heads cells
  let first := bussComparisonConfig idle pairs 0 false bussComparisonStart
  let last := bussComparisonConfig idle pairs pairs.length true
    (pairs.foldl bussComparisonStep bussComparisonStart)
  have hread (i : Fin 6) (p : ℕ) (d : Bool) (r : BussComparison) :
      (bussComparisonConfig idle pairs p d r).cells i = cells (E i) := by
    by_cases hi₄ : i = 4
    · subst i
      simpa [bussComparisonConfig] using hc₄.symm
    · by_cases hi₅ : i = 5
      · subst i
        simpa [bussComparisonConfig, hi₄] using hc₅.symm
      · simp [bussComparisonConfig, hi₄, hi₅, idle, mountedCompareIdle]
  have hi : bussTapeEmbedConfig localComparison E first heads cells =
      bussMountedComparisonEntry E heads cells := by
    apply mountedCompareEmbed_eq E first heads cells _ rfl
    · intro i
      by_cases hi₄ : i = 4
      · subst i
        simp [first, bussComparisonConfig, bussMountedComparisonEntry, h₄]
      · by_cases hi₅ : i = 5
        · subst i
          simp [first, bussComparisonConfig, bussMountedComparisonEntry, h₅]
        · simp [first, bussComparisonConfig, bussMountedComparisonEntry, idle, mountedCompareIdle, hi₄, hi₅]
    · exact fun i => hread i 0 false _
    · exact fun _ _ => ⟨rfl, rfl⟩
  have ho : bussTapeEmbedConfig localComparison E last heads cells =
      bussMountedComparisonExit E heads cells pairs := by
    apply mountedCompareEmbed_eq E last heads cells _ rfl
    · intro i
      have he₄ : E i = E 4 ↔ i = 4 := E.injective.eq_iff
      have he₅ : E i = E 5 ↔ i = 5 := E.injective.eq_iff
      simp only [last, bussComparisonConfig, bussMountedComparisonExit, he₄, he₅, idle, mountedCompareIdle]
    · exact fun i => hread i pairs.length true _
    · intro j hj
      have hj₄ : j ≠ E 4 := fun h => hj ⟨4, h.symm⟩
      have hj₅ : j ≠ E 5 := fun h => hj ⟨5, h.symm⟩
      exact ⟨by simp [bussMountedComparisonExit, hj₄, hj₅], rfl⟩
  have hno : E 0 = 0 ∨ ∀ s, localComparison.query s = false := Or.inr (fun _ => rfl)
  have hlocal : bussContinue localComparison.toMachine w time (some first) (pairs.length + 1) =
        some last ∧ holzerLogtimeAction localComparison.toMachine w (time + (pairs.length + 1)) last = none :=
    bussFieldCompare_run w time idle pairs
  have hb := (bussTapeEmbed_blocked_of_query localComparison E hno w (time + (pairs.length + 1))
    last heads cells).mpr hlocal.2
  have hr := bussTapeEmbed_continue_of_query localComparison E hno w time (pairs.length + 1)
    (some first) heads cells
  rw [hlocal.1] at hr
  change _ = some (bussTapeEmbedConfig localComparison E last heads cells) at hr
  rw [ho] at hr
  change bussContinue (localComparison.embedTapes E).toMachine w time
    (some (bussTapeEmbedConfig localComparison E first heads cells))
      (pairs.length + 1) = some (bussMountedComparisonExit E heads cells pairs) at hr
  rw [hi] at hr
  exact ⟨hr, by rwa [ho] at hb⟩

/-- Read the completed comparison in the public finite-control representation. -/
theorem bussMountedComparisonExit_read {t : ℕ} (E : Fin 6 ↪ Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MountedComparisonCell)
    (pairs : List (Bool × Bool)) :
    bussMountedComparisonRead (bussMountedComparisonExit E heads cells pairs).state =
      some (pairs.foldl bussComparisonStep bussComparisonStart) := by
  let r := pairs.foldl bussComparisonStep bussComparisonStart
  let code := Fintype.equivFin (Bool × BussComparison)
  change (let (done, result) := code.symm (code (true, r))
          if done then some result else none) = some r
  rewrite [Equiv.symm_apply_apply]
  rfl

/-- Only the two scanning heads advance. All tape cells are preserved. -/
theorem bussMountedComparisonExit_tapes {t : ℕ} (E : Fin 6 ↪ Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MountedComparisonCell)
    (pairs : List (Bool × Bool)) :
    let z := bussMountedComparisonExit E heads cells pairs
    z.head (E 4) = pairs.length ∧ z.head (E 5) = pairs.length ∧
      (∀ j, j ≠ E 4 → j ≠ E 5 → z.head j = heads j) ∧ z.cells = cells := by
  dsimp only [bussMountedComparisonExit]
  refine ⟨by simp, by simp, ?_, rfl⟩
  intro j hj₄ hj₅
  simp [hj₄, hj₅]


end

end Agafonov.Closing.Holzer2
