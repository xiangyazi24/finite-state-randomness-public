module
public import Agafonov.Algthermo.Energy.CompleteCellMass
public import Agafonov.Algthermo.Energy.CoarseEnergyRates
public import Agafonov.Algthermo.Energy.ReturnLengthConcentration
public import Agafonov.Algthermo.Energy.ReturnClusterMeanRates
@[expose] public section

/-!
# A deterministic grid estimate for return energy

In §4 of *Partition functions of finite-state energies and loss of
normality*, a complete-component cell uses the suffix channel energy
after its first macro. At most d minus one cells use the unrestricted
energy bound.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

/-- Concatenating macros and then exposing their return slots gives the
same word as encoding and concatenating them one at a time. -/
theorem returnMacroConcat_eq {b p : ℕ} {v : List (Fin b)}
    (X : List (Fin p → ReturnLetter v)) :
    (((X.map List.ofFn).flatten).map Subtype.val).flatten =
      (X.map returnMacroLetterWord).flatten := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih,
      returnMacroLetterWord]

/-- A positive-width return macro ends with the marker. -/
theorem returnMacroLetterWord_markerSuffix {b p : ℕ} {v : List (Fin b)}
    (hp : 0 < p) (x : Fin p → ReturnLetter v) : v <:+ returnMacroLetterWord x := by
  let Y := (List.ofFn x).map Subtype.val
  have hne : Y ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [Y, List.length_map, List.length_ofFn, List.length_nil] at hl
    omega
  have hY (y) (hy : y ∈ Y) : FirstReturnWord v y := by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact z.property
  obtain ⟨u,hu⟩ := returnFlatten_exists_markerSuffix Y hne hY
  show v <:+ Y.flatten
  rw [hu]
  exact ⟨u,rfl⟩

/-- Along a nonempty tuple of positive-width macros, the letter word is
nonempty whenever the marker is nonempty. -/
theorem returnMacroConcat_ne_nil {b p : ℕ} {v : List (Fin b)}
    (hv : v ≠ []) (hp : 0 < p) {X : List (Fin p → ReturnLetter v)} (hX : X ≠ []) :
    (X.map returnMacroLetterWord).flatten ≠ [] := by
  cases X with
  | nil => exact (hX rfl).elim
  | cons x X =>
    obtain ⟨u, hx⟩ := returnMacroLetterWord_markerSuffix hp x
    intro hz
    have h := (List.append_eq_nil_iff.mp hz).1
    have hword : returnMacroLetterWord x = u ++ v := hx.symm
    rw [hword] at h
    exact hv (List.append_eq_nil_iff.mp h).2

/-- Good tail cells yield the complete-component energy bound with one
prefix cost per cell and the unrestricted penalty for each crossing. -/
theorem returnEnergy_grid_le {b d p L k : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (mode : EnergyAggregation) {v : List (Fin b)}
    (hv : M.ReturnMarker v) (hp : 0 < p) (hL : 0 < L) (hk : 0 < k)
    (X : Fin L → Fin (k + 1) → Fin p → ReturnLetter v)
    (bad : List (Fin b))
    (hbad : ∀ s : Fin d, ¬ M.CompleteComponent (M.tropicalClassStates s) →
      ∀ i j, ¬ M.supports (M.tropicalClassStates s) bad i j)
    (hfactors : ∀ j, ∃ u w, ((List.ofFn fun i : Fin k => X j i.succ).map
      returnMacroLetterWord).flatten = u ++ bad ++ w)
    (H E U : ℝ)
    (hfirst : ∀ j, M.energy mode (returnMacroLetterWord (X j 0)) ≤ H)
    (hunrestricted : ∀ j, M.energy mode ((List.ofFn (X j)).map returnMacroLetterWord).flatten ≤ U)
    (hcluster : ∀ j J C, M.CompleteComponent J → C ∈ M.columnClusters J v →
      groupedReturnClusterEnergy M mode J C (List.ofFn fun i : Fin k => X j i.succ) ≤ E) :
    M.energy mode ((List.ofFn (returnTupleUngrouping L (k + 1) X)).map
      returnMacroLetterWord).flatten ≤
      (L : ℝ) * (H + E) + (d - 1 : ℕ) * max 0 (U - (H + E)) +
        (L : ℝ) * logBits ((1 + 2 ^ d : ℕ) : ℝ) := by
  let cells : List (List (Fin b)) :=
    List.ofFn fun j => ((List.ofFn (X j)).map returnMacroLetterWord).flatten
  have hlen : cells.length = L := List.length_ofFn
  let idx (i : Fin cells.length) : Fin L := Fin.cast hlen i
  have hget (i : Fin cells.length) :
      cells.get i = ((List.ofFn (X (idx i))).map returnMacroLetterWord).flatten :=
    List.get_ofFn _ i
  have hflatten (Z : List (Fin (k + 1) → Fin p → ReturnLetter v)) :
      ((Z.map List.ofFn).flatten.map returnMacroLetterWord).flatten =
        (Z.map fun z => ((List.ofFn z).map returnMacroLetterWord).flatten).flatten := by
    induction Z with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih]
  have hflat : ((List.ofFn (returnTupleUngrouping L (k + 1) X)).map
      returnMacroLetterWord).flatten = cells.flatten := by
    rw [returnTupleUngrouping_ofFn]
    have hrows : (List.ofFn fun j => List.ofFn (X j)) = (List.ofFn X).map List.ofFn :=
      List.ofFn_comp' X List.ofFn
    rw [hrows, hflatten]
    exact congrArg List.flatten
      (List.ofFn_comp' X (fun row => ((List.ofFn row).map returnMacroLetterWord).flatten)).symm
  have hnonempty : cells.flatten ≠ [] := by
    rw [← hflat]
    apply returnMacroConcat_ne_nil hv.1 hp
    intro he
    have hc := congrArg List.length he
    simp only [List.length_ofFn, List.length_nil] at hc
    exact (Nat.mul_ne_zero hL.ne' (Nat.succ_ne_zero k)) hc
  have hfactor (i : Fin cells.length) : ∃ u w, cells.get i = u ++ bad ++ w := by
    obtain ⟨u, w, hw⟩ := hfactors (idx i)
    refine ⟨returnMacroLetterWord (X (idx i) 0) ++ u, w, ?_⟩
    rw [hget, List.ofFn_succ, List.map_cons, List.flatten_cons, hw]
    simp only [List.append_assoc]
  let δ := max 0 (U - (H + E))
  have hδ : 0 ≤ δ := le_max_left _ _
  rw [hflat]
  refine (energy_le_of_coarseCellMass M hM mode cells hnonempty bad hbad hfactor
    (H + E) δ hδ ?_).trans_eq (by rw [hlen])
  intro i s hs
  have hnone : U ≤ H + E + δ := by
    have hmax : U - (H + E) ≤ δ := le_max_right _ _
    linarith only [hmax]
  cases s with
  | none =>
    have hw : cells.get i ≠ [] := by
      rw [hget]
      apply returnMacroConcat_ne_nil hv.1 hp
      rw [List.ofFn_succ]
      exact List.cons_ne_nil _ _
    have hU : M.energy mode (cells.get i) ≤ U := by
      rw [hget]
      exact hunrestricted (idx i)
    cases mode with
    | matrixProduct =>
      simp only [matrixCoarseCellMass]
      rw [matrixMass_eq_energyExponential M hM _ hw]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hU.trans hnone)
    | tropical =>
      simp only [tropicalCoarseCellMass]
      rw [M.tropicalWordMass_eq_energy hM]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hU.trans hnone)
  | some J =>
    let Y := List.ofFn fun t : Fin k => X (idx i) t.succ
    let y := returnMacroLetterWord (X (idx i) 0)
    have hY : Y ≠ [] := by
      intro he
      have hl := congrArg List.length he
      exact hk.ne' (by simpa only [Y, List.length_ofFn, List.length_nil] using hl)
    have hw : (((Y.map List.ofFn).flatten).map Subtype.val).flatten ≠ [] := by
      rw [returnMacroConcat_eq]
      exact returnMacroConcat_ne_nil hv.1 hp hY
    have hd : cells.get i = y ++ (((Y.map List.ofFn).flatten).map Subtype.val).flatten := by
      rw [returnMacroConcat_eq, hget, List.ofFn_succ, List.map_cons, List.flatten_cons]
    rw [hd]
    simp only [reduceCtorEq, ite_false, add_zero]
    have hf := completeCellMass_le_returnClusterEnergy M hM mode (hs J rfl) hv
      (returnMacroLetterWord_markerSuffix hp (X (idx i) 0))
      (Y.map List.ofFn).flatten hw E (fun C hC => hcluster (idx i) J C (hs J rfl) hC)
    have hexp : M.energy mode y + E ≤ H + E := by
      have hy := hfirst (idx i)
      dsimp only [y]
      linarith only [hy]
    have hpow : (2 : ℝ) ^ (M.energy mode y + E) ≤ (2 : ℝ) ^ (H + E) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    cases mode <;> exact hf.trans hpow


end Agafonov.Algthermo.Energy
