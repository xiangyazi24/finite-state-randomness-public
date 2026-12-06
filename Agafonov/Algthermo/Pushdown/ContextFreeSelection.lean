module
public import Agafonov.Algthermo.Pushdown.SelectionBatchNormalLimit
public import Agafonov.Algthermo.Pushdown.SelectionBatchDiscrepancy
public import Agafonov.Algthermo.Pushdown.SelectionBatchScheduleRates
public import Agafonov.Algthermo.Pushdown.SelectionOutputBias
public import Agafonov.Algthermo.Pushdown.SelectionLanguage
@[expose] public section

/-! Theorem 8.3: a real-time deterministic context-free selector
selects a positive-density biased subsequence of a normal tape. -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage
open Agafonov.Algthermo.Storage.ContextFreeSelection

/-- All selection and acceptance properties of the reflected batch witness
hold once normality of its input tape is established. -/
theorem contextFreeSelection_of_normalBatch (hn : IsNormal macroBatchTape) :
    contextFreeSelectionStatement := by
  have hd : 0 < selectionDensity macroSelector.decision macroBatchTape :=
    (by norm_num : (0:ℝ)<1/16).trans_le macroBatch_lower_density
  obtain ⟨z,hz⟩ := exists_selects_of_density_pos macroSelector.decision macroBatchTape hd
  refine ⟨macroSelector,macroBatchTape,z,macroSelector_contract.2.2.1,?_,hn,hz,
    macroBatch_lower_density,?_,macroSelector_acceptedLanguage⟩
  · intro n
    rw [macroSelector_contract.1]
    exact macroSelector_contract.2.2.2 _
  · exact selects_liminf_count_of_defect _ _ _ 0 hd hz (9/16) macroBatch_output_defect

end Agafonov.Algthermo.Pushdown

namespace Agafonov.Algthermo.Storage

open Agafonov.Algthermo.Pushdown

/-- A deterministic context-free selection with positive density and a
nonnormal selected tape, as quantified in Theorem 8.3. -/
theorem contextFreeSelection_holds : contextFreeSelectionStatement := by
  apply contextFreeSelection_of_normalBatch
  apply macroBatch_normal_of_discrepancy
  intro w _
  refine ⟨macroBatchError w, ?_⟩
  intro x a j _ hread
  exact macroBatchWord_discrepancy x w a j hread

end Agafonov.Algthermo.Storage
