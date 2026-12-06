module
public import Agafonov.Algthermo.StorageAlternatives
public import Agafonov.Algthermo.MirrorStageGeometry
public import Lean.Elab.Tactic.Omega
@[expose] public section

/-!
# Three-bit visible macro coding

The witness is assembled from a forward lexicographic stage and its
reverse, using distinct call/return macro codes.
-/

namespace Agafonov.Algthermo.Storage

open Filter

/-- The forward code for one source bit. -/
def phiCode (b : Bit) : Word :=
  if b = 0 then [0, 1, 0] else [0, 0, 0]

/-- The reverse code for one source bit. -/
def psiCode (b : Bit) : Word :=
  if b = 0 then [1, 0, 1] else [1, 1, 1]

/-- Concatenate the codewords for a finite source word. -/
def macroEncode (code : Bit → Word) (w : Word) : Word :=
  w.flatMap code

/-- One forward half followed by the reverse-coded reverse half. -/
def visibleStage (j : ℕ) : Word :=
  macroEncode phiCode (lexStage j) ++
    macroEncode psiCode (lexStage j).reverse

/-- The length through the first j+1 positive-index stages. -/
def visibleHorizon (j : ℕ) : ℕ :=
  (stageAssembly visibleStage (j + 1)).length

/-- The infinite visible coding of the lexicographic stage sequence. -/
def visibleWitnessTape : Tape :=
  concatenate visibleStage

private theorem macroEncode_length_three (code : Bit → Word)
    (hcode : ∀ b, (code b).length = 3) (w : Word) :
    (macroEncode code w).length = w.length * 3 := by
  induction w with
  | nil => simp [macroEncode]
  | cons b w ih =>
      change (code b ++ macroEncode code w).length = (w.length + 1) * 3
      rw [List.length_append, hcode b, ih]
      omega

/-- Each stage contains j * 2^j macros in each half. -/
theorem visibleStage_length (j : ℕ) :
    (visibleStage j).length = 6 * j * 2^j := by
  have hphi : ∀ b : Bit, (phiCode b).length = 3 := by
    intro b
    by_cases h : b.val = 0
    · have hb : b = 0 := Fin.ext h
      simp [phiCode, hb]
    · have hlt : b.val < 2 := b.isLt
      have hv : b.val = 1 := by omega
      have hb : b = 1 := Fin.ext hv
      simp [phiCode, hb]
  have hpsi : ∀ b : Bit, (psiCode b).length = 3 := by
    intro b
    by_cases h : b.val = 0
    · have hb : b = 0 := Fin.ext h
      simp [psiCode, hb]
    · have hlt : b.val < 2 := b.isLt
      have hv : b.val = 1 := by omega
      have hb : b = 1 := Fin.ext hv
      simp [psiCode, hb]
  simp only [visibleStage, List.length_append,
    macroEncode_length_three phiCode hphi,
    macroEncode_length_three psiCode hpsi,
    List.length_reverse, lexStage_length]
  ring

theorem visibleStage_pos (j : ℕ) :
    0 < (visibleStage (j + 1)).length := by
  rw [visibleStage_length]
  positivity

/-- A finite assembled stage prefix agrees with the infinite tape. -/
theorem visibleWitness_prefix (j : ℕ) :
    prefixList visibleWitnessTape (visibleHorizon j) =
      stageAssembly visibleStage (j + 1) := by
  apply List.ext_getElem
  · simp [visibleHorizon]
  · intro i hi₁ hi₂
    simp only [prefixList, List.getElem_ofFn, visibleWitnessTape]
    simpa only [List.getElem?_eq_getElem hi₂, Option.getD_some] using
      (concatenate_agrees_assembly visibleStage visibleStage_pos (j + 1) i hi₂)

/-- The stage endpoints form a cofinal sequence of input lengths. -/
theorem visibleHorizon_tendsto :
    Tendsto visibleHorizon atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [eventually_ge_atTop n] with j hj
  dsimp [visibleHorizon]
  exact (hj.trans (Nat.le_succ j)).trans
    (stageAssembly_length_ge visibleStage visibleStage_pos (j + 1))

end Agafonov.Algthermo.Storage
