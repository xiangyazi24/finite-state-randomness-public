module
public import Agafonov.Holzer.UniformDescentBounds
public import Agafonov.Holzer.UniformDescentCorrect
public import Agafonov.Holzer.UniformDescentReg
public import Agafonov.Holzer.UniformHeightReg
public import Agafonov.Holzer.UniformNCStream
public import Agafonov.Holzer.UniformFormulaLabels
public import Agafonov.Holzer.UniformIndexedArithmetic
public import Agafonov.Holzer.UniformRegToIndexed
@[expose] public section

/-!
# Uniform formulas give uniform constant-width streams

Holzer (2002), Theorem 8. The padded Barrington stream of an L-uniform
logarithmic-depth formula family has a depth and four descriptor components
that are register computable: the label function of the formula tree is
register computable, and the descent through the heap addresses is iterated
by the packed register program of `UniformDescentReg`. Hence the stream is
L-indexed, and the L-uniform class lies in the class of uniform
constant-width streams.
-/

namespace Agafonov.Holzer

noncomputable section

attribute [local irreducible] uniformPermCode

theorem dcRunOut_eq_descOut (lab : ℕ → ℕ) (h big j : ℕ) :
    dcOut lab (dcRun lab h (dcInit big j)) =
      descOut lab (descRun lab h (descInit big j)) := by
  rw [← dcInit_code, dcRun_code, dcOut_code]

/-- The descent invariant for the label function of a formula family with
polynomially bounded heap addresses. -/
theorem descInv_of_label (F : (n : ℕ) → HolzerFormula n) (C : ℕ)
    (haddr : ∀ n p, holzerFormulaLabel (F n) p ≠ 0 → p < 2 ^ (C + 1) * (n + 1) ^ C) :
    DescInv (fun n p => holzerFormulaLabel (F n) p)
      (fun n => 2 ^ (C + 1) * (n + 1) ^ C)
      (fun n => 8 ^ uniformBarringtonHeight C n) := by
  intro n j t
  have hB : ∀ p, holzerFormulaLabel (F n) p ≠ 0 → p ≤ 2 ^ (C + 1) * (n + 1) ^ C :=
    fun p hp => (haddr n p hp).le
  have hinit : DInv (2 ^ (C + 1) * (n + 1) ^ C) j (8 ^ uniformBarringtonHeight C n)
      (dcInit (8 ^ uniformBarringtonHeight C n) j) :=
    { p_le := by
        show 1 ≤ 2 * (2 ^ (C + 1) * (n + 1) ^ C) + 1
        omega
      ac_lt := uniformPermCode_lt 1
      e_le := by
        show 0 ≤ 1
        omega
      s_le := by
        show 0 ≤ 1
        omega
      k_le := by
        show 0 ≤ 1
        omega
      j_le := le_refl j
      big_le := le_refl _ }
  have h := dcRun_inv (fun p => holzerFormulaLabel (F n) p) hB t _ hinit
  exact ⟨h.p_le, h.ac_lt, h.e_le, h.s_le, h.k_le, h.j_le, h.big_le⟩

/-- Every component of the stream descriptor of a uniform formula family is
register computable (Holzer, 2002, Theorem 8). -/
theorem regComp_streamDescriptor
    (F : (n : ℕ) → HolzerFormula n) (C : ℕ)
    (hlab : HolzerIndexedBinary (fun n p => holzerFormulaLabel (F n) p))
    (haddr : ∀ n p, holzerFormulaLabel (F n) p ≠ 0 → p < 2 ^ (C + 1) * (n + 1) ^ C)
    (i : ℕ) :
    RegComp 2 (fun a => dcComp i (uniformStreamDescriptor F C (a 0) (a 1))) := by
  have hlab' : RegComp 2 (fun a => holzerFormulaLabel (F (a 0)) (a 1)) :=
    regComp_of_lindexed hlab
  have hH : RegComp 1 (fun a => uniformBarringtonHeight C (a 0)) :=
    regComp_barringtonHeight C
  have hP : RegComp 1 (fun a => 8 ^ uniformBarringtonHeight C (a 0)) :=
    regComp_barringtonPower C
  have hBd : RegComp 1 (fun a => 2 ^ (C + 1) * (a 0 + 1) ^ C) :=
    RegComp.mul (RegComp.const 1 _)
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 1)) C)
  have hinv := descInv_of_label F C haddr
  have hR := regComp_dcRadix (fun n => 2 ^ (C + 1) * (n + 1) ^ C)
    (fun n => 8 ^ uniformBarringtonHeight C n) hBd hP
  have hX : RegComp 3 (fun y => y (Fin.last 2)) := RegComp.coord 3 (Fin.last 2)
  have hp : RegComp 3 (fun y =>
      (dcUnpack (descentRadix (fun n => 2 ^ (C + 1) * (n + 1) ^ C)
        (fun n => 8 ^ uniformBarringtonHeight C n) (Fin.init y))
        (y (Fin.last 2))).p) :=
    regComp_radixDigit hR hX 0
  have h0 : RegComp 3 (fun y => Fin.init y 0) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.coord 3 (Fin.castSucc 0))
  have hl : RegComp 3 (fun y =>
      holzerFormulaLabel (F (Fin.init y 0))
        (dcUnpack (descentRadix (fun n => 2 ^ (C + 1) * (n + 1) ^ C)
          (fun n => 8 ^ uniformBarringtonHeight C n) (Fin.init y))
          (y (Fin.last 2))).p) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp2 hlab' h0 hp)
  have hstep := regComp_dcPackedStep (fun n p => holzerFormulaLabel (F n) p)
    (fun n => 2 ^ (C + 1) * (n + 1) ^ C) (fun n => 8 ^ uniformBarringtonHeight C n)
    hBd hP hl
  have hout := regComp_dcPackedOut (fun n p => holzerFormulaLabel (F n) p)
    (fun n => 2 ^ (C + 1) * (n + 1) ^ C) (fun n => 8 ^ uniformBarringtonHeight C n)
    hBd hP hl i
  have hrun := regComp_dcRunOut_of_packed hH hP hBd hinv i hstep hout
  refine RegComp.of_eq (fun a => ?_) hrun
  rw [dcRunOut_eq_descOut, uniformDescentCorrect]

/-- The stream of a uniform formula family is indexable (Holzer, 2002,
Theorem 8). -/
theorem uniformNCStream_indexable
    (F : (n : ℕ) → HolzerFormula n) (C : ℕ)
    (hlab : HolzerIndexedBinary (fun n p => holzerFormulaLabel (F n) p))
    (haddr : ∀ n p, holzerFormulaLabel (F n) p ≠ 0 → p < 2 ^ (C + 1) * (n + 1) ^ C) :
    CWStreamIndexable (uniformNCStreamSpec F C) := by
  refine ⟨lindexed_of_regComp (regComp_barringtonPower C), ?_, ?_, ?_, ?_⟩
  · refine lindexed_of_regComp (RegComp.of_eq (fun a => ?_)
      (regComp_streamDescriptor F C hlab haddr 0))
    simp [dcComp, uniformNCStreamSpec]
  · refine lindexed_of_regComp (RegComp.of_eq (fun a => ?_)
      (regComp_streamDescriptor F C hlab haddr 1))
    simp [dcComp, uniformNCStreamSpec]
  · refine lindexed_of_regComp (RegComp.of_eq (fun a => ?_)
      (regComp_streamDescriptor F C hlab haddr 2))
    simp [dcComp, uniformNCStreamSpec]
  · refine lindexed_of_regComp (RegComp.of_eq (fun a => ?_)
      (regComp_streamDescriptor F C hlab haddr 3))
    simp [dcComp, uniformNCStreamSpec]

/-- The L-uniform class lies in the uniform constant-width streams
(Holzer, 2002, Theorem 8). -/
theorem holzerUniformNC_subset_cwStream :
    HolzerUniformNCClass ⊆ UniformCWStream := by
  intro A hA
  obtain ⟨F, C, hdepth, hlab, haddr, hLang⟩ := holzerUniformNC_polynomial_addresses hA
  refine ⟨uniformNCStreamSpec F C, uniformNCStream_indexable F C hlab haddr, ?_⟩
  intro w
  rw [uniformNCStream_accepts F C (fun n => hdepth n) w]
  exact hLang w

end

end Agafonov.Holzer
