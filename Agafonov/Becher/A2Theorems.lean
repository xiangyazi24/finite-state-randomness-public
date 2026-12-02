import Agafonov.Becher.A2Statements
import Agafonov.Becher.Bch41JoinNormal

/-!
# Finite-record compression characterization

Becher and Heiber, Normal numbers and finite automata, TCS 477
(2013), Sections 2.2 and 3. The accepted-stream characterization
transfers through the pointwise equality of infima (D8).
-/

namespace Agafonov.Becher.A2

open scoped ENNReal

/-- The infimum is bounded above by the rate of any finite IL table
of the prescribed output alphabet and arity (Section 2.2). -/
theorem ilRatio_le_table {a b d q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hd : 0 < d) (x : ℕ → Fin a) (C : SequentialTable a b d q)
    (hC : C.FiniteLossless) :
    ilRatio b d ha hb hd x ≤ C.streamRate ha hb x := by
  unfold ilRatio
  exact iInf_le_of_le q (iInf_le_of_le C (iInf_le _ hC))

/-- Characterization Theorem, normal-to-incompressible direction,
using the parallel D8 compatibility contract. -/
theorem normalIncompressibleStatement_of_lemmas
    (hcompat : plainRatioCompatibilityStatement) :
    normalIncompressibleStatement := by
  intro a b ha hb x hx q C hC
  have he : ilRatio b 1 ha hb Nat.one_pos x = 1 :=
    (hcompat a b ha hb x).symm.trans (normal_rho_eq_one ha x hx)
  exact he ▸ ilRatio_le_table ha hb Nat.one_pos x C hC

/-- Characterization Theorem, nonnormal-to-compressible direction,
using D8 and the strict-gain half of D5. -/
theorem nonnormalCompressibleStatement_of_lemmas
    (hcompat : plainRatioCompatibilityStatement)
    (hinf : compressibilityInfimumStatement) :
    nonnormalCompressibleStatement := by
  intro a b ha hb x hx
  apply (hinf a b ha hb x).1.mpr
  rw [← hcompat a b ha hb x]
  exact rho_lt_one_of_not_normal ha x hx

/-- Characterization Theorem for each fixed output alphabet, using
the parallel D8 and D5 contracts without assuming a minimizing table. -/
theorem finiteRecordCharacterizationStatement_of_lemmas
    (hcompat : plainRatioCompatibilityStatement)
    (hinf : compressibilityInfimumStatement) :
    finiteRecordCharacterizationStatement := by
  intro a b ha hb x
  have he : IsNormal x ↔ ilRatio b 1 ha hb Nat.one_pos x = 1 := by
    rw [← hcompat a b ha hb x]
    exact normal_iff_incompressible a ha x
  exact ⟨he.trans (hinf a b ha hb x).2.symm, he⟩

end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.ilRatio_le_table
#print axioms Agafonov.Becher.A2.normalIncompressibleStatement_of_lemmas
#print axioms Agafonov.Becher.A2.nonnormalCompressibleStatement_of_lemmas
#print axioms Agafonov.Becher.A2.finiteRecordCharacterizationStatement_of_lemmas
