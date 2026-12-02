import Agafonov.FSD.BHVLogLossTransport
import Agafonov.NormalityDimension

/-!
# Normality and periodic classes

Bourke, Hitchcock and Vinodchandran (2005), Theorems 6.1 and 6.2.
The comparisons use the paper's one-account dimension transport and
the uniform binary law.
-/

namespace Agafonov.FSD.BHV

/-- The finite-state normality theorem gives the singleton
characterization once the log-loss and uniform models agree (Theorem 6.1). -/
theorem normalDimension_of_logLoss (hlog : logLossDimensionStatement)
    (hbinary : uniformDimensionStatement) : normalDimensionStatement := by
  intro S
  rw [hlog {S}, hbinary S]
  exact finiteStateDimension_binary_eq_one_iff_normal (encodeBit ∘ S)

/-- The log-loss and DLLM formulations give the same dimension for
the class of all ultimately periodic sequences (Theorem 6.2). -/
theorem periodicClassDimension_of_logLoss (hlog : logLossDimensionStatement)
    (hperiodic : rationalSequencesDimensionStatement) : periodicClassDimensionStatement := by
  exact (hlog RationalSequences).trans hperiodic.2

/-- Ordinary finite-state dimension one characterizes binary normality
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 6.1). -/
theorem normalDimension_holds : normalDimensionStatement :=
  normalDimension_of_logLoss logLossDimension_holds uniformDimension_holds

/-- The class of all ultimately periodic sequences has dimension one
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 6.2). -/
theorem periodicClassDimension_holds : periodicClassDimensionStatement :=
  periodicClassDimension_of_logLoss logLossDimension_holds rationalSequencesDimension_holds

#print axioms normalDimension_of_logLoss
#print axioms periodicClassDimension_of_logLoss
#print axioms normalDimension_holds
#print axioms periodicClassDimension_holds

end Agafonov.FSD.BHV
