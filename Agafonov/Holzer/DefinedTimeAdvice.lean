import Agafonov.Holzer.AdviceTheoremTwentySix
import Agafonov.Holzer.HeadsToLogspace
import Agafonov.Holzer.UniformClosure

/-!
# Advice with agreement at defined times

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, Theorem 26 and Corollary 27. The nonuniform advice upper
bound uses a schedule chosen separately at each length, including when
different words have different computation lengths.
-/

namespace Agafonov.Holzer

open Logspace

/-- Theorem 26 with Definition 1 interpreted at defined times. -/
def HolzerDefinedTimeTheoremTwentySixStatement : Prop :=
  HolzerNCOneClass =
      {A | ∃ k : ℕ, 0 < k ∧
        A ∈ HolzerAdvicePoly (HolzerUniformDiClass Bool k true false .definedTime)} ∧
    HolzerNCOneClass =
      HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false .definedTime)

/-- Theorem 26 follows from the defined-time upper bound and full-trajectory lower bound. -/
theorem holzerDefinedTimeTheoremTwentySix_holds :
    HolzerDefinedTimeTheoremTwentySixStatement := by
  have hclass : HolzerUniformDiClass Bool 5 true false .full ⊆
      HolzerUniformDiClass Bool 5 true false .definedTime := by
    rintro A ⟨hf, hn, hk, q, M, hd, hw, hi, he⟩
    exact ⟨hf, hn, hk, q, M, hd, hw, HolzerF_implies_P hi, he⟩
  have hlo := (holzerLowerNC_mode .full (Or.inl rfl)).trans
    (holzerAdvicePoly_mono hclass)
  have hup := HolzerAdviceDiUnionStatement_holds .definedTime
  exact ⟨Set.Subset.antisymm (fun _ h => ⟨5, by decide, hlo h⟩) hup,
    Set.Subset.antisymm hlo (fun _ h => hup ⟨5, by decide, h⟩)⟩

/-- Both equivalences of Corollary 27 at defined times. -/
def HolzerDefinedTimeCorollaryTwentySevenStatement : Prop :=
  (HolzerNCOneClass = HolzerAdvicePoly LogspaceL ↔
    HolzerUniformClass Bool 2 true true ⊆
      HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false .definedTime)) ∧
  (HolzerNCOneClass = HolzerAdvicePoly LogspaceNL ↔
    HolzerUniformClass Bool 2 false true ⊆
      HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false .definedTime))

/-- Corollary 27 transfers because both advice classes equal nonuniform NC¹. -/
theorem holzerDefinedTimeCorollaryTwentySeven_holds :
    HolzerDefinedTimeCorollaryTwentySevenStatement := by
  unfold HolzerDefinedTimeCorollaryTwentySevenStatement
  have he := holzerDefinedTimeTheoremTwentySix_holds.2.symm.trans
    (holzerTheoremTwentySix_holds .full (Or.inl rfl)).2.2
  rw [he]
  exact holzerCorollaryTwentySeven_of_theoremTwentySix HolzerIndexedProjectionRed .full
    (holzerTheoremTwentySix_holds .full (Or.inl rfl)) holzerLemmaSeven_holds
    HolzerIndexedProjection_closed_nc

#print axioms holzerDefinedTimeTheoremTwentySix_holds
#print axioms holzerDefinedTimeCorollaryTwentySeven_holds

end Agafonov.Holzer
