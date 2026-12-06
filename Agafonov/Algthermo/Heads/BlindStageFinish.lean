module
public import Agafonov.Algthermo.Heads.BlindStageCriterion
public import Agafonov.AdaptiveMultihead
@[expose] public section

/-!
# Recording a successful physical stage as a prepared extension

The restricted separator (§2.5) applies its diagonal to
finite words. A successful physical stage gives the same
prefix tests and endpoint correlation on its finite word.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead

/-- All the physical tests through the closing zero are
preserved when passing to the prepared finite word. -/
theorem blindStage_finish (η : ℚ) (k : ℕ) (u : List (Fin 2)) (x : ℕ → Fin 2) (E : ℕ)
    (hp : prefixList x u.length = u) (hN : u.length < E) (hE : 100 ≤ E)
    (hphase : (toggleRun x E).1 = false) (hpos : 5*(toggleRun x E).2 ≤ 3*E)
    (hsize : E-u.length ≤ 13*u.length)
    (hgain : ((η : ℝ)/(2:ℝ)^20/26)*((E : ℝ)-u.length) ≤
      toggleCorrelation x E-toggleCorrelation x u.length)
    (hpass : ∀ t, (∃ record, t = Sum.inr record) → blindStageCode t ≤ k → ∀ n, u.length ≤ n → n ≤ E →
      |blindStageTestDiscrepancy t x n-blindStageTestDiscrepancy t x u.length| ≤
        (1/((k : ℝ)+1))*((E : ℝ)-u.length)) :
    ∃ v, blindPreparedWord (u++v) ∧ 0 < v.length ∧ blindStagePass η k u (u++v) := by
  let v := prefixList (fun i => x (u.length+i)) (E-u.length)
  have hword : prefixList x E = u++v := by
    rw [← Nat.add_sub_of_le hN.le,prefix_add,hp]
  have hlen : (u++v).length = E := by rw [← hword,prefix_length]
  have hprefix (i : ℕ) (hi : i < E) : blindWordTape (u++v) i = x i :=
    blindWordTape_eq_of_prefix (u++v) x (by rwa [hlen]) i (by rwa [hlen])
  have hend : toggleRun (blindWordTape (u++v)) (u++v).length = toggleRun x E := by
    rw [hlen,blindStage_toggle_eq _ x _ hprefix]
  have hc (n : ℕ) (hn : n ≤ E) : toggleCorrelation (blindWordTape (u++v)) n = toggleCorrelation x n :=
    blindToggleCorrelation_prefix_eq _ _ _ (fun j hj => hprefix j (hj.trans_le hn))
  have ht (t : BlindStageTest) (n : ℕ) (hn : n ≤ E) :
      blindStageTestDiscrepancy t (blindWordTape (u++v)) n = blindStageTestDiscrepancy t x n :=
    blindStageTest_prefix_eq t _ _ n (fun j hj => hprefix j (hj.trans_le hn))
  refine ⟨v,?_,?_,?_⟩
  · unfold blindPreparedWord
    rw [hend,hlen]
    exact ⟨hE,hphase,hpos⟩
  · rw [show v.length = E-u.length from prefix_length _ _]
    omega
  · unfold blindStagePass
    rw [hlen]
    refine ⟨?_,?_,?_⟩
    · apply (sub_le_iff_le_add).2
      exact_mod_cast (show E ≤ 13*u.length+u.length by omega)
    · rwa [hc E le_rfl,hc u.length hN.le]
    · intro t hrecord hk n h₁ h₂
      rw [ht t n h₂,ht t u.length hN.le]
      exact hpass t hrecord hk n h₁ h₂

end Agafonov.Algthermo.Heads
