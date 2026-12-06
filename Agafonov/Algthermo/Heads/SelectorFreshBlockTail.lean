module
public import Agafonov.Algthermo.Heads.SelectorGatedSource
public import Agafonov.Algthermo.Heads.UniformRootFiberTest
public import Agafonov.Algthermo.Heads.WindowCapitalLaw
@[expose] public section

/-!
# Capital tails on every completely raw leader window

In the adaptive geometric construction of *Selection-based
multi-head Kamae–Weiss* (§3.14.15), all noncopy physical windows
have a fair leader vector independent of their raw past. The
actual raw-window test may depend on the entire leader history;
it is included in the unconditional prescribed Markov event.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

/-- A fixed incoming gambler configuration on a completely raw
leader block has the Markov multiplier tail. -/
theorem selectorGatedTape_freshBlock_tail {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (u : List (Fin 2)) (t L : ℕ) (hu : u.length ≤ t)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (g : Fin r) (p : Fin k → ℕ)
    (T : ℝ) (hT : 0 < T) :
    fairRootLaw ℕ {raw | let x := selectorGatedTape R K M P u raw
      (∀ i < L, x (t+i) = raw (t+i)) ∧
      T ≤ (blockTrace G (prefixList x t) g p (prefixList (fun i => x (t+i)) L)).factors.prod} ≤ ENNReal.ofReal (1/T) := by
  let Q := Finset.range t
  let extRaw (v : Q → Fin 2) (i : ℕ) := if hi : i ∈ Q then v ⟨i,hi⟩ else 0
  let old (v : Q → Fin 2) := prefixList (selectorGatedTape R K M P u (extRaw v)) t
  let addr (i : Fin L) := t+i.val
  let test (v : Q → Fin 2) (w : Fin L → Fin 2) := T ≤ (blockTrace G (old v) g p (List.ofFn w)).factors.prod
  have htest (v : Q → Fin 2) : rootTestFraction (test v) ≤ ENNReal.ofReal (1/T) :=
    blockTrace_bad_fraction G (old v) g p L T hT
  have haddr : Function.Injective addr := fun i j h => Fin.ext (Nat.add_left_cancel h)
  have hfresh (i : Fin L) : addr i ∉ Q := by simp [addr,Q]
  apply (measure_mono ?_).trans (fairRoot_fiberTest_le Q addr haddr hfresh test _ htest)
  intro raw hraw
  let x := selectorGatedTape R K M P u raw
  let v := fun i : Q => raw i.val
  have hcongr (i : ℕ) (hi : i < t) : extRaw v i = raw i := dite_eq_left (Finset.mem_range.mpr hi)
  have hword : selectorGatedWord R K M P u (extRaw v) (t-u.length) = selectorGatedWord R K M P u raw (t-u.length) :=
    selectorGatedWord_congr_fresh R K M P u (extRaw v) raw _ (fun i hi => hcongr i (by omega))
  have hold : old v = prefixList x t := by
    unfold old
    rw [← Nat.add_sub_of_le hu,selectorGatedTape_prefix,selectorGatedTape_prefix,hword]
  have hlead : List.ofFn (fun i : Fin L => raw (addr i)) = prefixList (fun i => x (t+i)) L := by
    apply congrArg List.ofFn
    funext i
    exact (hraw.1 i.val i.isLt).symm
  change test v (fun i => raw (addr i))
  unfold test
  rw [hold,hlead]
  exact hraw.2

/-- All fixed raw-block tests up to a finite horizon, including
all possible incoming gambler configurations. -/
theorem selectorGatedTape_freshBlock_uniform_tail {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (u : List (Fin 2)) (H : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (T : ℝ) (hT : 0 < T) :
    fairRootLaw ℕ {raw | ∃ t L : ℕ, ∃ g : Fin r, ∃ p : Fin k → ℕ,
      u.length ≤ t ∧ t+L ≤ H ∧ (∀ i, p i ≤ H) ∧
      (let x := selectorGatedTape R K M P u raw;
        (∀ i < L, x (t+i) = raw (t+i)) ∧
        T ≤ (blockTrace G (prefixList x t) g p (prefixList (fun i => x (t+i)) L)).factors.prod)} ≤
      (r : ℝ≥0∞)*((H+1 : ℕ) : ℝ≥0∞)^(k+2)*ENNReal.ofReal (1/T) := by
  let I := Fin r × (Fin k → Fin (H+1)) × Fin (H+1) × Fin (H+1)
  let E (i : I) : Set (ℕ → Fin 2) := {raw | u.length ≤ i.2.2.1.val ∧ i.2.2.1.val+i.2.2.2.val ≤ H ∧
    (let x := selectorGatedTape R K M P u raw;
      (∀ j < i.2.2.2.val, x (i.2.2.1.val+j) = raw (i.2.2.1.val+j)) ∧
      T ≤ (blockTrace G (prefixList x i.2.2.1.val) i.1 (fun j => (i.2.1 j).val)
        (prefixList (fun j => x (i.2.2.1.val+j)) i.2.2.2.val)).factors.prod)}
  have hsub : {raw : ℕ → Fin 2 | ∃ t L : ℕ, ∃ g : Fin r, ∃ p : Fin k → ℕ,
      u.length ≤ t ∧ t+L ≤ H ∧ (∀ i, p i ≤ H) ∧
      (let x := selectorGatedTape R K M P u raw;
        (∀ i < L, x (t+i) = raw (t+i)) ∧
        T ≤ (blockTrace G (prefixList x t) g p (prefixList (fun i => x (t+i)) L)).factors.prod)} ⊆ ⋃ i, E i := by
    rintro raw ⟨t,L,g,p,hu,hH,hp,hbad⟩
    exact Set.mem_iUnion.mpr ⟨(g,fun j => ⟨p j,by have := hp j; omega⟩,⟨t,by omega⟩,⟨L,by omega⟩),hu,hH,hbad⟩
  have hrow (i : I) : fairRootLaw ℕ (E i) ≤ ENNReal.ofReal (1/T) := by
    by_cases hu : u.length ≤ i.2.2.1.val
    · exact (measure_mono (show E i ⊆ _ from fun _ h => h.2.2)).trans
        (selectorGatedTape_freshBlock_tail R K M P u i.2.2.1.val i.2.2.2.val hu G i.1 (fun j => (i.2.1 j).val) T hT)
    · have he : E i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hu h.1)
      rw [he,measure_empty]
      exact zero_le
  calc
    _ ≤ ∑ i, fairRootLaw ℕ (E i) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : I, ENNReal.ofReal (1/T) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = _ := by
      simp only [I,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,pow_add,pow_two]

end
end Agafonov.Algthermo.Heads
