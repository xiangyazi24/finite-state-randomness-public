module
public import Agafonov.Algthermo.Heads.PairingAddressEvents
public import Agafonov.Algthermo.Heads.PairingPrefixDominance
public import Agafonov.Algthermo.Heads.RootReplayCapital
@[expose] public section

/-!
# Finite data-block tails for the paired tape

For the data component of the adaptive three-head separation (§7),
fix the complete flags and integrate the masked replay under the
fair data roots. The physical word and the finite freshness mask
are measurable, allowing the uniform bound to be integrated over
the flags.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

private def pairingOffset (A B : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if n%4 = 0 then A (n/4) else if n%4 = 1 then B (n/4) else pairingCellMask A B n

private theorem pairedProductTape_addressed (f : Fin 2 × ℕ → Fin 2) (z : Sum ℕ ℕ → Fin 2) :
    pairedProductTape (f,z) = addressedCell (pairingCellAddress (fun i => f (0,i)) (fun i => f (1,i)))
      (pairingOffset (fun i => f (0,i)) (fun i => f (1,i))) z := by
  let A := fun i => f (0,i)
  let B := fun i => f (1,i)
  let U := fun i => z (Sum.inl i)
  let V := fun i => z (Sum.inr i)
  funext n
  change pairingTape A B U V n = addressedCell (pairingCellAddress A B) (pairingOffset A B) z n
  cases ha : pairingCellAddress A B n with
  | none =>
    have h₂ : n%4 ≠ 2 := by
      intro h
      simp only [pairingCellAddress,ite_eq_left h] at ha
      contradiction
    have h₃ : n%4 ≠ 3 := by
      intro h
      simp only [pairingCellAddress,ite_eq_right h₂,ite_eq_left h] at ha
      contradiction
    rcases (by omega : n%4 = 0 ∨ n%4 = 1) with h₀ | h₁
    · have hn : 4*(n/4)=n := by omega
      simpa only [addressedCell,ha,Option.elim_none,pairingOffset,ite_eq_left h₀] using
        (congrArg (pairingTape A B U V) hn.symm).trans ((pairingTape_roles A B U V _).1)
    · have hn : 4*(n/4)+1=n := by omega
      simpa only [addressedCell,ha,Option.elim_none,pairingOffset,ite_eq_right (by omega : n%4 ≠ 0),ite_eq_left h₁] using
        (congrArg (pairingTape A B U V) hn.symm).trans ((pairingTape_roles A B U V _).2.1)
  | some r =>
    have h₂₃ : n%4 = 2 ∨ n%4 = 3 := by
      by_contra! h
      simp only [pairingCellAddress,ite_eq_right h.1,ite_eq_right h.2] at ha
      contradiction
    have h₀ : n%4 ≠ 0 := by omega
    have h₁ : n%4 ≠ 1 := by omega
    have H := pairingTape_data_cell A B U V ha
    have hz : Sum.elim U V r = z r := by cases r <;> rfl
    simpa only [addressedCell,ha,Option.elim_some,pairingOffset,ite_eq_right h₀,ite_eq_right h₁,hz] using H

/-- Data-only block multiplier retaining fresh-root factors. -/
def pairingFreshDataCapital {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (s : Fin q) (p : Fin k → ℕ) (N L : ℕ) (x : PairingReferenceSpace) : ℝ :=
  let address := pairingCellAddress (fun i => x.1 (0,i)) (fun i => x.1 (1,i))
  let word := pairedProductTape x
  causalWordMultiplier (rootReplayFactor G address (oldReadWindow N L p) (prefixList word N) s p)
    [] (prefixList (fun i => word (N+i)) L)

private theorem pairingFreshDataCapital_measurable {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (s : Fin q) (p : Fin k → ℕ) (N L : ℕ) :
    Measurable (pairingFreshDataCapital G s p N L) := by
  let V (x : PairingReferenceSpace) (i : Fin (N+L)) := pairedProductTape x i.val
  let M (x : PairingReferenceSpace) (i : Fin L) :=
    decide (freshReplayCell (pairingCellAddress (fun j => x.1 (0,j)) (fun j => x.1 (1,j)))
      (oldReadWindow N L p) N i.val)
  have hV : Measurable V := Measurable.of_eval (fun i =>
    (measurable_pi_apply i.val).comp pairedProductTape_measurable)
  have hM : Measurable M := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_countable'
    intro b
    have he : MeasurableSet {x : PairingReferenceSpace | M x i = true} := by
      change MeasurableSet (Prod.fst ⁻¹' {f : Fin 2 × ℕ → Fin 2 |
        decide (freshReplayCell (pairingCellAddress (fun j => f (0,j)) (fun j => f (1,j)))
          (oldReadWindow N L p) N i.val) = true})
      simp only [decide_eq_true_eq]
      exact measurable_fst (pairingFreshReplay_measurable (oldReadWindow N L p) N i.val)
    cases b
    · have hc : {x | M x i = false} = {x | M x i = true}ᶜ := by
        ext x
        change (M x i = false) ↔ ¬ M x i = true
        cases M x i <;> decide
      simpa only [Set.preimage,Set.mem_singleton_iff,hc] using he.compl
    · exact he
  let F (v : (Fin (N+L) → Fin 2) × (Fin L → Bool)) :=
    let old := List.ofFn (fun i : Fin N => v.1 (i.castAdd L))
    let fresh := List.ofFn (fun j : Fin L => v.1 (j.natAdd N))
    causalWordMultiplier (fun u a =>
      if h : u.length < L then
        if v.2 ⟨u.length,h⟩ then G.factor (blockTrace G old s p u).state a else 1
      else 1) [] fresh
  have he : pairingFreshDataCapital G s p N L = F ∘ (fun x => (V x,M x)) := by
    funext x
    simp only [Function.comp_apply,F,pairingFreshDataCapital,V,prefixList,Fin.val_castAdd,Fin.val_natAdd]
    apply causalWordMultiplier_congr_upto _ _ L
    · intro u b h
      simp only [rootReplayFactor,List.length_ofFn,dite_eq_left h,M,decide_eq_true_eq]
    · simp
  rw [he]
  exact (measurable_of_finite F).comp (hV.prodMk hM)

/-- The fresh-root block multiplier has a reciprocal tail on the
actual pairing source, for all fixed local starting configurations. -/
theorem pairingFreshDataCapital_tail {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (s : Fin q) (p : Fin k → ℕ) (N L : ℕ) (T : ℝ) (hT : 0 < T) :
    pairingReferenceLaw {x | T ≤ pairingFreshDataCapital G s p N L x} ≤ ENNReal.ofReal (1/T) := by
  let E : Set PairingReferenceSpace := {x | T ≤ pairingFreshDataCapital G s p N L x}
  have hm : MeasurableSet E := pairingFreshDataCapital_measurable G s p N L measurableSet_Ici
  unfold pairingReferenceLaw
  rw [Measure.prod_apply hm]
  have hrow (f : Fin 2 × ℕ → Fin 2) :
      fairRootLaw (Sum ℕ ℕ) (Prod.mk f ⁻¹' E) ≤ ENNReal.ofReal (1/T) := by
    have he :
        Prod.mk f ⁻¹' E =
          {z | T ≤ causalWordMultiplier (rootReplayFactor G (pairingCellAddress
            (fun i => f (0,i)) (fun i => f (1,i))) (oldReadWindow N L p)
            (prefixList (addressedCell (pairingCellAddress (fun i => f (0,i)) (fun i => f (1,i)))
              (pairingOffset (fun i => f (0,i)) (fun i => f (1,i))) z) N) s p)
            [] (prefixList (fun i => addressedCell (pairingCellAddress (fun j => f (0,j)) (fun j => f (1,j)))
              (pairingOffset (fun j => f (0,j)) (fun j => f (1,j))) z (N+i)) L)} := by
      ext z
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,E,pairingFreshDataCapital,pairedProductTape_addressed]
    rw [he]
    exact rootReplayCapital_tail _ _ G s p N L T hT
  exact (lintegral_mono hrow).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

end
end Agafonov.Algthermo.Heads
