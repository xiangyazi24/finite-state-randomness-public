module
public import Agafonov.Algthermo.Heads.PairingDataTail
public import Agafonov.Algthermo.Heads.PairingFlagCapital
public import Agafonov.Algthermo.Heads.RootReplayCharge
@[expose] public section

/-!
# Data capital and skipped-root charges in pairing blocks

Each data-block product in the adaptive three-head separation (§7)
is obtained from the actual incoming controller configuration.
Replacing the fresh-root multiplier by the unrestricted one pays
at most a factor of two for each repeated root.
-/

namespace Agafonov.Algthermo.Heads

open AdaptiveMultiheadGambler Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem pairingData_configuration_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {q k N : ℕ} (state : Ω → Fin q × (Fin k → ℕ))
    (hpos : ∀ x i, (state x).2 i ≤ N)
    (E : Fin q → (Fin k → ℕ) → Set Ω) (B : ℝ≥0∞)
    (hE : ∀ s p, μ (E s p) ≤ B) :
    μ {x | x ∈ E (state x).1 (state x).2} ≤
      (q : ℝ≥0∞)*((N+1 : ℕ) : ℝ≥0∞)^k*B := by
  let C := Fin q × (Fin k → Fin (N+1))
  let F (c : C) := E c.1 (fun i => (c.2 i).val)
  have hsub : {x | x ∈ E (state x).1 (state x).2} ⊆ ⋃ c, F c := by
    intro x hx
    refine Set.mem_iUnion.mpr
      ⟨⟨(state x).1, fun i =>
        ⟨(state x).2 i,Nat.lt_succ_of_le (hpos x i)⟩⟩,?_⟩
    exact hx
  calc
    _ ≤ μ (⋃ c, F c) := measure_mono hsub
    _ ≤ ∑ c, μ (F c) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _c : C, B := Finset.sum_le_sum (fun c _ => hE _ _)
    _ = _ := by simp [C,nsmul_eq_mul]

/-- Configurations of the actual replay at a fixed time form a
polynomial-size family for a fixed gambler. -/
theorem pairingFreshDataCapital_actual_tail {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (N L : ℕ) (T : ℝ) (hT : 0 < T) :
    pairingReferenceLaw {x | T ≤ pairingFreshDataCapital G
      (G.run (pairedProductTape x) N).1 (G.run (pairedProductTape x) N).2 N L x} ≤
      (q : ℝ≥0∞)*((N+1 : ℕ) : ℝ≥0∞)^k*ENNReal.ofReal (1/T) := by
  exact pairingData_configuration_bound pairingReferenceLaw
    (N := N)
    (fun x => G.run (pairedProductTape x) N)
    (fun x i => G.position_le (pairedProductTape x) N i)
    (fun s p => {x | T ≤ pairingFreshDataCapital G s p N L x})
    (ENNReal.ofReal (1/T))
    (fun s p => pairingFreshDataCapital_tail G s p N L T hT)

/-- The number of data factors omitted at a fixed block entrance. -/
def pairingDataSkipped {k : ℕ} (p : Fin k → ℕ) (N L : ℕ) (x : PairingReferenceSpace) : ℕ :=
  let A := fun i => x.1 (0,i)
  let B := fun i => x.1 (1,i)
  ((Finset.range L).filter (fun j =>
    repeatedReplayCell (pairingCellAddress A B) (oldReadWindow N L p) N j)).card

/-- The actual data capital over a block is bounded by its incoming
value, the fresh-root replay, and the charge for omitted factors. -/
theorem pairingDataCapital_block_le {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (N L : ℕ) (x : PairingReferenceSpace) :
    let tape := pairedProductTape x
    let c := G.run tape N
    pairingDataCapital G (prefixList tape (N+L)) ≤
      pairingDataCapital G (prefixList tape N)*
        (pairingFreshDataCapital G c.1 c.2 N L x*(2 : ℝ)^pairingDataSkipped c.2 N L x) := by
  intro tape c
  let A := fun i => x.1 (0,i)
  let B := fun i => x.1 (1,i)
  let address := pairingCellAddress A B
  let v := prefixList tape N
  let w := prefixList (fun i => tape (N+i)) L
  let f := pairingDataFactor G
  let g := rootReplayDataFactor G address v c.1 c.2
  have htrace (u : List (Fin 2)) : G.finiteBetState (v++u) = (blockTrace G v c.1 c.2 u).state := by
    unfold finiteBetState
    rw [wordTrace_append_block]
    simp only [v,c,(G.wordTrace_prefix tape N).1,(G.wordTrace_prefix tape N).2]
  have hfg (u : List (Fin 2)) (b : Fin 2) : f (v++u) b = g u b := by
    unfold f g pairingDataFactor rootReplayDataFactor
    rw [List.length_append,htrace]
    have hs := pairingCellAddress_isSome A B (v.length+u.length)
    by_cases h : 2 ≤ (v.length+u.length)%4
    · have ht : (address (v.length+u.length)).isSome = true := hs.mpr h
      simp only [ite_eq_left h,ite_eq_left ht]
    · have ht : ¬ (address (v.length+u.length)).isSome = true :=
        fun ht => h (hs.mp ht)
      simp only [ite_eq_right h,ite_eq_right ht]
  have hmul (u l : List (Fin 2)) :
      causalWordMultiplier f (v++u) l = causalWordMultiplier g u l := by
    induction l generalizing u with
    | nil => rfl
    | cons a l ih =>
      simp only [causalWordMultiplier,hfg,List.append_assoc,ih]
  rw [prefix_add]
  change pairingDataCapital G (v++w) ≤ _
  conv_lhs => unfold pairingDataCapital
  rw [causalWordMultiplier_append,List.nil_append]
  have he : causalWordMultiplier f v w = causalWordMultiplier g [] w := by
    simpa only [List.append_nil] using hmul [] w
  rw [he]
  apply mul_le_mul_of_nonneg_left
  · have H := rootReplayDataCapital_le G address (oldReadWindow N L c.2) v c.1 c.2 [] w
    simpa only [g,pairingFreshDataCapital,pairingDataSkipped,List.length_nil,Nat.zero_add,
      v,w,tape,c,address,A,B,prefix_length] using H
  · apply causalWordMultiplier_nonneg
    intro u b
    unfold pairingDataFactor
    split
    · exact G.factor_nonneg _ _
    · norm_num

end
end Agafonov.Algthermo.Heads
