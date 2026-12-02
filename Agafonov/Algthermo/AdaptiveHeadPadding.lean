import Agafonov.Algthermo.SelectorCycles
import Agafonov.AdaptivePredimension

/-!
# Adaptive head padding and predimension

Retain the original trailing heads in the initial segment of the head
index set, and hold every additional trailing head stationary. The
finite traces agree on the original positions and preserve the factors
exactly. Consequently adaptive predimension is antitone in head count.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

/-- Extend the original movement vector by stationary extra heads. -/
def paddedAdaptiveMoves {k l : ℕ} (v : Fin k → Bool) : Fin l → Bool :=
  fun j => if hj : j.val < k then v ⟨j.val,hj⟩ else false

/-- A retained head has its original movement instruction. -/
theorem paddedAdaptiveMoves_castLE {k l : ℕ} (hkl : k ≤ l)
    (v : Fin k → Bool) (i : Fin k) :
    paddedAdaptiveMoves (l:=l) v (Fin.castLE hkl i) = v i := by
  change (if hi : i.val < k then v ⟨i.val,hi⟩ else false) = v i
  rw [dif_pos i.isLt]

/-- Every additional head is stationary. -/
theorem paddedAdaptiveMoves_extra {k l : ℕ}
    (v : Fin k → Bool) (j : Fin l) (hj : k ≤ j.val) :
    paddedAdaptiveMoves v j = false := by
  unfold paddedAdaptiveMoves
  rw [dif_neg (Nat.not_lt_of_ge hj)]

/-- Embed an adaptive controller at any larger trailing-head count. -/
def padAdaptiveHeads {b q k l : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k) (hkl : k ≤ l) :
    AdaptiveMultiheadGambler (Fin b) (Fin q) l where
  alphabet_card := G.alphabet_card
  start := G.start
  step s obs a :=
    let z := G.step s (fun i => obs (Fin.castLE hkl i)) a
    (z.1,paddedAdaptiveMoves z.2)
  bet := G.bet
  bet_nonneg := G.bet_nonneg
  bet_sum := G.bet_sum

/-- Finite-word execution preserves the complete consumed word, the
betting state, the retained head positions and the factor list. -/
theorem padAdaptiveHeads_trace {b q k l : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (hkl : k ≤ l) (w : List (Fin b)) :
    ((padAdaptiveHeads G hkl).wordTrace w).consumed = (G.wordTrace w).consumed ∧
    ((padAdaptiveHeads G hkl).wordTrace w).state = (G.wordTrace w).state ∧
    (∀ i : Fin k, ((padAdaptiveHeads G hkl).wordTrace w).pos (Fin.castLE hkl i) =
      (G.wordTrace w).pos i) ∧
    ((padAdaptiveHeads G hkl).wordTrace w).factors = (G.wordTrace w).factors := by
  let H := padAdaptiveHeads G hkl
  change (H.wordTrace w).consumed = (G.wordTrace w).consumed ∧
    (H.wordTrace w).state = (G.wordTrace w).state ∧
    (∀ i : Fin k, (H.wordTrace w).pos (Fin.castLE hkl i) =
      (G.wordTrace w).pos i) ∧
    (H.wordTrace w).factors = (G.wordTrace w).factors
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,fun _ => rfl,rfl⟩
  | append_singleton w a ih =>
      obtain ⟨hc,hs,hp,hf⟩ := ih
      have hobs :
          (fun i : Fin k => AdaptiveMultiheadGambler.observe
            (H.wordTrace w).consumed a ((H.wordTrace w).pos (Fin.castLE hkl i))) =
          (fun i : Fin k => AdaptiveMultiheadGambler.observe
            (G.wordTrace w).consumed a ((G.wordTrace w).pos i)) := by
        funext i
        rw [hc,hp i]
      have hstep :
          G.step (H.wordTrace w).state
            (fun i => AdaptiveMultiheadGambler.observe
              (H.wordTrace w).consumed a ((H.wordTrace w).pos (Fin.castLE hkl i))) a =
          G.step (G.wordTrace w).state
            (fun i => AdaptiveMultiheadGambler.observe
              (G.wordTrace w).consumed a ((G.wordTrace w).pos i)) a := by
        rw [hs,hobs]
      simp only [AdaptiveMultiheadGambler.wordTrace_snoc]
      refine ⟨?_,?_,?_,?_⟩
      · change (H.wordTrace w).consumed ++ [a] =
          (G.wordTrace w).consumed ++ [a]
        rw [hc]
      · exact congrArg Prod.fst hstep
      · intro i
        change (H.wordTrace w).pos (Fin.castLE hkl i) +
          (paddedAdaptiveMoves
            (G.step (H.wordTrace w).state
              (fun j => AdaptiveMultiheadGambler.observe
                (H.wordTrace w).consumed a ((H.wordTrace w).pos (Fin.castLE hkl j))) a).2
            (Fin.castLE hkl i)).toNat =
          (G.wordTrace w).pos i +
            ((G.step (G.wordTrace w).state
              (fun j => AdaptiveMultiheadGambler.observe
                (G.wordTrace w).consumed a ((G.wordTrace w).pos j)) a).2 i).toNat
        rw [paddedAdaptiveMoves_castLE,hp i,hstep]
      · change (H.wordTrace w).factors ++ [G.factor (H.wordTrace w).state a] =
          (G.wordTrace w).factors ++ [G.factor (G.wordTrace w).state a]
        rw [hf,hs]

/-- The factors agree even when some of the original wagers vanish. -/
theorem padAdaptiveHeads_capital {b q k l : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (hkl : k ≤ l) (w : List (Fin b)) :
    (padAdaptiveHeads G hkl).finiteNormalizedCapital w =
      G.finiteNormalizedCapital w := by
  change ((padAdaptiveHeads G hkl).wordTrace w).factors.prod =
    (G.wordTrace w).factors.prod
  exact congrArg List.prod (padAdaptiveHeads_trace G hkl w).2.2.2

/-- All real gale parameters and initial capitals are preserved. -/
theorem padAdaptiveHeads_gale {b q k l : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (hkl : k ≤ l) (c s : ℝ) (w : List (Fin b)) :
    (padAdaptiveHeads G hkl).gale c s w = G.gale c s w := by
  unfold AdaptiveMultiheadGambler.gale AdaptiveMultiheadGambler.finiteCapital
  rw [padAdaptiveHeads_capital]

/-- Every successful parameter for a smaller head count remains successful
for any larger head count, with the original finite state set. -/
theorem adaptiveParameters_head_subset {b h j : ℕ} (hhj : h ≤ j)
    (X : Set (ℕ → Fin b)) :
    adaptiveSuccessParameters h X ⊆ adaptiveSuccessParameters j X := by
  rintro s ⟨hh,hs,q,hq,G,c,hc,hS⟩
  have hkl : h-1 ≤ j-1 := Nat.sub_le_sub_right hhj 1
  refine ⟨hh.trans_le hhj,hs,q,hq,padAdaptiveHeads G hkl,c,hc,?_⟩
  intro x hx
  have H : (padAdaptiveHeads G hkl).gale c s = G.gale c s :=
    funext (padAdaptiveHeads_gale G hkl c s)
  rw [H]
  exact hS x hx

/-- More available heads cannot increase the adaptive predimension.
The smaller parameter set is nonempty and both are bounded below by zero. -/
theorem adim_antitone_heads {b h j : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    (hhj : h ≤ j) (X : Set (ℕ → Fin b)) :
    adim j X ≤ adim h X := by
  unfold adim
  exact csInf_le_csInf ⟨0,fun _ hs => hs.2.1⟩
    ⟨2,adaptiveParameters_above_one hb hh X (by norm_num)⟩
    (adaptiveParameters_head_subset hhj X)

/-- Dimension one at a larger positive head count implies dimension one
at any smaller positive head count. -/
theorem dimensionNormal_of_more_heads {b h j : ℕ} (hb : 2 ≤ b)
    (hh : 0 < h) (hhj : h ≤ j) (x : ℕ → Fin b)
    (hx : DimensionNormal j x) : DimensionNormal h x := by
  change adim h {x} = 1
  have H : adim j {x} = 1 := hx
  apply le_antisymm (adim_le_one hb hh {x})
  calc
    1 = adim j {x} := H.symm
    _ ≤ adim h {x} := adim_antitone_heads hb hh hhj {x}

/-- The product-head input in binary two-head selection has dimension
one at head count two whenever its output head count is positive. -/
theorem dimensionNormal_two_of_product {r : ℕ} (hr : 0 < r)
    (x : ℕ → Fin 2) (hx : DimensionNormal (2*r) x) :
    DimensionNormal 2 x :=
  dimensionNormal_of_more_heads (by omega) (by omega) (by omega) x hx

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.paddedAdaptiveMoves_castLE
#print axioms Agafonov.Algthermo.paddedAdaptiveMoves_extra
#print axioms Agafonov.Algthermo.padAdaptiveHeads_trace
#print axioms Agafonov.Algthermo.padAdaptiveHeads_capital
#print axioms Agafonov.Algthermo.padAdaptiveHeads_gale
#print axioms Agafonov.Algthermo.adaptiveParameters_head_subset
#print axioms Agafonov.Algthermo.adim_antitone_heads
#print axioms Agafonov.Algthermo.dimensionNormal_of_more_heads
#print axioms Agafonov.Algthermo.dimensionNormal_two_of_product
