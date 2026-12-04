
import Agafonov.Algthermo.MirrorDyadicBudget
import Mathlib.Algebra.BigOperators.Fin

namespace Agafonov.Algthermo.Storage
open scoped BigOperators Classical
noncomputable section

/-- An interval product on the literal word-mass weights, indexed by the
actual global read ranks. -/
def mirrorLiteralSlice (G : PushdownGambler) (w : Word) (n len : ℕ) : ℝ :=
  ∏ j : Fin len, ((G.toPushdown.control.snapshot G.timing w (n+j.val)).map
    (fun c => ((G.bet c.state c.top).weight ((w[n+j.val]?).getD 0) : ℝ))).getD 0

theorem mirrorLiteralSlice_add (G : PushdownGambler) (w : Word) (n a b : ℕ) :
    mirrorLiteralSlice G w n (a+b) =
      mirrorLiteralSlice G w n a * mirrorLiteralSlice G w (n+a) b := by
  unfold mirrorLiteralSlice
  rw [Fin.prod_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.add_assoc]

theorem mirrorLiteralSlice_wordMass (G : PushdownGambler) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w) :
    G.wordMass w = mirrorLiteralSlice G w 0 w.length := by
  rw [PushdownGambler.wordMass,mass,if_pos hd]
  unfold mirrorLiteralSlice
  apply Finset.prod_congr rfl
  intro j _
  simp only [Nat.zero_add,List.getElem?_eq_getElem j.isLt,Option.getD_some]
  rfl

private theorem alignedPrediction_eq_full {k : ℕ} (v : MirrorMacroBlock k)
    (i : Fin k) (a : MirrorMacroSymbol k) :
    mirrorMacroPrediction (alignedMacroState v i) a = mirrorMacroPrediction (i,v) a := by
  rw [alignedMacroPrediction]
  cases a <;> rfl

section
variable (k : ℕ) (hk : 0<k) (phase : Fin k) (ε : ℚ) (he : 0<ε) (hle : ε≤1/2) (τ : Timing)
local notation "GM" => mirrorMacroGambler k hk phase ε he hle τ
local notation "ENC" => mirrorEncodedConfig k hk phase ε he hle τ

theorem mirrorLiteralSlice_one_macro (w : Word) (n : ℕ)
    (v : MirrorMacroBlock k) (s : List (MirrorMacroBlock k))
    (hb : ∀ i : Fin k, w[n+i.val]? = some (v i))
    (hc : (GM).toPushdown.control.trace w n = some (ENC (⟨0,hk⟩,fun _ => 0) s,n)) :
    mirrorLiteralSlice GM w n k = ((∏ i, macroPositionWeight ε v s.head? i : ℚ) : ℝ) := by
  unfold mirrorLiteralSlice
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  have hi : n+i.val<w.length := by
    by_contra h
    have H := hb i
    rw [List.getElem?_eq_none (by omega)] at H
    cases H
  have H := mirrorMacroGambler_aligned_mass_factor k hk phase ε he hle τ w n v s hb hc i hi
  have hget : ((w[n+i.val]?).getD 0) = w.get ⟨n+i.val,hi⟩ := by
    simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    rfl
  rw [hget]
  change _ = (mirrorWagerWeight ε (mirrorMacroPrediction (i,v) s.head?) (v i) : ℝ)
  rw [← alignedPrediction_eq_full v i s.head?]
  exact H

theorem mirrorLiteralSlice_macro_list (w : Word) (l : List (MirrorMacroBlock k))
    (n : ℕ) (s : List (MirrorMacroBlock k))
    (hb : ∀ (j : Fin l.length) (i : Fin k), w[n+j.val*k+i.val]? = some (l.get j i))
    (hc : (GM).toPushdown.control.trace w n = some (ENC (⟨0,hk⟩,fun _ => 0) s,n)) :
    mirrorLiteralSlice GM w n (l.length*k) = (mirrorMacroListProduct ε l s : ℝ) := by
  induction l generalizing n s with
  | nil =>
    rw [List.length_nil,zero_mul]
    simp [mirrorLiteralSlice,mirrorMacroListProduct]
  | cons v l ih =>
    have head : ∀ i : Fin k, w[n+i.val]? = some (v i) := by
      intro i
      simpa using hb ⟨0,by simp⟩ i
    have tail : ∀ (j : Fin l.length) (i : Fin k),
        w[n+k+j.val*k+i.val]? = some (l.get j i) := by
      intro j i
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        hb ⟨j.val+1,by simp [j.isLt]⟩ i
    have hc' := (mirrorMacroGambler_trace_aligned_block k hk phase ε he hle τ w n v s head hc).2
    have hlen : (v::l).length*k=k+l.length*k := by
      simp only [List.length_cons,Nat.succ_mul]
      omega
    rw [hlen,mirrorLiteralSlice_add,mirrorLiteralSlice_one_macro k hk phase ε he hle τ w n v s head hc]
    rw [ih (n+k) (mirrorMacroStep macroWordReverse v s).1 tail hc']
    simp only [mirrorMacroListProduct,Rat.cast_mul]

end

theorem mirrorLiteralSlice_reflected_dyadic (t : ℕ) (hk : 0<(2^t : ℕ))
    (phase : Fin (2^t)) (he : (0:ℚ)<(1/2)^(t+1))
    (hle : (1/2 : ℚ)^(t+1)≤1/2) (τ : Timing)
    (w : Word) (n : ℕ) (l s : List (MirrorMacroBlock (2^t)))
    (hs : reducedMirrorStack macroWordReverse s)
    (hb : ∀ (j : Fin (l++reflectedMacros macroWordReverse l).length) (i : Fin (2^t)),
      w[n+j.val*2^t+i.val]? = some ((l++reflectedMacros macroWordReverse l).get j i))
    (hc : (mirrorMacroGambler (2^t) hk phase ((1/2 : ℚ)^(t+1)) he hle τ).toPushdown.control.trace w n =
      some (mirrorEncodedConfig (2^t) hk phase ((1/2 : ℚ)^(t+1)) he hle τ (⟨0,hk⟩,fun _ => 0) s,n)) :
    (1/2 : ℝ)^(((2^t : ℕ)+t+1)*l.length) ≤
      mirrorLiteralSlice (mirrorMacroGambler (2^t) hk phase ((1/2 : ℚ)^(t+1)) he hle τ) w n
        ((l++reflectedMacros macroWordReverse l).length*2^t) := by
  rw [mirrorLiteralSlice_macro_list (2^t) hk phase ((1/2 : ℚ)^(t+1)) he hle τ
    w (l++reflectedMacros macroWordReverse l) n s hb hc]
  have H := (Rat.cast_le (K:=ℝ)).2 (mirrorMacroListProduct_reflected_dyadic t l s hs)
  push_cast at H
  exact H



end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.mirrorLiteralSlice_wordMass
#print axioms Agafonov.Algthermo.Storage.mirrorLiteralSlice_macro_list


#print axioms Agafonov.Algthermo.Storage.mirrorLiteralSlice_reflected_dyadic
