module
public import Agafonov.Algthermo.Heads.SelectorPositionClock
public import Agafonov.Algthermo.Heads.SelectorLagConditioning
@[expose] public section

/-!
# Physical lag and source-window contact

The noncontact geometry in *Selection-based multi-head
Kamae–Weiss* (§3.9.3) compares a trailer's gap at the target with
the distance back to the source entrance. Contact with a short
source span puts the gap in a short band around this lag.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- Any old read-window contact with a short source span brings
the corresponding trailer gap into the lag band. -/
theorem selectorContact_lag_le {k : ℕ} (pos : Fin k → ℕ)
    (pre A E N m W : ℕ) (hA : A ≤ E) (hE : E ≤ N) (hspan : E-A ≤ W) (hm : m ≤ W)
    (hmiss : ¬ ∀ i j, pos i ≤ j → j ≤ pos i+m → j < pre+A ∨ pre+E ≤ j) :
    ∃ i : Fin k, N-A ≤ (pre+N-pos i)+W ∧ pre+N-pos i ≤ (N-A)+W := by
  push Not at hmiss
  obtain ⟨i,j,hlo,hhi,hsrc₁,hsrc₂⟩ := hmiss
  refine ⟨i,?_,?_⟩ <;> omega

/-- The delay of a grid block with pair lag d is the actual
copied-window duration at the shifted rank. -/
theorem selectorPosition_pairLag {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2)
    (h : ∀ r, ∃ n, selectorCopyAtRank S s g x r n) (R d : ℕ) (hd : 2*d ≤ R) :
    let P := selectorPosition S s g x
    selectorPairLag S s g x (R-2*d) d (P (2*R)-P (2*(R-d))) := by
  intro P
  have hs : P (2*(R-d)) ≤ P (2*R) :=
    (selectorPosition_strictMono S s g x h).monotone (by omega)
  refine ⟨P (2*(R-d)),?_,?_⟩
  · rw [show R-2*d+d = R-d by omega]
    exact selectorPosition_spec S s g x _ (h _)
  · rw [Nat.add_sub_of_le hs,show R-2*d+2*d = R by omega]
    exact selectorPosition_spec S s g x _ (h _)

/-- A uniform bound on adjacent physical gaps bounds each
finite rank interval by its rank length times that bound. -/
theorem selectorPosition_span (P : ℕ → ℕ) (s d c : ℕ)
    (hgap : ∀ i < d, P (s+i+1) ≤ P (s+i)+c) :
    P (s+d) ≤ P s+d*c := by
  induction d with
  | zero => simp
  | succ d ih =>
    have H := (hgap d (Nat.lt_succ_self d)).trans
      (Nat.add_le_add_right (ih (fun i hi => hgap i (Nat.lt_succ_of_lt hi))) c)
    simpa only [Nat.add_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_zero] using H

end Agafonov.Algthermo.Heads
