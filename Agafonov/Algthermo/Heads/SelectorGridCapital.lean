module
public import Agafonov.Algthermo.AdaptiveAlphabetBalance
public import Agafonov.Algthermo.Heads.SelectorBlockRates
public import Agafonov.Algthermo.Heads.SelectorPositionClock
public import Agafonov.Algthermo.Heads.BlockExceptionRates
@[expose] public section

/-!
# Capital on regular selector grid blocks

For *Selection-based multi-head Kamae–Weiss* (§3.9.3), a
regular noncontact block on the actual rooted tape is one of
the finite experiments in the configuration union. The exact
input continuation includes the prescribed finite access word.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead
open scoped Classical

noncomputable section

/-- The causal rank-copy tape with its prescribed selector access
word. -/
def selectorCycleTape {q : ℕ} (S : Selector (Fin 2) (Fin q)) (initial : List (Fin 2))
    (x : SelectorCopyRoots → Fin 2) : ℕ → Fin 2 :=
  selectorCausalTape S initial
    (rankCopyTape selectorCycleLag (fun i => x (.inl (.inl i))) (fun i => x (.inl (.inr i))))
    (fun i => x (.inr i))

/-- The physical tail of this tape is the same causal root reader
used in the finite exit experiment. -/
theorem selectorCycleTape_tail {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (x : SelectorCopyRoots → Fin 2) :
    (fun n => selectorCycleTape S initial x (initial.length+n)) =
      freshQueryTape (selectorCopyRoot S (S.run S.start initial) selectorCycleLag) x := by
  unfold selectorCycleTape
  rw [selectorCausalTape_tail]
  funext n
  unfold selectorCausalTail freshQueryTape
  have H := selectorCausalWord_root_read S (S.run S.start initial) selectorCycleLag x n
  dsimp only at H
  rw [selectorCausalWord] at H
  rw [selectorCopyWord_eq_causal]
  exact List.singleton_inj.mp (List.append_cancel_left H)

/-- A full physical prefix appends the exact root-read word to
the prescribed access word. -/
theorem selectorCycleTape_prefix {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (x : SelectorCopyRoots → Fin 2) (N : ℕ) :
    prefixList (selectorCycleTape S initial x) (initial.length+N) =
      initial++freshQueryWord (selectorCopyRoot S (S.run S.start initial) selectorCycleLag) x N := by
  rw [prefix_add,selectorCycleTape_tail,freshQueryTape_word]
  exact congrArg (fun v => v++freshQueryWord
    (selectorCopyRoot S (S.run S.start initial) selectorCycleLag) x N) (selectorCausalTape_initial _ _ _ _)

/-- Physical starts of the logarithmic-square selected-pair
blocks. -/
def selectorCycleGridTime {q : ℕ} (S : Selector (Fin 2) (Fin q)) (initial : List (Fin 2))
    (x : SelectorCopyRoots → Fin 2) (i : ℕ) : ℕ :=
  initial.length+selectorPosition S (S.run S.start initial) selectorCycleLag x (2*flagBlockStart i)

/-- A good block is regular and misses the source interval in
every complete trailing read window of the fixed gambler. -/
def selectorCycleBlockGood {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : SelectorCopyRoots → Fin 2) (b : ℕ) : Prop :=
  let R := flagBlockStart b
  let j := copyPhase R
  let P := selectorPosition S (S.run S.start initial) selectorCycleLag x
  let A := P (2*(R-selectorPhaseLag j))
  let B := P (2*(R-selectorPhaseLag j+selectorPhaseBudget j))
  let n := selectorCycleGridTime S initial x b
  let m := selectorCycleGridTime S initial x (b+1)-n
  let pos := (G.run (selectorCycleTape S initial x) n).2
  selectorPhaseRegular j b ∧ ∀ i u, pos i ≤ u → u ≤ pos i+m →
    u < initial.length+A ∨ initial.length+B ≤ u

/-- The per-machine cap holds on an actual good block once its
physical endpoint and block length fit the prescribed union. -/
theorem selectorCycleGrid_good_log {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (hG : ∀ q b, 0 < G.factor q b) (c : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∀ᶠ b : ℕ in atTop,
      let s := S.run S.start initial
      let P := selectorPosition S s selectorCycleLag x
      let R := flagBlockStart b
      let j := copyPhase R
      let B := selectorCycleGridTime S initial x
      let tape := selectorCycleTape S initial x
      (∀ i, ∃ n, selectorCopyAtRank S s selectorCycleLag x i n) →
      P (2*R) ≤ 2^(j+c) → B (b+1)-B b ≤ 2*selectorPhaseBudget j →
      selectorCycleBlockGood S initial G x b →
      Real.log (G.finiteNormalizedCapital (prefixList tape (B (b+1)))) ≤
        Real.log (G.finiteNormalizedCapital (prefixList tape (B b)))+
          γ*((B (b+1)-B b : ℕ) : ℝ) := by
  filter_upwards [selectorBlock_ae_no_excess S (S.run S.start initial) G initial c γ hγ] with x hx
  filter_upwards [hx] with b hb
  intro s P R j B tape hP hU hm hgood
  let p := selectorPhaseBudget j
  let g := selectorPhaseLag j
  let t := P (2*(R-g+p))
  let n := P (2*R)
  let m := B (b+1)-B b
  let read := selectorCopyRoot S s selectorCycleLag
  let config := G.run tape (B b)
  have hmono := selectorPosition_strictMono S s selectorCycleLag x hP
  have hreg : selectorPhaseRegular j b := hgood.1
  have hp : p ≤ g := by
    unfold p g selectorPhaseBudget selectorPhaseLag
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have htN : t ≤ n := hmono.monotone (by have H := hreg.1; dsimp only [g,R] at *; omega)
  have hmid := selectorPosition_spec S s selectorCycleLag x (2*(R-g+p)) (hP _)
  have hlast := selectorPosition_spec S s selectorCycleLag x (2*R) (hP _)
  have hBs : StrictMono B := fun i j h =>
    Nat.add_lt_add_left (hmono (Nat.mul_lt_mul_of_pos_left (flagBlockStart_strictMono h) (by decide))) _
  have hBm : B b+m = B (b+1) := Nat.add_sub_of_le (hBs.monotone (Nat.le_succ _))
  have hlen : flagBlockLength R ≤ m := by
    have K : 2*flagBlockLength R ≤ P (2*flagBlockStart (b+1))-P (2*R) := by
      have hs : StrictMono (fun i => P (2*R+i)-P (2*R)) := by
        intro i j hi
        have hp₁ : P (2*R+i) < P (2*R+j) := hmono (Nat.add_lt_add_left hi (2*R))
        have hp₂ : P (2*R) ≤ P (2*R+i) := hmono.monotone (Nat.le_add_right (2*R) i)
        change P (2*R+i)-P (2*R) < P (2*R+j)-P (2*R)
        omega
      have h := hs.id_le (2*flagBlockLength R)
      change 2*flagBlockLength R ≤ P (2*R+2*flagBlockLength R)-P (2*R) at h
      rw [show 2*R+2*flagBlockLength R = 2*flagBlockStart (b+1) by rw [flagBlockStart]; dsimp [R]; ring] at h
      exact h
    change flagBlockLength R ≤ (initial.length+P (2*flagBlockStart (b+1)))-
      (initial.length+P (2*R))
    rw [Nat.add_sub_add_left]
    omega
  let T := Real.exp (γ*(flagBlockLength R : ℝ))
  let midEntry := S.run s (freshQueryWord read x t)
  let endEntry := S.run s (freshQueryWord read x n)
  have hex := hb hreg t n m htN hU hm midEntry endEntry config.1 config.2
    (fun i => (G.position_le tape (B b) i).trans (Nat.add_le_add_left hU initial.length))
  let M := (blockTrace G (prefixList tape (B b)) config.1 config.2
    (prefixList (fun i => tape (B b+i)) m)).factors.prod
  have hpast : prefixList tape (B b) = initial++freshQueryWord read x n :=
    selectorCycleTape_prefix S initial x n
  have htail : (fun i => tape (B b+i)) = fun i => freshQueryTape read x (n+i) := by
    funext i
    change tape (initial.length+n+i) = _
    rw [Nat.add_assoc]
    exact congrFun (selectorCycleTape_tail S initial x) (n+i)
  have hT : M < T := by
    apply lt_of_not_ge
    intro h
    apply hex
    refine ⟨P (2*(R-g)),selectorPosition_spec S s selectorCycleLag x _ (hP _),
      hmid.1,rfl,hlast.1,rfl,hgood.2,?_⟩
    simpa only [M,hpast,htail] using h
  have hMul : G.finiteNormalizedCapital (prefixList tape (B (b+1))) =
      G.finiteNormalizedCapital (prefixList tape (B b))*M := by
    rw [← hBm]
    exact finiteCapital_append_block G tape (B b) m
  have ha := adaptiveTapeCapital_pos G tape (fun t => hG (G.betState tape t) (tape t)) (B b)
  have hb' := adaptiveTapeCapital_pos G tape (fun t => hG (G.betState tape t) (tape t)) (B (b+1))
  rw [hMul] at hb'
  have hpos := pos_of_mul_pos_right hb' ha.le
  have ht := Real.log_lt_log hpos hT
  rw [show T = Real.exp (γ*(flagBlockLength R : ℝ)) from rfl,Real.log_exp] at ht
  rw [hMul,Real.log_mul ha.ne' hpos.ne']
  exact add_le_add le_rfl (ht.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) hγ.le))

end
end Agafonov.Algthermo.Heads
