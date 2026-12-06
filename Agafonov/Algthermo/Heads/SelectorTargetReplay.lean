module
public import Agafonov.Algthermo.Heads.PaddedRetainedSampling
public import Agafonov.Algthermo.Heads.WindowCapitalLaw
public import Agafonov.Algthermo.SelectorFreshWords
@[expose] public section

/-!
# Fresh-word capital for a prescribed adaptive target block

The fixed-corridor target replay of *Selection-based multi-head
Kamae–Weiss* (§3.14.14) uses one unused source coordinate at
each copied odd rank and the raw physical coordinate otherwise.
Every complete target word has its ordinary uniform mass.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The target query uses an unused reserved source coordinate
on a copied odd rank, and its own fresh coordinate otherwise.
Both arrays have a terminal padding slot for totality. -/
def selectorTargetReplayRead {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r H : ℕ) (copy : ℕ → Prop) (w : List (Fin 2)) : Fin (H+1) ⊕ Fin (H+1) :=
  let k := r+(S.select s w).length
  if S.keep (S.run s w) = true ∧ k%2 = 1 ∧ copy k then
    .inl ⟨min H (k/2-r/2),Nat.lt_succ_of_le (min_le_left _ _)⟩
  else .inr ⟨min H w.length,Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem selectorRetained_step_generic {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (x : ℕ → Fin 2) (i : ℕ) (hi : S.keep (S.run s (prefixList x i)) = true) :
    (S.select s (prefixList x (i+1))).length = (S.select s (prefixList x i)).length+1 := by
  rw [AdaptiveMultiheadGambler.prefixList_snoc',Selector.select_append,List.length_append]
  simp [Selector.select,hi]

/-- In any prescribed physical history, the target's first `H`
reads are distinct. The selected count strictly increases between
any two copied odd reads, so their pair indices differ. -/
theorem selectorTargetReplayRead_injective {Q : Type*} (S : Selector (Fin 2) Q) (s : Q)
    (r H : ℕ) (copy : ℕ → Prop) (x : ℕ → Fin 2) :
    Function.Injective (fun i : Fin H => selectorTargetReplayRead S s r H copy (prefixList x i.val)) := by
  have hk (i : Fin H) : (r+(S.select s (prefixList x i.val)).length)/2-r/2 ≤ i.val := by
    have H' := S.select_length_le s (prefixList x i.val)
    rw [prefix_length] at H'
    omega
  have hinj (i j : Fin H) (hij : i.val < j.val) :
      selectorTargetReplayRead S s r H copy (prefixList x i.val) ≠
        selectorTargetReplayRead S s r H copy (prefixList x j.val) := by
    let ki := r+(S.select s (prefixList x i.val)).length
    let kj := r+(S.select s (prefixList x j.val)).length
    let pi := S.keep (S.run s (prefixList x i.val)) = true ∧ ki%2 = 1 ∧ copy ki
    let pj := S.keep (S.run s (prefixList x j.val)) = true ∧ kj%2 = 1 ∧ copy kj
    unfold selectorTargetReplayRead
    change (if pi then Sum.inl (⟨min H (ki/2-r/2),_⟩ : Fin (H+1))
      else Sum.inr (⟨min H (prefixList x i.val).length,_⟩ : Fin (H+1))) ≠
      (if pj then Sum.inl (⟨min H (kj/2-r/2),_⟩ : Fin (H+1))
      else Sum.inr (⟨min H (prefixList x j.val).length,_⟩ : Fin (H+1)))
    have hi : ki/2-r/2 ≤ H := (hk i).trans i.isLt.le
    have hj : kj/2-r/2 ≤ H := (hk j).trans j.isLt.le
    intro he
    by_cases hp : pi <;> by_cases hq : pj
    · rw [ite_eq_left hp,ite_eq_left hq] at he
      have hroot := congrArg Fin.val (Sum.inl.inj he)
      change min H (ki/2-r/2) = min H (kj/2-r/2) at hroot
      rw [min_eq_right hi,min_eq_right hj] at hroot
      have hki := selectorRetained_step_generic S s x i.val hp.1
      have hkj := S.select_prefix_length_mono s x (Nat.succ_le_of_lt hij)
      rw [hki] at hkj
      have hlt : ki < kj := by dsimp [ki,kj]; omega
      have hi' : r/2 ≤ ki/2 := by dsimp [ki]; omega
      have hj' : r/2 ≤ kj/2 := by dsimp [kj]; omega
      have hpar₁ := hp.2.1
      have hpar₂ := hq.2.1
      omega
    · rw [ite_eq_left hp,ite_eq_right hq] at he
      contradiction
    · rw [ite_eq_right hp,ite_eq_left hq] at he
      contradiction
    · rw [ite_eq_right hp,ite_eq_right hq] at he
      have hroot := congrArg Fin.val (Sum.inr.inj he)
      change min H (prefixList x i.val).length = min H (prefixList x j.val).length at hroot
      rw [prefix_length,prefix_length,min_eq_right i.isLt.le,min_eq_right j.isLt.le] at hroot
      exact hij.ne hroot
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt|he|hlt
  · exact (hinj i j hlt h).elim
  · exact he
  · exact (hinj j i hlt h.symm).elim

/-- A finite reader whose prescribed histories have pairwise-distinct
roots gives the usual fair fraction of every output-word test. -/
theorem freshQueryTuple_test_fraction {m n : ℕ} (read : List (Fin 2) → Fin m)
    (hread : ∀ x : ℕ → Fin 2, Function.Injective (fun j : Fin n => read (prefixList x j.val)))
    (test : (Fin n → Fin 2) → Prop) :
    rootTestFraction (fun w : Fin m → Fin 2 => test (freshQueryTuple read w n)) = rootTestFraction test := by
  have hsum (d : ℕ) (P : (Fin d → Fin 2) → Prop) :
      (∑ w : Fin d → Fin 2, if P w then (1 : ℝ)/2^d else 0) =
        ((Finset.univ.filter P).card : ℝ)/2^d := by
    rw [← Finset.sum_filter]
    simp [div_eq_mul_inv]
  have heq (d : ℕ) (P : (Fin d → Fin 2) → Prop) :
      ENNReal.ofReal (((Finset.univ.filter P).card : ℝ)/2^d) = rootTestFraction P := by
    unfold rootTestFraction
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,ENNReal.inv_pow]
  have H := freshQueryTuple_mean read n hread (fun a => if test a then (1 : ℝ) else 0)
  rw [Finset.mul_sum] at H
  simp only [Fintype.card_fin,mul_ite,mul_one,mul_zero] at H
  calc
    _ = ENNReal.ofReal (∑ w : Fin m → Fin 2, if test (freshQueryTuple read w n) then (1 : ℝ)/2^m else 0) := by
      rw [hsum,heq]
    _ = ENNReal.ofReal (∑ w : Fin n → Fin 2, if test w then (1 : ℝ)/2^n else 0) := by
      congr 1
      convert H using 1
      apply Finset.sum_congr
      all_goals first | (ext w; simp) | (intro w _; split <;> simp_all)
    _ = _ := by rw [hsum,heq]

end
end Agafonov.Algthermo.Heads
