import Agafonov.Algthermo.SelectorCausalWords
import Agafonov.Algthermo.UniformProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators Classical

noncomputable section

/-- A causal reader selects a source coordinate using only the
letters already produced. -/
def freshQueryWord {I : Type*} (read : List (Fin 2) → I)
    (ω : I → Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 =>
      let w := freshQueryWord read ω n
      w ++ [ω (read w)]

def freshQueryTape {I : Type*} (read : List (Fin 2) → I)
    (ω : I → Fin 2) (n : ℕ) : Fin 2 :=
  ω (read (freshQueryWord read ω n))

theorem freshQueryTape_word {I : Type*} (read : List (Fin 2) → I)
    (ω : I → Fin 2) (n : ℕ) :
    prefixList (freshQueryTape read ω) n = freshQueryWord read ω n := by
  induction n with
  | zero => exact prefix_zero _
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc']
      exact congrArg (fun w => w ++ [freshQueryTape read ω n]) ih

/-- The event of a prescribed word is a cylinder on the source
coordinates queried along that word. -/
theorem freshQueryWord_iff {I : Type*} (read : List (Fin 2) → I)
    (ω : I → Fin 2) (x : ℕ → Fin 2) (n : ℕ) :
    freshQueryWord read ω n = prefixList x n ↔
      ∀ j < n, ω (read (prefixList x j)) = x j := by
  constructor
  · intro h j hj
    have he : prefixList (freshQueryTape read ω) n = prefixList x n :=
      (freshQueryTape_word read ω n).trans h
    have ht : (fun i : Fin n => freshQueryTape read ω i.val) =
        (fun i : Fin n => x i.val) := List.ofFn_injective he
    have hshort : freshQueryWord read ω j = prefixList x j := by
      rw [← freshQueryTape_word]
      unfold prefixList
      apply congrArg List.ofFn
      funext i
      exact congrFun ht ⟨i.val, i.isLt.trans hj⟩
    have ha := congrFun ht (⟨j, hj⟩ : Fin n)
    change ω (read (freshQueryWord read ω j)) = x j at ha
    rw [hshort] at ha
    exact ha
  · intro h
    induction n with
    | zero => exact (prefix_zero x).symm
    | succ n ih =>
        have hshort := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
        change freshQueryWord read ω n ++
          [ω (read (freshQueryWord read ω n))] = prefixList x (n+1)
        rw [AdaptiveMultiheadGambler.prefixList_snoc', hshort,
          h n (Nat.lt_succ_self n)]

/-- Distinct queried coordinates along a prescribed word give
exactly the uniform binary word mass. -/
theorem freshQueryWord_uniform {I : Type*} [Fintype I]
    (read : List (Fin 2) → I) (x : ℕ → Fin 2) (n : ℕ)
    (hf : Function.Injective (fun j : Fin n => read (prefixList x j.val))) :
    (∑ ω : I → Fin 2, if freshQueryWord read ω n = prefixList x n
        then (1 : ℝ) / 2 ^ Fintype.card I else 0) =
      (1 : ℝ) / 2 ^ n := by
  classical
  let f : Fin n → I := fun j => read (prefixList x j.val)
  let a : Fin n → Fin 2 := fun j => x j.val
  have he (ω : I → Fin 2) :
      freshQueryWord read ω n = prefixList x n ↔ ω ∘ f = a := by
    rw [freshQueryWord_iff]
    constructor
    · intro h
      funext j
      exact h j.val j.isLt
    · intro h j hj
      exact congrFun h (⟨j, hj⟩ : Fin n)
  simp_rw [he]
  simpa only [Fintype.card_fin, Nat.cast_two] using uniform_projection f hf a

/-- The finite output tuple of a causal reader. -/
def freshQueryTuple {I : Type*} (read : List (Fin 2) → I)
    (ω : I → Fin 2) (n : ℕ) : Fin n → Fin 2 :=
  fun i => freshQueryTape read ω i.val

/-- If every history of length n uses distinct coordinates, the
output tuple has the uniform finite law. -/
theorem freshQueryTuple_uniform {I : Type*} [Fintype I]
    (read : List (Fin 2) → I) (n : ℕ)
    (hf : ∀ x : ℕ → Fin 2,
      Function.Injective (fun j : Fin n => read (prefixList x j.val)))
    (a : Fin n → Fin 2) :
    (∑ ω : I → Fin 2, if freshQueryTuple read ω n = a
        then (1 : ℝ) / 2 ^ Fintype.card I else 0) =
      (1 : ℝ) / 2 ^ n := by
  classical
  let x : ℕ → Fin 2 := fun j => if hj : j < n then a ⟨j, hj⟩ else 0
  have ha : (fun j : Fin n => x j.val) = a := by
    funext j
    exact dif_pos j.isLt
  have hw : prefixList x n = List.ofFn a := congrArg List.ofFn ha
  have he (ω : I → Fin 2) :
      freshQueryTuple read ω n = a ↔
        freshQueryWord read ω n = prefixList x n := by
    rw [← freshQueryTape_word, hw]
    change freshQueryTuple read ω n = a ↔
      List.ofFn (freshQueryTuple read ω n) = List.ofFn a
    constructor
    · intro h
      exact congrArg List.ofFn h
    · intro h
      exact List.ofFn_injective h
  simp_rw [he]
  exact freshQueryWord_uniform read x n (hf x)

/-- Integrating a finite word test against the causal reader gives
its ordinary uniform-word expectation. -/
theorem freshQueryTuple_mean {I : Type*} [Fintype I]
    (read : List (Fin 2) → I) (n : ℕ)
    (hf : ∀ x : ℕ → Fin 2,
      Function.Injective (fun j : Fin n => read (prefixList x j.val)))
    (F : (Fin n → Fin 2) → ℝ) :
    (∑ ω : I → Fin 2, ((1 : ℝ) / 2 ^ Fintype.card I) *
      F (freshQueryTuple read ω n)) =
      ((1 : ℝ) / 2 ^ n) * ∑ a : Fin n → Fin 2, F a := by
  classical
  let c : ℝ := 1 / 2 ^ Fintype.card I
  let T := fun ω : I → Fin 2 => freshQueryTuple read ω n
  calc
    _ = ∑ ω : I → Fin 2, ∑ a : Fin n → Fin 2,
          (if T ω = a then c else 0) * F a := by
      apply Finset.sum_congr rfl
      intro ω _
      symm
      calc
        _ = (if T ω = T ω then c else 0) * F (T ω) :=
          Finset.sum_eq_single (T ω)
            (fun a _ ha => by rw [if_neg (fun he => ha he.symm), zero_mul])
            (fun h => (h (Finset.mem_univ _)).elim)
        _ = _ := by rw [if_pos rfl]
    _ = ∑ a : Fin n → Fin 2, (∑ ω : I → Fin 2,
          if T ω = a then c else 0) * F a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
    _ = ∑ a : Fin n → Fin 2, ((1 : ℝ) / 2 ^ n) * F a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show (∑ ω : I → Fin 2, if T ω = a then c else 0) =
        (1 : ℝ) / 2 ^ n from freshQueryTuple_uniform read n hf a]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Both consumed-source counts are monotone along a physical
history. -/
theorem selectorSourceCount_mono {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q) (x : ℕ → Fin 2) :
    Monotone (fun t => (S.select s (prefixList x t)).length) ∧
      Monotone (fun t => t - (S.select s (prefixList x t)).length) := by
  constructor
  · intro i j hij
    exact S.select_prefix_length_mono s x hij
  · intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    change i - (S.select s (prefixList x i)).length ≤
      (i+d) - (S.select s (prefixList x (i+d))).length
    rw [prefix_add, Selector.select_append, List.length_append]
    have h := S.select_length_le (S.run s (prefixList x i))
      (prefixList (fun t => x (i+t)) d)
    rw [prefix_length] at h
    omega

theorem selectorSourceCount_step {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q) (x : ℕ → Fin 2) (i : ℕ) :
    (S.select s (prefixList x (i+1))).length =
      (S.select s (prefixList x i)).length +
        (S.keep (S.run s (prefixList x i))).toNat := by
  rw [AdaptiveMultiheadGambler.prefixList_snoc', Selector.select_append,
    List.length_append]
  cases h : S.keep (S.run s (prefixList x i)) <;> simp [Selector.select, h]

/-- Choose the next unused address of the selected or discarded
source according to the pre-read state. -/
def selectorQueryIndex {q : ℕ} {I : Type*}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (a b : ℕ → I) (w : List (Fin 2)) : I :=
  if S.keep (S.run s w) then a (S.select s w).length
  else b (w.length - (S.select s w).length)

/-- Disjoint, nonrepeating source addresses guarantee fresh
physical queries along every history. Only the first n addresses
of either source need satisfy the hypotheses. -/
theorem selectorQueryIndex_injective {q : ℕ} {I : Type*}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (a b : ℕ → I) (n : ℕ)
    (ha : ∀ i j, i < n → j < n → a i = a j → i = j)
    (hb : ∀ i j, i < n → j < n → b i = b j → i = j)
    (hab : ∀ i j, i < n → j < n → a i ≠ b j)
    (x : ℕ → Fin 2) :
    Function.Injective
      (fun j : Fin n => selectorQueryIndex S s a b (prefixList x j.val)) := by
  let k : ℕ → ℕ := fun t => (S.select s (prefixList x t)).length
  let keep : ℕ → Bool := fun t => S.keep (S.run s (prefixList x t))
  have hk (t : ℕ) : k t ≤ t := by
    have h := S.select_length_le s (prefixList x t)
    rw [prefix_length] at h
    exact h
  obtain ⟨hmono, hdiscard⟩ := selectorSourceCount_mono S s x
  change Monotone k at hmono
  change Monotone (fun t => t-k t) at hdiscard
  have hstep (i : ℕ) : k (i+1) = k i + (keep i).toNat :=
    selectorSourceCount_step S s x i
  have hdistinct (i j : Fin n) (hij : i.val < j.val) :
      selectorQueryIndex S s a b (prefixList x i.val) ≠
        selectorQueryIndex S s a b (prefixList x j.val) := by
    change (if keep i.val then a (k i.val) else
      b ((prefixList x i.val).length-k i.val)) ≠
      (if keep j.val then a (k j.val) else
      b ((prefixList x j.val).length-k j.val))
    simp only [prefix_length]
    have hi : k i.val < n := (hk i.val).trans_lt i.isLt
    have hj : k j.val < n := (hk j.val).trans_lt j.isLt
    have hi' : i.val-k i.val < n := (Nat.sub_le _ _).trans_lt i.isLt
    have hj' : j.val-k j.val < n := (Nat.sub_le _ _).trans_lt j.isLt
    by_cases hki : keep i.val = true
    · rw [if_pos hki]
      by_cases hkj : keep j.val = true
      · rw [if_pos hkj]
        intro H
        have he := ha _ _ hi hj H
        have hs := hstep i.val
        rw [hki] at hs
        change k (i.val+1) = k i.val+1 at hs
        have hm := hmono (show i.val+1 ≤ j.val by omega)
        omega
      · rw [if_neg hkj]
        exact hab _ _ hi hj'
    · rw [if_neg hki]
      by_cases hkj : keep j.val = true
      · rw [if_pos hkj]
        exact fun H => hab _ _ hj hi' H.symm
      · rw [if_neg hkj]
        intro H
        have he := hb _ _ hi' hj' H
        have hs := hstep i.val
        have hfalse : keep i.val = false := by
          cases Hk : keep i.val
          · rfl
          · exact (hki Hk).elim
        rw [hfalse] at hs
        change k (i.val+1) = k i.val+0 at hs
        have hm := hdiscard (show i.val+1 ≤ j.val by omega)
        change i.val+1-k (i.val+1) ≤ j.val-k j.val at hm
        have hki_le := hk i.val
        omega
  intro i j h
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · exact (hdistinct i j hlt h).elim
  · exact Fin.ext he
  · exact (hdistinct j i hgt h.symm).elim

/-- The coordinate reader and the prescribed-stream construction
have the same finite physical word. -/
theorem selectorQueryWord_eq_causalWord {q : ℕ} {I : Type*}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (a b : ℕ → I) (ω : I → Fin 2) (n : ℕ) :
    freshQueryWord (selectorQueryIndex S s a b) ω n =
      selectorCausalWord S s (ω ∘ a) (ω ∘ b) n := by
  have hletter (w : List (Fin 2)) :
      ω (selectorQueryIndex S s a b w) =
        selectorCausalLetter S s (ω ∘ a) (ω ∘ b) w := by
    unfold selectorQueryIndex selectorCausalLetter
    split <;> rfl
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [freshQueryWord, selectorCausalWord, ih, hletter]

/-- The causal selector on disjoint fresh sources has exactly
the uniform physical word law at a given horizon. -/
theorem selectorCausalWord_uniform {q : ℕ} {I : Type*} [Fintype I]
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (a b : ℕ → I) (n : ℕ)
    (ha : ∀ i j, i < n → j < n → a i = a j → i = j)
    (hb : ∀ i j, i < n → j < n → b i = b j → i = j)
    (hab : ∀ i j, i < n → j < n → a i ≠ b j)
    (x : ℕ → Fin 2) :
    (∑ ω : I → Fin 2,
      if selectorCausalWord S s (ω ∘ a) (ω ∘ b) n = prefixList x n
      then (1 : ℝ) / 2 ^ Fintype.card I else 0) = (1 : ℝ) / 2 ^ n := by
  classical
  simp_rw [← selectorQueryWord_eq_causalWord]
  exact freshQueryWord_uniform (selectorQueryIndex S s a b) x n
    (selectorQueryIndex_injective S s a b n ha hb hab x)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.freshQueryTape_word
#print axioms Agafonov.Algthermo.freshQueryWord_iff
#print axioms Agafonov.Algthermo.freshQueryWord_uniform
#print axioms Agafonov.Algthermo.freshQueryTuple_uniform
#print axioms Agafonov.Algthermo.freshQueryTuple_mean
#print axioms Agafonov.Algthermo.selectorSourceCount_mono
#print axioms Agafonov.Algthermo.selectorSourceCount_step
#print axioms Agafonov.Algthermo.selectorQueryIndex_injective
#print axioms Agafonov.Algthermo.selectorQueryWord_eq_causalWord
#print axioms Agafonov.Algthermo.selectorCausalWord_uniform
