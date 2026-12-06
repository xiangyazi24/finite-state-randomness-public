module
public import Agafonov.Algthermo.SelectorExitBounds
@[expose] public section

/-!
# Replay of an adaptive gambler on a finite block

The block shielding argument used for head-product sharpness
(Selection-based multi-head Kamae–Weiss, §3.10.1) fixes the incoming
configuration and pays separately for each possible configuration.
From a fixed one, the continuation multiplier depends on the old cells
within reach of the tails and on the new leader word.
-/

namespace Agafonov.Algthermo.Heads

open AdaptiveMultiheadGambler Algthermo
open scoped BigOperators

/-- Replay a new leader word after an arbitrary incoming state and positions,
starting with unit block capital and an old prefix. -/
def blockTrace {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) (u : List (Fin 2)) :
    Trace (Fin 2) (Fin q) k :=
  u.foldl G.traceStep ⟨v,s,p,[]⟩

private theorem blockTrace_snoc {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) (u : List (Fin 2)) (a : Fin 2) :
    blockTrace G v s p (u ++ [a]) = G.traceStep (blockTrace G v s p u) a := by
  simp [blockTrace, List.foldl_append]

private theorem blockTrace_consumed {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) (u : List (Fin 2)) :
    (blockTrace G v s p u).consumed = v ++ u := by
  induction u using List.reverseRecOn with
  | nil => simp [blockTrace]
  | append_singleton u a ih => rw [blockTrace_snoc, traceStep, ih, List.append_assoc]

private theorem blockTrace_window {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) (u : List (Fin 2)) (i : Fin k) :
    p i ≤ (blockTrace G v s p u).pos i ∧
      (blockTrace G v s p u).pos i ≤ p i + u.length := by
  induction u using List.reverseRecOn with
  | nil => simp [blockTrace]
  | append_singleton u a ih =>
    rw [blockTrace_snoc]
    simp only [traceStep, List.length_append, List.length_singleton]
    have hmove : ∀ b : Bool, b.toNat ≤ 1 := by intro b; cases b <;> decide
    have h := hmove ((G.step (blockTrace G v s p u).state
      (fun j => observe (blockTrace G v s p u).consumed a
        ((blockTrace G v s p u).pos j)) a).2 i)
    omega

private theorem block_observe_eq (v w u : List (Fin 2)) (hlen : v.length = w.length)
    (a : Fin 2) (t : ℕ) (heq : ∀ ht : t < v.length, v[t] = w[t]'(hlen ▸ ht)) :
    observe (v ++ u) a t = observe (w ++ u) a t := by
  by_cases ht : t < (v ++ u).length
  · have htw : t < (w ++ u).length := by simpa only [List.length_append, hlen] using ht
    simp only [observe, dite_eq_left ht, dite_eq_left htw]
    change (v ++ u)[t] = (w ++ u)[t]
    by_cases hv : t < v.length
    · rw [List.getElem_append_left hv, List.getElem_append_left (hlen ▸ hv)]
      exact heq hv
    · rw [List.getElem_append_right (Nat.le_of_not_gt hv),
        List.getElem_append_right (hlen ▸ Nat.le_of_not_gt hv)]
      simp only [hlen]
  · have htw : ¬ t < (w ++ u).length := by simpa only [List.length_append, hlen] using ht
    simp only [observe, dite_eq_right ht, dite_eq_right htw]

/-- Two replays with the same incoming configuration and new leader word
agree in states, positions and factors if the old words agree in every
possible past window of the trailing heads. -/
theorem blockTrace_local {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v w : List (Fin 2)) (hlen : v.length = w.length) (s : Fin q) (p : Fin k → ℕ)
    (u : List (Fin 2))
    (hview : ∀ i t (ht : t < v.length), p i ≤ t → t ≤ p i + u.length →
      v[t] = w[t]'(hlen ▸ ht)) :
    (blockTrace G v s p u).state = (blockTrace G w s p u).state ∧
    (blockTrace G v s p u).pos = (blockTrace G w s p u).pos ∧
    (blockTrace G v s p u).factors = (blockTrace G w s p u).factors := by
  induction u using List.reverseRecOn with
  | nil => simp [blockTrace]
  | append_singleton u a ih =>
    obtain ⟨hstate, hpos, hfac⟩ := ih (by
      intro i t ht hleft hright
      apply hview i t ht hleft
      simp only [List.length_append, List.length_singleton]
      omega)
    have hobservation :
        (fun i => observe (blockTrace G v s p u).consumed a ((blockTrace G v s p u).pos i)) =
        fun i => observe (blockTrace G w s p u).consumed a ((blockTrace G w s p u).pos i) := by
      funext i
      rw [blockTrace_consumed, blockTrace_consumed, ← hpos]
      apply block_observe_eq v w u hlen a
      intro ht
      have hp := blockTrace_window G v s p u i
      apply hview i _ ht hp.1
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hpos] at hobservation
    simp [blockTrace_snoc, traceStep, hstate, hpos, hfac, hobservation]

/-- The word trace over a continuation restarts at the exact reached
state and cursor positions of the old word. -/
theorem wordTrace_append_block {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v w : List (Fin 2)) :
    G.wordTrace (v ++ w) =
      let t := blockTrace G v (G.wordTrace v).state (G.wordTrace v).pos w
      { t with factors := (G.wordTrace v).factors ++ t.factors } := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    have hv := G.wordTrace_consumed v
    cases he : G.wordTrace v with
    | mk consumed state pos factors =>
      rw [he] at hv
      change consumed = v at hv
      subst consumed
      simp [blockTrace]
  | append_singleton w a ih =>
    rw [← List.append_assoc, G.wordTrace_snoc, ih, blockTrace_snoc]
    simp [traceStep, List.append_assoc]

/-- The actual block multiplier is obtained from the replay whose incoming
configuration is the one reached on the old prefix. -/
theorem finiteCapital_append_block {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (N L : ℕ) :
    G.finiteNormalizedCapital (prefixList x (N + L)) =
      G.finiteNormalizedCapital (prefixList x N) *
      (blockTrace G (prefixList x N) (G.run x N).1 (G.run x N).2
        (prefixList (fun i => x (N + i)) L)).factors.prod := by
  rw [prefix_add]
  simp only [AdaptiveMultiheadGambler.finiteNormalizedCapital, AdaptiveMultiheadGambler.finiteFactors]
  rw [wordTrace_append_block]
  change ((G.wordTrace (prefixList x N)).factors ++ _).prod = _
  rw [List.prod_append, (G.wordTrace_prefix x N).1, (G.wordTrace_prefix x N).2]

/-- The possible leader words of a fixed length give mean normalized block
capital one for every fixed replay configuration and old prefix. -/
theorem blockTrace_uniform_sum {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) (n : ℕ) :
    (∑ u : Fin n → Fin 2, (blockTrace G v s p (List.ofFn u)).factors.prod) = (2 : ℝ)^n := by
  let f : List (Fin 2) → Fin 2 → ℝ := fun u => G.factor (blockTrace G v s p u).state
  have hfair (u : List (Fin 2)) : ∑ a, f u a = 2 := by
    simpa only [f, Fintype.card_fin, Nat.cast_ofNat] using G.sum_factor (blockTrace G v s p u).state
  have hreplay (u w : List (Fin 2)) :
      (blockTrace G v s p (u ++ w)).factors.prod =
        (blockTrace G v s p u).factors.prod * causalWordMultiplier f u w := by
    induction w generalizing u with
    | nil => simp [causalWordMultiplier]
    | cons a w ih =>
      have he : u ++ a :: w = (u ++ [a]) ++ w := by simp
      rw [he, ih, blockTrace_snoc, causalWordMultiplier]
      simp only [traceStep, List.prod_append, List.prod_cons, List.prod_nil, mul_one, f]
      ac_rfl
  have hmul := causalWordMultiplier_sum f hfair n []
  have hstart : (blockTrace G v s p []).factors.prod = 1 := rfl
  have heval (w : List (Fin 2)) :
      (blockTrace G v s p w).factors.prod = causalWordMultiplier f [] w := by
    simpa only [List.nil_append, hstart, one_mul] using hreplay [] w
  simpa only [← heval] using hmul

end Agafonov.Algthermo.Heads
