module
public import Agafonov.Algthermo.Pushdown.RationalPaddingRealtime
public import Agafonov.Algthermo.MirrorMacroGambler
@[expose] public section

/-! # Probability transport for periodically padded real-time pushdown gamblers

Corollary 4.4.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov
open scoped BigOperators Classical

noncomputable section

variable (G : PushdownGambler) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)

/-- A total real-time source has entire lifted traces and matching snapshots. -/
theorem liftPad_snapshot_realtime
    (hpq : p ≤ q)
    (hs : ∀ c, G.toPushdown.control.silent c = false)
    (ht : ∀ (w : Word) r, r ≤ w.length →
      ∃ c, G.toPushdown.control.trace w r = some (c,r))
    (x : Tape) (N n : ℕ) (hn : n ≤ N) :
    ∃ c : G.toPushdown.Config,
      G.toPushdown.control.snapshot G.timing (prefixList x (retainedRank p q N))
        (retainedRank p q n) = some c ∧
      (liftPadGambler G p q hp hq).toPushdown.control.snapshot (liftPadGambler G p q hp hq).timing (prefixList (periodicPad p q 0 x) N) n =
        some (padConfig G p q hp hq c (padPhase q hq n)) := by
  have hmono : Monotone (retainedRank p q) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [retainedRank_succ hpq hq]
    exact Nat.le_add_right _ _
  let w := prefixList x (retainedRank p q N)
  have hT : ∀ r ≤ retainedRank p q N, ∃ c, G.toPushdown.control.trace w r = some (c,r) := by
    intro r hr
    apply ht
    simpa [w] using hr
  let c : ℕ → G.toPushdown.Config := fun r =>
    if h : r ≤ retainedRank p q N then Classical.choose (hT r h) else G.start
  have hc : ∀ r ≤ retainedRank p q N, G.toPushdown.control.trace w r = some (c r,r) := by
    intro r hr
    simp only [c,dite_eq_left hr]
    exact Classical.choose_spec (hT r hr)
  have hsrc := hc _ (hmono hn)
  have hdst := liftPad_trace_realtime G p q hp hq hpq hs x N c hc n hn
  exact ⟨c (retainedRank p q n), realtime_snapshot_of_trace _ _ hs _ _ _ hsrc,
    realtime_snapshot_of_trace _ _ (liftPad_noSilent G p q hp hq hs) _ _ _ hdst⟩

theorem liftPad_defined_realtime
    (hpq : p ≤ q)
    (hs : ∀ c, G.toPushdown.control.silent c = false)
    (ht : ∀ (w : Word) r, r ≤ w.length →
      ∃ c, G.toPushdown.control.trace w r = some (c,r))
    (x : Tape) (N : ℕ) :
    (liftPadGambler G p q hp hq).toPushdown.control.Defined (liftPadGambler G p q hp hq).timing (prefixList (periodicPad p q 0 x) N) := by
  intro r hr
  obtain ⟨c,_,hc⟩ := liftPad_snapshot_realtime G p q hp hq hpq hs ht x N r
    (by simpa using hr)
  exact congrArg Option.isSome hc

/-- Extend a product by one position: a filler contributes one, and a
retained position extends the source product by exactly one factor. -/
theorem padding_factor_prod (hq' : 0 < q) (hpq : p ≤ q) (f g : ℕ → ℝ)
    (h : ∀ n, g n = if n % q < p then f (retainedRank p q n) else 1)
    (N : ℕ) :
    (∏ n ∈ Finset.range N, g n) = ∏ j ∈ Finset.range (retainedRank p q N), f j := by
  induction N with
  | zero => simp [retainedRank]
  | succ N ih =>
    rw [Finset.prod_range_succ,ih,h,retainedRank_succ hpq hq']
    by_cases hi : N % q < p
    · rw [ite_eq_left hi,ite_eq_left hi,Finset.prod_range_succ]
    · rw [ite_eq_right hi,ite_eq_right hi,Nat.add_zero,mul_one]

/-- On synthetic padding, a total real-time source and its lifted
machine assign equal masses at corresponding prefixes. -/
theorem liftPad_wordMass_realtime
    (hpq : p ≤ q)
    (hs : ∀ c, G.toPushdown.control.silent c = false)
    (ht : ∀ (w : Word) r, r ≤ w.length →
      ∃ c, G.toPushdown.control.trace w r = some (c,r))
    (x : Tape) (N : ℕ) :
    (liftPadGambler G p q hp hq).wordMass (prefixList (periodicPad p q 0 x) N) =
      G.wordMass (prefixList x (retainedRank p q N)) := by
  let y := periodicPad p q 0 x
  let f : ℕ → ℝ := fun r => ((storageHistoryWager G.toPushdown.control G.timing
    (fun c => G.bet c.state c.top) (prefixList x r)).weight (x r) : ℝ)
  let g : ℕ → ℝ := fun r => ((storageHistoryWager (liftPadGambler G p q hp hq).toPushdown.control (liftPadGambler G p q hp hq).timing
    (fun c => (liftPadGambler G p q hp hq).bet c.state c.top) (prefixList y r)).weight (y r) : ℝ)
  have hdef : ∀ w, G.toPushdown.control.Defined G.timing w := by
    intro w r hr
    obtain ⟨c,hc⟩ := ht w r hr
    exact congrArg Option.isSome (realtime_snapshot_of_trace _ _ hs _ _ _ hc)
  unfold PushdownGambler.wordMass
  rw [storageMass_eq_causal_of_defined _ _ _ _ _ (liftPad_defined_realtime G p q hp hq hpq hs ht x N),
    storageMass_eq_causal_of_defined _ _ _ _ _ (hdef _)]
  simp only [causalWagerMass_prefix]
  change (∏ r : Fin N, g r.val) = ∏ r : Fin (retainedRank p q N), f r.val
  rw [Fin.prod_univ_eq_prod_range g N,Fin.prod_univ_eq_prod_range f (retainedRank p q N)]
  apply padding_factor_prod p q hq hpq f g
  intro n
  obtain ⟨c,hc,hC⟩ := liftPad_snapshot_realtime G p q hp hq hpq hs ht x n n le_rfl
  change G.toPushdown.control.snapshot G.timing (prefixList x (retainedRank p q n))
    (retainedRank p q n) = some c at hc
  change (liftPadGambler G p q hp hq).toPushdown.control.snapshot (liftPadGambler G p q hp hq).timing (prefixList y n) n =
    some (padConfig G p q hp hq c (padPhase q hq n)) at hC
  dsimp [f,g,storageHistoryWager]
  rw [prefix_length y n, prefix_length x (retainedRank p q n),hc,hC]
  change (((liftPadGambler G p q hp hq).bet (paddingStateCode G q (c.state,padPhase q hq n)) c.top).weight (y n) : ℝ) =
    if n % q < p then ((G.bet c.state c.top).weight (x (retainedRank p q n)) : ℝ) else 1
  rw [liftPadGambler_bet]
  by_cases hi : n % q < p
  · simp [padPhase,hi,y,periodicPad]
  · simp [padPhase,hi,y,periodicPad,zeroPaddingWager]

/-- Endpoint mass transport for the explicit real-time mirror source
used to prove the upper bound on mirror dimension. -/
theorem liftPad_mirror_mass (hpq : p ≤ q)
    (k : ℕ) (hk : 0 < k) (phase : Fin k)
    (ε : ℚ) (he : 0 < ε) (hle : ε ≤ 1/2)
    (τ : Timing) (x : Tape) (j : ℕ) :
    (liftPadGambler (mirrorMacroGambler k hk phase ε he hle τ) p q hp hq).wordMass
      (prefixList (periodicPad p q 0 x) (q*j)) =
      (mirrorMacroGambler k hk phase ε he hle τ).wordMass (prefixList x (p*j)) := by
  let M := mirrorMacroGambler k hk phase ε he hle τ
  have ht : ∀ (w : Word) r, r ≤ w.length →
      ∃ c, M.toPushdown.control.trace w r = some (c,r) := by
    intro w r hr
    obtain ⟨c,hc,_⟩ := mirrorMacroGambler_trace k hk phase ε he hle τ w r hr
    exact ⟨c,hc⟩
  rw [liftPad_wordMass_realtime M p q hp hq hpq
    (mirrorMacroGambler_noSilent k hk phase ε he hle τ) ht x (q*j),
    retainedRank_block p q j hq]

end

end Agafonov.Algthermo.Pushdown
