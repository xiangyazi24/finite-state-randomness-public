import Agafonov.MultiheadGambler
import Agafonov.MultiheadFiniteWord
import Agafonov.MultiheadHierarchyExpansion
import Agafonov.MultiheadGales
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Finite guessed-state block betting for Theorem 5.1

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*
(arXiv:2509.22912v2), Theorem 5.1; signed K1973-14
hierarchy decomposition, item 5.

A guess consists of the pre-block betting state and c Boolean
symbols immediately preceding the block. For an external reading
strictly before that window, a separately fixed report is supplied.
A reading within the candidate block uses its already read prefix,
or its just-observed leading symbol when the two heads coincide.
The factor is taken before the new state is computed.

The actual capital ratio is never used: the genuine block factor
is a product, hence is meaningful even after earlier bankruptcy.
-/

namespace Agafonov.MultiheadHierarchyBlockBets

open scoped BigOperators
open Agafonov.MultiheadAffineFiber
open Agafonov.MultiheadHierarchyExpansion
open Agafonov.MultiheadSequenceMap

variable {T Q : Type*} {k : ℕ} [Fintype T] [Fintype Q]

/-- The finite set of possible betting states and c pre-block bits. -/
abbrev Guess (Q : Type*) (c : ℕ) := Q × (Fin c → Bool)

/-- A guess set has cardinality |Q| times 2 to the window length. -/
theorem guess_card (Q : Type*) [Fintype Q] (c : ℕ) :
    Fintype.card (Guess Q c) = Fintype.card Q * 2 ^ c := by
  simp [Guess]

/-- Report at a particular positional index. Reading before b-c is
external, reading in [b-c,b) uses the guessed past, and reading
in [b,b+t] uses the earlier candidate prefix or the current symbol. -/
def observation (b c : ℕ)
    (external : ℕ → Fin k → Bool) (past : Fin c → Bool)
    (seen : List Bool) (time position : ℕ) (i : Fin k) (a : Bool) : Bool :=
  if _h : position < b - c then external time i
  else if _h : position < b then
    if hj : position - (b - c) < c then
      past ⟨position - (b - c), hj⟩
    else false
  else if hj : position - b < seen.length then
    seen.get ⟨position - b, hj⟩
  else a

/-- The complete trailing observation at the current leading time. -/
def reports (G : MultiheadGambler Bool T Q k)
    (b c : ℕ) (external : ℕ → Fin k → Bool)
    (past : Fin c → Bool) (seen : List Bool) (a : Bool) :
    Fin k → Bool :=
  fun i => observation b c external past seen
    (b + seen.length) (G.position (b + seen.length) i) i a

/-- A multiplicative unit-capital block process, recursively reading
each candidate letter from left to right. -/
noncomputable def runCapital (G : MultiheadGambler Bool T Q k)
    (b c : ℕ) (external : ℕ → Fin k → Bool)
    (past : Fin c → Bool) (seen : List Bool) (state : Q) :
    List Bool → ℝ
  | [] => 1
  | a :: tail =>
      G.factor state a *
        runCapital G b c external past (seen ++ [a])
          (G.nextBet state (reports G b c external past seen a) a) tail

/-- Unit initial capital from a guess for a finite Boolean word. -/
noncomputable def terminal (G : MultiheadGambler Bool T Q k)
    (b c : ℕ) (external : ℕ → Fin k → Bool)
    (g : Guess Q c) {L : ℕ} (w : Fin L → Bool) : ℝ :=
  runCapital G b c external g.2 [] g.1 (List.ofFn w)

/-- Nonnegative unit capital, including zero wagers. -/
private theorem runCapital_nonneg
    (G : MultiheadGambler Bool T Q k) (b c : ℕ)
    (external : ℕ → Fin k → Bool) (past : Fin c → Bool) :
    ∀ (seen : List Bool) (state : Q) (w : List Bool),
      0 ≤ runCapital G b c external past seen state w := by
  intro seen state w
  induction w generalizing seen state with
  | nil => simp [runCapital]
  | cons a tail ih =>
      rw [runCapital]
      exact mul_nonneg (G.factor_nonneg state a) (ih _ _)

/-- The terminal capital is nonnegative for every guess and word. -/
theorem terminal_nonneg (G : MultiheadGambler Bool T Q k)
    (b c : ℕ) (external : ℕ → Fin k → Bool)
    (g : Guess Q c) {L : ℕ} (w : Fin L → Bool) :
    0 ≤ terminal G b c external g w :=
  runCapital_nonneg G b c external g.2 [] g.1 (List.ofFn w)

/-- Summing over all future words preserves a factor of two
per symbol, regardless of the candidate-dependent betting state. -/
private theorem runCapital_sum
    (G : MultiheadGambler Bool T Q k) (b c : ℕ)
    (external : ℕ → Fin k → Bool) (past : Fin c → Bool) :
    ∀ L : ℕ, ∀ (seen : List Bool) (state : Q),
      (∑ w : Fin L → Bool,
        runCapital G b c external past seen state (List.ofFn w)) =
        (2 : ℝ) ^ L := by
  intro L
  induction L with
  | zero =>
      intro seen state
      simp [runCapital]
  | succ L ih =>
      intro seen state
      have hsplit :
          (∑ w : Fin (L + 1) → Bool,
            runCapital G b c external past seen state (List.ofFn w)) =
          ∑ a : Bool, ∑ w : Fin L → Bool,
            runCapital G b c external past seen state
              (a :: List.ofFn w) := by
        rw [← (Fin.consEquiv (fun _ : Fin (L + 1) => Bool)).sum_comp]
        simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk,
          List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      rw [hsplit]
      calc
        (∑ a : Bool, ∑ w : Fin L → Bool,
          runCapital G b c external past seen state
            (a :: List.ofFn w)) =
          ∑ a : Bool, (G.factor state a * (2 : ℝ) ^ L) := by
            apply Finset.sum_congr rfl
            intro a _
            simp only [runCapital, ← Finset.mul_sum]
            rw [ih (seen ++ [a])
              (G.nextBet state (reports G b c external past seen a) a)]
        _ = (2 : ℝ) ^ (L + 1) := by
          rw [← Finset.sum_mul]
          have hf : (∑ a : Bool, G.factor state a) = (2 : ℝ) := by
            simpa using G.factor_fair state
          rw [hf, pow_succ]
          ring

/-- Exact fair sum over all 2^L candidate block words. -/
theorem terminal_fair (G : MultiheadGambler Bool T Q k)
    (b c : ℕ) (external : ℕ → Fin k → Bool)
    (g : Guess Q c) (L : ℕ) :
    (∑ w : Fin L → Bool, terminal G b c external g w) =
      (2 : ℝ) ^ L :=
  runCapital_sum G b c external g.2 L [] g.1

/-- The literal product of committed pre-read factors on [b,b+L). -/
noncomputable def streamFactor (G : MultiheadGambler Bool T Q k)
    (x : ℕ → Bool) (b : ℕ) : ℕ → ℝ
  | 0 => 1
  | L + 1 =>
      streamFactor G x b L * G.factor (G.betState x (b + L)) (x (b + L))


/-- The recursive factor is exactly a finite product of the committed
pre-read factors; no capital quotient is involved. -/
theorem streamFactor_product
    (G : MultiheadGambler Bool T Q k) (x : ℕ → Bool)
    (b L : ℕ) :
    streamFactor G x b L =
      (List.ofFn (fun i : Fin L =>
        G.factor (G.betState x (b + i.val)) (x (b + i.val)))).prod := by
  induction L with
  | zero => rfl
  | succ L ih =>
      change streamFactor G x b L *
        G.factor (G.betState x (b + L)) (x (b + L)) = _
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]

/-- Expanding the leading factor first is equivalent to the
recursion that appends the last factor. -/
private theorem streamFactor_shift
    (G : MultiheadGambler Bool T Q k) (x : ℕ → Bool)
    (b L : ℕ) :
    streamFactor G x b (L + 1) =
      G.factor (G.betState x b) (x b) *
        streamFactor G x (b + 1) L := by
  induction L with
  | zero =>
      simp [streamFactor]
  | succ L ih =>
      change streamFactor G x b (L + 1) *
          G.factor (G.betState x (b + (L + 1))) (x (b + (L + 1))) =
        G.factor (G.betState x b) (x b) *
          (streamFactor G x (b + 1) L *
            G.factor (G.betState x ((b + 1) + L))
              (x ((b + 1) + L)))
      rw [ih]
      have hindex : b + (L + 1) = (b + 1) + L := by omega
      rw [hindex]
      ring

/-- The product identity with the committed normalized capital
uses multiplication even when the earlier capital is zero. -/
theorem normalizedCapital_block (G : MultiheadGambler Bool T Q k)
    (x : ℕ → Bool) (b L : ℕ) :
    G.normalizedCapital x (b + L) =
      G.normalizedCapital x b * streamFactor G x b L := by
  induction L with
  | zero => simp [streamFactor]
  | succ L ih =>
      change G.normalizedCapital x ((b + L) + 1) =
        G.normalizedCapital x b * streamFactor G x b (L + 1)
      change G.normalizedCapital x (b + L) *
          G.factor (G.betState x (b + L)) (x (b + L)) =
        G.normalizedCapital x b * (streamFactor G x b L *
          G.factor (G.betState x (b + L)) (x (b + L)))
      rw [ih]
      ring

/-- The committed finite-word capital has the same product factor,
with no division by its possibly zero initial capital. -/
theorem finiteCapital_block (G : MultiheadGambler Bool T Q k)
    (x : ℕ → Bool) (b L : ℕ) :
    G.finiteCapital G.initialCapital (prefixList x (b + L)) =
      G.finiteCapital G.initialCapital (prefixList x b) *
        streamFactor G x b L := by
  rw [G.finiteCapital_prefix, G.finiteCapital_prefix]
  change G.initialCapital * G.normalizedCapital x (b + L) =
    (G.initialCapital * G.normalizedCapital x b) *
      streamFactor G x b L
  rw [normalizedCapital_block]
  ring

/-- The actual guessed state and the preceding c symbols. -/
def actualGuess (G : MultiheadGambler Bool T Q k)
    (x : ℕ → Bool) (b c : ℕ) : Guess Q c :=
  (G.betState x b, fun i => x (b - c + i.val))

/-- A candidate prefix and its observations agree with the stream. -/
private theorem reports_correct
    (G : MultiheadGambler Bool T Q k)
    (b c limit : ℕ) (external : ℕ → Fin k → Bool)
    (past : Fin c → Bool) (x : ℕ → Bool)
    (hbc : c ≤ b)
    (hpast : ∀ i, past i = x (b - c + i.val))
    (hext : ∀ t i, b ≤ t → t < b + limit →
      G.position t i < b - c →
        external t i = x (G.position t i))
    (r : ℕ) (hr : r < limit)
    (seen : List Bool)
    (hseen : seen = prefixList (fun j => x (b + j)) r)
    (i : Fin k) :
    reports G b c external past seen (x (b + r)) i =
      x (G.position (b + r) i) := by
  have hlen : seen.length = r := by
    rw [hseen]
    exact prefix_length _ _
  let pos := G.position (b + r) i
  have hpos : pos ≤ b + r := G.position_le _ _
  have htime : b + r < b + limit := by omega
  change observation b c external past seen
    (b + seen.length) (G.position (b + seen.length) i)
      i (x (b + r)) = x pos
  rw [hlen]
  change observation b c external past seen (b + r) pos
    i (x (b + r)) = x pos
  by_cases hlo : pos < b - c
  · simpa only [observation, dif_pos hlo] using
      hext (b + r) i (by omega) htime hlo
  · by_cases hbefore : pos < b
    · have hidx : pos - (b - c) < c := by omega
      simp only [observation, dif_neg hlo,
        dif_pos hbefore, dif_pos hidx]
      calc
        past ⟨pos - (b - c), hidx⟩ =
            x (b - c + (pos - (b - c))) := hpast _
        _ = x pos := by
          congr 1
          omega
    · by_cases hprev : pos - b < r
      · have hprev' : pos - b < seen.length := by
          simpa only [hlen] using hprev
        simp only [observation, dif_neg hlo,
          dif_neg hbefore, dif_pos hprev']
        have hget : seen.get ⟨pos - b, hprev'⟩ = x pos := by
          subst hseen
          simp only [prefixList, List.get_ofFn, Fin.cast_mk]
          congr 1
          omega
        exact hget
      · have hnow : pos = b + r := by omega
        have hprev' : ¬ pos - b < seen.length := by
          simpa only [hlen] using hprev
        simp only [observation, dif_neg hlo,
          dif_neg hbefore, dif_neg hprev']
        rw [hnow]

/-- Correctness on the genuine stream at every intermediate prefix. -/
private theorem runCapital_stream
    (G : MultiheadGambler Bool T Q k)
    (b c limit : ℕ) (external : ℕ → Fin k → Bool)
    (past : Fin c → Bool) (x : ℕ → Bool)
    (hbc : c ≤ b)
    (hpast : ∀ i, past i = x (b - c + i.val))
    (hext : ∀ t i, b ≤ t → t < b + limit →
      G.position t i < b - c →
        external t i = x (G.position t i)) :
    ∀ L r : ℕ, r + L ≤ limit →
      ∀ (seen : List Bool),
      seen = prefixList (fun j => x (b + j)) r →
      ∀ (state : Q), state = G.betState x (b + r) →
      runCapital G b c external past seen state
        (prefixList (fun j => x (b + r + j)) L) =
          streamFactor G x (b + r) L := by
  intro L
  induction L with
  | zero =>
      intro r _ seen _ state _
      simp [runCapital, streamFactor, prefixList]
  | succ L ih =>
      intro r hrL seen hseen state hstate
      have hword :
          prefixList (fun j => x (b + r + j)) (L + 1) =
            x (b + r) ::
              prefixList (fun j => x (b + (r + 1) + j)) L := by
        simp only [prefixList, List.ofFn_succ,
          Fin.val_zero, Fin.val_succ, Nat.add_zero]
        apply congrArg (List.cons (x (b + r)))
        apply congrArg List.ofFn
        funext j
        congr 1
        omega
      have hobs :
          reports G b c external past seen (x (b + r)) =
            (fun i => x (G.position (b + r) i)) := by
        funext i
        exact reports_correct G b c limit external past x hbc hpast
          hext r (by omega) seen hseen i
      have hnext :
          G.nextBet state (reports G b c external past seen (x (b + r)))
            (x (b + r)) = G.betState x (b + (r + 1)) := by
        rw [hstate, hobs]
        have ht : b + (r + 1) = (b + r) + 1 := by omega
        rw [ht]
        rfl
      have hprefix :
          seen ++ [x (b + r)] =
            prefixList (fun j => x (b + j)) (r + 1) := by
        rw [hseen, prefix_add]
        simp [prefixList]
      have htail := ih (r + 1) (by omega)
        (seen ++ [x (b + r)]) hprefix
        (G.nextBet state
          (reports G b c external past seen (x (b + r))) (x (b + r)))
        hnext
      calc
        runCapital G b c external past seen state
            (prefixList (fun j => x (b + r + j)) (L + 1)) =
          G.factor state (x (b + r)) *
            runCapital G b c external past
              (seen ++ [x (b + r)])
              (G.nextBet state
                (reports G b c external past seen (x (b + r)))
                (x (b + r)))
              (prefixList (fun j => x (b + (r + 1) + j)) L) := by
                rw [hword]
                rfl
        _ = G.factor (G.betState x (b + r)) (x (b + r)) *
              streamFactor G x (b + (r + 1)) L := by
            rw [htail, hstate]
        _ = streamFactor G x (b + r) (L + 1) := by
            rw [streamFactor_shift]
            have ht : b + (r + 1) = (b + r) + 1 := by omega
            rw [ht]

/-- Every candidate word and guess agreeing with a genuine stream
produce its exact block factor. No positive-capital premise is needed. -/
theorem terminal_matches_guess (G : MultiheadGambler Bool T Q k)
    (x : ℕ → Bool) (b c L : ℕ)
    (hbc : c ≤ b)
    (external : ℕ → Fin k → Bool)
    (hext : ∀ t i, b ≤ t → t < b + L →
      G.position t i < b - c →
        external t i = x (G.position t i))
    (g : Guess Q c) (w : Fin L → Bool)
    (hstate : g.1 = G.betState x b)
    (hpast : ∀ i, g.2 i = x (b - c + i.val))
    (hword : ∀ i, w i = x (b + i.val)) :
    terminal G b c external g w =
      streamFactor G x b L := by
  have hw : w = fun i : Fin L => x (b + i.val) := by
    funext i
    exact hword i
  rw [hw]
  change runCapital G b c external g.2 [] g.1
    (List.ofFn (fun i : Fin L => x (b + i.val))) =
      streamFactor G x b L
  exact runCapital_stream G b c L external g.2 x hbc hpast
    hext L 0 (by omega) [] (by simp [prefixList]) g.1 hstate

/-- The matching guess reproduces the genuine multiplicative factor. -/
theorem terminal_matches (G : MultiheadGambler Bool T Q k)
    (x : ℕ → Bool) (b c L : ℕ)
    (hbc : c ≤ b)
    (external : ℕ → Fin k → Bool)
    (hext : ∀ t i, b ≤ t → t < b + L →
      G.position t i < b - c →
        external t i = x (G.position t i)) :
    terminal G b c external (actualGuess G x b c)
      (fun i : Fin L => x (b + i.val)) =
      streamFactor G x b L := by
  change runCapital G b c external (fun i => x (b - c + i.val))
      [] (G.betState x b)
      (List.ofFn (fun i : Fin L => x (b + i.val))) =
    streamFactor G x b L
  exact runCapital_stream G b c L external
    (fun i => x (b - c + i.val)) x hbc (fun _ => rfl)
      hext L 0 (by omega) [] (by simp [prefixList])
      (G.betState x b) rfl

/-- Some finite guess matches the genuine factor after any past. -/
theorem terminal_exists (G : MultiheadGambler Bool T Q k)
    (x : ℕ → Bool) (b c L : ℕ) (hbc : c ≤ b)
    (external : ℕ → Fin k → Bool)
    (hext : ∀ t i, b ≤ t → t < b + L →
      G.position t i < b - c →
        external t i = x (G.position t i)) :
    ∃ g : Guess Q c,
      streamFactor G x b L =
        terminal G b c external g
          (fun i : Fin L => x (b + i.val)) :=
  ⟨actualGuess G x b c,
    (terminal_matches G x b c L hbc external hext).symm⟩

/-- Weighted capital on a triangular fiber is uniformly bounded. -/
theorem conditional_weighted_capital {h : ℕ}
    (C : BlockData h) (G : MultiheadGambler Bool T Q (h - 1))
    (c : ℕ) {U : Type*} (revealed : U → ℕ → Bool)
    (external : U → ℕ → Fin (h - 1) → Bool)
    (g : Guess Q c) (u : U) :
    (∑ bits : Fin C.rank → Bool,
      terminal G C.b c (external u) g
        (C.blockOutput (revealed u) bits)) ≤
      (2 : ℝ) ^ C.length := by
  exact C.block_conditional_weighted_sum_le revealed
    (fun v w => terminal G C.b c (external v) g w)
    (fun v w => terminal_nonneg G C.b c (external v) g w)
    (fun v => terminal_fair G C.b c (external v) g C.length)
    u

/-- Hidden assignments whose genuine block factor is large. -/
noncomputable def highActual {h : ℕ}
    (C : BlockData h) (G : MultiheadGambler Bool T Q (h - 1))
    (u : ℕ → Bool) (threshold : ℝ) : Finset (Fin C.rank → Bool) := by
  classical
  exact Finset.univ.filter (fun bits =>
    threshold <
      streamFactor G
        (F C.primes.schedule C.selected (C.source u bits))
        C.b C.length)

/-- A uniform conditional tail bound with a finite guess cost.
The same fixed external reports must equal the corresponding
outside-window observations for every hidden assignment. -/
theorem highActual_fraction_le {h : ℕ}
    (C : BlockData h) (G : MultiheadGambler Bool T Q (h - 1))
    (c : ℕ) (hbc : c ≤ C.b) (u : ℕ → Bool)
    (external : ℕ → Fin (h - 1) → Bool)
    (hexternal : ∀ bits : Fin C.rank → Bool,
      ∀ t i, C.b ≤ t → t ≤ C.n →
        G.position t i < C.b - c →
          external t i =
            F C.primes.schedule C.selected (C.source u bits)
              (G.position t i))
    (threshold : ℝ) (ht : 0 < threshold) :
    ((highActual C G u threshold).card : ℝ) /
        (2 : ℝ) ^ C.rank ≤
      (Fintype.card (Guess Q c) : ℝ) *
        (2 : ℝ) ^ (C.length - C.rank) / threshold := by
  let weight : Guess Q c → (Fin C.length → Bool) → ℝ :=
    fun g w => terminal G C.b c external g w
  have hnonneg : ∀ g w, 0 ≤ weight g w :=
    fun g w => terminal_nonneg G C.b c external g w
  have hfair : ∀ g, (∑ w : Fin C.length → Bool, weight g w) =
      (2 : ℝ) ^ C.length :=
    fun g => terminal_fair G C.b c external g C.length
  have hend : C.b + C.length = C.n + 1 := by
    have := C.b_le_n
    dsimp [BlockData.length]
    omega
  have hsubset :
      highActual C G u threshold ⊆
        unionTailSet (C.triangular u) weight threshold := by
    intro bits hbits
    have hlarge : threshold <
        streamFactor G
          (F C.primes.schedule C.selected (C.source u bits))
          C.b C.length :=
      (Finset.mem_filter.mp hbits).2
    let x : ℕ → Bool :=
      F C.primes.schedule C.selected (C.source u bits)
    have hreps :
        ∀ t i, C.b ≤ t → t < C.b + C.length →
          G.position t i < C.b - c →
            external t i = x (G.position t i) := by
      intro t i hbt htl hpos
      apply hexternal bits t i hbt
      · omega
      · exact hpos
    obtain ⟨g, hg⟩ :=
      terminal_exists G x C.b c C.length hbc external hreps
    have hword :
        (fun i : Fin C.length => x (C.b + i.val)) =
          C.blockOutput u bits := by
      funext i
      rfl
    have hexists : ∃ g : Guess Q c,
        threshold < weight g (C.blockOutput u bits) := by
      refine ⟨g, ?_⟩
      change threshold < terminal G C.b c external g
        (C.blockOutput u bits)
      rw [← hword]
      exact lt_of_lt_of_eq hlarge hg
    change bits ∈
      (Finset.univ : Finset (Fin C.rank → Bool)).filter
        (fun v => ∃ g : Guess Q c,
          threshold < weight g (C.blockOutput u v))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexists⟩
  have hcard :
      ((highActual C G u threshold).card : ℝ) ≤
        ((unionTailSet (C.triangular u) weight threshold).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  calc
    ((highActual C G u threshold).card : ℝ) /
        (2 : ℝ) ^ C.rank ≤
      ((unionTailSet (C.triangular u) weight threshold).card : ℝ) /
        (2 : ℝ) ^ C.rank :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ ≤ (Fintype.card (Guess Q c) : ℝ) *
        (2 : ℝ) ^ (C.length - C.rank) / threshold :=
      union_tail_fraction_le (C.triangular u)
        weight hnonneg hfair C.rank_le_length threshold ht

end Agafonov.MultiheadHierarchyBlockBets

#print axioms Agafonov.MultiheadHierarchyBlockBets.guess_card
#print axioms Agafonov.MultiheadHierarchyBlockBets.terminal_nonneg
#print axioms Agafonov.MultiheadHierarchyBlockBets.terminal_fair
#print axioms Agafonov.MultiheadHierarchyBlockBets.streamFactor_product
#print axioms Agafonov.MultiheadHierarchyBlockBets.normalizedCapital_block
#print axioms Agafonov.MultiheadHierarchyBlockBets.finiteCapital_block
#print axioms Agafonov.MultiheadHierarchyBlockBets.terminal_matches_guess
#print axioms Agafonov.MultiheadHierarchyBlockBets.terminal_matches
#print axioms Agafonov.MultiheadHierarchyBlockBets.terminal_exists
#print axioms Agafonov.MultiheadHierarchyBlockBets.conditional_weighted_capital
#print axioms Agafonov.MultiheadHierarchyBlockBets.highActual_fraction_le
