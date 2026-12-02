import Agafonov.Algthermo.LanguageSelection
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# Bounded observation windows

A bounded observation word is a finite register, even when the
virtual betting-state space is infinite. The potential of the
register defines a fair wager; the register is reset after exactly
one complete window. A final incomplete window obeys the same
capital domination estimate as a complete window.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

noncomputable section

/-- Histories strictly shorter than the chosen window length. -/
def ObservationWindow (b k m : ℕ) :=
  {w : List (View b k) // w.length < m}

noncomputable instance observationWindowFintype (b k m : ℕ) :
    Fintype (ObservationWindow b k m) := by
  classical
  let f : (Σ n : Fin m, Fin n.val → View b k) →
      ObservationWindow b k m :=
    fun z => ⟨List.ofFn z.2, by
      rw [List.length_ofFn]
      exact z.1.isLt⟩
  have hsurj : Function.Surjective f := by
    intro w
    refine ⟨⟨⟨w.val.length, w.property⟩, w.val.get⟩, ?_⟩
    apply Subtype.ext
    exact List.ofFn_get w.val
  letI : Finite (ObservationWindow b k m) := Finite.of_surjective f hsurj
  exact Fintype.ofFinite _

/-- The empty register is available at every positive window length. -/
def emptyObservationWindow {b k m : ℕ} (hm : 0 < m) :
    ObservationWindow b k m :=
  ⟨[], hm⟩

/-- Append a complete observation after the current wager. Reset
only when the appended word reaches the window length. -/
def advanceObservationWindow {b k m : ℕ} (hm : 0 < m)
    (w : ObservationWindow b k m) (v : View b k) :
    ObservationWindow b k m :=
  if h : (w.val ++ [v]).length < m then ⟨w.val ++ [v], h⟩
  else emptyObservationWindow hm

private theorem advanceObservationWindow_append {b k m : ℕ} (hm : 0 < m)
    (z : ObservationWindow b k m) (v : View b k)
    (hz : (z.val ++ [v]).length < m) :
    (advanceObservationWindow hm z v).val = z.val ++ [v] := by
  have he : advanceObservationWindow hm z v =
      (⟨z.val ++ [v], hz⟩ : ObservationWindow b k m) := by
    change (if h : (z.val ++ [v]).length < m then
        (⟨z.val ++ [v], h⟩ : ObservationWindow b k m)
      else emptyObservationWindow hm) = ⟨z.val ++ [v], hz⟩
    exact dif_pos hz
  exact congrArg (fun t : ObservationWindow b k m => t.val) he

private theorem advanceObservationWindow_reset {b k m : ℕ} (hm : 0 < m)
    (z : ObservationWindow b k m) (v : View b k)
    (hz : ¬ (z.val ++ [v]).length < m) :
    advanceObservationWindow hm z v = emptyObservationWindow hm := by
  change (if h : (z.val ++ [v]).length < m then
      (⟨z.val ++ [v], h⟩ : ObservationWindow b k m)
    else emptyObservationWindow hm) = emptyObservationWindow hm
  exact dif_neg hz

/-- Before the end of a window its register stores precisely all
the observations that have been read in that window. -/
theorem observationWindow_run_short {b k m : ℕ} (hm : 0 < m)
    (w : List (View b k)) (hw : w.length < m) :
    (w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm)).val = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w v ih =>
      have hlen : w.length < m := by
        rw [List.length_append, List.length_singleton] at hw
        omega
      have hprev := ih hlen
      rw [List.foldl_append]
      change (advanceObservationWindow hm
        (w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm)) v).val =
        w ++ [v]
      have hnext :
          (((w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm)).val)
            ++ [v]).length < m := by
        rw [hprev]
        exact hw
      exact (advanceObservationWindow_append hm
        (w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm)) v hnext).trans
        (congrArg (fun u : List (View b k) => u ++ [v]) hprev)

/-- At the end of a complete window the register is empty again. -/
theorem observationWindow_run_full {b k m : ℕ} (hm : 0 < m)
    (w : List (View b k)) (hw : w.length = m) :
    w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm) =
      emptyObservationWindow hm := by
  induction w using List.reverseRecOn with
  | nil =>
      have hz : 0 = m := hw
      omega
  | append_singleton w v _ih =>
      have hlen : w.length < m := by
        rw [List.length_append, List.length_singleton] at hw
        omega
      have hprev := observationWindow_run_short hm w hlen
      rw [List.foldl_append]
      change advanceObservationWindow hm
        (w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm)) v =
        emptyObservationWindow hm
      have hnext :
          ¬ (((w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm)).val)
            ++ [v]).length < m := by
        rw [hprev, hw]
        exact lt_irrefl _
      exact advanceObservationWindow_reset hm
        (w.foldl (advanceObservationWindow hm) (emptyObservationWindow hm)) v hnext

namespace ObservationBets

variable {b k : ℕ} {Q : Type}

/-- Splitting a virtual observation history factors its capital at
the virtual state attained at the split. -/
theorem virtualCapital_append (R : ObservationBets b k Q)
    (q : Q) (u v : List (View b k)) :
    R.virtualCapital q (u ++ v) =
      R.virtualCapital q u * R.virtualCapital (u.foldl R.next q) v := by
  induction u generalizing q with
  | nil =>
      change R.virtualCapital q v = 1 * R.virtualCapital q v
      exact (one_mul _).symm
  | cons a u ih =>
      change R.multiplier q a.2 * R.virtualCapital (R.next q a) (u ++ v) =
        (R.multiplier q a.2 * R.virtualCapital (R.next q a) u) *
          R.virtualCapital (u.foldl R.next (R.next q a)) v
      rw [ih, mul_assoc]

/-- A finite-window observation bettor whose next state is a bounded
observation history. The multiplier depends on the pre-read register
and the leader letter, not on the current trailing observations. -/
def windowBets (R : ObservationBets b k Q) (hb : 0 < b)
    (B : Finset Q) (m : ℕ) (hm : 0 < m) :
    ObservationBets b k (ObservationWindow b k m) where
  start := emptyObservationWindow hm
  next := advanceObservationWindow hm
  multiplier w a := (b : ℚ) * R.windowWager B m w.val a
  positive w a := mul_pos (Nat.cast_pos.mpr hb)
    (R.windowWager_pos hb B m w.val a)
  fair w := by
    rw [← Finset.mul_sum, R.windowWager_sum hb B m w.val, mul_one]

/-- Multiplying the old potential by its fair factor gives the
potential on the actual extended word. -/
theorem windowPotential_mul_factor (R : ObservationBets b k Q)
    (hb : 0 < b) (B : Finset Q) (m : ℕ)
    (w : List (View b k)) (v : View b k) :
    R.windowPotential B m w * ((b : ℚ) * R.windowWager B m w v.2) =
      R.windowPotential B m (w ++ [v]) := by
  have hden : (b : ℚ) * R.windowPotential B m w ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hb)
      (zero_lt_one.trans_le (R.one_le_windowPotential B m w))).ne'
  unfold windowWager
  calc
    _ = ((b : ℚ) * R.windowPotential B m w) *
        (R.windowPotential B m (w ++ [(fun _ => v.2, v.2)]) /
          ((b : ℚ) * R.windowPotential B m w)) := by ring
    _ = R.windowPotential B m (w ++ [(fun _ => v.2, v.2)]) := by
      rw [mul_comm, div_mul_cancel₀ _ hden]
    _ = R.windowPotential B m (w ++ [v]) := by
      rcases v with ⟨obs, a⟩
      exact R.windowPotential_last B m w (fun _ => a) obs a

/-- The normalized window capital is the potential divided by the
initial potential, in multiplication form. The formula includes
the last wager before the register resets. -/
theorem windowBets_capital_mul (R : ObservationBets b k Q)
    (hb : 0 < b) (B : Finset Q) (m : ℕ) (hm : 0 < m)
    (w : List (View b k)) (hw : w.length ≤ m) :
    (R.windowBets hb B m hm).virtualCapital
        (R.windowBets hb B m hm).start w * R.windowPotential B m [] =
      R.windowPotential B m w := by
  let S := R.windowBets hb B m hm
  change S.virtualCapital S.start w * R.windowPotential B m [] =
    R.windowPotential B m w
  induction w using List.reverseRecOn with
  | nil =>
      change 1 * R.windowPotential B m [] = R.windowPotential B m []
      exact one_mul _
  | append_singleton w v ih =>
      have hlen : w.length < m := by
        rw [List.length_append, List.length_singleton] at hw
        omega
      have hstate : (w.foldl S.next S.start).val = w :=
        observationWindow_run_short hm w hlen
      have hfactor : S.multiplier (w.foldl S.next S.start) v.2 =
          (b : ℚ) * R.windowWager B m w v.2 := by
        change (b : ℚ) * R.windowWager B m (w.foldl S.next S.start).val v.2 = _
        rw [hstate]
      calc
        S.virtualCapital S.start (w ++ [v]) * R.windowPotential B m [] =
            (S.virtualCapital S.start w * R.windowPotential B m []) *
              ((b : ℚ) * R.windowWager B m w v.2) := by
          rw [S.virtualCapital_snoc, hfactor]
          ring
        _ = R.windowPotential B m w *
              ((b : ℚ) * R.windowWager B m w v.2) := by
          rw [ih hlen.le]
        _ = R.windowPotential B m (w ++ [v]) :=
          R.windowPotential_mul_factor hb B m w v

/-- Every actual virtual capital increment in a complete or
incomplete window is bounded by the finite-window capital times
the initial number of accounts. -/
theorem windowBets_dominates_short (R : ObservationBets b k Q)
    (hb : 0 < b) (B : Finset Q)
    (hout : ∀ q ∉ B, ∀ a, R.multiplier q a = 1)
    (m : ℕ) (hm : 0 < m) (w : List (View b k)) (hw : w.length ≤ m)
    (q : Q) :
    R.virtualCapital q w ≤ R.windowPotential B m [] *
      (R.windowBets hb B m hm).virtualCapital (R.windowBets hb B m hm).start w := by
  calc
    R.virtualCapital q w ≤ R.windowPotential B m w :=
      R.virtualCapital_le_windowPotential B hout m w hw q
    _ = _ := by
      rw [mul_comm, R.windowBets_capital_mul hb B m hm w hw]

/-- On an arbitrary finite observation history, complete windows
and the last possibly incomplete window incur at most one initial
potential per window. The number of complete windows is bounded
by the length budget. No assumption of finitely many rejecting
states or bounded gaps is used. -/
theorem windowBets_dominates (R : ObservationBets b k Q)
    (hb : 0 < b) (B : Finset Q)
    (hout : ∀ q ∉ B, ∀ a, R.multiplier q a = 1)
    (m : ℕ) (hm : 0 < m) (w : List (View b k)) (q : Q) :
    ∃ j : ℕ, j * m ≤ w.length ∧
      R.virtualCapital q w ≤
        (R.windowPotential B m []) ^ (j + 1) *
        (R.windowBets hb B m hm).virtualCapital (R.windowBets hb B m hm).start w := by
  let S := R.windowBets hb B m hm
  let A := R.windowPotential B m []
  have hA : 0 ≤ A := zero_le_one.trans (R.one_le_windowPotential B m [])
  have aux : ∀ n : ℕ, ∀ (w : List (View b k)) (q : Q), w.length = n →
      ∃ j : ℕ, j * m ≤ n ∧
        R.virtualCapital q w ≤ A ^ (j + 1) * S.virtualCapital S.start w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro w q hn
        by_cases hshort : w.length < m
        · refine ⟨0, by simp, ?_⟩
          rw [zero_add, pow_one]
          exact R.windowBets_dominates_short hb B hout m hm w hshort.le q
        · let u := w.take m
          let v := w.drop m
          have huv : u ++ v = w := List.take_append_drop m w
          have hu : u.length = m := by
            change (w.take m).length = m
            rw [List.length_take, min_eq_left (le_of_not_gt hshort)]
          have hlength : m + v.length = n := by
            have E := congrArg List.length huv
            rw [List.length_append, hu, hn] at E
            exact E
          have hv : v.length < n := by omega
          obtain ⟨j, hj, hback⟩ :=
            ih v.length hv v (u.foldl R.next q) rfl
          have hfront : R.virtualCapital q u ≤ A * S.virtualCapital S.start u :=
            R.windowBets_dominates_short hb B hout m hm u hu.le q
          have hreset : u.foldl S.next S.start = S.start :=
            observationWindow_run_full hm u hu
          have hSappend : S.virtualCapital S.start w =
              S.virtualCapital S.start u * S.virtualCapital S.start v := by
            calc
              _ = S.virtualCapital S.start (u ++ v) := congrArg (S.virtualCapital S.start) huv.symm
              _ = _ := by rw [S.virtualCapital_append, hreset]
          refine ⟨j + 1, ?_, ?_⟩
          · rw [Nat.succ_mul]
            omega
          · calc
              R.virtualCapital q w =
                  R.virtualCapital q u * R.virtualCapital (u.foldl R.next q) v := by
                calc
                  _ = R.virtualCapital q (u ++ v) := congrArg (R.virtualCapital q) huv.symm
                  _ = _ := R.virtualCapital_append q u v
              _ ≤ (A * S.virtualCapital S.start u) *
                  (A ^ (j + 1) * S.virtualCapital S.start v) :=
                mul_le_mul hfront hback (R.virtualCapital_pos _ _).le
                  (mul_nonneg hA (S.virtualCapital_pos _ _).le)
              _ = A ^ (j + 1 + 1) *
                    (S.virtualCapital S.start u * S.virtualCapital S.start v) := by
                rw [pow_succ A (j + 1)]
                ring
              _ = A ^ (j + 1 + 1) * S.virtualCapital S.start w := by
                rw [hSappend]
  exact aux w.length w q rfl

end ObservationBets

/-- The finite-window bettor is implemented on the original adaptive
driver, adding only a finite computation register. All movement bits
are copied from the driver, including on histories not reached by the
designated tape. -/
def observationWindowDriver {b q k : ℕ} {Q : Type}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (R : ObservationBets b k Q) (B : Finset Q) (m : ℕ) (hm : 0 < m) :
    AdaptiveMultiheadGambler (Fin b) (Fin q × ObservationWindow b k m) k := by
  have hb : 0 < b := by
    have H := G.alphabet_card
    rw [Fintype.card_fin] at H
    omega
  exact
    { alphabet_card := G.alphabet_card
      start := (G.start, emptyObservationWindow hm)
      step := fun s obs a =>
        let r := G.step s.1 obs a
        ((r.1, advanceObservationWindow hm s.2 (obs, a)), r.2)
      bet := fun s a => R.windowWager B m s.2.val a
      bet_nonneg := fun s a => (R.windowWager_pos hb B m s.2.val a).le
      bet_sum := fun s => R.windowWager_sum hb B m s.2.val }

/-- The original state, every physical trailing address, and the
finite register on the actual observation history are reproduced
at each pre-read time. -/
theorem observationWindowDriver_run {b q k : ℕ} {Q : Type}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (R : ObservationBets b k Q) (B : Finset Q) (m : ℕ) (hm : 0 < m)
    (x : ℕ → Fin b) (n : ℕ) :
    ((observationWindowDriver G R B m hm).run x n).1.1 = (G.run x n).1 ∧
    ((observationWindowDriver G R B m hm).run x n).2 = (G.run x n).2 ∧
    ((observationWindowDriver G R B m hm).run x n).1.2 =
      (history G x n).foldl (advanceObservationWindow hm) (emptyObservationWindow hm) := by
  let H := observationWindowDriver G R B m hm
  change (H.run x n).1.1 = (G.run x n).1 ∧
    (H.run x n).2 = (G.run x n).2 ∧
    (H.run x n).1.2 =
      (history G x n).foldl (advanceObservationWindow hm) (emptyObservationWindow hm)
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
      obtain ⟨hs, hp, hw⟩ := ih
      have hobs : (fun i => x ((H.run x n).2 i)) =
          (fun i => x ((G.run x n).2 i)) := by rw [hp]
      constructor
      · change (G.step (H.run x n).1.1
            (fun i => x ((H.run x n).2 i)) (x n)).1 =
          (G.step (G.run x n).1
            (fun i => x ((G.run x n).2 i)) (x n)).1
        rw [hs, hobs]
      constructor
      · change (fun i => (H.run x n).2 i +
            ((G.step (H.run x n).1.1 (fun j => x ((H.run x n).2 j))
              (x n)).2 i).toNat) =
          (fun i => (G.run x n).2 i +
            ((G.step (G.run x n).1 (fun j => x ((G.run x n).2 j))
              (x n)).2 i).toNat)
        rw [hs, hp]
      · rw [history_succ, List.foldl_append]
        change advanceObservationWindow hm (H.run x n).1.2
            (fun i => x ((H.run x n).2 i), x n) =
          advanceObservationWindow hm
            ((history G x n).foldl (advanceObservationWindow hm) (emptyObservationWindow hm))
            (fun i => x ((G.run x n).2 i), x n)
        rw [hw, hobs]

/-- The finite driver's capital equals the finite-window virtual
capital on the original observation history at each physical time. -/
theorem observationWindowDriver_capital {b q k : ℕ} {Q : Type}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (R : ObservationBets b k Q) (hb : 0 < b)
    (B : Finset Q) (m : ℕ) (hm : 0 < m)
    (x : ℕ → Fin b) (n : ℕ) :
    (observationWindowDriver G R B m hm).finiteNormalizedCapital (prefixList x n) =
      ((R.windowBets hb B m hm).virtualCapital
        (R.windowBets hb B m hm).start (history G x n) : ℝ) := by
  let H := observationWindowDriver G R B m hm
  let S := R.windowBets hb B m hm
  change H.finiteNormalizedCapital (prefixList x n) =
    (S.virtualCapital S.start (history G x n) : ℝ)
  induction n with
  | zero =>
      change H.finiteNormalizedCapital [] = ((1 : ℚ) : ℝ)
      rw [H.finiteNormalizedCapital_nil, Rat.cast_one]
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',
        H.finiteNormalizedCapital_snoc, ih, history_succ,
        S.virtualCapital_snoc, Rat.cast_mul]
      have hreg : (H.run x n).1.2 = (history G x n).foldl S.next S.start :=
        (observationWindowDriver_run G R B m hm x n).2.2
      have hf : H.factor (H.finiteBetState (prefixList x n)) (x n) =
          (S.multiplier ((history G x n).foldl S.next S.start) (x n) : ℝ) := by
        rw [H.finiteBetState_prefix]
        have hbet : H.bet (H.betState x n) (x n) =
            R.windowWager B m (H.run x n).1.2.val (x n) := rfl
        have hmult : S.multiplier ((history G x n).foldl S.next S.start) (x n) =
            (b : ℚ) * R.windowWager B m
              ((history G x n).foldl S.next S.start).val (x n) := rfl
        have hwager : R.windowWager B m (H.run x n).1.2.val (x n) =
            R.windowWager B m ((history G x n).foldl S.next S.start).val (x n) :=
          congrArg (fun w : ObservationWindow b k m =>
            R.windowWager B m w.val (x n)) hreg
        rw [AdaptiveMultiheadGambler.factor, hbet, hmult, hwager,
          Fintype.card_fin, Rat.cast_mul, Rat.cast_natCast]
      rw [hf]

/-- The finite-state approximation with the same number of physical
heads dominates the countable-state capital up to one account-count
factor per complete or incomplete window. The finite state type is
reindexed to a literal Fin type for the predimension interface. -/
theorem exists_windowCapital_approximation {b q k : ℕ} {Q : Type}
    (hb : 2 ≤ b) (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (R : ObservationBets b k Q) (B : Finset Q)
    (hout : ∀ s ∉ B, ∀ a, R.multiplier s a = 1)
    (m : ℕ) (hm : 0 < m) (x : ℕ → Fin b) :
    ∃ r : ℕ, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin r) k,
      ∀ n : ℕ, ∃ j : ℕ, j * m ≤ n ∧
        (R.virtualCapital R.start (history G x n) : ℝ) ≤
          (1 + (m : ℝ) * (B.card : ℝ)) ^ (j + 1) *
            H.finiteNormalizedCapital (prefixList x n) := by
  classical
  have hbpos : 0 < b := by omega
  let H := observationWindowDriver G R B m hm
  let e := Fintype.equivFin (Fin q × ObservationWindow b k m)
  refine ⟨Fintype.card (Fin q × ObservationWindow b k m),
    reindexAdaptive H e, ?_⟩
  intro n
  obtain ⟨j, hj, hbound⟩ :=
    R.windowBets_dominates hbpos B hout m hm (history G x n) R.start
  have hlen : (history G x n).length = n := by
    unfold history
    exact prefix_length _ _
  refine ⟨j, hlen ▸ hj, ?_⟩
  have hcap : (reindexAdaptive H e).finiteNormalizedCapital (prefixList x n) =
      H.finiteNormalizedCapital (prefixList x n) := by
    unfold AdaptiveMultiheadGambler.finiteNormalizedCapital
      AdaptiveMultiheadGambler.finiteFactors
    rw [reindexAdaptive_trace]
  have hreal :
      (R.virtualCapital R.start (history G x n) : ℝ) ≤
        (R.windowPotential B m [] : ℝ) ^ (j + 1) *
          ((R.windowBets hbpos B m hm).virtualCapital
            (R.windowBets hbpos B m hm).start (history G x n) : ℝ) := by
    exact_mod_cast hbound
  rw [R.windowPotential_nil B m, Rat.cast_add, Rat.cast_one,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
    ← observationWindowDriver_capital G R hbpos B m hm x n] at hreal
  rw [hcap]
  exact hreal

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.observationWindow_run_short
#print axioms Agafonov.Algthermo.observationWindow_run_full
#print axioms Agafonov.Algthermo.ObservationBets.virtualCapital_append
#print axioms Agafonov.Algthermo.ObservationBets.windowPotential_mul_factor
#print axioms Agafonov.Algthermo.ObservationBets.windowBets_capital_mul
#print axioms Agafonov.Algthermo.ObservationBets.windowBets_dominates_short
#print axioms Agafonov.Algthermo.ObservationBets.windowBets_dominates
#print axioms Agafonov.Algthermo.observationWindowDriver_run
#print axioms Agafonov.Algthermo.observationWindowDriver_capital
#print axioms Agafonov.Algthermo.exists_windowCapital_approximation
