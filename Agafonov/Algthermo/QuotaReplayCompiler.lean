import Agafonov.Algthermo.QuotaFiniteControl
import Agafonov.Algthermo.QuotaReplayQueue
import Agafonov.Algthermo.QuotaCapitalTransfer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Finite-state replay of a quota selector

The main selector runs at the physical leader. Each output trailing
head has a separate selector copy, with its own physical replay leader,
selector tails, and bounded FIFO of already produced letters.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators Classical
noncomputable section

/-- The trailing heads consist of the main selector's tails and a
complete selector group for each output trailer. -/
abbrev QuotaReplayHead (k h : ℕ) :=
  Sum (Fin k) (Fin h × Option (Fin k))

/-- The finite control contains only selector states, the output
betting state, and bounded queues. -/
abbrev QuotaReplayState (b q h C : ℕ) (A : Type) :=
  A × Fin q × (Fin h → A × ReplayRegister (Fin b) C)

/-- The replay leader is the none coordinate; the other coordinates
are the selector tails at that replay time. -/
private def replayGroupAddress {b k : ℕ} {A : Type}
    (R : SelectionRule b k A) (x : ℕ → Fin b) (p : ℕ) :
    Option (Fin k) → ℕ
  | none => p
  | some j => (R.run x p).2 j

/-- A full queue freezes the selector copy and all of its heads.
The current output demand may consume a letter regardless of scanning. -/
private def replayGroupAdvance {b k : ℕ} {A : Type}
    (R : SelectionRule b k A) (C : ℕ)
    (s : A × ReplayRegister (Fin b) C)
    (obs : Option (Fin k) → Fin b) (consume : Bool) :
    (A × ReplayRegister (Fin b) C) × (Option (Fin k) → Bool) :=
  let z := R.step s.1 (fun j => obs (some j), obs none)
  let scan := decide (s.2.val.length < C)
  ((if s.2.val.length < C then z.1 else s.1,
      replayRegisterStep C s.2 scan (R.accepts s.1) consume (obs none)),
    fun j => match j with
      | none => scan
      | some i => if s.2.val.length < C then z.2 i else false)

/-- One replay group implements the abstract cursor and queue
recurrences with legal physical movement. -/
private theorem replayGroupAdvance_at {b k : ℕ} {A : Type}
    (R : SelectionRule b k A) (x : ℕ → Fin b)
    (P : ℕ → Prop)
    (hP : ∀ n, P n ↔ R.accepts (R.run x n).1 = true)
    (D : ℕ → ℕ) (C n : ℕ)
    (hready : D n ≤ retained P (quotaReplayCursor P D C n))
    (hmono : D n ≤ D (n + 1))
    (hcur : (quotaReplayContents x P D C n).length ≤ C)
    (hnext : (quotaReplayContents x P D C (n + 1)).length ≤ C)
    (consume : Bool) (hc : consume.toNat = D (n + 1) - D n) :
    let p := quotaReplayCursor P D C n
    let pn := quotaReplayCursor P D C (n + 1)
    let z := replayGroupAdvance R C
      ((R.run x p).1, ⟨quotaReplayContents x P D C n, hcur⟩)
      (fun j => x (replayGroupAddress R x p j)) consume
    z.1 = ((R.run x pn).1, ⟨quotaReplayContents x P D C (n + 1), hnext⟩) ∧
      ∀ j, replayGroupAddress R x p j + (z.2 j).toNat =
        replayGroupAddress R x pn j := by
  classical
  let p := quotaReplayCursor P D C n
  let pn := quotaReplayCursor P D C (n + 1)
  let w : ReplayRegister (Fin b) C := ⟨quotaReplayContents x P D C n, hcur⟩
  let wn : ReplayRegister (Fin b) C := ⟨quotaReplayContents x P D C (n + 1), hnext⟩
  let z := replayGroupAdvance R C ((R.run x p).1, w)
    (fun j => x (replayGroupAddress R x p j)) consume
  change z.1 = ((R.run x pn).1, wn) ∧
    ∀ j, replayGroupAddress R x p j + (z.2 j).toNat =
      replayGroupAddress R x pn j
  have hf : decide (P p) = R.accepts (R.run x p).1 := by
    cases he : R.accepts (R.run x p).1 <;> simp [hP p, he]
  have hw : z.1.2 = wn := by
    change replayRegisterStep C w (decide (w.val.length < C))
      (R.accepts (R.run x p).1) consume (x p) = wn
    rw [← hf]
    exact quotaReplayRegister_step x P D C n hready hmono hcur hnext consume hc
  by_cases hs : (quotaReplayContents x P D C n).length < C
  · have hs' := (quotaReplayContents_scan x P D C n hready).mp hs
    have hp : pn = p + 1 := by
      change quotaReplayCursor P D C (n + 1) = quotaReplayCursor P D C n + 1
      rw [quotaReplayCursor, if_pos hs']
    constructor
    · apply Prod.ext
      · change (if (quotaReplayContents x P D C n).length < C then
          (R.step (R.run x p).1 (fun j => x ((R.run x p).2 j), x p)).1
          else (R.run x p).1) = (R.run x pn).1
        (rw [if_pos hs, hp]; rfl)
      · exact hw
    · intro j
      cases j with
      | none =>
          change p + (decide ((quotaReplayContents x P D C n).length < C)).toNat = pn
          simp [hs, hp]
      | some j =>
          change (R.run x p).2 j +
            (if (quotaReplayContents x P D C n).length < C then
              (R.step (R.run x p).1 (fun i => x ((R.run x p).2 i), x p)).2 j
              else false).toNat = (R.run x pn).2 j
          (rw [if_pos hs, hp]; rfl)
  · have hs' : ¬ retained P p < D n + C :=
      fun h => hs ((quotaReplayContents_scan x P D C n hready).mpr h)
    have hp : pn = p := by
      change quotaReplayCursor P D C (n + 1) = quotaReplayCursor P D C n
      rw [quotaReplayCursor, if_neg hs']
    constructor
    · apply Prod.ext
      · change (if (quotaReplayContents x P D C n).length < C then
          (R.step (R.run x p).1 (fun j => x ((R.run x p).2 j), x p)).1
          else (R.run x p).1) = (R.run x pn).1
        rw [if_neg hs, hp]
      · exact hw
    · intro j
      cases j with
      | none =>
          change p + (decide ((quotaReplayContents x P D C n).length < C)).toNat = pn
          simp [hs, hp]
      | some j =>
          change (R.run x p).2 j +
            (if (quotaReplayContents x P D C n).length < C then
              (R.step (R.run x p).1 (fun i => x ((R.run x p).2 i), x p)).2 j
              else false).toNat = (R.run x pn).2 j
          simp [hs, hp]

/-- The output controller reads the queues only during its transition.
If the main selector rejects, neither its state nor its heads advance. -/
private def replayOutputAdvance {b q h C : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h)
    (keep : Bool) (s : Fin q) (w : Fin h → ReplayRegister (Fin b) C)
    (a : Fin b) : Fin q × (Fin h → Bool) :=
  if keep = true then G.step s (fun i => (w i).val.head?.getD a) a
  else (s, fun _ => false)

/-- The grouped finite transition. The selector's own step never
depends on the replay queues or the simulated output gambler. -/
private def quotaReplayAdvance {b k q h : ℕ} {A : Type}
    (R : SelectionRule b k A)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h) (C : ℕ)
    (s : QuotaReplayState b q h C A)
    (obs : QuotaReplayHead k h → Fin b) (a : Fin b) :
    QuotaReplayState b q h C A × (QuotaReplayHead k h → Bool) :=
  let main := R.step s.1 (fun j => obs (Sum.inl j), a)
  let out := replayOutputAdvance G (R.accepts s.1) s.2.1
    (fun i => (s.2.2 i).2) a
  let replay := fun i : Fin h => replayGroupAdvance R C (s.2.2 i)
    (fun j => obs (Sum.inr (i,j))) (out.2 i)
  ((main.1, out.1, fun i => (replay i).1),
    fun j => match j with
      | Sum.inl i => main.2 i
      | Sum.inr (i,t) => (replay i).2 t)

/-- The physical gambler has a fair wager in every state, including
states reached by inconsistent replay histories. -/
def quotaReplayGambler {b k q h m : ℕ} {A : Type} [Fintype A]
    (hb : 2 ≤ b) (R : SelectionRule b k A)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h) (C : ℕ)
    (e : QuotaReplayHead k h ≃ Fin m) :
    AdaptiveMultiheadGambler (Fin b) (QuotaReplayState b q h C A) m where
  alphabet_card := G.alphabet_card
  start := (R.start, G.start, fun _ => (R.start, ⟨[], by simp⟩))
  step s obs a :=
    let z := quotaReplayAdvance R G C s (fun j => obs (e j)) a
    (z.1, fun j => z.2 (e.symm j))
  bet s a := if R.accepts s.1 = true then G.bet s.2.1 a else (b : ℚ)⁻¹
  bet_nonneg s a := by
    split
    · exact G.bet_nonneg _ _
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  bet_sum s := by
    by_cases hs : R.accepts s.1 = true
    · simp only [if_pos hs]
      exact G.bet_sum _
    · simp only [if_neg hs]
      exact (uniformAdaptive hb m).bet_sum 0

/-- A finite selector whose equal-duration intervals have uniformly
comparable production counts admits exact capital replay. The head
equivalence specifies the complete physical allocation. -/
theorem finiteReplay_capital_of_intervalBound {b k q h m : ℕ} {A : Type} [Fintype A]
    (hb : 2 ≤ b) (R : SelectionRule b k A)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h)
    (x : ℕ → Fin b) (e : QuotaReplayHead k h ≃ Fin m)
    (B : ℕ)
    (hcompare :
      let P : ℕ → Prop := fun n => R.accepts (R.run x n).1 = true
      ∀ a c d : ℕ, retained P (c + d) - retained P c ≤
        retained P (a + d) - retained P a + B) :
    ∃ p : ℕ, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin p) m,
      ∀ n, H.finiteNormalizedCapital (prefixList x n) =
        G.finiteNormalizedCapital
          (prefixList (output x (fun t => R.accepts (R.run x t).1 = true))
            (retained (fun t => R.accepts (R.run x t).1 = true) n)) := by
  classical
  let P : ℕ → Prop := fun n => R.accepts (R.run x n).1 = true
  let y := output x P
  let D (i : Fin h) (n : ℕ) := G.position y (retained P n) i
  let C := B + 2
  let cursor (i : Fin h) (n : ℕ) := quotaReplayCursor P (D i) C n
  have hD (i : Fin h) : ReplayConsumption P (D i) :=
    replayConsumption_adaptive G x P i
  have hi (i : Fin h) (n : ℕ) :
      cursor i n ≤ n ∧ D i n ≤ retained P (cursor i n) ∧
        retained P (cursor i n) ≤ D i n + C ∧
        (cursor i n < n → D i n < retained P (cursor i n)) := by
    have hr := quotaReplayCursor_ready P (D i) (hD i) B C le_rfl hcompare n
    exact ⟨quotaReplayCursor_le P (D i) C n, hr.1,
      quotaReplayCursor_capacity P (D i) (hD i) C n, hr.2⟩
  have hlen (i : Fin h) (n : ℕ) :
      (quotaReplayContents x P (D i) C n).length ≤ C := by
    rw [quotaReplayContents_length]
    have hu := (hi i n).2.2.1
    change retained P (quotaReplayCursor P (D i) C n) ≤ D i n + C at hu
    omega
  let W (i : Fin h) (n : ℕ) : ReplayRegister (Fin b) C :=
    ⟨quotaReplayContents x P (D i) C n, hlen i n⟩
  let S (n : ℕ) : QuotaReplayState b q h C A :=
    ((R.run x n).1, (G.run y (retained P n)).1,
      fun i => ((R.run x (cursor i n)).1, W i n))
  let addr (n : ℕ) (j : QuotaReplayHead k h) : ℕ :=
    match j with
    | Sum.inl i => (R.run x n).2 i
    | Sum.inr (i,t) => replayGroupAddress R x (cursor i n) t
  let O (n : ℕ) := replayOutputAdvance G (R.accepts (R.run x n).1)
    (G.run y (retained P n)).1 (fun i => W i n) (x n)
  have ho (n : ℕ) :
      (O n).1 = (G.run y (retained P (n + 1))).1 ∧
        ∀ i, D i n + ((O n).2 i).toNat = D i (n + 1) := by
    by_cases hp : P n
    · have hf : R.accepts (R.run x n).1 = true := hp
      have hobs : (fun i : Fin h => (W i n).val.head?.getD (x n)) =
          (fun i => y (D i n)) := by
        funext i
        exact quotaReplayContents_read x P (D i) C n hp
          (hi i n).2.1 (hi i n).2.2.2
      have ha : y (retained P n) = x n := output_at_selected x P n hp
      have he : O n = G.step (G.run y (retained P n)).1
          (fun i => y (D i n)) (y (retained P n)) := by
        change (if R.accepts (R.run x n).1 = true then
          G.step (G.run y (retained P n)).1
            (fun i => (W i n).val.head?.getD (x n)) (x n)
          else ((G.run y (retained P n)).1, fun _ => false)) = _
        rw [if_pos hf, hobs, ha]
      have hr : retained P (n + 1) = retained P n + 1 := by
        rw [retained_succ, if_pos hp]
      constructor
      · (rw [he, hr]; rfl)
      · intro i
        rw [he]
        change D i n + ((
          G.step (G.run y (retained P n)).1
            (fun j => y (D j n)) (y (retained P n))).2 i).toNat =
          G.position y (retained P (n + 1)) i
        (rw [hr]; rfl)
    · have hf : ¬ R.accepts (R.run x n).1 = true := hp
      have he : O n = ((G.run y (retained P n)).1, fun _ => false) := by
        change (if R.accepts (R.run x n).1 = true then _ else _) = _
        rw [if_neg hf]
      have hr : retained P (n + 1) = retained P n := by
        rw [retained_succ, if_neg hp, Nat.add_zero]
      constructor
      · rw [he, hr]
      · intro i
        have hd : D i (n + 1) = D i n := by
          change G.position y (retained P (n + 1)) i =
            G.position y (retained P n) i
          rw [hr]
        (rw [he, hd]; rfl)
  let V (n : ℕ) := quotaReplayAdvance R G C (S n)
    (fun j => x (addr n j)) (x n)
  have hg (i : Fin h) (n : ℕ) :
      let z := replayGroupAdvance R C ((R.run x (cursor i n)).1, W i n)
        (fun j => x (replayGroupAddress R x (cursor i n) j)) ((O n).2 i)
      z.1 = ((R.run x (cursor i (n + 1))).1, W i (n + 1)) ∧
        ∀ j, replayGroupAddress R x (cursor i n) j + (z.2 j).toNat =
          replayGroupAddress R x (cursor i (n + 1)) j := by
    have hc : ((O n).2 i).toNat = D i (n + 1) - D i n := by
      have he := (ho n).2 i
      omega
    exact replayGroupAdvance_at R x P (fun _ => Iff.rfl) (D i) C n
      (hi i n).2.1 ((hD i).2 n).1 (hlen i n) (hlen i (n + 1)) _ hc
  have hvstate (n : ℕ) : (V n).1 = S (n + 1) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact (ho n).1
      · funext i
        exact (hg i n).1
  have hvmove (n : ℕ) (j : QuotaReplayHead k h) :
      addr n j + ((V n).2 j).toNat = addr (n + 1) j := by
    rcases j with j | ⟨i,j⟩
    · rfl
    · exact (hg i n).2 j
  let H := quotaReplayGambler hb R G C e
  have hz : retained P 0 = 0 := by simp [retained]
  have hrun (n : ℕ) :
      H.run x n = (S n, fun j => addr n (e.symm j)) := by
    induction n with
    | zero =>
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · change G.start = (G.run y (retained P 0)).1
              (rw [hz]; rfl)
            · funext i
              apply Prod.ext
              · rfl
              · apply Subtype.ext
                change [] = quotaReplayContents x P (D i) C 0
                simp [quotaReplayContents, quotaReplayCursor, selectedWord]
        · funext j
          change 0 = addr 0 (e.symm j)
          rcases e.symm j with j | ⟨i,j⟩
          · rfl
          · cases j <;> rfl
    | succ n ih =>
        have hstep : H.step (S n) (fun j => x (addr n (e.symm j))) (x n) =
            ((V n).1, fun j => (V n).2 (e.symm j)) := by
          have hobs : (fun j : QuotaReplayHead k h => x (addr n (e.symm (e j)))) =
              (fun j => x (addr n j)) := by
            funext j
            rw [e.symm_apply_apply]
          change
            (let z := quotaReplayAdvance R G C (S n)
                (fun j => x (addr n (e.symm (e j)))) (x n)
             (z.1, fun j => z.2 (e.symm j))) = _
          rw [hobs]
        rw [AdaptiveMultiheadGambler.run, ih]
        change
          (let z := H.step (S n) (fun j => x (addr n (e.symm j))) (x n)
           (z.1, fun j => addr n (e.symm j) + (z.2 j).toNat)) = _
        rw [hstep]
        exact Prod.ext (hvstate n) (funext (fun j => hvmove n (e.symm j)))
  have hf (n : ℕ) :
      H.factor (H.finiteBetState (prefixList x n)) (x n) =
        if P n then G.factor (G.finiteBetState (prefixList y (retained P n)))
          (y (retained P n)) else 1 := by
    rw [H.finiteBetState_prefix, G.finiteBetState_prefix]
    change H.factor (H.run x n).1 (x n) =
      if P n then G.factor (G.run y (retained P n)).1
        (y (retained P n)) else 1
    rw [hrun n]
    change H.factor (S n) (x n) = _
    have hbet : H.bet (S n) (x n) =
        (if R.accepts (R.run x n).1 = true then
          G.bet (G.run y (retained P n)).1 (x n) else (b : ℚ)⁻¹) := rfl
    by_cases hp : P n
    · have ht : R.accepts (R.run x n).1 = true := hp
      have ha : y (retained P n) = x n := output_at_selected x P n hp
      rw [if_pos hp, ha]
      unfold AdaptiveMultiheadGambler.factor
      rw [hbet, if_pos ht]
    · have ht : ¬ R.accepts (R.run x n).1 = true := hp
      rw [if_neg hp]
      unfold AdaptiveMultiheadGambler.factor
      rw [hbet, if_neg ht, Fintype.card_fin, Rat.cast_inv, Rat.cast_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hcapital (n : ℕ) :
      H.finiteNormalizedCapital (prefixList x n) =
        G.finiteNormalizedCapital (prefixList y (retained P n)) := by
    induction n with
    | zero =>
        (rw [hz]; rfl)
    | succ n ih =>
        rw [AdaptiveMultiheadGambler.prefixList_snoc',
          H.finiteNormalizedCapital_snoc, ih, hf n]
        by_cases hp : P n
        · rw [if_pos hp, retained_succ, if_pos hp,
            AdaptiveMultiheadGambler.prefixList_snoc',
            G.finiteNormalizedCapital_snoc]
        · rw [if_neg hp, mul_one, retained_succ, if_neg hp, Nat.add_zero]
  let f := Fintype.equivFin (QuotaReplayState b q h C A)
  refine ⟨Fintype.card (QuotaReplayState b q h C A), reindexAdaptive H f, ?_⟩
  intro n
  have heq : (reindexAdaptive H f).finiteNormalizedCapital (prefixList x n) =
      H.finiteNormalizedCapital (prefixList x n) := by
    unfold AdaptiveMultiheadGambler.finiteNormalizedCapital
      AdaptiveMultiheadGambler.finiteFactors
    rw [reindexAdaptive_trace]
  exact heq.trans (hcapital n)

/-- Exact finite-state capital replay for any finite selector whose
designated run has a positive quota. The head equivalence specifies
the complete physical allocation, with no additional heads. -/
theorem finiteQuotaReplay_capital {b k q h m : ℕ} {A : Type} [Fintype A]
    (hb : 2 ≤ b) (R : SelectionRule b k A)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) h)
    (x : ℕ → Fin b) (e : QuotaReplayHead k h ≃ Fin m)
    (hq : HasQuota (fun n => R.accepts (R.run x n).1 = true)) :
    ∃ p : ℕ, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin p) m,
      ∀ n, H.finiteNormalizedCapital (prefixList x n) =
        G.finiteNormalizedCapital
          (prefixList (output x (fun t => R.accepts (R.run x t).1 = true))
            (retained (fun t => R.accepts (R.run x t).1 = true) n)) := by
  obtain ⟨N,L,a,_,hL,hquota⟩ := hq
  exact finiteReplay_capital_of_intervalBound hb R G x e (4 * a + 2 * N)
    (quotaEqualIntervalBound (fun n => R.accepts (R.run x n).1 = true)
      N L a hL hquota)

/-- The physical trailing-head allocation has the required product
count, including the cases of one selector head or one output head. -/
noncomputable def quotaReplayHeadEquiv (g r : ℕ) (hg : 0 < g) (hr : 0 < r) :
    QuotaReplayHead (g - 1) (r - 1) ≃ Fin (g * r - 1) :=
  Fintype.equivFinOfCardEq (by
    have he : g - 1 + 1 = g := by omega
    have hf : r - 1 + 1 = r := by omega
    have hm : g * r = (r - 1) * g + g := by
      calc
        g * r = r * g := Nat.mul_comm _ _
        _ = (r - 1 + 1) * g := congrArg (fun t : ℕ => t * g) hf.symm
        _ = (r - 1) * g + g := Nat.succ_mul _ _
    simp only [QuotaReplayHead, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_option, Fintype.card_fin]
    rw [he]
    omega)

/-- The adaptive dimension and randomness conclusions of quota
selection hold for the countable rule itself on the designated run. -/
theorem quotaAdaptivePreservation {b g r : ℕ} (hb : 2 ≤ b)
    (hg : 0 < g) (hr : 0 < r) {Q : Type}
    (R : SelectionRule b (g - 1) Q) (hF : R.finiteFlags) (x : ℕ → Fin b)
    (hq : HasQuota (fun n => R.accepts (R.run x n).1 = true)) :
    let P := fun n => R.accepts (R.run x n).1 = true
    (DimensionNormal (g*r) x → DimensionNormal r (output x P)) ∧
      (AdaptiveRandom (g*r) x → AdaptiveRandom r (output x P)) := by
  classical
  let P : ℕ → Prop := fun n => R.accepts (R.run x n).1 = true
  change (DimensionNormal (g*r) x → DimensionNormal r (output x P)) ∧
    (AdaptiveRandom (g*r) x → AdaptiveRandom r (output x P))
  obtain ⟨A,hA,S,hS,_⟩ := quotaFiniteSimulation R hF x hq
  letI : Fintype A := hA
  let P' : ℕ → Prop := fun n => S.accepts (S.run x n).1 = true
  have he : P' = P := by
    funext n
    change (S.accepts (S.run x n).1 = true) =
      (R.accepts (R.run x n).1 = true)
    rw [(hS n).1]
  have hq' : HasQuota P' := by
    rw [he]
    exact hq
  apply quotaAdaptiveCapitalTransfer hb hg hr x P hq
  intro q G
  obtain ⟨p,H,hH⟩ := finiteQuotaReplay_capital hb S G x
    (quotaReplayHeadEquiv g r hg hr) hq'
  have hcap : ∀ n, H.finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital (prefixList (output x P') (retained P' n)) := hH
  rw [he] at hcap
  exact ⟨p,H,hcap⟩

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.finiteReplay_capital_of_intervalBound
#print axioms Agafonov.Algthermo.finiteQuotaReplay_capital
#print axioms Agafonov.Algthermo.quotaAdaptivePreservation
