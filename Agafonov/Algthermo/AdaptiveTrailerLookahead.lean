import Agafonov.Algthermo.AdaptiveStateRecurrence

/-!
# A single trailer with finite lookahead

The augmented finite-state machine stores a bounded window at the
original trailer position and places its own trailer just beyond that
window. Every advance shifts the buffer by one cell, preserving the
original pre-read state and the prescribed auxiliary memory evolution.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

/-- Movement bit of the original trailer at the current step. -/
def trailerAdvance {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) : Bool :=
  (G.step (G.betState x n) (fun i => x (G.position x n i)) (x n)).2 0

theorem trailerPosition_succ {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    G.position x (n + 1) 0 =
      G.position x n 0 + (trailerAdvance G x n).toNat := rfl

/-- The flag is set exactly at times immediately following an advance. -/
def trailerArrival {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) : ℕ → Bool
  | 0 => false
  | n + 1 => trailerAdvance G x n

/-- A nonempty window of length L+1 starting at the original trailer. -/
def trailerWindow {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (L n : ℕ) : Fin (L + 1) → Fin b :=
  fun i => x (G.position x n 0 + i.val)

private def sideShift {b L : ℕ}
    (B : Fin (L + 1) → Fin b) (z : Fin b) :
    Fin (L + 1) → Fin b :=
  fun i => if h : i.val + 1 < L + 1 then B ⟨i.val + 1, h⟩ else z

private theorem sideShift_agrees {b L : ℕ}
    (x : ℕ → Fin b) (p : ℕ) :
    sideShift (L := L) (fun i => x (p + i.val)) (x (p + (L + 1))) =
      (fun i => x (p + 1 + i.val)) := by
  funext i
  unfold sideShift
  split
  · change x (p + (i.val + 1)) = x (p + 1 + i.val)
    exact congrArg x (by omega)
  · rename_i h
    have hi := i.isLt
    apply congrArg x
    omega

/-- Warm-up states and active states with arbitrary finite auxiliary memory. -/
abbrev TrailerLookaheadState (b q L N : ℕ) (R : Type*) :=
  Sum (Fin N) (Fin q × (Fin (L + 1) → Fin b) × Bool × R)

/-- Auxiliary memory evolution, indexed by elapsed steps after the warm-up. -/
def lookaheadExtra {b q L : ℕ} {R : Type*}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (N : ℕ) (ξ : R)
    (Θ : R → Fin q → (Fin (L + 1) → Fin b) → Bool → Fin b → R) :
    ℕ → R
  | 0 => ξ
  | t + 1 =>
      Θ (lookaheadExtra G x N ξ Θ t) (G.betState x (N + t))
        (trailerWindow G x L (N + t)) (trailerArrival G x (N + t))
        (x (N + t))

/-- The same single trailer implements a finite lookahead buffer.
The entire rational bet table is supplied on the finite augmented
state space; the transition construction does not depend on it.
The warm-up uses only finitely many fixed tape constants. -/
theorem exists_trailerLookahead {b q : ℕ} {R : Type*} [Fintype R]
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (L N : ℕ) (hN : 0 < N)
    (hfit : G.position x N 0 + (L + 1) ≤ N)
    (ξ : R)
    (Θ : R → Fin q → (Fin (L + 1) → Fin b) → Bool → Fin b → R)
    (weights : TrailerLookaheadState b q L N R → Fin b → ℚ)
    (hnonneg : ∀ s a, 0 ≤ weights s a)
    (hfair : ∀ s, ∑ a, weights s a = 1) :
    ∃ H : AdaptiveMultiheadGambler (Fin b) (TrailerLookaheadState b q L N R) 1,
      H.bet = weights ∧
      ∀ t,
        H.betState x (N + t) =
          Sum.inr (G.betState x (N + t), trailerWindow G x L (N + t),
            trailerArrival G x (N + t), lookaheadExtra G x N ξ Θ t) ∧
        H.position x (N + t) 0 = G.position x (N + t) 0 + (L + 1) := by
  let P := G.position x N 0 + (L + 1)
  let payload : ℕ → Fin q × (Fin (L + 1) → Fin b) × Bool × R :=
    fun t => (G.betState x (N + t), trailerWindow G x L (N + t),
      trailerArrival G x (N + t), lookaheadExtra G x N ξ Θ t)
  let H : AdaptiveMultiheadGambler (Fin b) (TrailerLookaheadState b q L N R) 1 :=
    { alphabet_card := G.alphabet_card
      start := Sum.inl ⟨0, hN⟩
      step := fun st obs a =>
        match st with
        | Sum.inl i =>
            (if h : i.val + 1 < N then Sum.inl ⟨i.val + 1, h⟩
             else Sum.inr (payload 0), fun _ => decide (i.val < P))
        | Sum.inr r =>
            let old := G.step r.1 (fun _ => r.2.1 0) a
            let m := old.2 0
            (Sum.inr (old.1,
                if m then sideShift r.2.1 (obs 0) else r.2.1,
                m, Θ r.2.2.2 r.1 r.2.1 r.2.2.1 a),
              fun _ => m)
      bet := weights
      bet_nonneg := hnonneg
      bet_sum := hfair }
  have hwarm : ∀ n, n ≤ N →
      H.betState x n =
        (if h : n < N then Sum.inl ⟨n, h⟩ else Sum.inr (payload 0)) ∧
      H.position x n 0 = min n P := by
    intro n
    induction n with
    | zero =>
        intro _
        constructor
        · change (Sum.inl (⟨0, hN⟩ : Fin N) :
              TrailerLookaheadState b q L N R) = _
          rw [dif_pos hN]
        · change 0 = min 0 P
          exact (Nat.zero_min _).symm
    | succ n ih =>
        intro hn
        have hlt : n < N := by omega
        obtain ⟨hs, hp⟩ := ih (by omega)
        rw [dif_pos hlt] at hs
        constructor
        · change (H.step (H.betState x n)
              (fun i => x (H.position x n i)) (x n)).1 = _
          rw [hs]
        · change H.position x n 0 +
              ((H.step (H.betState x n)
                (fun i => x (H.position x n i)) (x n)).2 0).toNat =
              min (n + 1) P
          rw [hs, hp]
          change min n P + (decide (n < P)).toNat = min (n + 1) P
          by_cases h : n < P
          · rw [Nat.min_eq_left (le_of_lt h),
                Nat.min_eq_left (show n + 1 ≤ P by omega)]
            simp [h]
          · rw [Nat.min_eq_right (show P ≤ n by omega),
                Nat.min_eq_right (show P ≤ n + 1 by omega)]
            simp [h]
  have hbase := hwarm N le_rfl
  rw [dif_neg (lt_irrefl N),
    Nat.min_eq_right (show P ≤ N from hfit)] at hbase
  have hactive : ∀ t,
      H.betState x (N + t) = Sum.inr (payload t) ∧
      H.position x (N + t) 0 = G.position x (N + t) 0 + (L + 1) := by
    intro t
    induction t with
    | zero => exact hbase
    | succ t ih =>
        let n := N + t
        have hs : H.betState x n = Sum.inr (payload t) := ih.1
        have hp : H.position x n 0 = G.position x n 0 + (L + 1) := ih.2
        have hread :
            (fun _ : Fin 1 => trailerWindow G x L n 0) =
              (fun i : Fin 1 => x (G.position x n i)) := by
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          change x (G.position x n 0 + 0) = x (G.position x n 0)
          rw [Nat.add_zero]
        have hstep :
            G.step (G.betState x n)
                (fun _ : Fin 1 => trailerWindow G x L n 0) (x n) =
              G.step (G.betState x n)
                (fun i => x (G.position x n i)) (x n) := by
          rw [hread]
        have hstate :
            (G.step (G.betState x n)
                (fun _ : Fin 1 => trailerWindow G x L n 0) (x n)).1 =
              G.betState x (n + 1) :=
          congrArg Prod.fst hstep
        have hmove :
            (G.step (G.betState x n)
                (fun _ : Fin 1 => trailerWindow G x L n 0) (x n)).2 0 =
              trailerAdvance G x n :=
          congrArg (fun r => r.2 0) hstep
        have hbuffer :
            (if trailerAdvance G x n then
                sideShift (trailerWindow G x L n)
                  (x (G.position x n 0 + (L + 1)))
              else trailerWindow G x L n) =
              trailerWindow G x L (n + 1) := by
          cases hm : trailerAdvance G x n with
          | false =>
              have hpos : G.position x (n + 1) 0 = G.position x n 0 := by
                simp [trailerPosition_succ, hm]
              change trailerWindow G x L n = trailerWindow G x L (n + 1)
              funext i
              change x (G.position x n 0 + i.val) =
                x (G.position x (n + 1) 0 + i.val)
              rw [hpos]
          | true =>
              have hpos : G.position x (n + 1) 0 = G.position x n 0 + 1 := by
                simp [trailerPosition_succ, hm]
              change sideShift (L := L) (fun i => x (G.position x n 0 + i.val))
                  (x (G.position x n 0 + (L + 1))) =
                (fun i => x (G.position x (n + 1) 0 + i.val))
              rw [hpos]
              exact sideShift_agrees x (G.position x n 0)
        constructor
        · change (H.step (H.betState x n)
              (fun i => x (H.position x n i)) (x n)).1 =
              Sum.inr (payload (t + 1))
          rw [hs]
          change Sum.inr
              ((G.step (G.betState x n)
                (fun _ : Fin 1 => trailerWindow G x L n 0) (x n)).1,
                (if (G.step (G.betState x n)
                    (fun _ : Fin 1 => trailerWindow G x L n 0) (x n)).2 0 then
                  sideShift (trailerWindow G x L n) (x (H.position x n 0))
                else trailerWindow G x L n),
                (G.step (G.betState x n)
                  (fun _ : Fin 1 => trailerWindow G x L n 0) (x n)).2 0,
                Θ (lookaheadExtra G x N ξ Θ t) (G.betState x n)
                  (trailerWindow G x L n) (trailerArrival G x n) (x n)) =
              Sum.inr (payload (t + 1))
          rw [hstate, hmove, hp, hbuffer]
          rfl
        · change H.position x n 0 +
              ((H.step (H.betState x n)
                (fun i => x (H.position x n i)) (x n)).2 0).toNat =
              G.position x (n + 1) 0 + (L + 1)
          rw [hs]
          change H.position x n 0 +
              ((G.step (G.betState x n)
                (fun _ : Fin 1 => trailerWindow G x L n 0) (x n)).2 0).toNat =
              G.position x (n + 1) 0 + (L + 1)
          rw [hp, hmove, trailerPosition_succ]
          omega
  exact ⟨H, rfl, hactive⟩

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trailerPosition_succ
#print axioms Agafonov.Algthermo.exists_trailerLookahead
