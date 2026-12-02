import Agafonov.Algthermo.AffineGambling

/-!
# Exact affine coordinates of a periodic positional clock

The repeated positional state yields exact affine positions at every
phase of every subsequent cycle. Bounds on cycle-boundary capital
extend to all physical times, even when capital vanishes.
-/

namespace Agafonov.Algthermo

open Multihead

noncomputable section

/-- A positional state repeats within the finite positional orbit. -/
theorem exists_clock_return {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k) :
    ∃ m L : ℕ, 0 < L ∧ m + L ≤ t ∧
      G.positionState (m + L) = G.positionState m := by
  let f : Fin (t + 1) → Fin t := fun i => G.positionState i.val
  obtain ⟨i, j, hij, hstates⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  change G.positionState i.val = G.positionState j.val at hstates
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨i.val, j.val-i.val, by omega, ?_, ?_⟩
    · have hj := j.isLt
      omega
    · rw [show i.val+(j.val-i.val) = j.val by omega]
      exact hstates.symm
  · refine ⟨j.val, i.val-j.val, by omega, ?_, ?_⟩
    · have hi := i.isLt
      omega
    · rw [show j.val+(i.val-j.val) = i.val by omega]
      exact hstates

/-- Equality of two positional states is preserved by every subsequent
autonomous transition. -/
theorem clock_return_phase {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (m L : ℕ) (h : G.positionState (m+L) = G.positionState m)
    (u : ℕ) :
    G.positionState (m+u+L) = G.positionState (m+u) := by
  induction u with
  | zero => simpa only [Nat.add_zero] using h
  | succ u ih =>
      rw [show m+(u+1)+L = (m+u+L)+1 by omega,
        show m+(u+1) = (m+u)+1 by omega]
      change G.nextPosition (G.positionState (m+u+L)) =
        G.nextPosition (G.positionState (m+u))
      rw [ih]

private theorem position_advance_bound {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (i : Fin k) (n d : ℕ) :
    G.position (n+d) i ≤ G.position n i+d := by
  induction d with
  | zero => simp
  | succ d ih =>
      change G.position (n+d+1) i ≤ G.position n i+d+1
      have hstep : G.position (n+d+1) i ≤ G.position (n+d) i+1 := by
        rcases G.position_step (n+d) i with he | he
        · exact he.le.trans (Nat.le_succ _)
        · exact he.le
      exact hstep.trans (Nat.add_le_add_right ih 1)

/-- The number of advances in one complete cycle does not depend on
its starting phase after the clock has entered its periodic orbit. -/
theorem position_return_phase {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (m L : ℕ) (h : G.positionState (m+L) = G.positionState m)
    (i : Fin k) (u : ℕ) :
    G.position (m+u+L) i =
      G.position (m+u) i + (G.position (m+L) i-G.position m i) := by
  induction u with
  | zero =>
      simp only [Nat.add_zero]
      have hm : G.position m i ≤ G.position (m+L) i :=
        G.position_mono i (show m ≤ m+L by omega)
      omega
  | succ u ih =>
      rw [show m+(u+1)+L = (m+u+L)+1 by omega,
        show m+(u+1) = (m+u)+1 by omega]
      simp only [MultiheadGambler.position,
        clock_return_phase G m L h u, ih]
      omega

/-- Exact positions, not just limiting speeds, at each phase of
every cycle. Each slope lies between zero and the cycle length. -/
theorem exists_affine_cycle_positions {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k) :
    ∃ m L : ℕ, 0 < L ∧ m+L ≤ t ∧
      ∃ d : Fin k → ℕ, (∀ i, d i ≤ L) ∧
        (∀ u, G.positionState (m+u+L) = G.positionState (m+u)) ∧
        ∀ i u v, G.position (m+u+v*L) i =
          G.position (m+u) i + v*d i := by
  obtain ⟨m,L,hL,hbound,hreturn⟩ := exists_clock_return G
  let d : Fin k → ℕ := fun i => G.position (m+L) i-G.position m i
  refine ⟨m,L,hL,hbound,d,?_,clock_return_phase G m L hreturn,?_⟩
  · intro i
    dsimp [d]
    have hi := position_advance_bound G i m L
    omega
  · intro i u v
    induction v with
    | zero => simp
    | succ v ih =>
        have H := position_return_phase G m L hreturn i (u+v*L)
        rw [← Nat.add_assoc m u (v*L)] at H
        change G.position (m+u+v*L+L) i =
          G.position (m+u+v*L) i+d i at H
        calc
          G.position (m+u+Nat.succ v*L) i =
              G.position (m+u+v*L+L) i := by
                rw [Nat.succ_mul, ← Nat.add_assoc (m+u) (v*L) L]
          _ = G.position (m+u+v*L) i+d i := H
          _ = (G.position (m+u) i+v*d i)+d i := by rw [ih]
          _ = G.position (m+u) i+Nat.succ v*d i := by
                rw [Nat.succ_mul,Nat.add_assoc]

/-- The finite initial segment and the incomplete cycles cannot
destroy a bound on the capital at all complete cycle boundaries. -/
theorem capital_bddAbove_of_cycle_bound {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (m L : ℕ) (hL : 0 < L)
    (H : BddAbove (Set.range (fun v : ℕ =>
      G.normalizedCapital x (m+v*L)))) :
    BddAbove (Set.range (G.normalizedCapital x)) := by
  obtain ⟨C,hC⟩ := H
  have hb : 2 ≤ b := by
    simpa only [Fintype.card_fin] using G.alphabet_card
  have hbR : (1 : ℝ) ≤ b := by
    exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hpow : ∀ e : ℕ, (1 : ℝ) ≤ (b : ℝ)^e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
        rw [pow_succ]
        calc
          (1 : ℝ) = 1*1 := by simp
          _ ≤ (b : ℝ)^e * (b : ℝ) :=
            mul_le_mul ih hbR zero_le_one (pow_nonneg hb0 e)
  have hp (a d : ℕ) (had : a ≤ d) :
      (b : ℝ)^a ≤ (b : ℝ)^d := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le had
    rw [pow_add]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hpow e) (pow_nonneg hb0 a)
  refine ⟨(b : ℝ)^m + (b : ℝ)^L * max C 0, ?_⟩
  rintro y ⟨n,rfl⟩
  by_cases hn : n < m
  · have hc := capital_add_le_card_pow G x 0 n
    change G.normalizedCapital x (0+n) ≤ (b : ℝ)^n * 1 at hc
    simp only [Nat.zero_add,mul_one] at hc
    exact (hc.trans (hp n m hn.le)).trans
      (le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg hb0 L) (le_max_right C 0)))
  · let v := (n-m)/L
    let r := (n-m)%L
    have hr : r < L := Nat.mod_lt _ hL
    have hn' : n = m+v*L+r := by
      have hd := Nat.div_add_mod (n-m) L
      rw [Nat.mul_comm L ((n-m)/L)] at hd
      dsimp [v,r]
      omega
    have hboundary : G.normalizedCapital x (m+v*L) ≤ max C 0 :=
      (hC (Set.mem_range_self v)).trans (le_max_left C 0)
    calc
      G.normalizedCapital x n ≤
          (b : ℝ)^r * G.normalizedCapital x (m+v*L) := by
        rw [hn']
        exact capital_add_le_card_pow G x _ _
      _ ≤ (b : ℝ)^r * max C 0 :=
        mul_le_mul_of_nonneg_left hboundary (pow_nonneg hb0 r)
      _ ≤ (b : ℝ)^L * max C 0 :=
        mul_le_mul_of_nonneg_right (hp r L hr.le) (le_max_right C 0)
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hb0 m)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.exists_clock_return
#print axioms Agafonov.Algthermo.clock_return_phase
#print axioms Agafonov.Algthermo.position_return_phase
#print axioms Agafonov.Algthermo.exists_affine_cycle_positions
#print axioms Agafonov.Algthermo.capital_bddAbove_of_cycle_bound
