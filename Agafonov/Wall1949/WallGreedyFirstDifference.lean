import Agafonov.Wall1949.WallGreedyRotatedWindows
import Agafonov.Wall1949.WallGreedyBitWitness
import Agafonov.Wall1949.WallCyclicWindowLex

/-!
# First-difference reduction for Wall's rotated greedy cycle

This module proves the wrap case of the first-difference comparison
in Wall, Normal numbers (1949), Part Three, Section 5. The common
prefix identifies the window state at the first differing position.
A zero greedy bit supplies a previously visited odd successor; cyclic
de Bruijn uniqueness forces its visit index into the initial segment,
where the binary predecessor calculation identifies the wrap blocker.
-/

namespace Agafonov.Wall1949

private theorem wallGreedyFirstDifference_nat_lt_pow (n : ℕ) :
    n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hp : 0 < 2 ^ n :=
        pow_pos (by decide : 0 < (2 : ℕ)) _
      calc
        n + 1 ≤ 2 ^ n := by omega
        _ < 2 ^ (n + 1) := by
          rw [pow_succ]
          omega

private theorem wallGreedyFirstDifference_modulus
    (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
      change 2 ^ (k + 1) = 2 * 2 ^ k
      rw [pow_succ]
      ring

/-- Windows ending strictly before the first differing position are
identical. The proof compares their canonical finite indices rather
than rewriting under the dependent proof field of Fin. Wall (1949),
Part Three, Section 5. -/
private theorem wallGreedy_first_difference_window_eq
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (j p : Fin (2 ^ n))
    (hp : p.val + n ≤ j.val)
    (hprefix : ∀ i : Fin (2 ^ n), i < j →
      D i = wallGreedyRotated n hn i) :
    wallCyclicWindow n D p =
      wallCyclicWindow n (wallGreedyRotated n hn) p := by
  funext t
  have hpos : p.val + t.val < j.val := by
    have ht := t.isLt
    omega
  have hlt : p.val + t.val < 2 ^ n :=
    lt_trans hpos j.isLt
  have hfin :
      (⟨(p.val + t.val) % (2 ^ n),
        Nat.mod_lt _ (pow_pos (by decide : 0 < (2 : ℕ)) _)⟩ :
          Fin (2 ^ n)) =
        ⟨p.val + t.val, hlt⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hlt)
  have hDval :
      wallPeriodicCycle n D (p.val + t.val) =
        D ⟨p.val + t.val, hlt⟩ := by
    unfold wallPeriodicCycle
    exact congrArg D hfin
  have hGval :
      wallPeriodicCycle n (wallGreedyRotated n hn)
          (p.val + t.val) =
        wallGreedyRotated n hn ⟨p.val + t.val, hlt⟩ := by
    unfold wallPeriodicCycle
    exact congrArg (wallGreedyRotated n hn) hfin
  change
    wallPeriodicCycle n D (p.val + t.val) =
      wallPeriodicCycle n (wallGreedyRotated n hn)
        (p.val + t.val)
  calc
    wallPeriodicCycle n D (p.val + t.val) =
        D ⟨p.val + t.val, hlt⟩ := hDval
    _ = wallGreedyRotated n hn ⟨p.val + t.val, hlt⟩ :=
      hprefix ⟨p.val + t.val, hlt⟩ hpos
    _ = wallPeriodicCycle n (wallGreedyRotated n hn)
          (p.val + t.val) := hGval.symm

/-- If two cyclic words agree before position j, then their windows
starting at j-n agree. This is the common-prefix part of Wall's
first-difference comparison (1949), Part Three, Section 5. -/
theorem wallGreedy_first_difference_prefix_window
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (j : Fin (2 ^ n)) (hjn : n ≤ j.val)
    (hprefix : ∀ i : Fin (2 ^ n), i < j →
      D i = wallGreedyRotated n hn i) :
    wallCyclicWindow n D
        ⟨j.val - n, by omega⟩ =
      wallCyclicWindow n (wallGreedyRotated n hn)
        ⟨j.val - n, by omega⟩ := by
  let p : Fin (2 ^ n) := ⟨j.val - n, by omega⟩
  have hp : p.val + n ≤ j.val := by
    dsimp [p]
    omega
  simpa [p] using
    wallGreedy_first_difference_window_eq n hn D j p hp hprefix

/-- The common-prefix window at j-n encodes the greedy state at time
j. This is the state-identification step in Wall (1949), Part Three,
Section 5. -/
theorem wallGreedy_first_difference_prefix_window_value
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (j : Fin (2 ^ n)) (hjn : n ≤ j.val)
    (hprefix : ∀ i : Fin (2 ^ n), i < j →
      D i = wallGreedyRotated n hn i) :
    wallWordIndex 2 n
      (wallCyclicWindow n D ⟨j.val - n, by omega⟩) =
        (wallGreedy n j.val).val := by
  let p : Fin (2 ^ n) := ⟨j.val - n, by omega⟩
  have hwindow :=
    wallGreedy_first_difference_prefix_window n hn D j hjn hprefix
  have hindex := congrArg (wallWordIndex 2 n) hwindow
  have hsum : n + p.val = j.val := by
    dsimp [p]
    omega
  have hstart : (n + p.val) % 2 ^ n = j.val := by
    rw [hsum, Nat.mod_eq_of_lt j.isLt]
  rw [wallGreedyRotated_window_value n hn p, hstart] at hindex
  simpa [p] using hindex

/-- The rejected odd successor exists even at the closing position
of the greedy period. At the last position it is the initial state
1, revisited at time 1. Wall (1949), Section 5. -/
private theorem wallGreedy_odd_visited_of_bit_zero_period
    (n : ℕ) (hn : 1 ≤ n) (j : ℕ)
    (hj : j < 2 ^ n)
    (hG : wallGreedyRotated n hn ⟨j, hj⟩ = 0) :
    ∃ k : ℕ, k ≤ j ∧
      (wallGreedy n k).val =
        (2 * (wallGreedy n j).val + 1) % 2 ^ n := by
  let M : ℕ := 2 ^ n
  let H : ℕ := 2 ^ (n - 1)
  by_cases hnext : j + 1 < M
  · have hG' :
        wallGreedyRotated n hn ⟨j, by omega⟩ = 0 := by
      have hfin : (⟨j, hj⟩ : Fin M) = ⟨j, by omega⟩ :=
        Fin.ext rfl
      rw [← hfin]
      exact hG
    exact wallGreedy_odd_visited_of_bit_zero n hn j hnext hG'
  · have hjlast : j + 1 = M := by omega
    have hjval : j = M - 1 := by omega
    have hstate : (wallGreedy n j).val = H := by
      rw [hjval]
      exact wallGreedy_last n hn
    have hmodulus : M = 2 * H := by
      dsimp [M, H]
      exact wallGreedyFirstDifference_modulus n hn
    have hMgt : 1 < 2 * H := by
      have hH : 0 < H :=
        pow_pos (by decide : 0 < (2 : ℕ)) _
      omega
    have hodd :
        (2 * (wallGreedy n j).val + 1) % M = 1 := by
      rw [hstate, hmodulus]
      calc
        (2 * H + 1) % (2 * H) =
            ((2 * H) % (2 * H) + 1 % (2 * H)) % (2 * H) := by
              rw [Nat.add_mod]
        _ = 1 := by simp [Nat.mod_eq_of_lt hMgt]
    have hone : (wallGreedy n 1).val = 1 :=
      wallGreedy_initial_values n n le_rfl 1 (by omega)
    exact ⟨1, by omega, by rw [hone]; exact hodd.symm⟩

/--
The wrap case of the first-difference comparison in Wall (1949),
Part Three, Section 5.

If the first differing digit is zero in the rotated greedy word and
one in the competing de Bruijn word, the greedy state at that position
is the wrap blocker w_k, for some 1 ≤ k < n. The next competing window
has the all-ones-prefix index 2^k-1.
-/
theorem wallGreedy_first_difference_wrap
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D)
    (j : Fin (2 ^ n))
    (hjn : n ≤ j.val)
    (hprefix : ∀ i : Fin (2 ^ n), i < j →
      D i = wallGreedyRotated n hn i)
    (hG : wallGreedyRotated n hn j = 0)
    (hDj : D j = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
      (wallGreedy n j.val).val =
        2 ^ (n - 1) + 2 ^ (k - 1) - 1 ∧
      wallWordIndex 2 n
        (wallCyclicWindow n D
          ⟨j.val - n + 1, by omega⟩) = 2 ^ k - 1 := by
  let M : ℕ := 2 ^ n
  let H : ℕ := 2 ^ (n - 1)
  let v : ℕ := (wallGreedy n j.val).val
  let p : Fin M := ⟨j.val - n, by omega⟩
  let q : Fin M := ⟨j.val - n + 1, by omega⟩
  have hMpos : 0 < M := by
    dsimp [M]
    exact pow_pos (by decide : 0 < (2 : ℕ)) _
  have hMgt : 1 < M := by
    have hnlt := wallGreedyFirstDifference_nat_lt_pow n
    dsimp [M]
    omega
  have hmodulus : M = 2 * H := by
    dsimp [M, H]
    exact wallGreedyFirstDifference_modulus n hn
  have hdiv : 2 ∣ M := by
    rw [hmodulus]
    exact ⟨H, rfl⟩
  have hMEven : M % 2 = 0 := by
    rw [hmodulus]
    simp
  have hprevIndex :
      wallWordIndex 2 n (wallCyclicWindow n D p) = v := by
    simpa [p, v] using
      wallGreedy_first_difference_prefix_window_value
        n hn D j hjn hprefix
  have hnextFin :
      (⟨(p.val + 1) % M, Nat.mod_lt _ hMpos⟩ : Fin M) = q := by
    apply Fin.ext
    dsimp [p, q]
    exact Nat.mod_eq_of_lt (by omega)
  have hsum : p.val + n = j.val := by
    dsimp [p]
    omega
  have hperiodic_at_j : wallPeriodicCycle n D j.val = D j := by
    unfold wallPeriodicCycle
    exact congrArg D (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  have hbit :
      (wallPeriodicCycle n D (p.val + n)).val = 1 := by
    rw [hsum, hperiodic_at_j, hDj]
    rfl
  have hshift := wallCyclicWindow_succ_value n hn D p
  rw [hnextFin, hprevIndex, hbit] at hshift
  have hremEven : ((2 * v) % M) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ hdiv]
    omega
  have hremLt : (2 * v) % M + 1 < M := by
    have hlt := Nat.mod_lt (2 * v) hMpos
    omega
  have hmodadd : (2 * v) % M + 1 = (2 * v + 1) % M := by
    calc
      (2 * v) % M + 1 = ((2 * v) % M + 1) % M :=
        (Nat.mod_eq_of_lt hremLt).symm
      _ = (2 * v + 1) % M := by
        have hleft := Nat.add_mod ((2 * v) % M) 1 M
        have hright := Nat.add_mod (2 * v) 1 M
        rw [hleft, hright]
        simp only [Nat.mod_mod, Nat.mod_eq_of_lt hMgt]
  have hnextIndex :
      wallWordIndex 2 n (wallCyclicWindow n D q) =
        (2 * v + 1) % M :=
    hshift.trans hmodadd
  obtain ⟨k, hkj, hkv⟩ :=
    wallGreedy_odd_visited_of_bit_zero_period n hn j.val j.isLt hG
  have hklt : k < M := lt_of_le_of_lt hkj j.isLt
  have hoddEq :
      (2 * v + 1) % M = (wallGreedy n k).val := by
    simpa [v, M] using hkv.symm
  have hkn : k < n := by
    by_contra hnot
    have hnk : n ≤ k := by omega
    let r : Fin M := ⟨k - n, by omega⟩
    have hrWindow :
        wallCyclicWindow n D r =
          wallCyclicWindow n (wallGreedyRotated n hn) r :=
      wallGreedy_first_difference_window_eq n hn D j r
        (by dsimp [r]; omega) hprefix
    have hrIndex := congrArg (wallWordIndex 2 n) hrWindow
    have hrstart : (n + r.val) % M = k := by
      rw [show n + r.val = k by dsimp [r]; omega,
        Nat.mod_eq_of_lt hklt]
    rw [wallGreedyRotated_window_value n hn r, hrstart] at hrIndex
    have hsame :
        wallWordIndex 2 n (wallCyclicWindow n D q) =
          wallWordIndex 2 n (wallCyclicWindow n D r) := by
      calc
        wallWordIndex 2 n (wallCyclicWindow n D q) =
            (2 * v + 1) % M := hnextIndex
        _ = (wallGreedy n k).val := hoddEq
        _ = wallWordIndex 2 n (wallCyclicWindow n D r) :=
          hrIndex.symm
    have hstarts :=
      wallCyclicWindow_injective_of_deBruijn n D hD q r hsame
    have hvals := congrArg Fin.val hstarts
    dsimp [q, r] at hvals
    omega
  have hkpos : 0 < k := by
    by_contra hnot
    have hkzero : k = 0 := by omega
    subst k
    have hparity : ((2 * v + 1) % M) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ hdiv]
      omega
    have hzero : (wallGreedy n 0).val = 0 := rfl
    have heq := congrArg (fun a : ℕ => a % 2) hkv
    rw [hzero, Nat.zero_mod, hparity] at heq
    omega
  have hinit :
      (wallGreedy n k).val = 2 ^ k - 1 :=
    wallGreedy_initial_values n n le_rfl k (by omega)
  have hoddValue :
      (2 * v + 1) % M = 2 ^ k - 1 :=
    hoddEq.trans hinit
  let qdiv : ℕ := (2 * v + 1) / M
  have hdivision : 2 ^ k - 1 + M * qdiv = 2 * v + 1 := by
    have h := Nat.mod_add_div (2 * v + 1) M
    rw [hoddValue] at h
    simpa [qdiv] using h
  have hvlt : v < M := by
    have h1 := (wallGreedy n j.val).isLt
    have h2 := wallGreedyFirstDifference_modulus n hn
    dsimp [v, M]
    omega
  have hqdivLt : qdiv < 3 := by
    dsimp [qdiv]
    apply (Nat.div_lt_iff_lt_mul hMpos).2
    omega
  have hkpowLower : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k :=
        pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hkpos
  have hspos : 0 < 2 ^ k - 1 := by omega
  have hqdivNeTwo : qdiv ≠ 2 := by
    intro hq
    rw [hq] at hdivision
    omega
  have hqdivLeOne : qdiv ≤ 1 := by omega
  have hKpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hexp : k - 1 + 1 = k := by omega
    calc
      2 ^ k = 2 ^ (k - 1 + 1) :=
        congrArg (fun e : ℕ => 2 ^ e) hexp.symm
      _ = 2 ^ (k - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (k - 1) := by ring
  have hlowInit :
      (wallGreedy n (k - 1)).val = 2 ^ (k - 1) - 1 :=
    wallGreedy_initial_values n n le_rfl (k - 1) (by omega)
  have hkm1lt : k - 1 < M := by
    have hnlt := wallGreedyFirstDifference_nat_lt_pow n
    dsimp [M]
    omega
  have hqdivNotZero : qdiv ≠ 0 := by
    intro hq
    have hdivisionZero := hdivision
    rw [hq] at hdivisionZero
    have hlowValue : v = 2 ^ (k - 1) - 1 := by
      rw [hKpow] at hdivisionZero
      omega
    have hstateEq :
        (wallGreedy n j.val).val =
          (wallGreedy n (k - 1)).val := by
      exact hlowValue.trans hlowInit.symm
    have hindexEq :=
      wallGreedy_index_eq_of_val_eq n hn j.val (k - 1)
        j.isLt hkm1lt hstateEq
    omega
  have hqdivLtTwo : qdiv < 2 := by
    have hMpos : 0 < M := by
      dsimp [M]
      positivity
    dsimp [qdiv]
    exact (Nat.div_lt_iff_lt_mul hMpos).2 (by omega)
  have hqdivOne : qdiv = 1 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp hqdivLtTwo)
      (Nat.pos_of_ne_zero hqdivNotZero)
  have hhighValue : v = H + 2 ^ (k - 1) - 1 := by
    have hdivisionOne := hdivision
    rw [hqdivOne, hKpow, hmodulus] at hdivisionOne
    omega
  have hstateValue :
      v = 2 ^ (n - 1) + 2 ^ (k - 1) - 1 := by
    simpa [H] using hhighValue
  have hwindowValue :
      wallWordIndex 2 n (wallCyclicWindow n D q) = 2 ^ k - 1 := by
    calc
      wallWordIndex 2 n (wallCyclicWindow n D q) =
          (2 * v + 1) % M := hnextIndex
      _ = (wallGreedy n k).val := hoddEq
      _ = 2 ^ k - 1 := hinit
  refine ⟨k, hkpos, hkn, ?_, ?_⟩
  · simpa [v] using hstateValue
  · simpa [q] using hwindowValue

#print axioms Agafonov.Wall1949.wallGreedy_first_difference_prefix_window
#print axioms Agafonov.Wall1949.wallGreedy_first_difference_prefix_window_value
#print axioms Agafonov.Wall1949.wallGreedy_first_difference_wrap

end Agafonov.Wall1949
