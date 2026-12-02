import Agafonov.Wall1949.WallCyclicWindowLex
import Mathlib.Tactic.NormNum

/-!
# Forced paths in a cyclic de Bruijn word

If a length-n window has value 2^k - 1, and every competing
zero-successor window has already occurred earlier, a de Bruijn word
must append one at each of the next n-k steps. The shift-register
identity and uniqueness of cyclic windows make this forced path
formal. Wall, Normal numbers (1949), Part Three, Section 5.
-/

namespace Agafonov.Wall1949

private theorem wallCyclic_forced_path_step
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D)
    (s k d : ℕ)
    (hk : 1 ≤ k) (hkn : k < n)
    (hroom : s + (n - k) < 2 ^ n)
    (hblock : ∀ t : ℕ, k ≤ t → t < n →
      ∃ r : ℕ, ∃ hr : r < s,
        wallWordIndex 2 n
          (wallCyclicWindow n D ⟨r, by omega⟩) =
            2 ^ (t + 1) - 2)
    (hd : d < n - k)
    (hidx : wallWordIndex 2 n
      (wallCyclicWindow n D ⟨s + d, by omega⟩) =
        2 ^ (k + d) - 1) :
    wallWordIndex 2 n
      (wallCyclicWindow n D ⟨s + d + 1, by omega⟩) =
        2 ^ (k + d + 1) - 1 := by
  let t : Fin (2 ^ n) := ⟨s + d, by omega⟩
  let tNext : Fin (2 ^ n) := ⟨s + d + 1, by omega⟩
  have hnextLt : s + d + 1 < 2 ^ n := by omega
  have hnextFin :
      (⟨(t.val + 1) % (2 ^ n),
        Nat.mod_lt _ (pow_pos (by decide : 0 < (2 : ℕ)) _)⟩ :
        Fin (2 ^ n)) = tNext := by
    apply Fin.ext
    change (s + d + 1) % (2 ^ n) = s + d + 1
    exact Nat.mod_eq_of_lt hnextLt
  have hshift := wallCyclicWindow_succ_value n hn D t
  rw [hnextFin] at hshift
  have hshift' :
      wallWordIndex 2 n (wallCyclicWindow n D tNext) =
        (2 * wallWordIndex 2 n (wallCyclicWindow n D t)) %
          (2 ^ n) +
          (wallPeriodicCycle n D (s + d + n)).val := by
    simpa [t] using hshift
  have hidx' :
      wallWordIndex 2 n (wallCyclicWindow n D t) =
        2 ^ (k + d) - 1 := by
    simpa [t] using hidx
  rw [hidx'] at hshift'
  have hpow : 2 ^ (k + d + 1) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega)
  have htwo : 2 ≤ 2 ^ (k + d + 1) :=
    Nat.le_self_pow (by omega) 2
  have hcalc :
      2 * (2 ^ (k + d) - 1) = 2 ^ (k + d + 1) - 2 := by
    rw [pow_succ]
    omega
  have hbaseLt : 2 ^ (k + d + 1) - 2 < 2 ^ n := by omega
  have hbase :
      (2 * (2 ^ (k + d) - 1)) % (2 ^ n) =
        2 ^ (k + d + 1) - 2 := by
    rw [hcalc, Nat.mod_eq_of_lt hbaseLt]
  rw [hbase] at hshift'
  let b : Fin 2 := wallPeriodicCycle n D (s + d + n)
  have hshift'' :
      wallWordIndex 2 n (wallCyclicWindow n D tNext) =
        (2 ^ (k + d + 1) - 2) + b.val := by
    simpa [b] using hshift'
  by_cases hbzero : b.val = 0
  · obtain ⟨r, hr, hridx⟩ :=
      hblock (k + d) (by omega) (by omega)
    let rFin : Fin (2 ^ n) := ⟨r, by omega⟩
    have hridx' :
        wallWordIndex 2 n (wallCyclicWindow n D rFin) =
          2 ^ (k + d + 1) - 2 := by
      simpa [rFin] using hridx
    have hnextZero :
        wallWordIndex 2 n (wallCyclicWindow n D tNext) =
          2 ^ (k + d + 1) - 2 := by
      rw [hshift'', hbzero]
      omega
    have hsame : rFin = tNext :=
      wallCyclicWindow_injective_of_deBruijn n D hD rFin tNext
        (by rw [hridx', hnextZero])
    have hval := congrArg Fin.val hsame
    change r = s + d + 1 at hval
    omega
  · have hb : b.val = 1 := by
      have hbLt := b.isLt
      omega
    have htarget :
        (2 ^ (k + d + 1) - 2) + 1 =
          2 ^ (k + d + 1) - 1 := by omega
    rw [hb] at hshift''
    rw [htarget] at hshift''
    exact hshift''

/-- Once the window at s is the state 2^k-1, earlier occurrences
of every zero-successor blocker force the successive states
2^(k+d)-1. Wall (1949), Part Three, Section 5, forced path for
the case 1 ≤ k < n. -/
theorem wallCyclic_forced_path
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D)
    (s k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hroom : s + (n - k) < 2 ^ n)
    (hcur : wallWordIndex 2 n
      (wallCyclicWindow n D ⟨s, by omega⟩) = 2 ^ k - 1)
    (hblock : ∀ t : ℕ, k ≤ t → t < n →
      ∃ r : ℕ, ∃ hr : r < s,
        wallWordIndex 2 n
          (wallCyclicWindow n D ⟨r, by omega⟩) =
            2 ^ (t + 1) - 2) :
    ∀ d : ℕ, ∀ hd : d ≤ n - k,
      wallWordIndex 2 n
        (wallCyclicWindow n D ⟨s + d, by omega⟩) =
          2 ^ (k + d) - 1 := by
  intro d
  induction d with
  | zero =>
      intro hd
      simpa using hcur
  | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      exact wallCyclic_forced_path_step n hn D hD s k d hk hkn
        hroom hblock (by omega) hprev

/-- The forced path reaches the all-ones state at its final
position s+n-k. Wall (1949), Part Three, Section 5. -/
theorem wallCyclic_forced_path_root
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D)
    (s k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hroom : s + (n - k) < 2 ^ n)
    (hcur : wallWordIndex 2 n
      (wallCyclicWindow n D ⟨s, by omega⟩) = 2 ^ k - 1)
    (hblock : ∀ t : ℕ, k ≤ t → t < n →
      ∃ r : ℕ, ∃ hr : r < s,
        wallWordIndex 2 n
          (wallCyclicWindow n D ⟨r, by omega⟩) =
            2 ^ (t + 1) - 2) :
    wallWordIndex 2 n
      (wallCyclicWindow n D ⟨s + (n - k), by omega⟩) =
        2 ^ n - 1 := by
  have hpath := wallCyclic_forced_path n hn D hD s k hk hkn
    hroom hcur hblock (n - k) le_rfl
  have hexp : k + (n - k) = n := by omega
  simpa only [hexp] using hpath

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallCyclic_forced_path
#print axioms Agafonov.Wall1949.wallCyclic_forced_path_root
