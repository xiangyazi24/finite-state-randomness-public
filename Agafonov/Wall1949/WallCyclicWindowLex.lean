import Agafonov.Wall1949.WallDeBruijnConcat
import Agafonov.Wall1949.WallGreedyOrbit
import Agafonov.Wall1949.WallGreedyExtremal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lexicographic bridges for cyclic de Bruijn words

The wrapped-window shift identity is the binary shift-register
recurrence from Wall (1949), Section 4. Injectivity of the binary
word index identifies equal windows. The first-difference order and
bitwise complement lemmas provide the lexicographic bridges used
in the extremality argument of Section 5.
-/

namespace Agafonov.Wall1949

/-- Splitting off the most significant digit in the binary word index.
Wall (1949), Section 4, binary shift-register convention. -/
private theorem wallCyclicWindowLex_wordIndex_head
    (k : ℕ) (w : Fin (k + 1) → Fin 2) :
    wallWordIndex 2 (k + 1) w =
      (w 0).val * 2 ^ k +
        wallWordIndex 2 k (fun i : Fin k => w i.succ) := by
  have hs (i : Fin k) :
      k + 1 - (i.succ.val + 1) = k - (i.val + 1) := by
    simp only [Fin.val_succ]
    omega
  unfold wallWordIndex
  rw [Fin.sum_univ_succ]
  simp_rw [hs]
  simp

private theorem wallCyclicWindowLex_wordIndex_lt_pow
    (k : ℕ) (w : Fin k → Fin 2) :
    wallWordIndex 2 k w < 2 ^ k := by
  induction k with
  | zero =>
      simp [wallWordIndex]
  | succ k ih =>
      have htail :
          wallWordIndex 2 k (fun i : Fin k => w i.succ) < 2 ^ k :=
        ih (fun i : Fin k => w i.succ)
      have hpowpos : 0 < 2 ^ k :=
        pow_pos (by decide : 0 < (2 : ℕ)) _
      have hhead :
          (w 0).val = 0 ∨ (w 0).val = 1 := by
        omega
      rw [wallCyclicWindowLex_wordIndex_head]
      rw [pow_succ]
      rcases hhead with hzero | hone
      · simp only [hzero, Nat.zero_mul, Nat.zero_add]
        omega
      · simp only [hone, Nat.one_mul]
        omega

/-- Appending a binary digit at the right multiplies the old binary
index by two and adds that digit. Wall (1949), Section 4. -/
private theorem wallCyclicWindowLex_wordIndex_snoc
    (k : ℕ) (w : Fin k → Fin 2) (b : Fin 2) :
    wallWordIndex 2 (k + 1) (Fin.snoc w b) =
      2 * wallWordIndex 2 k w + b.val := by
  classical
  unfold wallWordIndex
  rw [Fin.sum_univ_castSucc]
  have hexp (i : Fin k) :
      k + 1 - (i.val + 1) =
        (k - (i.val + 1)) + 1 := by
    omega
  simp only [Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero]
  simp_rw [hexp, pow_succ, ← mul_assoc]
  rw [← Finset.sum_mul]
  ring

/-- Periodic extension is unchanged when a period is first removed
from the left-hand summand of a position. -/
private theorem wallCyclicWindowLex_periodic_mod_add
    (n : ℕ) (D : Fin (2 ^ n) → Fin 2) (a b : ℕ) :
    wallPeriodicCycle n D (a % (2 ^ n) + b) =
      wallPeriodicCycle n D (a + b) := by
  unfold wallPeriodicCycle
  apply congrArg D
  apply Fin.ext
  change
    (a % (2 ^ n) + b) % (2 ^ n) =
      (a + b) % (2 ^ n)
  rw [Nat.add_mod, Nat.add_mod]
  simp

/-- The next wrapped n-window is obtained by dropping the first
digit and appending the periodic digit at position t+n. Its binary
index is the shift-register update. Wall (1949), Section 4. -/
theorem wallCyclicWindow_succ_value
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2) (t : Fin (2 ^ n)) :
    wallWordIndex 2 n
        (wallCyclicWindow n D
          ⟨(t.val + 1) % 2 ^ n,
            Nat.mod_lt _ (pow_pos (by decide : 0 < (2 : ℕ)) _)⟩) =
      (2 * wallWordIndex 2 n (wallCyclicWindow n D t)) % 2 ^ n +
        (wallPeriodicCycle n D (t.val + n)).val := by
  cases n with
  | zero =>
      omega
  | succ k =>
      let t' : Fin (2 ^ (k + 1)) :=
        ⟨(t.val + 1) % 2 ^ (k + 1),
          Nat.mod_lt _ (pow_pos (by decide : 0 < (2 : ℕ)) _)⟩
      let tail : Fin k → Fin 2 :=
        fun i => wallCyclicWindow (k + 1) D t i.succ
      let lastBit : Fin 2 :=
        wallPeriodicCycle (k + 1) D (t.val + (k + 1))
      have hwindow :
          wallCyclicWindow (k + 1) D t' =
            Fin.snoc tail lastBit := by
        funext i
        cases i using Fin.lastCases with
        | last =>
            rw [Fin.snoc_last]
            calc
              wallPeriodicCycle (k + 1) D (t'.val + k) =
                  wallPeriodicCycle (k + 1) D
                    (((t.val + 1) % 2 ^ (k + 1)) + k) := rfl
              _ = wallPeriodicCycle (k + 1) D (t.val + 1 + k) :=
                wallCyclicWindowLex_periodic_mod_add
                  (k + 1) D (t.val + 1) k
              _ = wallPeriodicCycle (k + 1) D (t.val + (k + 1)) := by
                congr 1
                omega
        | cast i =>
            simp only [wallCyclicWindow, Fin.snoc_castSucc,
              Fin.val_castSucc]
            calc
              wallPeriodicCycle (k + 1) D (t'.val + i.val) =
                  wallPeriodicCycle (k + 1) D
                    (((t.val + 1) % 2 ^ (k + 1)) + i.val) := rfl
              _ = wallPeriodicCycle (k + 1) D (t.val + 1 + i.val) :=
                wallCyclicWindowLex_periodic_mod_add
                  (k + 1) D (t.val + 1) i.val
              _ = wallPeriodicCycle (k + 1) D (t.val + (i.val + 1)) := by
                congr 1
                omega
      have hcurrent :
          wallWordIndex 2 (k + 1) (wallCyclicWindow (k + 1) D t) =
            (wallCyclicWindow (k + 1) D t 0).val * 2 ^ k +
              wallWordIndex 2 k tail := by
        change
          wallWordIndex 2 (k + 1) (wallCyclicWindow (k + 1) D t) =
            (wallCyclicWindow (k + 1) D t 0).val * 2 ^ k +
              wallWordIndex 2 k
                (fun i : Fin k => wallCyclicWindow (k + 1) D t i.succ)
        exact wallCyclicWindowLex_wordIndex_head k
          (wallCyclicWindow (k + 1) D t)
      have hnext :
          wallWordIndex 2 (k + 1) (wallCyclicWindow (k + 1) D t') =
            2 * wallWordIndex 2 k tail + lastBit.val := by
        rw [hwindow]
        exact wallCyclicWindowLex_wordIndex_snoc k tail lastBit
      have htailBound :
          wallWordIndex 2 k tail < 2 ^ k :=
        wallCyclicWindowLex_wordIndex_lt_pow k tail
      have htailDouble :
          2 * wallWordIndex 2 k tail < 2 ^ (k + 1) := by
        rw [pow_succ]
        nlinarith
      have hheadCases :
          (wallCyclicWindow (k + 1) D t 0).val = 0 ∨
            (wallCyclicWindow (k + 1) D t 0).val = 1 := by
        omega
      have hmod :
          (2 * ((wallCyclicWindow (k + 1) D t 0).val * 2 ^ k +
            wallWordIndex 2 k tail)) % 2 ^ (k + 1) =
              2 * wallWordIndex 2 k tail := by
        rcases hheadCases with hzero | hone
        · rw [hzero]
          simp only [Nat.zero_mul, Nat.zero_add]
          exact Nat.mod_eq_of_lt htailDouble
        · rw [hone, Nat.one_mul]
          have heq :
              2 * (2 ^ k + wallWordIndex 2 k tail) =
                2 ^ (k + 1) + 2 * wallWordIndex 2 k tail := by
            rw [pow_succ]
            ring
          rw [heq, Nat.add_mod, Nat.mod_self]
          simp only [Nat.zero_add]
          rw [Nat.mod_eq_of_lt htailDouble,
            Nat.mod_eq_of_lt htailDouble]
      rw [hnext, hcurrent, hmod]

/-- The binary word index is injective: the leading digit and the
index of the remaining suffix are recovered successively.
Wall (1949), Section 4, binary expansion convention. -/
private theorem wallCyclicWindowLex_wordIndex_injective
    (n : ℕ) :
    Function.Injective (wallWordIndex 2 n) := by
  induction n with
  | zero =>
      intro u v _h
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      intro u v huv
      have huTail :
          wallWordIndex 2 k (fun i : Fin k => u i.succ) < 2 ^ k :=
        wallCyclicWindowLex_wordIndex_lt_pow k (fun i : Fin k => u i.succ)
      have hvTail :
          wallWordIndex 2 k (fun i : Fin k => v i.succ) < 2 ^ k :=
        wallCyclicWindowLex_wordIndex_lt_pow k (fun i : Fin k => v i.succ)
      have huHead : (u 0).val = 0 ∨ (u 0).val = 1 := by
        omega
      have hvHead : (v 0).val = 0 ∨ (v 0).val = 1 := by
        omega
      have huv' := huv
      rw [wallCyclicWindowLex_wordIndex_head,
        wallCyclicWindowLex_wordIndex_head] at huv'
      have hhead : u 0 = v 0 := by
        rcases huHead with huzero | huone
        · rcases hvHead with hvzero | hvone
          · apply Fin.ext
            omega
          · simp only [huzero, hvone, Nat.zero_mul,
              Nat.one_mul, Nat.zero_add] at huv'
            omega
        · rcases hvHead with hvzero | hvone
          · simp only [huone, hvzero, Nat.zero_mul,
              Nat.one_mul, Nat.zero_add] at huv'
            omega
          · apply Fin.ext
            omega
      have htailEq :
          wallWordIndex 2 k (fun i : Fin k => u i.succ) =
            wallWordIndex 2 k (fun i : Fin k => v i.succ) := by
        rw [hhead] at huv'
        omega
      have htail :
          (fun i : Fin k => u i.succ) =
            (fun i : Fin k => v i.succ) :=
        ih htailEq
      funext i
      cases i using Fin.cases with
      | zero => exact hhead
      | succ j => exact congrFun htail j

/-- Equal binary indices give equal wrapped n-windows, hence equal
cyclic starts in a de Bruijn cycle. Wall (1949), Section 5. -/
theorem wallCyclicWindow_injective_of_deBruijn
    (n : ℕ) (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D)
    (s t : Fin (2 ^ n))
    (h : wallWordIndex 2 n (wallCyclicWindow n D s) =
      wallWordIndex 2 n (wallCyclicWindow n D t)) :
    s = t := by
  have hwindow :
      wallCyclicWindow n D s = wallCyclicWindow n D t :=
    wallCyclicWindowLex_wordIndex_injective n h
  obtain ⟨u, hu, huniq⟩ := hD (wallCyclicWindow n D s)
  exact (huniq s rfl).trans (huniq t hwindow.symm).symm

/-- Lexicographic non-strict order on words read from their first
coordinate to their last. Wall (1949), Section 5, lexicographic
comparison of rooted cyclic words. -/
def wallLexLE (M : ℕ) (D G : Fin M → Fin 2) : Prop :=
  D = G ∨
    ∃ j : Fin M,
      (∀ i : Fin M, i < j → D i = G i) ∧ D j < G j

private theorem wallLexLE_at_first_difference
    (M : ℕ) (D G : Fin M → Fin 2) (j : Fin M)
    (hfirst : D j ≠ G j)
    (hbefore : ∀ i : Fin M, i < j → D i = G i) :
    wallLexLE M D G ↔ D j < G j := by
  constructor
  · intro h
    rcases h with heq | ⟨k, hprefix, hlt⟩
    · exact False.elim (hfirst (congrFun heq j))
    · by_cases hkj : k = j
      · rw [hkj] at hlt
        exact hlt
      · by_cases hkjlt : k < j
        · have heq' := hbefore k hkjlt
          rw [heq'] at hlt
          exact False.elim (lt_irrefl _ hlt)
        · have hjk : j < k := by omega
          exact False.elim (hfirst (hprefix j hjk))
  · intro h
    exact Or.inr ⟨j, hbefore, h⟩

/-- For distinct words, the least coordinate at which they differ
decides their lexicographic order. Wall (1949), Section 5,
lexicographic comparison of rooted cyclic words. -/
theorem wallLexLE_of_first_difference
    (M : ℕ) (D G : Fin M → Fin 2) (hDG : D ≠ G) :
    ∃ j : Fin M,
      (∀ i : Fin M, i < j → D i = G i) ∧
        (wallLexLE M D G ↔ D j < G j) := by
  classical
  let S : Finset (Fin M) :=
    Finset.univ.filter (fun i => D i ≠ G i)
  have hS : S.Nonempty := by
    by_contra hEmpty
    have hEq : D = G := by
      funext i
      by_contra hne
      exact hEmpty ⟨i, by simp [S, hne]⟩
    exact hDG hEq
  obtain ⟨j, hjS, hmin⟩ :=
    Finset.exists_min_image S (fun i : Fin M => i) hS
  have hfirst : D j ≠ G j :=
    (Finset.mem_filter.mp hjS).2
  have hbefore : ∀ i : Fin M, i < j → D i = G i := by
    intro i hij
    by_contra hne
    have hiS : i ∈ S := by simp [S, hne]
    have hji := hmin i hiS
    omega
  exact ⟨j, hbefore,
    wallLexLE_at_first_difference M D G j hfirst hbefore⟩

/-- Complementing a binary digit is an involution.
Wall (1949), Section 5, complemented de Bruijn cycles. -/
private theorem wallCyclicWindowLex_bit_complement_involutive
    (b : Fin 2) :
    1 - (1 - b) = b := by
  apply Fin.ext
  have hb : (1 - b).val = 1 - b.val :=
    Fin.sub_val_of_le (by omega)
  have hbb : (1 - (1 - b)).val = 1 - (1 - b).val :=
    Fin.sub_val_of_le (by omega)
  rw [hbb, hb]
  omega

/-- Complementation reverses the order of the two binary digits.
Wall (1949), Section 5, largest and smallest cycles. -/
private theorem wallCyclicWindowLex_bit_complement_lt
    (a b : Fin 2) :
    (1 - b) < (1 - a) ↔ a < b := by
  have ha : (1 - a).val = 1 - a.val :=
    Fin.sub_val_of_le (by omega)
  have hb : (1 - b).val = 1 - b.val :=
    Fin.sub_val_of_le (by omega)
  simp only [Fin.lt_def, ha, hb]
  omega

private theorem wallCyclicWindowLex_complement_window
    (n : ℕ) (D : Fin (2 ^ n) → Fin 2)
    (t : Fin (2 ^ n)) :
    wallCyclicWindow n (fun i => 1 - D i) t =
      fun j => 1 - wallCyclicWindow n D t j := by
  funext j
  simp [wallCyclicWindow, wallPeriodicCycle]

/-- Bitwise complementation preserves the cyclic de Bruijn property.
Wall (1949), Section 5, complemented cycles. -/
theorem wallCyclicDeBruijn_complement
    (n : ℕ) (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D) :
    IsCyclicDeBruijn n (fun i => 1 - D i) := by
  intro w
  obtain ⟨t, ht, huniq⟩ := hD (fun j => 1 - w j)
  refine ⟨t, ?_, ?_⟩
  · funext j
    rw [wallCyclicWindowLex_complement_window]
    have hj := congrFun ht j
    calc
      1 - wallCyclicWindow n D t j = 1 - (1 - w j) := by rw [hj]
      _ = w j :=
        wallCyclicWindowLex_bit_complement_involutive (w j)
  · intro s hs
    have hsD :
        wallCyclicWindow n D s = fun j => 1 - w j := by
      funext j
      have hj : 1 - wallCyclicWindow n D s j = w j := by
        have hh := congrFun hs j
        rw [wallCyclicWindowLex_complement_window] at hh
        exact hh
      calc
        wallCyclicWindow n D s j =
            1 - (1 - wallCyclicWindow n D s j) :=
          (wallCyclicWindowLex_bit_complement_involutive _).symm
        _ = 1 - w j := by rw [hj]
    exact huniq s hsD

/-- Complementing both words reverses lexicographic order.
Wall (1949), Section 5, the complemented smallest-cycle statement. -/
theorem wallLexLE_complement
    (M : ℕ) (D G : Fin M → Fin 2) :
    wallLexLE M D G ↔
      wallLexLE M (fun i => 1 - G i) (fun i => 1 - D i) := by
  constructor
  · intro h
    rcases h with heq | ⟨j, hprefix, hlt⟩
    · left
      funext i
      exact congrArg (fun b : Fin 2 => 1 - b) (congrFun heq i).symm
    · right
      refine ⟨j, ?_, ?_⟩
      · intro i hij
        exact congrArg (fun b : Fin 2 => 1 - b)
          (hprefix i hij).symm
      · exact
          (wallCyclicWindowLex_bit_complement_lt (D j) (G j)).2 hlt
  · intro h
    rcases h with heq | ⟨j, hprefix, hlt⟩
    · left
      funext i
      have hi := congrFun heq i
      calc
        D i = 1 - (1 - D i) :=
          (wallCyclicWindowLex_bit_complement_involutive (D i)).symm
        _ = 1 - (1 - G i) := by rw [hi.symm]
        _ = G i :=
          wallCyclicWindowLex_bit_complement_involutive (G i)
    · right
      refine ⟨j, ?_, ?_⟩
      · intro i hij
        have hi := hprefix i hij
        calc
          D i = 1 - (1 - D i) :=
            (wallCyclicWindowLex_bit_complement_involutive (D i)).symm
          _ = 1 - (1 - G i) := by
            simp only [] at hi ⊢
            rw [hi.symm]
          _ = G i :=
            wallCyclicWindowLex_bit_complement_involutive (G i)
      · exact
          (wallCyclicWindowLex_bit_complement_lt (D j) (G j)).1 hlt

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallCyclicWindow_succ_value
#print axioms Agafonov.Wall1949.wallCyclicWindow_injective_of_deBruijn
#print axioms Agafonov.Wall1949.wallLexLE_of_first_difference
#print axioms Agafonov.Wall1949.wallCyclicDeBruijn_complement
#print axioms Agafonov.Wall1949.wallLexLE_complement
