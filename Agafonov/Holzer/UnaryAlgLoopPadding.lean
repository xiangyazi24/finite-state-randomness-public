import Agafonov.Holzer.UnaryAlgInitState
import Agafonov.Holzer.UnaryAlgLoopTotal
import Mathlib.Tactic.Ring

/-!
# A cutoff for storing a totalized diagonal table

The reverse-search state count gives a bound on the number of bits needed to encode the
totalized table. At the resulting cutoff, one total code works for every admitted width
and tape length in Holzer's Theorem 17.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Diag Agafonov.Holzer.Sim

private def dfsStateEquiv (Q b : ℕ) :
    DState Q b ≃ Option Bool ⊕ ((Fin Q ⊕ Fin Q) ⊕ ((Fin Q × Fin (b + 1)) ⊕ (Fin Q × Fin b))) where
  toFun
    | .init => .inl none
    | .yes => .inl (some true)
    | .no => .inl (some false)
    | .enter s => .inr (.inl (.inl s))
    | .testL s => .inr (.inl (.inr s))
    | .scan s i => .inr (.inr (.inl (s, i)))
    | .probe s i => .inr (.inr (.inr (s, i)))
  invFun
    | .inl none => .init
    | .inl (some true) => .yes
    | .inl (some false) => .no
    | .inr (.inl (.inl s)) => .enter s
    | .inr (.inl (.inr s)) => .testL s
    | .inr (.inr (.inl (s, i))) => .scan s i
    | .inr (.inr (.inr (s, i))) => .probe s i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | x
    · rcases a with _ | b
      · rfl
      · cases b <;> rfl
    · rcases x with x | x
      · cases x <;> rfl
      · rcases x with ⟨s, i⟩ | ⟨s, i⟩ <;> rfl

/-- The reverse-search control has three distinguished states, three sets of `Q`
states, and two sets of `Q * b` states (Holzer, 2002, Theorem 17). -/
theorem dfsState_card (Q b : ℕ) : Fintype.card (DState Q b) = 3 + 3 * Q + 2 * Q * b := by
  rw [Fintype.card_congr (dfsStateEquiv Q b)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-- State count of totalization of a `k`-head `q`-state table in Holzer's Theorem 17. -/
def totalStateCount (k q : ℕ) : ℕ := 3 + 3 * (q + 1) + 2 * (q + 1) * ((q + 1) * 3 ^ k)

/-- The totalized table has the indicated reverse-search state count
(Holzer, 2002, Theorem 17). -/
theorem totalTab_count {k : ℕ} (t : Tab k) : (totalTab t).q = totalStateCount k t.q := by
  change Fintype.card (DState (t.q + 1) ((t.q + 1) * 3 ^ k)) = _
  exact dfsState_card _ _

/-- The width cutoff for the diagonal simulation with a stored totalized code
(Holzer, 2002, Theorem 17). Zero-state tables use the original cutoff. -/
def paddedCutoff (n B e : ℕ) : ℕ :=
  if codeQ e = 0 then initCutoff n B e
  else max (initCutoff n B e)
    (initCutoff n B (2 ^ codeBits (n + 1) (totalStateCount (n + 1) (codeQ e))))

/-- The padded cutoff still supports the original entry contract of Holzer's Theorem 17. -/
theorem initCutoff_le_paddedCutoff (n B e : ℕ) : initCutoff n B e ≤ paddedCutoff n B e := by
  unfold paddedCutoff
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem padding_scale_ge (n B : ℕ) : 100 ≤ initScale n B := by
  unfold initScale
  exact Nat.add_le_add_right (Nat.zero_le (B + 3 ^ (n + 1) + n)) 100

theorem totalStateCount_le_sq (n B e : ℕ) (he : 0 < e) :
    totalStateCount (n + 1) (codeQ e) ≤ (initScale n B * e) ^ 2 := by
  let S := initScale n B
  let Q := codeQ e + 1
  have hS : 8 ≤ S := (show 8 ≤ 100 by omega).trans (padding_scale_ge n B)
  have hD : 3 ^ (n + 1) ≤ S := by
    change 3 ^ (n + 1) ≤ B + 3 ^ (n + 1) + n + 100
    omega
  have hQ : Q ≤ e :=
    (Nat.succ_le_of_lt (show codeQ e < 2 ^ codeQ e from Nat.lt_two_pow_self)).trans
      (pow_codeQ_le he)
  have heS : e ≤ S * e ^ 2 :=
    (Nat.le_self_pow (by omega) e).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hPort : 2 * Q * (Q * 3 ^ (n + 1)) ≤ 2 * (S * e ^ 2) := by
    calc
      2 * Q * (Q * 3 ^ (n + 1)) ≤ 2 * e * (e * S) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ) (Nat.mul_le_mul hQ hD)
      _ = 2 * (S * e ^ 2) := by ring
  have hEight : 8 * S ≤ S ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right S hS
  calc
    totalStateCount (n + 1) (codeQ e) = 3 + 3 * Q + 2 * Q * (Q * 3 ^ (n + 1)) := rfl
    _ ≤ 8 * (S * e ^ 2) := by omega
    _ = 8 * S * e ^ 2 := by ring
    _ ≤ S ^ 2 * e ^ 2 := Nat.mul_le_mul_right (e ^ 2) hEight
    _ = (initScale n B * e) ^ 2 := (mul_pow _ _ _).symm

/-- Once the original cutoff passes, the register cap can hold the number of halvings
needed to test the padded cutoff in Holzer's Theorem 17. -/
theorem padded_halvings_le_cutoff (n B e : ℕ) (he : 0 < e) :
    12 * codeBits (n + 1) (totalStateCount (n + 1) (codeQ e)) ≤ initCutoff n B e := by
  let S := initScale n B
  let A := S * e
  let k := n + 1
  let P := totalStateCount k (codeQ e)
  let D := 3 ^ k
  let L := codeBits k P
  change 12 * L ≤ initCutoff n B e
  have hSA : S ≤ A := Nat.le_mul_of_pos_right _ he
  have hS : 100 ≤ S := padding_scale_ge n B
  have hA := hS.trans hSA
  have hP : P ≤ A ^ 2 := totalStateCount_le_sq n B e he
  have hD : D ≤ A := by
    apply le_trans _ hSA
    change D ≤ B + D + n + 100
    omega
  have hkD : k ≤ D :=
    (show k < 2 ^ k from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)
  have hk : 1 + 2 * k ≤ A := by
    apply le_trans _ hSA
    change 1 + 2 * (n + 1) ≤ B + D + n + 100
    change n + 1 ≤ D at hkD
    omega
  have hA2 : A ≤ A ^ 2 := Nat.le_self_pow (by omega) A
  have hRow : rowW k P ≤ 2 * A ^ 2 := by
    change 1 + P + 2 * k ≤ 2 * A ^ 2
    omega
  have hRows : P * D * rowW k P ≤ 2 * A ^ 5 := by
    calc
      P * D * rowW k P ≤ A ^ 2 * A * (2 * A ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hP hD) hRow
      _ = 2 * A ^ 5 := by ring
  have hApos : 0 < A ^ 2 := pow_pos (by omega) _
  have hHead : A ^ 2 + 1 ≤ A ^ 5 := by
    calc
      A ^ 2 + 1 ≤ A ^ 2 * 2 := by omega
      _ ≤ A ^ 2 * A := Nat.mul_le_mul_left _ (by omega)
      _ = A ^ 3 := by ring
      _ ≤ A ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hL : L ≤ 4 * A ^ 5 := by
    change P + 2 + (P + P * D * rowW k P) ≤ 4 * A ^ 5
    omega
  calc
    12 * L ≤ 12 * (4 * A ^ 5) := Nat.mul_le_mul_left _ hL
    _ = 48 * A ^ 5 := by ring
    _ ≤ A * A ^ 5 := Nat.mul_le_mul_right _ (by omega)
    _ = A ^ 6 := by ring
    _ ≤ A ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = initCutoff n B e := by simp [A, S, initCutoff, mul_pow]

/-- For a positive-state code, the padded test uses the original cutoff followed by
halving the width and comparing with the same fixed constant (Holzer, 2002, Theorem 17). -/
theorem paddedCutoff_le_iff {n B e W : ℕ} (hq : 0 < codeQ e) :
    paddedCutoff n B e ≤ W ↔ initCutoff n B e ≤ W ∧
      initScale n B ^ 12 ≤ W / 2 ^ (12 * codeBits (n + 1) (totalStateCount (n + 1) (codeQ e))) := by
  let L := codeBits (n + 1) (totalStateCount (n + 1) (codeQ e))
  change paddedCutoff n B e ≤ W ↔ initCutoff n B e ≤ W ∧ initScale n B ^ 12 ≤ W / 2 ^ (12 * L)
  have hPower : ((2 : ℕ) ^ L) ^ 12 = 2 ^ (12 * L) := by
    rw [← pow_mul, Nat.mul_comm L 12]
  change (if codeQ e = 0 then initCutoff n B e else
      max (initCutoff n B e) (initCutoff n B (2 ^ L))) ≤ W ↔
    initCutoff n B e ≤ W ∧ initScale n B ^ 12 ≤ W / 2 ^ (12 * L)
  rw [if_neg (Nat.ne_of_gt hq), max_le_iff, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  simp only [initCutoff, hPower]

/-- For each positive-state input code, a single odd total code preserves the
diagonal predicate on all tape lengths and satisfies the initializer cutoff at
every padded width (Holzer, 2002, Theorem 17). -/
theorem exists_total_code_at_paddedCutoff (n B e : ℕ) (hq : 0 < codeQ e) :
    ∃ E, E < 2 ^ codeBits (n + 1) (totalStateCount (n + 1) (codeQ e)) ∧ Odd E ∧
      codeQ E = totalStateCount (n + 1) (codeQ e) ∧ TabOk (codeTab (n + 1) E) ∧
      initCutoff n B E ≤ paddedCutoff n B e ∧ ∀ N, 1 ≤ N →
      (AccTab N (codeTab (n + 1) E) ∨ BlocksNon N (codeTab (n + 1) E)) ∧
        (BlocksNon N (codeTab (n + 1) E) ↔ BlocksNon N (codeTab (n + 1) e)) := by
  obtain ⟨E, hBound, hOdd, hCount, hOk, hSpec⟩ := exists_total_code_of_pos (n + 1) e hq
  have hSize : (totalTab (codeTab (n + 1) e)).q = totalStateCount (n + 1) (codeQ e) :=
    totalTab_count (codeTab (n + 1) e)
  rw [hSize] at hBound hCount
  refine ⟨E, hBound, hOdd, hCount, hOk, ?_, hSpec⟩
  have hCut : initCutoff n B E ≤
      initCutoff n B (2 ^ codeBits (n + 1) (totalStateCount (n + 1) (codeQ e))) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBound.le _)
  unfold paddedCutoff
  rw [if_neg (Nat.ne_of_gt hq)]
  exact hCut.trans (le_max_right _ _)

#print axioms totalStateCount_le_sq
#print axioms dfsState_card
#print axioms totalTab_count
#print axioms initCutoff_le_paddedCutoff
#print axioms padded_halvings_le_cutoff
#print axioms paddedCutoff_le_iff
#print axioms exists_total_code_at_paddedCutoff

end Agafonov.Holzer.Alg
