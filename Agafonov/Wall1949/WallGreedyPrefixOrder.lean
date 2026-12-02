import Agafonov.Wall1949.WallGreedyVisitIndex
import Mathlib.Tactic.Ring

/-!
# Prefix-suffix order in Wall's prefer-one greedy cycle

Wall (1949), Section 5, line 76. A state is read as a
most-significant-bit-first binary word. For a nonzero prefix x,
the state x1y occurs before x0y. The proof inducts on the suffix
length and uses the minimum visit-index formula for odd states and
the maximum visit-index formula for nonzero even states.
-/

namespace Agafonov.Wall1949

/-- The two binary word encodings have the same quotient after
removing their final suffix bit. -/
theorem wallGreedy_prefix_suffix_word_identity_one
    (l x y τ : ℕ) :
    x * 2 ^ (l + 2) + 2 ^ (l + 1) + (2 * y + τ) =
      2 * (x * 2 ^ (l + 1) + 2 ^ l + y) + τ := by
  have hpA : 2 ^ (l + 2) = 2 ^ (l + 1) * 2 := by
    rw [pow_succ]
  have hpB : 2 ^ (l + 1) = 2 ^ l * 2 := by
    rw [pow_succ]
  rw [hpA, hpB]
  ring

/-- The zero-middle-bit word has the corresponding quotient
after removing its final suffix bit. -/
theorem wallGreedy_prefix_suffix_word_identity_zero
    (l x y τ : ℕ) :
    x * 2 ^ (l + 2) + (2 * y + τ) =
      2 * (x * 2 ^ (l + 1) + y) + τ := by
  have hpA : 2 ^ (l + 2) = 2 ^ (l + 1) * 2 := by
    rw [pow_succ]
  rw [hpA]
  ring

/-- Division by two removes the final suffix bit in the
one-middle-bit encoding. -/
theorem wallGreedy_prefix_suffix_div_one
    (l x y τ : ℕ) (hτ : τ < 2) :
    (x * 2 ^ (l + 2) + 2 ^ (l + 1) + (2 * y + τ)) / 2 =
      x * 2 ^ (l + 1) + 2 ^ l + y := by
  rw [wallGreedy_prefix_suffix_word_identity_one]
  omega

/-- Division by two removes the final suffix bit in the
zero-middle-bit encoding. -/
theorem wallGreedy_prefix_suffix_div_zero
    (l x y τ : ℕ) (hτ : τ < 2) :
    (x * 2 ^ (l + 2) + (2 * y + τ)) / 2 =
      x * 2 ^ (l + 1) + y := by
  rw [wallGreedy_prefix_suffix_word_identity_zero]
  omega

/-- The high binary predecessor adds the leading bit to the
prefix in the one-middle-bit encoding. -/
theorem wallGreedy_prefix_suffix_high_predecessor_one
    (n m l x y : ℕ) (hml : m + 1 + 1 + l = n) :
    x * 2 ^ (l + 1) + 2 ^ l + y + 2 ^ (n - 1) =
      (x + 2 ^ m) * 2 ^ (l + 1) + 2 ^ l + y := by
  have hexp : n - 1 = m + (l + 1) := by omega
  rw [hexp, pow_add]
  ring

/-- The high binary predecessor adds the leading bit to the
prefix in the zero-middle-bit encoding. -/
theorem wallGreedy_prefix_suffix_high_predecessor_zero
    (n m l x y : ℕ) (hml : m + 1 + 1 + l = n) :
    x * 2 ^ (l + 1) + y + 2 ^ (n - 1) =
      (x + 2 ^ m) * 2 ^ (l + 1) + y := by
  have hexp : n - 1 = m + (l + 1) := by omega
  rw [hexp, pow_add]
  ring

private theorem wallGreedyPrefixOrder_modulus (n : ℕ)
    (hn : 1 ≤ n) :
    2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
      change 2 * 2 ^ k = 2 ^ (k + 1)
      rw [pow_succ]
      ring

/-- A binary word with a prescribed leading block and a middle one
is strictly below the full range of length-n words. -/
private theorem wallGreedy_prefix_word_lt
    (n m l x y : ℕ) (hml : m + 1 + l = n)
    (hx : x < 2 ^ m) (hy : y < 2 ^ l) :
    x * 2 ^ (l + 1) + 2 ^ l + y < 2 ^ n := by
  have hexp : n = m + (l + 1) := by omega
  have hpow : 2 ^ n = 2 ^ m * 2 ^ (l + 1) := by
    rw [hexp, pow_add]
  have htail : 2 ^ l + y < 2 ^ (l + 1) := by
    rw [pow_succ]
    omega
  have hprefix : x + 1 ≤ 2 ^ m := Nat.succ_le_of_lt hx
  calc
    x * 2 ^ (l + 1) + 2 ^ l + y <
        x * 2 ^ (l + 1) + 2 ^ (l + 1) := by
          simpa only [Nat.add_assoc] using
            (Nat.add_lt_add_left htail (x * 2 ^ (l + 1)))
    _ = (x + 1) * 2 ^ (l + 1) := by ring
    _ ≤ 2 ^ m * 2 ^ (l + 1) :=
      Nat.mul_le_mul_right _ hprefix
    _ = 2 ^ n := hpow.symm

/-- The corresponding word with middle zero is also in the
length-n state range. -/
private theorem wallGreedy_prefix_word_zero_lt
    (n m l x y : ℕ) (hml : m + 1 + l = n)
    (hx : x < 2 ^ m) (hy : y < 2 ^ l) :
    x * 2 ^ (l + 1) + y < 2 ^ n := by
  have hone := wallGreedy_prefix_word_lt n m l x y hml hx hy
  have hpos : 0 < 2 ^ l :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  omega

/-- Choose the unique visit index of a state in Wall's greedy
permutation of the residues. -/
noncomputable def wallGreedyIndexForState
    (n : ℕ) (hn : 1 ≤ n) (s : Fin (2 ^ n)) : Fin (2 ^ n) :=
  Classical.choose ((wallGreedy_theoremNine n hn).2 s)

/-- The selected index visits the requested state. -/
theorem wallGreedyIndexForState_spec_val
    (n : ℕ) (hn : 1 ≤ n) (s : Fin (2 ^ n)) :
    (wallGreedy n (wallGreedyIndexForState n hn s).val).val = s.val := by
  have h := Classical.choose_spec ((wallGreedy_theoremNine n hn).2 s)
  have hv := congrArg Fin.val h
  change
    (wallGreedy n
      (Classical.choose ((wallGreedy_theoremNine n hn).2 s)).val).val = s.val
  simpa only [Fin.val_cast] using hv

/-- The empty-suffix case: among the two states with common
predecessors x and x + 2^(n-1), the odd state is visited first.
Wall (1949), Section 5. -/
theorem wallGreedy_odd_before_even
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ)
    (hx0 : 0 < x) (hx : x < 2 ^ (n - 1))
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hvi : (wallGreedy n i).val = 2 * x + 1)
    (hvj : (wallGreedy n j).val = 2 * x) :
    i < j := by
  have hmod := wallGreedyPrefixOrder_modulus n hn
  have hp0 : x < 2 ^ n := by omega
  have hp1 : x + 2 ^ (n - 1) < 2 ^ n := by
    rw [← hmod]
    omega
  let p0 : Fin (2 ^ n) := ⟨x, hp0⟩
  let p1 : Fin (2 ^ n) := ⟨x + 2 ^ (n - 1), hp1⟩
  let a := wallGreedyIndexForState n hn p0
  let b := wallGreedyIndexForState n hn p1
  have hpa : (wallGreedy n a.val).val = (2 * x + 1) / 2 := by
    change (wallGreedy n (wallGreedyIndexForState n hn p0).val).val =
      (2 * x + 1) / 2
    rw [wallGreedyIndexForState_spec_val n hn p0]
    change x = (2 * x + 1) / 2
    omega
  have hpb :
      (wallGreedy n b.val).val =
        (2 * x + 1) / 2 + 2 ^ (n - 1) := by
    change (wallGreedy n (wallGreedyIndexForState n hn p1).val).val =
      (2 * x + 1) / 2 + 2 ^ (n - 1)
    rw [wallGreedyIndexForState_spec_val n hn p1]
    change x + 2 ^ (n - 1) =
      (2 * x + 1) / 2 + 2 ^ (n - 1)
    omega
  have hpaEven : (wallGreedy n a.val).val = (2 * x) / 2 := by
    change (wallGreedy n (wallGreedyIndexForState n hn p0).val).val =
      (2 * x) / 2
    rw [wallGreedyIndexForState_spec_val n hn p0]
    change x = (2 * x) / 2
    omega
  have hpbEven :
      (wallGreedy n b.val).val = (2 * x) / 2 + 2 ^ (n - 1) := by
    change (wallGreedy n (wallGreedyIndexForState n hn p1).val).val =
      (2 * x) / 2 + 2 ^ (n - 1)
    rw [wallGreedyIndexForState_spec_val n hn p1]
    change x + 2 ^ (n - 1) =
      (2 * x) / 2 + 2 ^ (n - 1)
    omega
  have hodd := wallGreedy_odd_visit_index n hn (2 * x + 1)
    (by omega) (by omega) a.val b.val a.isLt b.isLt hpa hpb
  have heven := wallGreedy_even_visit_index n hn (2 * x)
    (by omega) (by omega) (by omega)
    a.val b.val a.isLt b.isLt hpaEven hpbEven
  have hiEq :
      i = min a.val b.val + 1 :=
    wallGreedy_index_eq_of_val_eq n hn i (min a.val b.val + 1)
      hi hodd.1 (hvi.trans hodd.2.symm)
  have hjEq :
      j = max a.val b.val + 1 :=
    wallGreedy_index_eq_of_val_eq n hn j (max a.val b.val + 1)
      hj heven.1 (hvj.trans heven.2.symm)
  have hab : a.val ≠ b.val := by
    intro heq
    have hEq : p0.val = p1.val := by
      calc
        p0.val = (wallGreedy n a.val).val :=
          (wallGreedyIndexForState_spec_val n hn p0).symm
        _ = (wallGreedy n b.val).val :=
          congrArg (fun t : ℕ => (wallGreedy n t).val) heq
        _ = p1.val := wallGreedyIndexForState_spec_val n hn p1
    change x = x + 2 ^ (n - 1) at hEq
    have hHpos : 0 < 2 ^ (n - 1) :=
      pow_pos (by decide : 0 < (2 : ℕ)) _
    omega
  have hminmax : min a.val b.val < max a.val b.val := by omega
  omega

/-- The suffix-order induction, with all word parameters and visit
indices generalized so the induction hypothesis applies to both
binary predecessors. Wall (1949), Section 5. -/
private theorem wallGreedy_prefix_suffix_order_aux
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ (l m x y i j : ℕ),
      m + 1 + l = n →
      0 < x →
      x < 2 ^ m →
      y < 2 ^ l →
      i < 2 ^ n →
      j < 2 ^ n →
      (wallGreedy n i).val =
        x * 2 ^ (l + 1) + 2 ^ l + y →
      (wallGreedy n j).val =
        x * 2 ^ (l + 1) + y →
      i < j := by
  intro l
  induction l with
  | zero =>
      intro m x y i j hml hx0 hx hy hi hj hvi hvj
      have hy0 : y = 0 := by omega
      have hm : m = n - 1 := by omega
      have hx' : x < 2 ^ (n - 1) := by
        simpa [hm] using hx
      subst y
      have hvi' : (wallGreedy n i).val = 2 * x + 1 := by
        have ht : (wallGreedy n i).val = x * 2 + 1 := by
          simpa using hvi
        omega
      have hvj' : (wallGreedy n j).val = 2 * x := by
        have ht : (wallGreedy n j).val = x * 2 := by
          simpa using hvj
        omega
      exact wallGreedy_odd_before_even n hn x hx0 hx' i j hi hj hvi' hvj'
  | succ l ih =>
      intro m x y i j hml hx0 hx hy hi hj hvi hvj
      let z := y / 2
      let τ := y % 2
      have hySplit : y = 2 * z + τ := by
        dsimp [z, τ]
        omega
      have hτ : τ < 2 := by
        dsimp [τ]
        omega
      have hz : z < 2 ^ l := by
        dsimp [z]
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
        calc
          y < 2 ^ (l + 1) := hy
          _ = 2 ^ l * 2 := by rw [pow_succ]
      have hmlShift : m + 1 + 1 + l = n := by omega
      have hpowm : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
      have hpowmPos : 0 < 2 ^ m :=
        pow_pos (by decide : 0 < (2 : ℕ)) _
      have hxLow : x < 2 ^ (m + 1) := by
        rw [hpowm]
        omega
      have hxHigh0 : 0 < x + 2 ^ m := by omega
      have hxHigh : x + 2 ^ m < 2 ^ (m + 1) := by
        rw [hpowm]
        omega
      have hlpow : l + 1 + 1 = l + 2 := by omega
      let A := x * 2 ^ (l + 2) + 2 ^ (l + 1) + y
      let B := x * 2 ^ (l + 2) + y
      have hviA : (wallGreedy n i).val = A := by
        change (wallGreedy n i).val =
          x * 2 ^ (l + 2) + 2 ^ (l + 1) + y
        simpa only [hlpow] using hvi
      have hvjB : (wallGreedy n j).val = B := by
        change (wallGreedy n j).val = x * 2 ^ (l + 2) + y
        simpa only [hlpow] using hvj
      have hAeq :
          A = 2 * (x * 2 ^ (l + 1) + 2 ^ l + z) + τ := by
        calc
          A = x * 2 ^ (l + 2) + 2 ^ (l + 1) + (2 * z + τ) := by
            change x * 2 ^ (l + 2) + 2 ^ (l + 1) + y =
              x * 2 ^ (l + 2) + 2 ^ (l + 1) + (2 * z + τ)
            exact congrArg
              (fun t : ℕ => x * 2 ^ (l + 2) + 2 ^ (l + 1) + t) hySplit
          _ = _ := wallGreedy_prefix_suffix_word_identity_one l x z τ
      have hBeq :
          B = 2 * (x * 2 ^ (l + 1) + z) + τ := by
        calc
          B = x * 2 ^ (l + 2) + (2 * z + τ) := by
            change x * 2 ^ (l + 2) + y =
              x * 2 ^ (l + 2) + (2 * z + τ)
            exact congrArg (fun t : ℕ => x * 2 ^ (l + 2) + t) hySplit
          _ = _ := wallGreedy_prefix_suffix_word_identity_zero l x z τ
      have hAdiv : A / 2 = x * 2 ^ (l + 1) + 2 ^ l + z := by
        rw [hAeq]
        omega
      have hBdiv : B / 2 = x * 2 ^ (l + 1) + z := by
        rw [hBeq]
        omega
      have hAmod : A % 2 = τ := by
        rw [hAeq]
        omega
      have hBmod : B % 2 = τ := by
        rw [hBeq]
        omega
      have hApos : 0 < A := by
        have hp : 0 < 2 ^ (l + 2) :=
          pow_pos (by decide : 0 < (2 : ℕ)) _
        have hmul : 0 < x * 2 ^ (l + 2) := Nat.mul_pos hx0 hp
        dsimp [A]
        omega
      have hBpos : 0 < B := by
        have hp : 0 < 2 ^ (l + 2) :=
          pow_pos (by decide : 0 < (2 : ℕ)) _
        have hmul : 0 < x * 2 ^ (l + 2) := Nat.mul_pos hx0 hp
        dsimp [B]
        omega
      have hmod := wallGreedyPrefixOrder_modulus n hn
      have hA_lt : A < 2 ^ n := by
        rw [← hviA, ← hmod]
        exact (wallGreedy n i).isLt
      have hB_lt : B < 2 ^ n := by
        rw [← hvjB, ← hmod]
        exact (wallGreedy n j).isLt
      let pA0 : Fin (2 ^ n) :=
        ⟨x * 2 ^ (l + 1) + 2 ^ l + z,
          wallGreedy_prefix_word_lt n (m + 1) l x z
            hmlShift hxLow hz⟩
      let pB0 : Fin (2 ^ n) :=
        ⟨x * 2 ^ (l + 1) + z,
          wallGreedy_prefix_word_zero_lt n (m + 1) l x z
            hmlShift hxLow hz⟩
      let pA1 : Fin (2 ^ n) :=
        ⟨(x + 2 ^ m) * 2 ^ (l + 1) + 2 ^ l + z,
          wallGreedy_prefix_word_lt n (m + 1) l (x + 2 ^ m) z
            hmlShift hxHigh hz⟩
      let pB1 : Fin (2 ^ n) :=
        ⟨(x + 2 ^ m) * 2 ^ (l + 1) + z,
          wallGreedy_prefix_word_zero_lt n (m + 1) l (x + 2 ^ m) z
            hmlShift hxHigh hz⟩
      have hAlo : A / 2 = pA0.val := by
        change A / 2 = x * 2 ^ (l + 1) + 2 ^ l + z
        exact hAdiv
      have hBlo : B / 2 = pB0.val := by
        change B / 2 = x * 2 ^ (l + 1) + z
        exact hBdiv
      have hAhi : A / 2 + 2 ^ (n - 1) = pA1.val := by
        change A / 2 + 2 ^ (n - 1) =
          (x + 2 ^ m) * 2 ^ (l + 1) + 2 ^ l + z
        rw [hAdiv]
        exact wallGreedy_prefix_suffix_high_predecessor_one
          n m l x z hmlShift
      have hBhi : B / 2 + 2 ^ (n - 1) = pB1.val := by
        change B / 2 + 2 ^ (n - 1) =
          (x + 2 ^ m) * 2 ^ (l + 1) + z
        rw [hBdiv]
        exact wallGreedy_prefix_suffix_high_predecessor_zero
          n m l x z hmlShift
      let ia0 := wallGreedyIndexForState n hn pA0
      let ib0 := wallGreedyIndexForState n hn pB0
      let ia1 := wallGreedyIndexForState n hn pA1
      let ib1 := wallGreedyIndexForState n hn pB1
      have hia0 :
          (wallGreedy n ia0.val).val = pA0.val :=
        wallGreedyIndexForState_spec_val n hn pA0
      have hib0 :
          (wallGreedy n ib0.val).val = pB0.val :=
        wallGreedyIndexForState_spec_val n hn pB0
      have hia1 :
          (wallGreedy n ia1.val).val = pA1.val :=
        wallGreedyIndexForState_spec_val n hn pA1
      have hib1 :
          (wallGreedy n ib1.val).val = pB1.val :=
        wallGreedyIndexForState_spec_val n hn pB1
      have hia0' :
          (wallGreedy n ia0.val).val =
            x * 2 ^ (l + 1) + 2 ^ l + z := by
        simpa [pA0] using hia0
      have hib0' :
          (wallGreedy n ib0.val).val =
            x * 2 ^ (l + 1) + z := by
        simpa [pB0] using hib0
      have hia1' :
          (wallGreedy n ia1.val).val =
            (x + 2 ^ m) * 2 ^ (l + 1) + 2 ^ l + z := by
        simpa [pA1] using hia1
      have hib1' :
          (wallGreedy n ib1.val).val =
            (x + 2 ^ m) * 2 ^ (l + 1) + z := by
        simpa [pB1] using hib1
      have hIH0 : ia0.val < ib0.val :=
        ih (m + 1) x z ia0.val ib0.val hmlShift hx0 hxLow hz
          ia0.isLt ib0.isLt hia0' hib0'
      have hIH1 : ia1.val < ib1.val :=
        ih (m + 1) (x + 2 ^ m) z ia1.val ib1.val
          hmlShift hxHigh0 hxHigh hz ia1.isLt ib1.isLt hia1' hib1'
      have hia0div : (wallGreedy n ia0.val).val = A / 2 :=
        hia0.trans hAlo.symm
      have hia1div :
          (wallGreedy n ia1.val).val = A / 2 + 2 ^ (n - 1) :=
        hia1.trans hAhi.symm
      have hib0div : (wallGreedy n ib0.val).val = B / 2 :=
        hib0.trans hBlo.symm
      have hib1div :
          (wallGreedy n ib1.val).val = B / 2 + 2 ^ (n - 1) :=
        hib1.trans hBhi.symm
      by_cases hτ1 : τ = 1
      · have hAodd : A % 2 = 1 := by rw [hAmod, hτ1]
        have hBodd : B % 2 = 1 := by rw [hBmod, hτ1]
        have hAvisit := wallGreedy_odd_visit_index n hn A hA_lt hAodd
          ia0.val ia1.val ia0.isLt ia1.isLt hia0div hia1div
        have hBvisit := wallGreedy_odd_visit_index n hn B hB_lt hBodd
          ib0.val ib1.val ib0.isLt ib1.isLt hib0div hib1div
        have hidxI := wallGreedy_index_eq_of_val_eq n hn i
          (min ia0.val ia1.val + 1) hi hAvisit.1
          (hviA.trans hAvisit.2.symm)
        have hidxJ := wallGreedy_index_eq_of_val_eq n hn j
          (min ib0.val ib1.val + 1) hj hBvisit.1
          (hvjB.trans hBvisit.2.symm)
        have hmin : min ia0.val ia1.val < min ib0.val ib1.val :=
          min_lt_min hIH0 hIH1
        omega
      · have hτ0 : τ = 0 := by omega
        have hAeven : A % 2 = 0 := by rw [hAmod, hτ0]
        have hBeven : B % 2 = 0 := by rw [hBmod, hτ0]
        have hAvisit := wallGreedy_even_visit_index n hn A hA_lt
          (Nat.ne_of_gt hApos) hAeven
          ia0.val ia1.val ia0.isLt ia1.isLt hia0div hia1div
        have hBvisit := wallGreedy_even_visit_index n hn B hB_lt
          (Nat.ne_of_gt hBpos) hBeven
          ib0.val ib1.val ib0.isLt ib1.isLt hib0div hib1div
        have hidxI := wallGreedy_index_eq_of_val_eq n hn i
          (max ia0.val ia1.val + 1) hi hAvisit.1
          (hviA.trans hAvisit.2.symm)
        have hidxJ := wallGreedy_index_eq_of_val_eq n hn j
          (max ib0.val ib1.val + 1) hj hBvisit.1
          (hvjB.trans hBvisit.2.symm)
        have hmax : max ia0.val ia1.val < max ib0.val ib1.val :=
          max_lt_max hIH0 hIH1
        omega
/-- The prefer-one greedy cycle visits the state x1y before x0y
whenever the leading block x is nonzero. The word is read with
its first digit most significant. Wall (1949),
Section 5, order remark on the greedy cycle. -/
theorem wallGreedy_prefix_suffix_order
    (n : ℕ) (hn : 1 ≤ n) (m l x y : ℕ)
    (hml : m + 1 + l = n) (hx0 : 0 < x)
    (hx : x < 2 ^ m) (hy : y < 2 ^ l)
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hvi : (wallGreedy n i).val =
      x * 2 ^ (l + 1) + 2 ^ l + y)
    (hvj : (wallGreedy n j).val =
      x * 2 ^ (l + 1) + y) :
    i < j :=
  wallGreedy_prefix_suffix_order_aux n hn l m x y i j
    hml hx0 hx hy hi hj hvi hvj

/-- The special states w_(k+1) and w_k occur in decreasing order
of their suffix parameter. This is the prefix-suffix theorem with
the leading block 1 followed by n-k-1 zeroes.
Wall (1949), Section 5. -/
theorem wallGreedy_w_order
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n)
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hvi : (wallGreedy n i).val = 2 ^ (n - 1) + 2 ^ k - 1)
    (hvj : (wallGreedy n j).val = 2 ^ (n - 1) + 2 ^ (k - 1) - 1) :
    i < j := by
  have hkm : k - 1 + 1 = k := by omega
  have hexp : n - k - 1 + k = n - 1 := by omega
  have hprod :
      2 ^ (n - k - 1) * 2 ^ k = 2 ^ (n - 1) := by
    calc
      2 ^ (n - k - 1) * 2 ^ k =
          2 ^ ((n - k - 1) + k) := by rw [← pow_add]
      _ = 2 ^ (n - 1) := by rw [hexp]
  have hpowk : 2 ^ k = 2 ^ (k - 1) * 2 := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) :=
        congrArg (fun t : ℕ => 2 ^ t) hkm.symm
      _ = 2 ^ (k - 1) * 2 := by rw [pow_succ]
  have hml : (n - k) + 1 + (k - 1) = n := by omega
  have hx0 : 0 < 2 ^ (n - k - 1) :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  have hx : 2 ^ (n - k - 1) < 2 ^ (n - k) := by
    have hexp' : n - k - 1 + 1 = n - k := by omega
    have hpowNext : 2 ^ (n - k) = 2 ^ (n - k - 1) * 2 := by
      calc
        2 ^ (n - k) = 2 ^ ((n - k - 1) + 1) :=
          congrArg (fun t : ℕ => 2 ^ t) hexp'.symm
        _ = 2 ^ (n - k - 1) * 2 := by rw [pow_succ]
    rw [hpowNext]
    have hp : 0 < 2 ^ (n - k - 1) :=
      pow_pos (by decide : 0 < (2 : ℕ)) _
    omega
  have hy : 2 ^ (k - 1) - 1 < 2 ^ (k - 1) := by
    have hp : 0 < 2 ^ (k - 1) :=
      pow_pos (by decide : 0 < (2 : ℕ)) _
    omega
  have hA :
      2 ^ (n - k - 1) * 2 ^ k + 2 ^ (k - 1) +
          (2 ^ (k - 1) - 1) =
        2 ^ (n - 1) + 2 ^ k - 1 := by
    rw [hprod, hpowk]
    have hp : 0 < 2 ^ (k - 1) :=
      pow_pos (by decide : 0 < (2 : ℕ)) _
    omega
  have hB :
      2 ^ (n - k - 1) * 2 ^ k + (2 ^ (k - 1) - 1) =
        2 ^ (n - 1) + 2 ^ (k - 1) - 1 := by
    rw [hprod]
    have hp : 0 < 2 ^ (k - 1) :=
      pow_pos (by decide : 0 < (2 : ℕ)) _
    omega
  have hviForm :
      (wallGreedy n i).val =
        2 ^ (n - k - 1) * 2 ^ ((k - 1) + 1) +
          2 ^ (k - 1) + (2 ^ (k - 1) - 1) := by
    rw [hkm]
    calc
      (wallGreedy n i).val = 2 ^ (n - 1) + 2 ^ k - 1 := hvi
      _ = 2 ^ (n - k - 1) * 2 ^ k +
            2 ^ (k - 1) + (2 ^ (k - 1) - 1) := hA.symm
  have hvjForm :
      (wallGreedy n j).val =
        2 ^ (n - k - 1) * 2 ^ ((k - 1) + 1) +
          (2 ^ (k - 1) - 1) := by
    rw [hkm]
    calc
      (wallGreedy n j).val = 2 ^ (n - 1) + 2 ^ (k - 1) - 1 := hvj
      _ = 2 ^ (n - k - 1) * 2 ^ k +
            (2 ^ (k - 1) - 1) := hB.symm
  exact wallGreedy_prefix_suffix_order n hn (n - k) (k - 1)
    (2 ^ (n - k - 1)) (2 ^ (k - 1) - 1)
    hml hx0 hx hy i j hi hj hviForm hvjForm

#print axioms Agafonov.Wall1949.wallGreedyIndexForState_spec_val
#print axioms Agafonov.Wall1949.wallGreedy_prefix_suffix_word_identity_one
#print axioms Agafonov.Wall1949.wallGreedy_prefix_suffix_word_identity_zero
#print axioms Agafonov.Wall1949.wallGreedy_prefix_suffix_div_one
#print axioms Agafonov.Wall1949.wallGreedy_prefix_suffix_div_zero
#print axioms Agafonov.Wall1949.wallGreedy_prefix_suffix_high_predecessor_one
#print axioms Agafonov.Wall1949.wallGreedy_prefix_suffix_high_predecessor_zero
#print axioms Agafonov.Wall1949.wallGreedy_odd_before_even
#print axioms Agafonov.Wall1949.wallGreedy_prefix_suffix_order
#print axioms Agafonov.Wall1949.wallGreedy_w_order

end Agafonov.Wall1949
