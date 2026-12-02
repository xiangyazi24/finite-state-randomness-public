import Agafonov.MultiheadLanguage.SparseRowsK

/-!
# Membership and nonmembership of the sparse words

Duris, Kralovic and Pardubska (2020), Definition 5 and the proof of
Theorem 9. Readback of the designated track substrings makes their
contents independent of the existential witnesses in the language.
-/

namespace Agafonov.MultiheadLanguage
namespace SparseK

noncomputable section

/-- Every equal-pair word belongs to the language (Duris, Kralovic and Pardubska, 2020,
proof of Theorem 9). -/
theorem yes_mem (K d : ℕ) (hK : 3 ≤ K) (hd : 0 < d) (z : Bits K d) :
    word K d z z ∈ langK K :=
  word_mem_of_pairs K d hK hd z z (fun _ => rfl)

/-!
For the reverse implication, the exact length forces the same n, and
the witness rows must agree with their readback. The three cases below
use the corresponding defining equality of the language.
-/

private theorem repeat_length {α : Type} (u : List α) (c : ℕ) :
    (u.flatMap (List.replicate c)).length = u.length * c := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem scale_length {α : Type} (u : List α) (c : ℕ) (hu : 0 < u.length) :
    (scaleWord u (u.length * c)).length = u.length * c := by
  rw [scaleWord_mul_length u c hu, repeat_length]

/-- A word of the constructed shape in Definition 5 has matching free bits at every rank
(Duris, Kralovic and Pardubska, 2020, proof of Theorem 9). -/
theorem bits_eq_of_mem (K d : ℕ) (hK : 3 ≤ K) (hd : 0 < d)
    (zx zy : Bits K d) (hw : word K d zx zy ∈ langK K) :
    ∀ i : Fin (r K), zx i = zy i := by
  classical
  obtain ⟨n, _hn, hlen, x, y, hxlen, hylen, hyzero, houter, hplain, hscaled,
    htrackzero, htrackone, htrackx, htracky, htrackscaled⟩ := hw
  have hr := r_eq K hK
  have he : 4 * n * (m K + 1) = 4 * (a K * d) * (m K + 1) :=
    hlen.symm.trans ((word_length K d zx zy).trans (actualTotal K d))
  have hn' : n = a K * d :=
    Nat.mul_left_cancel (by decide : 0 < 4)
      (Nat.mul_right_cancel (by omega : 0 < m K + 1) he)
  subst n
  intro i
  have hi : i.val < r K := i.isLt
  by_cases hz : i.val = 0
  · have hm : i.val ≤ m K := by omega
    have hx : x i.val = row K d zx zy (false, i) := by
      apply row_unique K d hK zx zy (false, i)
      · simpa [span, hm, actualBlock] using hxlen i.val hm
      · intro p hp _hl hu
        have hbase : base K d (false, i) = 0 := by simp [base, hz]
        have hspan : span K d (false, i) = 2 * (a K * d) := by
          simp [span, hz, actualBlock]
        have hpB : p < 2 * (a K * d) := by
          have hupper : p < base K d (false, i) + span K d (false, i) := hu
          rw [hbase, hspan] at hupper
          simpa using hupper
        have htr : tr K (false, i) = 1 := by simp [tr, hz]
        rw [htr, hbase, Nat.sub_zero]
        rw [hz]
        exact htrackone p hp hpB
    have hy : y i.val = row K d zx zy (true, i) := by
      apply row_unique K d hK zx zy (true, i)
      · simpa [span, hz, actualTotal] using hyzero
      · intro p hp _hl _hu
        have hbase : base K d (true, i) = 0 := by simp [base, hz]
        have htr : tr K (true, i) = 0 := by simp [tr, hz]
        rw [htr, hbase, Nat.sub_zero]
        rw [hz]
        exact htrackzero p hp
    have hh : y i.val = scaleWord (x i.val) (len K d) := by
      simpa only [hz, actualTotal] using houter
    rw [hx, hy] at hh
    exact (pair_outer_iff K d hd zx zy i hz).mp hh
  · have hp : 0 < i.val := Nat.pos_of_ne_zero hz
    have hsucc : i.val + 1 ≤ r K := Nat.succ_le_of_lt hi
    have hy : y i.val = row K d zx zy (true, i) := by
      apply row_unique K d hK zx zy (true, i)
      · simpa [span, hz, actualBlock] using hylen i.val hp hsucc
      · intro p hp' hl _hu
        have hb : base K d (true, i) =
            2 * (a K * d) * (2 * m K + 1) := by
          simp [base, hz, actualY]
        have hl' : 2 * (a K * d) * (2 * m K + 1) ≤ p := by
          rw [← hb]
          exact hl
        have hh := htracky i.val hp hsucc p hp' hl'
        have htr : tr K (true, i) = i.val + 1 := by simp [tr, hz]
        rw [htr, hb]
        exact hh
    by_cases hm : i.val ≤ m K
    · have hx : x i.val = row K d zx zy (false, i) := by
        apply row_unique K d hK zx zy (false, i)
        · simpa [span, hm, actualBlock] using hxlen i.val hm
        · intro p hp' hl hu
          have hb : base K d (false, i) = 2 * (a K * d) * i.val := by
            calc
              base K d (false, i) = B K * i.val * d := by
                simp only [base, Bool.false_eq_true, if_false, if_pos hm]
              _ = (B K * d) * i.val := by ring
              _ = 2 * (a K * d) * i.val := by rw [actualBlock]
          have hs : span K d (false, i) = 2 * (a K * d) := by
            simp [span, hm, actualBlock]
          have hl' : 2 * (a K * d) * i.val ≤ p := by
            rw [← hb]
            exact hl
          have hu' : p < 2 * (a K * d) * (i.val + 1) := by
            calc
              p < base K d (false, i) + span K d (false, i) := hu
              _ = 2 * (a K * d) * (i.val + 1) := by
                rw [hb, hs, Nat.mul_succ]
          have hh := htrackx i.val hp hm p hp' hl' hu'
          have htr : tr K (false, i) = i.val + 1 := by simp [tr]
          rw [htr, hb]
          exact hh
      have hh := hplain i.val hp hm
      rw [hx, hy] at hh
      exact (pair_plain_iff K d hK zx zy i hp hm).mp hh
    · set j := i.val - m K with hjdef
      have hj : 1 ≤ j := by rw [hjdef]; omega
      have hi' : i.val < m K + h K + 1 := by
        simpa only [hr] using hi
      have hjh : j ≤ h K := by
        rw [hjdef]
        omega
      have hjK : j + 3 ≤ K := by
        change j ≤ K - 3 at hjh
        omega
      have hij : m K + j = i.val := by rw [hjdef]; omega
      have hcoeff := actualScale K d j hK hjh
      have hh := hscaled j hj hjK
      rw [hij, ← hcoeff] at hh
      have hyl : (y i.val).length = B K * d := by
        rw [hylen i.val hp hsucc, actualBlock]
      have hx : x i.val = row K d zx zy (false, i) := by
        apply row_unique K d hK zx zy (false, i)
        · rw [hh]
          have hypos : 0 < (y i.val).length := by
            rw [hyl]
            exact Nat.mul_pos (B_pos K) hd
          have hscale := scale_length (y i.val) (coeff K j) hypos
          rw [hyl] at hscale
          have hspan : span K d (false, i) = B K * d * coeff K j := by
            simp only [span, Bool.false_eq_true, if_false, if_neg hm]
            rw [← hjdef]
          rw [hspan]
          exact hscale
        · intro p hp' hl hu
          have hb : base K d (false, i) =
              2 * (a K * d) * (1 + j * (j - 1) / 2) := by
            simp only [base, Bool.false_eq_true, if_false, if_neg hm]
            rw [← hjdef, actualOrigin]
          have htop : base K d (false, i) + span K d (false, i) = Y K * d := by
            simp only [base, span, Bool.false_eq_true, if_false, if_neg hm]
            rw [← hjdef]
            calc
              origin K j * d + B K * d * coeff K j =
                  (origin K j + B K * coeff K j) * d := by ring
              _ = Y K * d :=
                congrArg (fun z : ℕ => z * d) (scaled_end K j hK hjh)
          have hl' : base K d (false, i) ≤ p := hl
          have hu' : p < base K d (false, i) + span K d (false, i) := hu
          have huScaled : p < 2 * (a K * d) * (2 * m K + 1) := by
            calc
              p < base K d (false, i) + span K d (false, i) := hu'
              _ = Y K * d := htop
              _ = 2 * (a K * d) * (2 * m K + 1) := actualY K d
          have hlScaled : 2 * (a K * d) * (1 + j * (j - 1) / 2) ≤ p := by
            calc
              2 * (a K * d) * (1 + j * (j - 1) / 2) =
                  base K d (false, i) := hb.symm
              _ ≤ p := hl
          have hhread := htrackscaled j hj hjK p hp' hlScaled huScaled
          rw [hij] at hhread
          have htr : tr K (false, i) = i.val + 1 := by simp [tr]
          rw [htr, hb]
          exact hhread
      rw [hx, hy] at hh
      have hpair : row K d zx zy (false, i) =
          scaleWord (row K d zx zy (true, i)) (B K * d * coeff K (i.val - m K)) := by
        simpa only [← hjdef] using hh
      exact (pair_scaled_iff K d hK hd zx zy i (Nat.lt_of_not_ge hm)).mp hpair
/-- A discrepancy at any one rank, regardless of the other ranks, prevents membership
(Duris, Kralovic and Pardubska, 2020, proof of Theorem 9). -/
theorem hybrid_not_mem (K d : ℕ) (hK : 3 ≤ K) (hd : 0 < d) (zx zy : Bits K d)
    (i : Fin (r K)) (hne : zx i ≠ zy i) : word K d zx zy ∉ langK K :=
  fun hw => hne (bits_eq_of_mem K d hK hd zx zy hw i)

end
end SparseK

open SparseK in
/-- The sparse family of Theorem 9 for L_K, K at least 3
(Duris, Kralovic and Pardubska, 2020, proof of Theorem 9). -/
noncomputable def sparseFamilyK (K : ℕ) (hK : 3 ≤ K) :
    SparseFamily (SigmaK K) (pairCount K) (langK K) where
  grain := 1
  grain_pos := by decide
  slope := SparseK.total K
  len := SparseK.len K
  xl := SparseK.xl K
  xr := SparseK.xr K
  yl := SparseK.yl K
  yr := SparseK.yr K
  word := SparseK.word K
  len_le := fun _ _ => le_rfl
  length_eq := fun d _ zx zy => word_length K d zx zy
  x_nonempty := by
    intro d hd i
    change xStart K i.val * d < (xStart K i.val + xWidth K i.val) * d
    exact Nat.mul_lt_mul_of_pos_right
      (by have hp := xWidth_pos K i.val hK i.isLt; omega) hd.1
  y_nonempty := by
    intro d hd i
    change yStart K i.val * d < (yStart K i.val + yWidth K i.val) * d
    exact Nat.mul_lt_mul_of_pos_right
      (by have hp := yWidth_pos K i.val; omega) hd.1
  x_le_y := fun d _ i => Nat.mul_le_mul_right d
    ((x_end_le_Y K i.val hK i.isLt).trans (y_start_ge_Y K i.val hK))
  y_le_len := fun d _ i => Nat.mul_le_mul_right d (y_end_le_total K i.val hK)
  x_order := fun d _ i j hij =>
    Nat.mul_le_mul_right d (x_order_units K i.val j.val hK j.isLt hij)
  y_order := fun d _ i j hij =>
    Nat.mul_le_mul_right d (y_order_units K i.val j.val hK j.isLt hij)
  xy_order := fun d _ _ j _ => Nat.mul_le_mul_right d
    ((x_end_le_Y K j.val hK j.isLt).trans (y_start_ge_Y K j.val hK))
  outside_agree := fun d _ zx zy zx' zy' p hp => outside_agree K d zx zy zx' zy' p hp
  x_local := by
    intro d _ zx zy zx' zy' i p hl hr he
    exact slot_local K d hK zx zy zx' zy' (false, i) p ⟨hl, hr⟩ he
  y_local := by
    intro d _ zx zy zx' zy' i p hl hr he
    exact slot_local K d hK zx zy zx' zy' (true, i) p ⟨hl, hr⟩ he
  x_injective := by
    intro d _ zx zx' zy i hn
    obtain ⟨p, hp, hne⟩ := slot_injective K d hK zx zy zx' zy (false, i) hn
    exact ⟨p, hp.1, hp.2, hne⟩
  y_injective := by
    intro d _ zx zy zy' i hn
    obtain ⟨p, hp, hne⟩ := slot_injective K d hK zx zy zx zy' (true, i) hn
    exact ⟨p, hp.1, hp.2, hne⟩
  yes_mem := fun d hd z => SparseK.yes_mem K d hK hd.1 z
  hybrid_not_mem := fun d hd zx zy i _ hne => SparseK.hybrid_not_mem K d hK hd.1 zx zy i hne

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.SparseK.yes_mem
#print axioms Agafonov.MultiheadLanguage.SparseK.bits_eq_of_mem
#print axioms Agafonov.MultiheadLanguage.SparseK.hybrid_not_mem
#print axioms Agafonov.MultiheadLanguage.sparseFamilyK
