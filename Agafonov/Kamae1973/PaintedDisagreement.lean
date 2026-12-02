import Agafonov.Kamae1973.ErgodicPaintedSequence

/-!
# Disagreement counts for painted sequences

The finite disagreement count is bounded by uncovered coordinates, bad
selected blocks, and the discrepancy of the balanced offset choices. This is
the finite counting step in Kamae (1973), proof of Theorem 1, §3.3.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

private lemma painted_disagreement_partition
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (hH : 0 < H)
    (choice : ℕ → Fin L) (Q : ℕ) :
    (Finset.range (Q * H)).filter
      (fun i => s i ≠ paintedSequence s L H G g filler choice i) =
    (Finset.range Q).biUnion
      (fun q => paintedDisagreementStarts s L H G g filler q (choice q)) := by
  classical
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
  constructor
  · rintro ⟨hiQ, hdis⟩
    let q : ℕ := i / H
    have hqQ : q < Q := by
      dsimp [q]
      exact (Nat.div_lt_iff_lt_mul hH).2 hiQ
    have hqmul : q * H ≤ i := by
      dsimp [q]
      exact Nat.div_mul_le_self i H
    have hdecomp : i = H * q + i % H := by
      dsimp [q]
      have h := Nat.mod_add_div i H
      omega
    have hmod : i % H < H := Nat.mod_lt i hH
    have hmul : (q + 1) * H = H * q + H := by
      dsimp [q]
      ring
    have hupper : i < (q + 1) * H := by omega
    have hpaint :
        paintedSequence s L H G g filler choice i =
          paintedBlockValue s L H G g filler (choice q) q i := by
      simp [paintedSequence, q]
    have hdis' :
        s i ≠ paintedBlockValue s L H G g filler (choice q) q i := by
      simpa [hpaint] using hdis
    refine ⟨q, hqQ, ?_⟩
    change i ∈ (Finset.range ((q + 1) * H)).filter
      (fun t => q * H ≤ t ∧ t < (q + 1) * H ∧
        s t ≠ paintedBlockValue s L H G g filler (choice q) q t)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hupper, ⟨hqmul, hupper, hdis'⟩⟩
  · rintro ⟨q, hqQ, hi⟩
    change i ∈ (Finset.range ((q + 1) * H)).filter
      (fun t => q * H ≤ t ∧ t < (q + 1) * H ∧
        s t ≠ paintedBlockValue s L H G g filler (choice q) q t) at hi
    rcases Finset.mem_filter.mp hi with ⟨_, ⟨hlo, hupper, hdis⟩⟩
    have hqle : q ≤ i / H :=
      (Nat.le_div_iff_mul_le hH).2 hlo
    have hqhi : i / H < q + 1 :=
      (Nat.div_lt_iff_lt_mul hH).2 hupper
    have hdiv : i / H = q := by omega
    have hqBound :
        (q + 1) * H ≤ Q * H :=
      Nat.mul_le_mul_right H
        (Nat.succ_le_of_lt hqQ)
    have hiQ : i < Q * H := lt_of_lt_of_le hupper hqBound
    have hpaint :
        paintedSequence s L H G g filler choice i =
          paintedBlockValue s L H G g filler (choice q) q i := by
      simp [paintedSequence, hdiv]
    refine ⟨hiQ, ?_⟩
    simpa [hpaint] using hdis

private lemma bad_admissible_starts_sum_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (hL : 0 < L) (Q : ℕ) :
    (∑ q ∈ Finset.range Q,
      (badAdmissibleStarts s L G q H).card) ≤
    ((Finset.range (Q * H)).filter
      (fun i => wordAt s i L ∉ G)).card := by
  classical
  let B : ℕ → Finset ℕ := fun q => badAdmissibleStarts s L G q H
  let Btotal : Finset ℕ :=
    (Finset.range (Q * H)).filter (fun i => wordAt s i L ∉ G)
  have hdisj : ((Finset.range Q : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro q hq p hp hqp
    apply Finset.disjoint_left.mpr
    intro i hiq hip
    change i ∈ (Finset.range ((q + 1) * H)).filter
      (fun t => q * H ≤ t ∧ t + L ≤ (q + 1) * H ∧
        wordAt s t L ∉ G) at hiq
    change i ∈ (Finset.range ((p + 1) * H)).filter
      (fun t => p * H ≤ t ∧ t + L ≤ (p + 1) * H ∧
        wordAt s t L ∉ G) at hip
    rcases Finset.mem_filter.mp hiq with ⟨_, ⟨hqlow, hqhigh, _⟩⟩
    rcases Finset.mem_filter.mp hip with ⟨_, ⟨hplow, hphigh, _⟩⟩
    rcases lt_or_gt_of_ne hqp with hqp' | hpq'
    · have hgap : (q + 1) * H ≤ p * H :=
        Nat.mul_le_mul_right H (Nat.succ_le_of_lt hqp')
      have hboundary : (q + 1) * H = q * H + H := by ring
      have hil : i < i + L := Nat.lt_add_of_pos_right hL
      omega
    · have hgap : (p + 1) * H ≤ q * H :=
        Nat.mul_le_mul_right H (Nat.succ_le_of_lt hpq')
      have hboundary : (p + 1) * H = p * H + H := by ring
      have hil : i < i + L := Nat.lt_add_of_pos_right hL
      omega
  have hsub : (Finset.range Q).biUnion B ⊆ Btotal := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨q, hq, hiq⟩
    change i ∈ (Finset.range ((q + 1) * H)).filter
      (fun t => q * H ≤ t ∧ t + L ≤ (q + 1) * H ∧
        wordAt s t L ∉ G) at hiq
    rcases Finset.mem_filter.mp hiq with ⟨_, ⟨hqlow, hqhigh, hbad⟩⟩
    have hqBound :
        (q + 1) * H ≤ Q * H :=
      Nat.mul_le_mul_right H
        (Nat.succ_le_of_lt (Finset.mem_range.mp hq))
    have hil : i < i + L := Nat.lt_add_of_pos_right hL
    have hiQ : i < Q * H := by omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hiQ, hbad⟩
  have hcard := Finset.card_biUnion hdisj
  calc
    (∑ q ∈ Finset.range Q, (badAdmissibleStarts s L G q H).card) =
        ((Finset.range Q).biUnion B).card := by
          simpa [B] using hcard.symm
    _ ≤ Btotal.card := Finset.card_le_card hsub

private lemma norm_constant_fin_one (x : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 => x)‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- The disagreements of a painted sequence below a union of complete
superblocks are bounded by the uncovered coordinates, bad selected blocks,
and the balanced offset discrepancy. Kamae (1973), proof of Theorem 1,
§3.3. -/
theorem painted_disagreement_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (hL : 0 < L) (hH : 0 < H)
    (choice : ℕ → Fin L)
    (hchoice : ∀ Q : ℕ,
      ‖∑ q ∈ Finset.range Q,
        (offsetVolumeVector s L H G q (choice q) -
          weightedMean (uniformOffsetWeight L)
            (offsetVolumeVector s L H G q))‖ ≤
      2 * ((L : ℝ) * (H + 1 : ℝ)) * Real.sqrt (Q : ℝ))
    (Q : ℕ) :
    (countBelow {i : ℕ | s i ≠ paintedSequence s L H G g filler choice i}
      (Q * H) : ℝ) ≤
      2 * (L : ℝ) * Q +
        (((Finset.range (Q * H)).filter
          (fun i => wordAt s i L ∉ G)).card : ℝ) +
        2 * ((L : ℝ) * (H + 1 : ℝ)) * Real.sqrt (Q : ℝ) := by
  classical
  let D : Finset ℕ :=
    (Finset.range (Q * H)).filter
      (fun i => s i ≠ paintedSequence s L H G g filler choice i)
  let T : ℕ → Finset ℕ :=
    fun q => paintedDisagreementStarts s L H G g filler q (choice q)
  let V : ℕ → ℝ :=
    fun q => offsetBadBlockVolume s L G q H (choice q).val
  let B : ℕ → ℝ :=
    fun q => (badAdmissibleStarts s L G q H).card
  let E : ℝ := ∑ q ∈ Finset.range Q, (V q - B q)
  have hD :
      D = (Finset.range Q).biUnion T := by
    exact painted_disagreement_partition s L H G g filler hH choice Q
  have hDcard : D.card ≤ ∑ q ∈ Finset.range Q, (T q).card := by
    rw [hD]
    exact Finset.card_biUnion_le
  have hDreal :
      (D.card : ℝ) ≤ ∑ q ∈ Finset.range Q, ((T q).card : ℝ) := by
    exact_mod_cast hDcard
  have hTbound (q : ℕ) :
      ((T q).card : ℝ) ≤ 2 * (L : ℝ) + V q := by
    have hpaint :=
      paintedDisagreementStarts_card_le s L H G g filler q (choice q) hL
    have hunc :=
      Nat.le_of_lt
        (offsetUncoveredCount_lt q H L (choice q).val hL (choice q).isLt)
    have hnat :
        (T q).card ≤ 2 * L +
          L * (badOffsetBlocks s L H G q (choice q)).card := by
      exact hpaint.trans (Nat.add_le_add_right hunc _)
    change ((paintedDisagreementStarts s L H G g filler q (choice q)).card : ℝ) ≤
      2 * (L : ℝ) +
        (L : ℝ) * ((badOffsetBlocks s L H G q (choice q)).card : ℝ)
    exact_mod_cast hnat
  have hTsum :
      (∑ q ∈ Finset.range Q, ((T q).card : ℝ)) ≤
        2 * (L : ℝ) * Q + ∑ q ∈ Finset.range Q, V q := by
    calc
      (∑ q ∈ Finset.range Q, ((T q).card : ℝ)) ≤
          ∑ q ∈ Finset.range Q, (2 * (L : ℝ) + V q) :=
        Finset.sum_le_sum (fun q _ => hTbound q)
      _ = 2 * (L : ℝ) * Q + ∑ q ∈ Finset.range Q, V q := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hvec :
      (∑ q ∈ Finset.range Q,
        (offsetVolumeVector s L H G q (choice q) -
          weightedMean (uniformOffsetWeight L)
            (offsetVolumeVector s L H G q))) =
      WithLp.toLp 2 (fun _ : Fin 1 => E) := by
    calc
      (∑ q ∈ Finset.range Q,
        (offsetVolumeVector s L H G q (choice q) -
          weightedMean (uniformOffsetWeight L)
            (offsetVolumeVector s L H G q))) =
        ∑ q ∈ Finset.range Q,
          (WithLp.toLp 2
              (fun _ : Fin 1 => V q) -
            WithLp.toLp 2 (fun _ : Fin 1 => B q)) := by
              apply Finset.sum_congr rfl
              intro q _
              change
                (WithLp.toLp 2 (fun _ : Fin 1 =>
                  offsetBadBlockVolume s L G q H (choice q).val) -
                  weightedMean (uniformOffsetWeight L)
                    (offsetVolumeVector s L H G q)) =
                (WithLp.toLp 2 (fun _ : Fin 1 => V q) -
                  WithLp.toLp 2 (fun _ : Fin 1 => B q))
              rw [offsetVolumeVector_weightedMean_eq_badStarts s L H G q hL]
      _ = WithLp.toLp 2 (fun _ : Fin 1 => E) := by
        ext j
        simp [E, Finset.sum_sub_distrib]
  have hbal : |E| ≤
      2 * ((L : ℝ) * (H + 1 : ℝ)) * Real.sqrt (Q : ℝ) := by
    have h := hchoice Q
    rw [hvec, norm_constant_fin_one] at h
    exact h
  have hvol :
      (∑ q ∈ Finset.range Q, V q) ≤
        (∑ q ∈ Finset.range Q, B q) +
          2 * ((L : ℝ) * (H + 1 : ℝ)) * Real.sqrt (Q : ℝ) := by
    have hsum :
        (∑ q ∈ Finset.range Q, V q) =
          (∑ q ∈ Finset.range Q, B q) + E := by
      calc
        (∑ q ∈ Finset.range Q, V q) =
            (∑ q ∈ Finset.range Q, B q) +
              ((∑ q ∈ Finset.range Q, V q) -
                (∑ q ∈ Finset.range Q, B q)) := by ring
        _ = (∑ q ∈ Finset.range Q, B q) + E := by
          rw [← Finset.sum_sub_distrib]
    rw [hsum]
    linarith [le_abs_self E, hbal]
  have hbadNat := bad_admissible_starts_sum_le s L H G hL Q
  have hbadReal :
      (∑ q ∈ Finset.range Q, B q) ≤
        (((Finset.range (Q * H)).filter
          (fun i => wordAt s i L ∉ G)).card : ℝ) := by
    dsimp [B]
    exact_mod_cast hbadNat
  have hcount : countBelow
      {i : ℕ | s i ≠ paintedSequence s L H G g filler choice i}
      (Q * H) = D.card := by
    simp [countBelow, D]
  rw [hcount]
  calc
    (D.card : ℝ) ≤
        2 * (L : ℝ) * Q + ∑ q ∈ Finset.range Q, V q := hDreal.trans hTsum
    _ ≤ 2 * (L : ℝ) * Q +
          (((Finset.range (Q * H)).filter
            (fun i => wordAt s i L ∉ G)).card : ℝ) +
          2 * ((L : ℝ) * (H + 1 : ℝ)) * Real.sqrt (Q : ℝ) := by
        linarith [hvol, hbadReal]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.painted_disagreement_le
