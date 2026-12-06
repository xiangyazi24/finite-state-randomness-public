module
public import Agafonov.Algthermo.CounterSelectionClock
public import Agafonov.Algthermo.Pushdown.SelectionPrefixTape
@[expose] public section

/-! Positive lower density makes the nested selected words an infinite
output. Additive prefix defects then transfer to all output ranks.

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov

open Filter
open scoped Classical

/-- Extending the input extends the selected prefix. -/
theorem selected_tape_prefix (keep : Word → Bool) (x : Tape) {n m : ℕ}
    (h : n ≤ m) :
    selectedWord keep (prefixList x n) <+: selectedWord keep (prefixList x m) := by
  induction m with
  | zero =>
    have h₀ : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    exact List.prefix_refl _
  | succ m ih =>
    by_cases hEq : n = m+1
    · subst n
      exact List.prefix_refl _
    · have hn : n ≤ m := by omega
      apply (ih hn).trans
      rw [selectedWord_tape_succ]
      exact List.prefix_append _ _

/-- A positive-density selection has an actual infinite output tape. -/
theorem exists_selects_of_density_pos (keep : Word → Bool) (x : Tape)
    (hd : 0 < selectionDensity keep x) :
    ∃ z : Tape, selects keep x z := by
  let w (n : ℕ) := selectedWord keep (prefixList x n)
  have hu (k : ℕ) : ∃ n, k < (w n).length := by
    obtain ⟨n, hn⟩ := selectedWord_tape_length_surjective keep x hd (k+1)
    exact ⟨n, by change k < (selectedWord keep (prefixList x n)).length; omega⟩
  obtain ⟨z, hz⟩ :=
    exists_stream_of_nested_words w (fun _ _ h => selected_tape_prefix keep x h) hu
  exact ⟨z, fun n => by simpa [w, prefixList] using hz n⟩

/-- A vanishing additive defect per input letter yields a lower frequency
bound at every output rank when the input lower density is positive. -/
theorem selects_liminf_count_of_defect (keep : Word → Bool) (x z : Tape) (a : Bit)
    (hd : 0 < selectionDensity keep x) (hz : selects keep x z) (b : ℝ)
    (hdef : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      b * ((selectedWord keep (prefixList x n)).length : ℝ) ≤
        ((selectedWord keep (prefixList x n)).count a : ℝ) + ε * (n : ℝ)) :
    b ≤ liminf (fun n : ℕ => ((prefixList z n).count a : ℝ)/(n : ℝ)) atTop := by
  let w (n : ℕ) := selectedWord keep (prefixList x n)
  let f (n : ℕ) : ℝ := ((w n).length : ℝ)/(n : ℝ)
  let g (n : ℕ) : ℝ := ((prefixList z n).count a : ℝ)/(n : ℝ)
  let δ : ℝ := selectionDensity keep x / 2
  have hδ : 0 < δ := half_pos hd
  have hδd : δ < liminf f atTop := half_lt_self hd
  have hflower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0, fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hδd hflower)
  have hg0 (n : ℕ) : 0 ≤ g n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hg1 (n : ℕ) : g n ≤ 1 := by
    by_cases hn : n = 0
    · simp [g, hn]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcount : (prefixList z n).count a ≤ n := by
        simpa [prefix_length] using
          (List.count_le_length (a := a) (l := prefixList z n))
      exact (div_le_iff₀ hn').mpr (by simpa using (Nat.cast_le.mpr hcount : _ ≤ (n : ℝ)))
  have hgb : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) g :=
    Filter.isBoundedUnder_of ⟨0, hg0⟩
  have hgc : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) g :=
    IsCoboundedUnder.of_frequently_le (a := (1 : ℝ)) (Frequently.of_forall hg1)
  change b ≤ liminf g atTop
  apply (le_liminf_iff' hgc hgb).2
  intro y hy
  let ε : ℝ := (b-y)*δ
  have hbd : 0 < b-y := sub_pos.mpr hy
  have hε : 0 < ε := mul_pos hbd hδ
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (hdef ε hε)
  apply eventually_atTop.mpr
  refine ⟨max (max N N') 1, ?_⟩
  intro j hj
  obtain ⟨n, hn⟩ := selectedWord_tape_length_surjective keep x hd j
  have hlen : (w n).length = j := hn
  have hjn : j ≤ n := hn ▸ selectedWord_tape_length_le keep x n
  have hNj : N ≤ j := (le_max_left ..).trans ((le_max_left ..).trans hj)
  have hN'j : N' ≤ j := (le_max_right ..).trans ((le_max_left ..).trans hj)
  have hjpos : 0 < j := (le_max_right ..).trans hj
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (hjpos.trans_le hjn)
  have hjpos' : (0 : ℝ) < j := Nat.cast_pos.mpr hjpos
  have hdense : δ*(n : ℝ) < j := by
    have hdn := (lt_div_iff₀ hnpos).mp (hN n (hNj.trans hjn))
    simpa [hlen] using hdn
  have hsmall : ε*(n : ℝ) ≤ (b-y)*(j : ℝ) := by
    exact (mul_assoc (b-y) δ (n : ℝ)) ▸
      mul_le_mul_of_nonneg_left hdense.le hbd.le
  have hw : w n = prefixList z j := by
    have h := hz n
    change w n = prefixList z (w n).length at h
    rwa [hlen] at h
  have hdn : b*(j : ℝ) ≤ ((prefixList z j).count a : ℝ) + ε*(n : ℝ) := by
    have hdn' : b*((w n).length : ℝ) ≤ ((w n).count a : ℝ) + ε*(n : ℝ) :=
      hN' n (hN'j.trans hjn)
    rw [hlen, hw] at hdn'
    exact hdn'
  exact (le_div_iff₀ hjpos').mpr (by linarith)

end Agafonov.Algthermo.Pushdown
