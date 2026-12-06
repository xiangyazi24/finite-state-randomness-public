module
public import Agafonov.Algthermo.SelectionRanks
public import Agafonov.Kamae1973.BadSpanBounds
@[expose] public section

/-!
# Tightness of fixed rank displacements on affine clocks

The finite patch cover used in item 7, Theorem S needs a tail bound on
physical displacement when a fixed number of ranks is added or removed.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology

private theorem rankSpan_count_le {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 0 < q) (d R N : ℕ) (c : ℤ) (hc : |c| ≤ (d : ℤ)) :
    ((Finset.range N).filter (fun t : ℕ =>
      (R : ℤ) ≤ |(e (((q : ℤ) * t + c).toNat) : ℤ) - e ((q * t : ℕ))|)).card ≤
      ((Finset.range (q * N)).filter (fun t => R ≤ selectorSpan e t (2 * d))).card + d := by
  classical
  let P (t : ℕ) := (R : ℤ) ≤ |(e (((q : ℤ) * t + c).toNat) : ℤ) - e (q * t)|
  let A := (Finset.range N).filter P
  let B := A.filter (fun t => d ≤ t)
  let C := (Finset.range (q * N)).filter (fun t => R ≤ selectorSpan e t (2 * d))
  let g (t : ℕ) := q * t - d
  have hmap : Set.MapsTo g B C := by
    intro t ht
    obtain ⟨htA, htD⟩ := Finset.mem_filter.mp ht
    obtain ⟨htN, htP⟩ := Finset.mem_filter.mp htA
    have htop := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp htN) hq
    have hlo : d ≤ q * t := htD.trans (Nat.le_mul_of_pos_left _ hq)
    have hleft : g t ≤ ((q : ℤ) * t + c).toNat := by
      have hc' := (abs_le.mp hc).1
      dsimp only [g]
      omega
    have hright : ((q : ℤ) * t + c).toNat ≤ g t + 2 * d := by
      have hc' := (abs_le.mp hc).2
      dsimp only [g]
      omega
    have he₁ := he.monotone hleft
    have he₂ := he.monotone hright
    have he₃ : e (g t) ≤ e (q * t) := he.monotone (Nat.sub_le (q * t) d)
    have he₄ : e (q * t) ≤ e (g t + 2 * d) := he.monotone (by dsimp [g]; omega)
    have hs := he.monotone (Nat.le_add_right (g t) (2 * d))
    have hb : R ≤ selectorSpan e (g t) (2 * d) := by
      unfold selectorSpan
      apply (Nat.cast_le (α := ℤ)).mp
      rw [Nat.cast_sub hs]
      apply htP.trans
      apply abs_le.mpr
      constructor <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt htop), hb⟩
  have hinj : Set.InjOn g B := by
    intro x hx y hy hh
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hxq := hx'.trans (Nat.le_mul_of_pos_left x hq)
    have hyq := hy'.trans (Nat.le_mul_of_pos_left y hq)
    have H : q * x = q * y := by dsimp [g] at hh; omega
    exact Nat.eq_of_mul_eq_mul_left hq H
  have hprefix : A ⊆ B ∪ Finset.range d := by
    intro n hn
    by_cases h : d ≤ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (lt_of_not_ge h))
  calc
    _ ≤ (B ∪ Finset.range d).card := Finset.card_le_card hprefix
    _ ≤ B.card + (Finset.range d).card := Finset.card_union_le _ _
    _ ≤ C.card + d := by
      rw [Finset.card_range]
      exact Nat.add_le_add_right (Finset.card_le_card_of_injOn g hmap hinj) _

/-- A fixed affine rank offset changes the physical address by a
bounded amount outside a set of arbitrarily small upper density. -/
theorem rank_offset_tight {e : ℕ → ℕ} (he : StrictMono e) (hg : HasLinearGrowth e)
    {q : ℕ} (hq : 0 < q) (c : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ N : ℕ in atTop,
      frequency (fun t =>
        (R : ℤ) ≤ |(e (((q : ℤ) * t + c).toNat) : ℤ) - e (q * t)|) N < ε := by
  classical
  obtain ⟨C, hC, hlin⟩ := exists_positive_linear_bound e hg
  let d := c.natAbs + 1
  have hd : |c| ≤ (d : ℤ) := by
    exact (Int.abs_eq_natAbs c).trans_le (by dsimp [d]; exact_mod_cast Nat.le_succ _)
  let η := ε / (2 * (q : ℝ))
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (C / η)
  have hD' : 0 < D := by
    have hpos : 0 < C / η := div_pos hC hη
    exact Nat.cast_pos.mp (hpos.trans hD)
  let R := D * (2 * d)
  have hR : 0 < R := Nat.mul_pos hD' (by dsimp [d]; omega)
  refine ⟨R, hR, ?_⟩
  let B (N : ℕ) := badSpanFraction e N (2 * d) R
  have hlim : limsup B atTop ≤ C / (D : ℝ) :=
    badSpanFraction_limsup_le e he hC hlin (by dsimp [d]; omega) hD'
  have hsmall : C / (D : ℝ) < η := by
    apply (div_lt_iff₀ (by exact_mod_cast hD')).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hη).mp hD
  have hB : ∀ᶠ N : ℕ in atTop, B N < η := eventually_lt_of_limsup_lt
    (hlim.trans_lt hsmall)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun N => by
      change badSpanFraction e N (2*d) R ≤ 1
      unfold badSpanFraction
      by_cases hN : N = 0
      · simp [hN]
      · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)).mpr
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range N))))
  have htop : Tendsto (fun N : ℕ => q * N) atTop atTop :=
    (show StrictMono (fun N : ℕ => q * N) from
      (fun _ _ h => Nat.mul_lt_mul_of_pos_left h hq)).tendsto_atTop
  have hrem : Tendsto (fun N : ℕ => (d : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
  filter_upwards [htop.eventually hB, hrem.eventually (Iio_mem_nhds (by positivity : 0 < ε/2)),
    eventually_ge_atTop (1 : ℕ)] with N hn hleft hN
  have hNP : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have H := rankSpan_count_le he hq d R N c hd
  have HE : frequency (fun t =>
      (R : ℤ) ≤ |(e (((q : ℤ) * t + c).toNat) : ℤ) - e (q * t)|) N ≤
      (q : ℝ) * B (q * N) + (d : ℝ) / (N : ℝ) := by
    unfold frequency
    dsimp only [B, badSpanFraction]
    have hcancel (a : ℝ) : (q : ℝ) * (a / ((q * N : ℕ) : ℝ)) = a / N := by
      rw [Nat.cast_mul]
      field_simp
    rw [hcancel, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast H) hNP.le
  have hbound := mul_lt_mul_of_pos_left hn hq'
  have hη' : (q : ℝ) * η = ε / 2 := by dsimp [η]; field_simp
  exact HE.trans_lt (by rw [hη'] at hbound; linarith)

end Agafonov.Algthermo.Order
