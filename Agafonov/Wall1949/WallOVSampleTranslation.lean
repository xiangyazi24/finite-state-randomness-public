import Agafonov.Wall1949.WallOVProduct
import Agafonov.Wall1949.WallTranslationMetric

/-!
# Passing from a Fourier sample to a Class V counterexample

In part D of the integer-translation argument for Wall's Class V, the
resonant frequency has mean one quarter. Translation multiplies its centered
observations by the characters of the negative powers of the base.
-/

noncomputable section
namespace Agafonov.Wall1949

open Filter Set
open scoped Topology ComplexConjugate

/-- One-based Cesàro convergence as used by Wall's Weyl sums in part D. -/
def CharacterMean (u : ℕ → ℂ) (z : ℂ) : Prop :=
  Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, u (j+1)) / (N : ℂ)) atTop (𝓝 z)

private theorem mean_congr {u v : ℕ → ℂ} {z : ℂ} (hu : CharacterMean u z)
    (he : ∀ n, u n = v n) : CharacterMean v z := (funext he) ▸ hu

private theorem mean_scale {u : ℕ → ℂ} {z : ℂ} (c : ℂ) (hu : CharacterMean u z) :
    CharacterMean (fun n => c * u n) (c*z) := by
  unfold CharacterMean at *
  simpa only [← Finset.mul_sum, mul_div_assoc] using hu.const_mul c

private theorem mean_add {u v : ℕ → ℂ} {z w : ℂ} (hu : CharacterMean u z)
    (hv : CharacterMean v w) : CharacterMean (fun n => u n + v n) (z+w) := by
  unfold CharacterMean at *
  simpa only [Finset.sum_add_distrib, add_div] using hu.add hv

private theorem mean_const (c : ℂ) : CharacterMean (fun _ => c) c := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [Finset.sum_const, nsmul_eq_mul, hn]

private theorem mean_char_iff (ρ y : ℝ) (h : ℤ) (z : ℂ) :
    CharacterMean (fun n => char ((h : ℝ)*ρ^n) y) z ↔
      Tendsto (fun N : ℕ => wallWeylSum (fun n : ℕ => y*ρ^n) h N / (N : ℂ))
        atTop (𝓝 z) := by
  have he (N : ℕ) : (∑ j ∈ Finset.range N, char ((h : ℝ)*ρ^(j+1)) y) =
      wallWeylSum (fun n : ℕ => y*ρ^n) h N := by
    apply Finset.sum_congr rfl
    intro j _
    unfold char
    congr 1
    push_cast
    ring
  simp only [CharacterMean, he]

private theorem char_conjugate (t y : ℝ) : conj (char t y) = char (-t) y := by
  unfold char
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private theorem mean_conjugate {u : ℕ → ℂ} {z : ℂ} (hu : CharacterMean u z) :
    CharacterMean (fun n => conj (u n)) (conj z) := by
  unfold CharacterMean at *
  have hh := Complex.continuous_conj.continuousAt.tendsto.comp hu
  simpa [Function.comp_def] using hh

private theorem char_translate (t y : ℝ) : char t (-1) * char t y = char t (y-1) := by
  unfold char
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem positive_modes_UD (ρ y : ℝ)
    (hpos : ∀ k : ℕ, 1 ≤ k → CharacterMean (fun n => char ((k : ℝ)*ρ^n) y) 0) :
    WallUD (fun n : ℕ => y*ρ^n) := by
  apply wallUD_of_weyl
  intro h hh
  apply (mean_char_iff ρ y h 0).mp
  cases h with
  | ofNat k =>
    have hk : k ≠ 0 := fun e => hh (e ▸ rfl)
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hpos k (Nat.pos_of_ne_zero hk)
  | negSucc k =>
    have hg := mean_conjugate (hpos (k+1) (by omega))
    simp only [map_zero, char_conjugate] at hg
    apply mean_congr hg
    intro n
    congr 1
    push_cast
    ring

/-- The resonant, translated and integer tests give the Class V witness in part D. -/
theorem translated_sample_counterexample (β y : ℝ) (hβ : β ∈ G) (hy : y ∈ K)
    (hbase : WallUD (fun n : ℕ => β^n))
    (hres : CharacterMean (fun n => char (β^n) y - 1/4) 0)
    (hshift : CharacterMean (fun n => char (β^n) (-1) * (char (β^n) y - 1/4)) 0)
    (hhigher : ∀ k : ℕ, 2 ≤ k →
      CharacterMean (fun n => char ((k : ℝ)*β^n) (-1) * char ((k : ℝ)*β^n) y) 0)
    (hint : ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k →
      CharacterMean (fun n => char ((k : ℝ)*(b : ℝ)^n) y) 0) :
    ∃ R : WallRealBaseFamily, ∃ x : ℝ,
      x ∈ Ioo (0 : ℝ) 1 ∧ WallClassV R x ∧ ¬ WallClassV R (x+1) := by
  have hneg : CharacterMean (fun n => char (β^n) (-1)) 0 := by
    have hw := wallUD_weyl_forward _ hbase (-1) (by norm_num)
    have hw' := (mean_char_iff β 1 (-1) 0).mpr (by simpa using hw)
    apply mean_congr hw'
    intro n
    simp [char]
  have hfund : CharacterMean (fun n => char (β^n) (y-1)) 0 := by
    have hh := mean_add hshift (mean_scale (1/4) hneg)
    simp only [mul_zero, add_zero] at hh
    apply mean_congr hh
    intro n
    rw [← char_translate]
    ring
  have hbetaUD : WallUD (fun n : ℕ => (y-1)*β^n) := by
    apply positive_modes_UD
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | h
    · simpa using hfund
    · simpa only [char_translate] using hhigher k (by omega)
  have hfail : ¬WallUD (fun n : ℕ => y*β^n) := by
    intro huw
    have hz := wallUD_weyl_forward _ huw 1 (by norm_num)
    have hz' := (mean_char_iff β y 1 0).mpr hz
    have hn := mean_add hres (mean_const (1/4))
    simp only [sub_add_cancel, zero_add] at hn
    simp only [Int.cast_one, one_mul] at hz'
    have := tendsto_nhds_unique hn hz'
    norm_num at this
  let B : Set ℝ := (fun n : ℕ => ((n+2 : ℕ) : ℝ)) '' univ
  let R : WallRealBaseFamily := {
    carrier := insert β B
    countable := (countable_univ.image _).insert _
    gt_one := by
      rintro ρ (rfl | ⟨n, _, rfl⟩)
      · linarith [hβ.1]
      · change (1 : ℝ) < ((n+2 : ℕ) : ℝ)
        exact_mod_cast (show 1 < n+2 by omega)
    contains_integer_bases := by
      intro r hr
      refine Or.inr ⟨r-2, trivial, ?_⟩
      change ((r-2+2 : ℕ) : ℝ) = (r : ℝ)
      exact_mod_cast (show r-2+2=r by omega) }
  refine ⟨R, y-1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_, ?_⟩
  · rintro ρ (rfl | ⟨n, _, rfl⟩)
    · exact hbetaUD
    · have hu := positive_modes_UD ((n+2 : ℕ) : ℝ) y (hint (n+2) (by omega))
      simpa [sub_eq_add_neg] using (wallUD_add_integer_for_integer_base (n+2) y (-1)).mpr hu
  · intro h
    apply hfail
    simpa using h β (show β ∈ R.carrier from Or.inl rfl)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.translated_sample_counterexample
