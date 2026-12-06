module
public import Agafonov.Algthermo.Order.CoprimeDensity
public import Mathlib.NumberTheory.Divisors
@[expose] public section

/-!
# Average totient ratio over multiplicative stretches

The root count in item 7, Theorem 4 is proportional to the sum of
φ(d)/d over the divisors of a stretch product. Its average tends to
zero along products of larger finite initial sets of primes.
-/

namespace Agafonov.Algthermo.Order

open scoped BigOperators Classical

noncomputable section

private def stretchTotientAverage (L : ℕ) : ℝ :=
  (∑ d ∈ L.divisors, (d.totient : ℝ) / d) / (L.divisors.card : ℝ)

private theorem stretchDivisors_extend {L p : ℕ} (hL : 0 < L) (hp : p.Prime) :
    (p*L).divisors = L.divisors ∪ L.divisors.image (fun d => p*d) := by
  ext d
  rw [Finset.mem_union, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, _⟩
    by_cases hpd : p ∣ d
    · obtain ⟨u, rfl⟩ := hpd
      obtain ⟨v, hv⟩ := hd
      have hv' : L = u * v := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        simpa [Nat.mul_assoc] using hv
      exact Or.inr (Finset.mem_image.mpr ⟨u, Nat.mem_divisors.mpr ⟨⟨v, hv'⟩, hL.ne'⟩, rfl⟩)
    · exact Or.inl ⟨((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd), hL.ne'⟩
  · rintro (⟨hd, _⟩ | hd)
    · exact ⟨hd.trans (dvd_mul_left L p), Nat.mul_ne_zero hp.ne_zero hL.ne'⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hw), Nat.mul_ne_zero hp.ne_zero hL.ne'⟩

private theorem stretchTotientAverage_extend {L p : ℕ} (hL : 0 < L) (hp : p.Prime) (hPL : ¬ p ∣ L) :
    stretchTotientAverage (p*L) = (1 - (1 : ℝ)/(2*p)) * stretchTotientAverage L := by
  let D := L.divisors
  let E := D.image (fun d => p*d)
  have hDE : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro d hd he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact hPL ((dvd_mul_right p u).trans (Nat.dvd_of_mem_divisors hd))
  have hf : Function.Injective (fun d : ℕ => p*d) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
  have hc : E.card = D.card := Finset.card_image_of_injective _ hf
  have hweight (d : ℕ) (hd : d ∈ D) : ((p*d).totient : ℝ) / ((p*d : ℕ) : ℝ) =
      (1 - (1 : ℝ) / p) * ((d.totient : ℝ) / d) := by
    have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hPL (h.trans (Nat.dvd_of_mem_divisors hd)))
    rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    push_cast [Nat.cast_sub hp.one_lt.le]
    field_simp
  have hS : (∑ d ∈ E, (d.totient : ℝ) / d) =
      (1 - (1 : ℝ) / p) * ∑ d ∈ D, (d.totient : ℝ) / d := by
    rw [Finset.sum_image hf.injOn, Finset.mul_sum]
    exact Finset.sum_congr rfl hweight
  have hde : (p*L).divisors = D ∪ E := stretchDivisors_extend hL hp
  unfold stretchTotientAverage
  rw [hde, Finset.sum_union hDE, Finset.card_union_of_disjoint hDE, hc, hS]
  change _ = (1 - (1 : ℝ)/(2*p)) * ((∑ d ∈ D, (d.totient : ℝ) / d) / (D.card : ℝ))
  simp only [Nat.cast_add]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hD : (D.card : ℝ) ≠ 0 := by
    have H : D.Nonempty := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hL.ne'⟩⟩
    exact_mod_cast (Finset.card_pos.mpr H).ne'
  field_simp
  ring

private theorem stretchTotientAverage_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    stretchTotientAverage (∏ p ∈ P, p) = ∏ p ∈ P, (1 - (1 : ℝ)/(2*p)) := by
  induction P using Finset.induction_on with
  | empty => norm_num [stretchTotientAverage]
  | insert p P hp ih =>
    have hpp : p.Prime := hP _ (Finset.mem_insert_self _ _)
    have hP' (d : ℕ) (hd : d ∈ P) : d.Prime := hP _ (Finset.mem_insert_of_mem hd)
    have hL : 0 < ∏ q ∈ P, q := Finset.prod_pos (fun q hq => (hP' q hq).pos)
    have hpd : ¬ p ∣ ∏ q ∈ P, q := by
      intro h
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime (fun q : ℕ => q)).mp h
      rcases (Nat.dvd_prime (hP' q hq)).mp hpq with H | H
      · exact hpp.ne_one H
      · exact hp (H.symm ▸ hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, stretchTotientAverage_extend hL hpp hpd, ih hP']

/-- A squarefree primorial can make the divisor average of φ(d)/d
arbitrarily small. -/
theorem exists_small_stretchTotientAverage {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ (∑ d ∈ L.divisors, (d.totient : ℝ)/d) < ε * L.divisors.card := by
  obtain ⟨K, hK⟩ := exists_prime_reciprocal_sum_gt (-2*Real.log ε)
  let P := K.primesBelow
  let L := ∏ p ∈ P, p
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hL := Finset.prod_pos (fun p hp' => (hp p hp').pos)
  have hcard : 0 < (L.divisors.card : ℝ) := by
    have hx : L.divisors.Nonempty := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hL.ne'⟩⟩
    exact_mod_cast Finset.card_pos.mpr hx
  refine ⟨L, hL, (div_lt_iff₀ hcard).mp ?_⟩
  change stretchTotientAverage L < ε
  rw [stretchTotientAverage_prod P hp]
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-(1 : ℝ)/(2*p)) := by
      apply Finset.prod_le_prod₀
      · intro p hp'
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (hp p hp').one_lt.le
        have hpp : (1 : ℝ) ≤ 2*p := by linarith
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hpp)
      · intro p _
        simpa only [neg_div, ← sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 : ℝ)/(2*p))
    _ = Real.exp (-(1/2) * ∑ p ∈ P, (1 : ℝ)/p) := by
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp'
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p hp').ne_zero
      field_simp
    _ < ε := by
      rw [← Real.exp_log hε]
      exact Real.exp_lt_exp.mpr (by change -2*Real.log ε < ∑ p ∈ P, (1 : ℝ)/p at hK; linarith)

end

end Agafonov.Algthermo.Order
