module
public import Agafonov.Algthermo.Energy.ReturnTupleCylinders
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-!
# Comparing return rates with deterministic uniform means

The rate argument in §4 compares a typical concatenation of a fixed number
of return blocks with a deterministic letter prefix. If the concatenation
is shorter, subadditivity bounds the extra suffix from above. If it is
longer, subadditivity bounds the prefix from below after subtracting that
suffix. The finite-horizon cylinder law transfers the probability of the
good return tuples to the uniform letter law.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo
open scoped BigOperators

private theorem returnRate_energy_appendBound {b : ℕ} (A : List (Fin b) → ℝ) (B : ℝ)
    (hsub : ∀ u z, A (u ++ z) ≤ A u + A z) (hB : ∀ u, |A u| ≤ B * u.length)
    {u w : List (Fin b)} (hp : u.IsPrefix w) :
    A w ≤ A u + B * ((w.length : ℝ) - (u.length : ℝ)) := by
  obtain ⟨z, hz⟩ := hp
  have hlen : (w.length : ℝ) = (u.length : ℝ) + (z.length : ℝ) := by
    have h := congrArg List.length hz
    rw [List.length_append] at h
    exact_mod_cast h.symm
  calc
    A w = A (u ++ z) := congrArg A hz.symm
    _ ≤ A u + A z := hsub _ _
    _ ≤ A u + B * (z.length : ℝ) := add_le_add_right ((le_abs_self _).trans (hB z)) _
    _ = _ := by rw [hlen]; ring

private theorem returnRate_finiteMean_le {ι : Type*} [Fintype ι]
    (F : ι → ℝ) (E : Finset ι) (a B C : ℝ)
    (hcard : 0 < (Fintype.card ι : ℝ)) (ha : 0 ≤ a)
    (hB : ∀ x, F x ≤ B) (hC : ∀ x ∈ E, F x ≤ C)
    (hprob : a ≤ (E.card : ℝ) / (Fintype.card ι : ℝ)) :
    (∑ x, F x) / (Fintype.card ι : ℝ) ≤ a * C + (1 - a) * B := by
  classical
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := hcard
  change (∑ x, F x) / d ≤ _
  by_cases hCB : C ≤ B
  · have hsum : (∑ x, F x) ≤ d * B + (E.card : ℝ) * (C - B) := by
      calc
        _ ≤ ∑ x, (B + if x ∈ E then C - B else 0) := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : x ∈ E
          · rw [ite_eq_left hx]
            linarith only [hC x hx]
          · simpa only [ite_eq_right hx, add_zero] using hB x
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, d]
    calc
      _ ≤ (d * B + (E.card : ℝ) * (C - B)) / d := div_le_div_of_nonneg_right hsum hd.le
      _ = B + ((E.card : ℝ) / d) * (C - B) := by field_simp [hd.ne']
      _ ≤ B + a * (C - B) :=
        add_le_add_right (mul_le_mul_of_nonpos_right hprob (sub_nonpos.mpr hCB)) _
      _ = _ := by ring
  · calc
      _ ≤ B := by
        apply (div_le_iff₀ hd).mpr
        rw [mul_comm B d]
        have hh : (∑ x, F x) ≤ ∑ _x : ι, B := Finset.sum_le_sum fun x _ => hB x
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d] using hh
      _ ≤ B + a * (C - B) := le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge hCB)))
      _ = _ := by ring

private theorem returnRate_uniformEnergy_eq_average {b : ℕ} (A : List (Fin b) → ℝ) (N : ℕ) :
    uniformEnergyAtLength A N =
      (∑ x : Fin N → Fin b, A (List.ofFn x) / (N : ℝ)) /
        (Fintype.card (Fin N → Fin b) : ℝ) := by
  unfold uniformEnergyAtLength
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ring

private theorem returnRate_tuple_mass_nonneg {b n : ℕ} {v : List (Fin b)}
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y})) :
    0 ≤ ∑ Y ∈ T, ∏ i, firstReturnWeight (Y i) :=
  Finset.sum_nonneg fun Y _ => Finset.prod_nonneg fun i _ => firstReturnWeight_nonneg (Y i)

/-- A family of short return concatenations gives an upper bound at the
deterministic prefix length. Here \`Lmin\` and \`Emax\` bound the member
length and energy from below and above respectively. -/
theorem returnRate_uniformEnergy_le_of_short {b n N : ℕ} (hb : 0 < b) (hN : 0 < N)
    {v : List (Fin b)} (A : List (Fin b) → ℝ) (B Lmin Emax : ℝ)
    (hsub : ∀ u z, A (u ++ z) ≤ A u + A z)
    (hB0 : 0 ≤ B) (hB : ∀ u, |A u| ≤ B * u.length)
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y}))
    (hshort : ∀ Y ∈ T, (returnTupleCylinderWord Y).length ≤ N)
    (hlen : ∀ Y ∈ T, Lmin ≤ ((returnTupleCylinderWord Y).length : ℝ))
    (henergy : ∀ Y ∈ T, A (returnTupleCylinderWord Y) ≤ Emax) :
    let a := ∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)
    uniformEnergyAtLength A N ≤ a * ((Emax + B * ((N : ℝ) - Lmin)) / (N : ℝ)) +
      (1 - a) * B := by
  classical
  let a := ∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)
  let C := Emax + B * ((N : ℝ) - Lmin)
  let E : Finset (Fin N → Fin b) := Finset.univ.filter fun x => A (List.ofFn x) ≤ C
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard : 0 < (Fintype.card (Fin N → Fin b) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr hb) _
  have hmass : a ≤ (E.card : ℝ) / (Fintype.card (Fin N → Fin b) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    apply returnTupleCylinders_mass_le_prefixEvent hb (le_rfl : N ≤ N) T E hshort
    intro Y hY x hpre
    have hx : x ∘ Fin.castLE (le_rfl : N ≤ N) = x := by
      funext i
      exact congrArg x (Fin.ext rfl)
    rw [hx]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc := returnRate_energy_appendBound A B hsub hB hpre
    simp only [List.length_ofFn] at hc
    exact hc.trans (add_le_add (henergy Y hY)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hlen Y hY) _) hB0))
  change uniformEnergyAtLength A N ≤ a * (C / (N : ℝ)) + (1 - a) * B
  rw [returnRate_uniformEnergy_eq_average]
  apply returnRate_finiteMean_le _ E a B (C / (N : ℝ)) hcard (returnRate_tuple_mass_nonneg T) _ _ hmass
  · intro x
    apply (div_le_iff₀ hN').mpr
    simpa only [List.length_ofFn] using (le_abs_self _).trans (hB (List.ofFn x))
  · intro x hx
    exact div_le_div_of_nonneg_right (Finset.mem_filter.mp hx).2 hN'.le

/-- A family of long return concatenations gives a lower bound at the
deterministic prefix length. Here \`Lmax\` and \`Emin\` bound the member
length and energy from above and below respectively. -/
theorem returnRate_le_uniformEnergy_of_long {b n N H : ℕ} (hb : 0 < b) (hN : 0 < N)
    {v : List (Fin b)} (hNH : N ≤ H) (A : List (Fin b) → ℝ) (B Lmax Emin : ℝ)
    (hsub : ∀ u z, A (u ++ z) ≤ A u + A z)
    (hB0 : 0 ≤ B) (hB : ∀ u, |A u| ≤ B * u.length)
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y}))
    (hH : ∀ Y ∈ T, (returnTupleCylinderWord Y).length ≤ H)
    (hlong : ∀ Y ∈ T, N ≤ (returnTupleCylinderWord Y).length)
    (hlen : ∀ Y ∈ T, ((returnTupleCylinderWord Y).length : ℝ) ≤ Lmax)
    (henergy : ∀ Y ∈ T, Emin ≤ A (returnTupleCylinderWord Y)) :
    let a := ∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)
    a * ((Emin - B * (Lmax - (N : ℝ))) / (N : ℝ)) - (1 - a) * B ≤
      uniformEnergyAtLength A N := by
  classical
  let a := ∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)
  let C := Emin - B * (Lmax - (N : ℝ))
  let E : Finset (Fin N → Fin b) := Finset.univ.filter fun x => C ≤ A (List.ofFn x)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard : 0 < (Fintype.card (Fin N → Fin b) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr hb) _
  have hmass : a ≤ (E.card : ℝ) / (Fintype.card (Fin N → Fin b) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    apply returnTupleCylinders_mass_le_prefixEvent hb hNH T E hH
    intro Y hY x hpre
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hp := returnTuple_observedPrefix hNH Y x (hlong Y hY) hpre
    have hc := returnRate_energy_appendBound A B hsub hB hp
    simp only [List.length_ofFn] at hc
    have hd := mul_le_mul_of_nonneg_left (sub_le_sub_right (hlen Y hY) (N : ℝ)) hB0
    dsimp [C]
    linarith only [henergy Y hY, hc, hd]
  have hmean := returnRate_finiteMean_le (fun x : Fin N → Fin b => -(A (List.ofFn x) / (N : ℝ)))
    E a B (-(C / (N : ℝ))) hcard (returnRate_tuple_mass_nonneg T)
    (fun x => by
      rw [← neg_div]
      apply (div_le_iff₀ hN').mpr
      simpa only [List.length_ofFn] using (neg_le_abs _).trans (hB (List.ofFn x)))
    (fun x hx => neg_le_neg (div_le_div_of_nonneg_right (Finset.mem_filter.mp hx).2 hN'.le))
    hmass
  rw [Finset.sum_neg_distrib, neg_div, ← returnRate_uniformEnergy_eq_average] at hmean
  change a * (C / (N : ℝ)) - (1 - a) * B ≤ uniformEnergyAtLength A N
  nlinarith only [hmean]


end Agafonov.Algthermo.Energy
