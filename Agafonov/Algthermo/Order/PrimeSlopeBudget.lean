module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section

/-!
# Prime dilations and the mixed-order slope budget

In item 7, Theorem 5, two different scales of a family consisting
of one and primes share at most one slope.
-/

namespace Agafonov.Algthermo.Order

private theorem eq_of_prime_dvd_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : p ∣ q) : p = q := by
  rcases (Nat.dvd_prime hq).mp h with H | H
  · exact (hp.ne_one H).elim
  · exact H

private theorem prime_or_one_mul_eq {a b c d : ℕ}
    (ha : a = 1 ∨ Nat.Prime a) (hb : b = 1 ∨ Nat.Prime b)
    (hc : c = 1 ∨ Nat.Prime c) (hd : d = 1 ∨ Nat.Prime d)
    (H : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have positive {x : ℕ} (h : x = 1 ∨ Nat.Prime x) : 0 < x :=
    h.elim (fun h => h.symm ▸ Nat.zero_lt_one) Nat.Prime.pos
  have prime_dvd {x y : ℕ} (h : x = 1 ∨ Nat.Prime x) (p : Nat.Prime y) (d : y ∣ x) :
      y = x := by
    rcases h with rfl | h
    · exact (p.ne_one (Nat.dvd_one.mp d)).elim
    · exact eq_of_prime_dvd_prime p h d
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · have hc' : c = 1 := Nat.dvd_one.mp ⟨d, by simpa only [one_mul] using H⟩
      have hd' : d = 1 := by simpa [hc'] using H.symm
      exact Or.inl ⟨hc'.symm, hd'.symm⟩
    · have hdiv : b ∣ c * d := H ▸ dvd_mul_left b 1
      rcases hb.dvd_mul.mp hdiv with h | h
      · have he := prime_dvd hc hb h
        have hE : b * 1 = b * d := by simpa [← he] using H
        exact Or.inr ⟨Nat.eq_of_mul_eq_mul_left hb.pos hE, he⟩
      · have he := prime_dvd hd hb h
        have hE : 1 * b = c * b := by simpa [← he] using H
        exact Or.inl ⟨Nat.eq_of_mul_eq_mul_right hb.pos hE, he⟩
  · have hdiv : a ∣ c * d := H ▸ dvd_mul_right a b
    rcases ha.dvd_mul.mp hdiv with h | h
    · have hE := prime_dvd hc ha h
      rw [← hE] at H
      exact Or.inl ⟨hE, Nat.eq_of_mul_eq_mul_left ha.pos H⟩
    · have hE := prime_dvd hd ha h
      rw [← hE, Nat.mul_comm c a] at H
      exact Or.inr ⟨hE, Nat.eq_of_mul_eq_mul_left ha.pos H⟩

/-- At most one common slope can arise from distinct dilates of a set
whose members are one or prime. -/
theorem primeDilates_inter_card_le_one (R : Finset ℕ)
    (hR : ∀ r ∈ R, r = 1 ∨ Nat.Prime r)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    ((R.image fun r => u * r) ∩ (R.image fun r => v * r)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨a, ha, Hx₁⟩ := Finset.mem_image.mp hx₁
  obtain ⟨b, hb, Hx₂⟩ := Finset.mem_image.mp hx₂
  obtain ⟨c, hc, Hy₁⟩ := Finset.mem_image.mp hy₁
  obtain ⟨d, hd, Hy₂⟩ := Finset.mem_image.mp hy₂
  have H₁ : u * a = v * b := Hx₁.trans Hx₂.symm
  have H₂ : u * c = v * d := Hy₁.trans Hy₂.symm
  have H : a * d = b * c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hv)
    calc
      _ = (u * a) * (v * d) := by ac_rfl
      _ = (v * b) * (u * c) := by rw [H₁, H₂]
      _ = _ := by ac_rfl
  rcases prime_or_one_mul_eq (hR a ha) (hR d hd) (hR b hb) (hR c hc) H with h | h
  · have ha' : 0 < a := (hR a ha).elim
      (fun h => h.symm ▸ Nat.zero_lt_one) Nat.Prime.pos
    rw [← h.1] at H₁
    exact (huv (Nat.eq_of_mul_eq_mul_right ha' H₁)).elim
  · rw [h.1] at Hx₁
    exact Hx₁.symm.trans Hy₁

/-- Two such scaled families require at least twice the family size
minus one distinct source slopes. -/
theorem primeDilates_budget (R T : Finset ℕ)
    (hR : ∀ r ∈ R, r = 1 ∨ Nat.Prime r)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (h₁ : (R.image fun r => u * r) ⊆ T) (h₂ : (R.image fun r => v * r) ⊆ T) :
    2 * R.card - 1 ≤ T.card := by
  let A := R.image (fun r => u * r)
  let B := R.image (fun r => v * r)
  have hA : A.card = R.card := Finset.card_image_of_injective _
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left hu h)
  have hB : B.card = R.card := Finset.card_image_of_injective _
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left hv h)
  have hU : (A ∪ B).card ≤ T.card := Finset.card_le_card (Finset.union_subset h₁ h₂)
  have hI : (A ∩ B).card ≤ 1 := primeDilates_inter_card_le_one R hR hu hv huv
  have H := Finset.card_union_add_card_inter A B
  omega

end Agafonov.Algthermo.Order
