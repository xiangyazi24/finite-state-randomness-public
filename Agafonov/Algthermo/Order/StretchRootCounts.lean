module
public import Agafonov.Algthermo.Order.CoprimeDensity
public import Mathlib.NumberTheory.Divisors
@[expose] public section

/-!
# Normalized offsets of multiplicative stretches

For item 7, Theorem 4, multiply each stretched argument by L/a.
The normalized offset has a denominator dividing a. Each denominator
contributes at most a fixed multiple of its totient.
-/

namespace Agafonov.Algthermo.Order

open scoped BigOperators Classical

noncomputable section

/-- Normalize every affine offset to a common slope using the active stretches. -/
def stretchRootOffsets (L A : ℕ) (B : ℤ) (D : Finset ℕ) : Finset ℤ :=
  D.biUnion fun a => (Finset.range a).image (fun c : ℕ => ((L/a : ℕ) : ℤ) * ((A : ℤ)*(c : ℤ)+B))

private theorem stretch_offset_reduced {L a A c : ℕ} (hL : 0 < L) (ha : 0 < a)
    (haL : a ∣ L) (hc : c < a) (B : ℤ) :
    let k : ℤ := ((L/a : ℕ) : ℤ) * ((A : ℤ)*c+B)
    ∃ d u : ℕ, d ∣ a ∧ d ∣ L ∧ 0 < d ∧ d.Coprime u ∧ u ≤ (A+B.natAbs)*d ∧
      (k = ((L/d : ℕ) : ℤ)*u ∨ k = -(((L/d : ℕ) : ℤ)*u)) := by
  dsimp only
  let k : ℤ := ((L/a : ℕ) : ℤ) * ((A : ℤ)*c+B)
  let G := L.gcd k.natAbs
  let d := L / G
  let u := k.natAbs / G
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hL
  have hdG : d * G = L := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have huG : u * G = k.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd : 0 < d := Nat.div_gcd_pos_of_pos_left _ hL
  have hLdiva : 0 < L/a := Nat.div_pos (Nat.le_of_dvd hL haL) ha
  have hLa : (L/a)*a = L := Nat.div_mul_cancel haL
  have hLd : L/d = G := by rw [← hdG, Nat.mul_div_cancel_left _ hd]
  have hk : k.natAbs = (L/a)*((A : ℤ)*c+B).natAbs := by
    simp only [k, Int.natAbs_mul, Int.natAbs_natCast]
  have hGdiv : L/a ∣ G := by
    apply Nat.dvd_gcd
    · exact ⟨a, hLa.symm⟩
    · exact ⟨((A : ℤ)*c+B).natAbs, hk⟩
  obtain ⟨v, hv⟩ := hGdiv
  have hda : d ∣ a := by
    refine ⟨v, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hLdiva
    calc
      (L/a)*a = L := hLa
      _ = d * G := hdG.symm
      _ = (L/a)*(d*v) := by rw [hv]; ac_rfl
  have hcop : d.Coprime u := Nat.gcd_div_gcd_div_gcd_of_pos_left hL
  have hku : k.natAbs ≤ (A+B.natAbs)*L := by
    have hsum : ((A : ℤ)*c+B).natAbs ≤ A*c+B.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_add_le ((A : ℤ)*c) B
    have H : A*c+B.natAbs ≤ (A+B.natAbs)*a := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hc.le) (Nat.le_mul_of_pos_right _ ha)
    rw [hk]
    calc
      _ ≤ (L/a)*((A+B.natAbs)*a) := Nat.mul_le_mul_left _ (hsum.trans H)
      _ = (A+B.natAbs)*((L/a)*a) := by ac_rfl
      _ = _ := congrArg ((A+B.natAbs)*·) hLa
  have hbound : u ≤ (A+B.natAbs)*d := by
    apply Nat.le_of_mul_le_mul_right _ hG
    rw [huG, Nat.mul_assoc, hdG]
    exact hku
  refine ⟨d, u, hda, hda.trans haL, hd, hcop, hbound, ?_⟩
  have hh : (((L/d : ℕ) : ℤ)*u) = (k.natAbs : ℤ) := by
    rw [hLd, mul_comm]
    exact_mod_cast huG
  rw [hh]
  by_cases h : 0 ≤ k
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem normalized_root_bucket_count (L C d : ℕ) (hd : 0 < d) :
    let U := (Finset.Ico 0 ((C+1)*d)).filter (fun u => d.Coprime u)
    let R := U.image (fun u : ℕ => ((L/d : ℕ) : ℤ)*(u : ℤ)) ∪ U.image (fun u : ℕ => -(((L/d : ℕ) : ℤ)*(u : ℤ)))
    R.card ≤ 2 * (C+2) * d.totient := by
  dsimp only
  let U := (Finset.Ico 0 ((C+1)*d)).filter (fun u => d.Coprime u)
  have HU : U.card ≤ d.totient * (C+2) := by
    have H := Nat.Ico_filter_coprime_le (a := d) 0 ((C+1)*d) hd.ne'
    simpa [U, Nat.mul_div_cancel _ hd] using H
  calc
    _ ≤ (U.image (fun u : ℕ => ((L/d : ℕ) : ℤ)*(u : ℤ))).card +
        (U.image (fun u : ℕ => -(((L/d : ℕ) : ℤ)*(u : ℤ)))).card := Finset.card_union_le _ _
    _ ≤ U.card+U.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ _ := by nlinarith

/-- Bound the number of normalized offsets by totients of all divisors
of active stretches. -/
theorem stretchRootOffsets_card_le {L : ℕ} (hL : 0 < L) (A : ℕ) (B : ℤ) (D : Finset ℕ)
    (hD : ∀ a ∈ D, a ∣ L) :
    let V := L.divisors.filter (fun d => ∃ a ∈ D, d ∣ a)
    (stretchRootOffsets L A B D).card ≤ 2 * (A+B.natAbs+2) * ∑ d ∈ V, d.totient := by
  dsimp only
  let C := A+B.natAbs
  let V := L.divisors.filter (fun d => ∃ a ∈ D, d ∣ a)
  let U (d : ℕ) := (Finset.Ico 0 ((C+1)*d)).filter (fun u => d.Coprime u)
  let R (d : ℕ) := (U d).image (fun u : ℕ => ((L/d : ℕ) : ℤ)*(u : ℤ)) ∪ (U d).image (fun u : ℕ => -(((L/d : ℕ) : ℤ)*(u : ℤ)))
  have hsub : stretchRootOffsets L A B D ⊆ V.biUnion R := by
    intro k hk
    obtain ⟨a, ha, hImage⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨c, hRange, rfl⟩ := Finset.mem_image.mp hImage
    have haL := hD a ha
    have hap : 0 < a := Nat.pos_of_dvd_of_pos haL hL
    obtain ⟨d, u, hda, hdL, hd, hcop, hu, hval⟩ :=
      stretch_offset_reduced (A := A) (c := c) hL hap haL (Finset.mem_range.mp hRange) B
    have hu' : u ≤ C * d := hu
    have hU : u ∈ U d := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le u, by
        rw [Nat.add_mul, Nat.one_mul]
        exact hu'.trans_lt (Nat.lt_add_of_pos_right hd)⟩, hcop⟩
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdL, hL.ne'⟩, ⟨a, ha, hda⟩⟩, ?_⟩
    exact hval.elim (fun h => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hU,h.symm⟩))
      (fun h => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,hU,h.symm⟩))
  calc
    _ ≤ (V.biUnion R).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ V, (R d).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ V, 2*(C+2)*d.totient := Finset.sum_le_sum (fun d hd =>
      normalized_root_bucket_count L C d (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1))
    _ = _ := by rw [Finset.mul_sum]

end

end Agafonov.Algthermo.Order
