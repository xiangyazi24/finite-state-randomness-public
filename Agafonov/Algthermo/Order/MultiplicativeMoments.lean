module
public import Agafonov.Algthermo.NullKernelBlockTests
public import Agafonov.Algthermo.NullKernelGroupLaw
@[expose] public section

/-!
# Affine moments of a multiplicative tape

In item 7, Proposition B, a normal completely multiplicative binary tape
has zero affine product mean when a rational root has odd multiplicity.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

noncomputable section

/-- On binary letters, sign converts addition modulo two into multiplication. -/
theorem letterSign_add (a b : Fin 2) :
    kernelLetterSign (a + b) = kernelLetterSign a * kernelLetterSign b := by
  have casesBit (z : Fin 2) : z = 0 ∨ z = 1 := by
    fin_cases z <;> decide
  have hbit : (1 : Fin 2) ≠ 0 := by decide
  rcases casesBit a with rfl | rfl
  · simp [kernelLetterSign]
  rcases casesBit b with rfl | rfl
  · simp [kernelLetterSign]
  · have hsum : (1 : Fin 2) + 1 = 0 := rfl
    norm_num [hsum, kernelLetterSign, hbit]

private theorem letterSign_mul_self (a : Fin 2) :
    kernelLetterSign a * kernelLetterSign a = 1 := by
  by_cases h : a = 0 <;> norm_num [kernelLetterSign, h]

/-- The signs of the two binary letters cancel after an odd power. -/
theorem letterSign_odd_power_sum {n : ℕ} (hn : Odd n) :
    (∑ a : Fin 2, kernelLetterSign a ^ n) = 0 := by
  obtain ⟨k, hk⟩ := hn
  have hexp : n = 2 * k + 1 := by omega
  have hneg : (-1 : ℝ) ^ n = -1 := by
    rw [hexp, pow_add, pow_mul]
    norm_num
  have hbit : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.sum_univ_two]
  simp [kernelLetterSign, hbit, hneg]

private theorem scaled_offset_eq_iff {s t m n D a b : ℤ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hD : D ≠ 0)
    (hm : m * s = D) (hn : n * t = D) :
    m * a = n * b ↔ a * t = b * s := by
  have hleft : (s * t) * (m * a) = D * (a * t) := by
    rw [← hm]
    ring
  have hright : (s * t) * (n * b) = D * (b * s) := by
    rw [← hn]
    ring
  constructor
  · intro h
    apply mul_left_cancel₀ hD
    rw [← hleft, ← hright, h]
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero hs ht)
    rw [hleft, hright, h]

/-- The indices whose affine forms have the same rational root as the
form at index i. -/
def affineRootFiber {I : Type*} [Fintype I] (f : I → AffineForm) (i : I) : Finset I :=
  Finset.univ.filter fun j =>
    (f j).offset * ((f i).slope : ℤ) = (f i).offset * ((f j).slope : ℤ)

/-- A normal completely multiplicative binary tape has zero Cesàro
product mean if a rational root has odd multiplicity. -/
theorem multiplicative_affine_moment_of_odd_root {I : Type*} [Fintype I]
    (x : ℕ → Fin 2) (hx : IsNormal x)
    (hmulTape : ∀ m n : ℕ, 0 < m → 0 < n → x (m * n) = x m + x n)
    (f : I → AffineForm) (i : I) (hodd : Odd (affineRootFiber f i).card) :
    Tendsto (scalarCesaro (fun t => ∏ j, kernelLetterSign (x ((f j).cell t))))
      atTop (𝓝 0) := by
  classical
  let D : ℕ := ∏ j, (f j).slope
  let m (j : I) : ℕ := ∏ k ∈ Finset.univ.erase j, (f k).slope
  have hD : 0 < D := Finset.prod_pos fun j _ => (f j).positive
  have hm (j : I) : 0 < m j := Finset.prod_pos fun k _ => (f k).positive
  have hmul (j : I) : m j * (f j).slope = D :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  have hmZ (j : I) : (m j : ℤ) * ((f j).slope : ℤ) = (D : ℤ) := by
    exact_mod_cast hmul j
  have hDZ : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsZ (j : I) : ((f j).slope : ℤ) ≠ 0 := by
    exact_mod_cast (f j).positive.ne'
  let offset (j : I) : ℤ := (m j : ℤ) * (f j).offset
  let S := (Finset.univ : Finset I).image offset
  let A := (S : Type)
  let label (j : I) : A := ⟨offset j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let : Nonempty A := ⟨label i⟩
  have hroot (j : I) : label j = label i ↔
      (f j).offset * ((f i).slope : ℤ) = (f i).offset * ((f j).slope : ℤ) := by
    have H := scaled_offset_eq_iff (a := (f j).offset) (b := (f i).offset)
      (hsZ j) (hsZ i) hDZ (hmZ j) (hmZ i)
    exact ⟨fun e => H.mp (congrArg Subtype.val e), fun e => Subtype.ext (H.mpr e)⟩
  let fiber (a : A) : Finset I := Finset.univ.filter fun j => label j = a
  have hfiber : fiber (label i) = affineRootFiber f i := by
    ext j
    simp only [fiber, affineRootFiber, Finset.mem_filter, hroot]
  let P (w : A → Fin 2) : ℝ := ∏ j, kernelLetterSign (w (label j))
  have hgroup (w : A → Fin 2) :
      P w = ∏ a : A, kernelLetterSign (w a) ^ (fiber a).card := by
    dsimp only [P]
    rw [← Finset.prod_fiberwise_of_maps_to (g := label)
      (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset A))
      (fun j _ => Finset.mem_univ (label j)) (fun j => kernelLetterSign (w (label j)))]
    apply Finset.prod_congr rfl
    intro a _
    change (∏ j ∈ fiber a, kernelLetterSign (w (label j))) = _
    calc
      _ = ∏ _j ∈ fiber a, kernelLetterSign (w a) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp only [Finset.prod_const]
  have hcenter : (∑ w : A → Fin 2, P w) = 0 := by
    simp_rw [hgroup]
    rw [← Fintype.prod_sum
      (fun (a : A) (b : Fin 2) => kernelLetterSign b ^ (fiber a).card)]
    apply Finset.prod_eq_zero (Finset.mem_univ (label i))
    rw [hfiber]
    exact letterSign_odd_power_sum hodd
  let K : ℝ := ∏ j, kernelLetterSign (x (m j))
  let F (w : A → Fin 2) : ℝ := K * P w
  have hF : (∑ w : A → Fin 2, F w) = 0 := by
    simp only [F, ← Finset.mul_sum, hcenter, mul_zero]
  let y (t : ℕ) (a : A) : Fin 2 := x (((D : ℤ) * (t : ℤ) + a.val).toNat)
  have hjoint : JointNormal 1 x := (oneSlope (by decide : 2 ≤ 2) x).mpr hx
  have hcount : (((Finset.univ : Finset A).image fun _ => D).card) ≤ 1 := by
    have hsub : (Finset.univ : Finset A).image (fun _ => D) ⊆ ({D} : Finset ℕ) := by
      intro d hd
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hd
      exact Finset.mem_singleton.mpr ha.symm
    simpa only [Finset.card_singleton] using Finset.card_le_card hsub
  have hlaw (w : A → Fin 2) : Tendsto (frequency fun t => y t = w)
      atTop (𝓝 (((2 : ℝ) ^ Fintype.card A)⁻¹)) := by
    exact affine_tuple_uniform_of_grouped_words (A := A) (by decide : 0 < 2) x
      (by simpa only [JointNormal, prefixList] using hjoint)
      (fun _ => D) Subtype.val (fun _ => hD)
      (fun a b e => Subtype.ext (congrArg Prod.snd e)) hcount w
  apply scalarCesaro_eventually_congr (scalarCesaro_uniform_centered y F _ hlaw hF)
  filter_upwards [eventually_nonnegative_slope_bases
    (fun j => (f j).slope) (fun j => (f j).offset - 1) (fun j => (f j).positive)]
      with t ht
  change K * (∏ j, kernelLetterSign (y t (label j))) = _
  dsimp only [K]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hp : 0 < (f j).cell t := by
    have h := ht j
    unfold AffineForm.cell
    omega
  have hcellCast : ((f j).cell t : ℤ) =
      ((f j).slope : ℤ) * (t : ℤ) + (f j).offset :=
    Int.toNat_of_nonneg (by have h := ht j; omega)
  have haddress : (D : ℤ) * (t : ℤ) + offset j =
      ((m j * (f j).cell t : ℕ) : ℤ) := by
    dsimp only [offset]
    rw [Nat.cast_mul, hcellCast, ← hmZ j]
    ring
  have hletter : y t (label j) = x (m j) + x ((f j).cell t) := by
    change x (((D : ℤ) * (t : ℤ) + offset j).toNat) = _
    rw [haddress, Int.toNat_natCast]
    exact hmulTape _ _ (hm j) hp
  rw [hletter, letterSign_add, ← mul_assoc, letterSign_mul_self, one_mul]

/-- A rational root appearing exactly once forces the affine product
mean of a normal completely multiplicative binary tape to vanish. -/
theorem multiplicative_affine_moment_of_unique_root {I : Type*} [Fintype I]
    (x : ℕ → Fin 2) (hx : IsNormal x)
    (hmulTape : ∀ m n : ℕ, 0 < m → 0 < n → x (m * n) = x m + x n)
    (f : I → AffineForm) (i : I)
    (hunique : ∀ j,
      (f j).offset * ((f i).slope : ℤ) = (f i).offset * ((f j).slope : ℤ) → j = i) :
    Tendsto (scalarCesaro (fun t => ∏ j, kernelLetterSign (x ((f j).cell t))))
      atTop (𝓝 0) := by
  classical
  apply multiplicative_affine_moment_of_odd_root x hx hmulTape f i
  have hfiber : affineRootFiber f i = {i} := by
    ext j
    simp only [affineRootFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨hunique j, fun e => by subst j; rfl⟩
  rw [hfiber, Finset.card_singleton]
  exact ⟨0, rfl⟩

end

end Agafonov.Algthermo.Order
