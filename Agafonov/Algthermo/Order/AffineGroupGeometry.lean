module
public import Agafonov.Algthermo.AffineSelection
public import Agafonov.Algthermo.SortedSlopeGroups
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-!
# Disjoint affine groups on a prime residue class

In item 7, Theorem P, the chart coordinates have distinct positive
slopes. Above all the slopes, each pair excludes at most one residue
modulo a prime. On a remaining residue class, the chart coordinates
give disjoint sets of addresses once they are all nonnegative.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter
open scoped BigOperators

/-- The residue of the integer address of an affine form at a given phase. -/
def affinePhaseValue (g : AffineForm) {p : ℕ} (a : Fin p) : ZMod p :=
  (g.slope : ZMod p) * (a.val : ZMod p) + (g.offset : ZMod p)

/-- The exceptional phases in item 7, Theorem P, where distinct chart
coordinates have the same address modulo the period. -/
noncomputable def affineCollisionPhases {r : ℕ} (p : ℕ) (g : Fin r → AffineForm) :
    Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun a => ∃ i j, i ≠ j ∧ affinePhaseValue (g i) a = affinePhaseValue (g j) a

/-- Membership in the exceptional set gives a pair with equal address residues. -/
theorem mem_affineCollisionPhases {r p : ℕ} (g : Fin r → AffineForm) (a : Fin p) :
    a ∈ affineCollisionPhases p g ↔
      ∃ i j, i ≠ j ∧ affinePhaseValue (g i) a = affinePhaseValue (g j) a := by
  classical
  simp [affineCollisionPhases]

private theorem natCast_zmod_eq_of_lt {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val h

/-- For item 7, Theorem P, each ordered pair of distinct slopes excludes
at most one phase modulo a prime larger than all the slopes. -/
theorem affineCollisionPhases_card_le {r p : ℕ} (g : Fin r → AffineForm)
    (hg : Function.Injective (fun i => (g i).slope)) (hp : p.Prime)
    (hs : ∀ i, (g i).slope < p) : (affineCollisionPhases p g).card ≤ r * r := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let roots (ij : Fin r × Fin r) : Finset (Fin p) :=
    Finset.univ.filter fun a => ij.1 ≠ ij.2 ∧ affinePhaseValue (g ij.1) a = affinePhaseValue (g ij.2) a
  have hroots (ij : Fin r × Fin r) : (roots ij).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨hne, ha'⟩ := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2.2
    have hd : ((g ij.1).slope : ZMod p) - ((g ij.2).slope : ZMod p) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      exact hne (hg (natCast_zmod_eq_of_lt (hs ij.1) (hs ij.2) heq))
    have heq : (((g ij.1).slope : ZMod p) - ((g ij.2).slope : ZMod p)) * (a.val : ZMod p) =
        (((g ij.1).slope : ZMod p) - ((g ij.2).slope : ZMod p)) * (b.val : ZMod p) := by
      unfold affinePhaseValue at ha' hb'
      linear_combination ha' - hb'
    exact Fin.ext (natCast_zmod_eq_of_lt a.isLt b.isLt (mul_left_cancel₀ hd heq))
  have hsub : affineCollisionPhases p g ⊆ Finset.univ.biUnion roots := by
    intro a ha
    obtain ⟨i, j, hij, hval⟩ := (mem_affineCollisionPhases g a).mp ha
    exact Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hval⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion roots).card := Finset.card_le_card hsub
    _ ≤ ∑ ij, (roots ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij : Fin r × Fin r, (1 : ℕ) := Finset.sum_le_sum (fun ij _ => hroots ij)
    _ = r * r := by simp [Fintype.card_prod]

private theorem affinePhaseValue_cell {p : ℕ} (g : AffineForm) (a : Fin p) (n : ℕ)
    (hn : 0 ≤ (g.slope : ℤ) * ((p * n + a.val : ℕ) : ℤ) + g.offset) :
    (g.cell (p * n + a.val) : ZMod p) = affinePhaseValue g a := by
  have h : (g.cell (p * n + a.val) : ℤ) =
      (g.slope : ℤ) * ((p * n + a.val : ℕ) : ℤ) + g.offset := Int.toNat_of_nonneg hn
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, zero_add, affinePhaseValue] using
    congrArg (fun z : ℤ => (z : ZMod p)) h

/-- On a good phase in item 7, Theorem P, every group coordinate at
every anchor has its own physical address after one common shift. -/
theorem affine_phase_injective {r p : ℕ} (g : Fin r → AffineForm) (hp : 0 < p)
    (a : Fin p) (ha : a ∉ affineCollisionPhases p g) :
    ∃ T : ℕ, Function.Injective (fun x : ℕ × Fin r => (g x.2).cell (p * (x.1 + T) + a.val)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_nonnegative_slope_bases
    (fun i => (g i).slope) (fun i => (g i).offset) (fun i => (g i).positive))
  have hstart (n : ℕ) : T ≤ p * (n + T) + a.val := by
    have hmul := Nat.mul_le_mul_right (n + T) (show 1 ≤ p by omega)
    rw [Nat.one_mul] at hmul
    omega
  have hnonneg (i : Fin r) (n : ℕ) :
      0 ≤ ((g i).slope : ℤ) * ((p * (n + T) + a.val : ℕ) : ℤ) + (g i).offset :=
    hT _ (hstart n) i
  refine ⟨T, ?_⟩
  rintro ⟨n, i⟩ ⟨m, j⟩ heq
  change (g i).cell (p * (n + T) + a.val) = (g j).cell (p * (m + T) + a.val) at heq
  have hmod := congrArg (fun x : ℕ => (x : ZMod p)) heq
  rw [affinePhaseValue_cell (g i) a (n + T) (hnonneg i n),
    affinePhaseValue_cell (g j) a (m + T) (hnonneg j m)] at hmod
  have hij : i = j := by
    by_cases h : i = j
    · exact h
    · exact (ha ((mem_affineCollisionPhases g a).mpr ⟨i, j, h, hmod⟩)).elim
  subst j
  have hcast (u : ℕ) : ((g i).cell (p * (u + T) + a.val) : ℤ) =
      ((g i).slope : ℤ) * ((p * (u + T) + a.val : ℕ) : ℤ) + (g i).offset :=
    Int.toNat_of_nonneg (hnonneg i u)
  have hz := congrArg (fun x : ℕ => (x : ℤ)) heq
  rw [hcast n, hcast m] at hz
  have hs : ((g i).slope : ℤ) ≠ 0 := by exact_mod_cast (g i).positive.ne'
  have ht : p * (n + T) + a.val = p * (m + T) + a.val := by
    exact_mod_cast mul_left_cancel₀ hs (add_right_cancel hz)
  have hnm : n + T = m + T := Nat.mul_left_cancel hp (add_right_cancel ht)
  exact Prod.ext (add_right_cancel hnm) rfl

/-- On a good phase in item 7, Theorem P, distinct chart coordinates
have disjoint ranges after a phase-dependent common shift. -/
theorem affine_phase_pairwise_disjoint {r p : ℕ} (g : Fin r → AffineForm) (hp : 0 < p)
    (a : Fin p) (ha : a ∉ affineCollisionPhases p g) :
    ∃ T : ℕ, Pairwise (fun i j : Fin r => Disjoint
      (Set.range fun n : ℕ => (g i).cell (p * (n + T) + a.val))
      (Set.range fun n : ℕ => (g j).cell (p * (n + T) + a.val))) := by
  obtain ⟨T, hT⟩ := affine_phase_injective g hp a ha
  refine ⟨T, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  have h : (n, i) = (m, j) := hT (hn.trans hm.symm)
  exact hij (congrArg Prod.snd h)

/-- The prime in item 7, Theorem P can exceed any prescribed bound.
At most `r * r` phases are exceptional, and each other phase gives
pairwise disjoint chart ranges after a common shift. -/
theorem exists_large_prime_affine_phases {r : ℕ} (g : Fin r → AffineForm)
    (hg : Function.Injective (fun i => (g i).slope)) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (∀ i, (g i).slope < p) ∧ r * r < p ∧
      (affineCollisionPhases p g).card ≤ r * r ∧
      ∀ a : Fin p, a ∉ affineCollisionPhases p g →
        ∃ T : ℕ, Pairwise (fun i j : Fin r => Disjoint
          (Set.range fun n : ℕ => (g i).cell (p * (n + T) + a.val))
          (Set.range fun n : ℕ => (g j).cell (p * (n + T) + a.val))) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (B + r * r + (∑ i, (g i).slope) + 1)
  have hs (i : Fin r) : (g i).slope < p := by
    have hi : (g i).slope ≤ ∑ j, (g j).slope :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (g j).slope) (Finset.mem_univ i)
    omega
  refine ⟨p, by omega, hprime, hs, by omega, affineCollisionPhases_card_le g hg hprime hs, ?_⟩
  exact fun a ha => affine_phase_pairwise_disjoint g hprime.pos a ha

end Agafonov.Algthermo.Order
