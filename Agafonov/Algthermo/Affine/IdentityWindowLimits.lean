module
public import Agafonov.Algthermo.Affine.IdentityWindowUpperBound
public import Agafonov.Algthermo.Affine.DilationInteriors
public import Mathlib.Data.Rat.Defs
@[expose] public section

/-!
# Identity window limits

Corollaries B1 and B2 use dilation families with arbitrarily large interiors.
Each interior slope can be multiplied by any past slope while staying in
that family, and every interior dilation is divisible by the context modulus.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- The polynomial dilation boxes realize the interior condition for a
finite past context, for every prescribed relative loss. -/
theorem exists_identityUpperDilation (C : PastContext) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ D E : Finset ℕ, D.Nonempty ∧ E ⊆ D ∧ (∀ a ∈ D, 0 < a) ∧
      (1 - ε) * (D.card : ℝ) ≤ E.card ∧ ∀ a ∈ E, IdentityUpperDilation C D a := by
  let p (j : Fin C.forms.length) := C.forms.get j
  let u (j : Fin C.forms.length) := (p j).slope.num.toNat
  let v (j : Fin C.forms.length) := (p j).slope.den
  have hpos (j : Fin C.forms.length) : 0 < (p j).slope.num := Rat.num_pos.mpr (p j).positive
  have hu (j) : 0 < u j := by
    have H := hpos j
    change 0 < (p j).slope.num.toNat
    omega
  have hv (j) : 0 < v j := Rat.pos _
  obtain ⟨D,E,hD,hED,hP,hcard,hmem⟩ := exists_dilation_interior C.modulus C.positive u v hu hv ε hε hε'
  refine ⟨D,E,hD,hED,hP,hcard,fun a ha => ?_⟩
  obtain ⟨hmod, hread⟩ := hmem a ha
  refine ⟨hmod,fun f hf => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
  obtain ⟨b,hb,hEq⟩ := hread j
  refine ⟨b,hb,?_⟩
  have hnum : (u j : ℚ) = ((p j).slope.num : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg (hpos j).le)
  have hden : (0 : ℚ) < v j := by exact_mod_cast hv j
  have hs : (p j).slope = (u j : ℚ) / (v j : ℚ) := by
    rw [hnum]
    exact (Rat.num_div_den (p j).slope).symm
  change (b : ℚ) = (p j).slope * (a : ℚ)
  rw [hs, div_mul_eq_mul_div]
  apply (eq_div_iff hden.ne').mpr
  have hcast : (v j : ℚ) * b = (u j : ℚ) * a := by exact_mod_cast hEq
  simpa only [mul_comm (b : ℚ)] using hcast

/-- An eventual affine upper bound with vanishing error passes to the limit superior. -/
theorem limsup_le_affine_of_eventually_le_add (f g e : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hf : atTop.IsBoundedUnder (· ≤ ·) f) (hg : atTop.IsBoundedUnder (· ≥ ·) g)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ N in atTop, g N ≤ a * f N + b + e N) :
    limsup g atTop ≤ a * limsup f atTop + b := by
  by_contra! hbad
  let ε := (limsup g atTop - (a * limsup f atTop + b)) / (a + 2)
  have hden : 0 < a + 2 := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) hden
  have hscale : ε * (a + 2) = limsup g atTop - (a * limsup f atTop + b) := by
    unfold ε
    exact div_mul_cancel₀ _ hden.ne'
  have hlo : ∃ᶠ N in atTop, limsup g atTop - ε / 2 < g N :=
    frequently_lt_of_lt_limsup hg.isCobounded_flip (sub_lt_self _ (by positivity))
  have hhi : ∀ᶠ N in atTop, f N < limsup f atTop + ε :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hf
  have hsmall : ∀ᶠ N in atTop, e N < ε / 2 := he.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hgN, hfN, heN, hh⟩ := (hlo.and_eventually (hhi.and (hsmall.and h))).exists
  have H := mul_le_mul_of_nonneg_left hfN.le ha
  nlinarith only [hscale,hgN,heN,hh,H,hε]

/-- The finite identity-window estimate passes to the limit superior. -/
theorem identityUpper_limsup_bound {A : Type*} [Fintype A] (z : ℕ → A) (C : PastContext)
    (D E : Finset ℕ) (R B : ℕ) (hED : E ⊆ D) (hD : ∀ a ∈ D, 0 < a)
    (hE : ∀ a ∈ E, IdentityUpperDilation C D a)
    (hB : ∀ p ∈ C.forms, |p.offset| ≤ p.slope * (B : ℚ)) :
    limsup (fun N => conditionalBits (identityWindowRows z D R N) (identityActivity D N) N) atTop ≤
      (R : ℝ) * E.card * limsup (fun N => conditionalBits z (C.observe z N) N) atTop +
      ((R * (D \ E).card + 2 * B * E.card : ℕ) : ℝ) * (Real.log (Fintype.card A : ℝ) / Real.log 2) +
      Real.log ((D.card * (C.cuts.card + 1) + 1 : ℕ) : ℝ) / Real.log 2 := by
  let f (N : ℕ) := conditionalBits z (C.observe z N) N
  let g (N : ℕ) := conditionalBits (identityWindowRows z D R N) (identityActivity D N) N
  let a : ℝ := (R : ℝ) * E.card
  let b : ℝ := ((R * (D \ E).card + 2 * B * E.card : ℕ) : ℝ) * (Real.log (Fintype.card A : ℝ) / Real.log 2) +
    Real.log ((D.card * (C.cuts.card + 1) + 1 : ℕ) : ℝ) / Real.log 2
  obtain ⟨K,L,hK⟩ := identityUpper_finite_bound z C D E R B hED hD hE hB
  let e (N : ℕ) := (K : ℝ) * ((Real.log ((N : ℝ) + L + 1) + 1) / Real.log 2) / N
  have hpoint : ∀ᶠ N in atTop, g N ≤ a * f N + b + e N := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    apply (mul_le_mul_iff_of_pos_left hp).mp
    unfold e b a f g
    rw [mul_add, mul_div_cancel₀ _ hp.ne']
    have hs := hK N
    nlinarith only [hs]
  have hf : atTop.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of ⟨_, fun N => conditionalBits_le_card_div_log z (C.observe z N) N⟩
  have hg : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of ⟨0,fun N => conditionalBits_nonnegative _ _ N⟩
  have H := limsup_le_affine_of_eventually_le_add f g e (by dsimp [a]; positivity) hf hg
    (tendsto_sampleEntropyEditBound K L) hpoint
  exact H.trans_eq (by dsimp [a,b,f]; ring)

end Agafonov.Algthermo.Affine
