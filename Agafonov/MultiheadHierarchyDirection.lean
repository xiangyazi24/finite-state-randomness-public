import Agafonov.MultiheadHierarchySlopes
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite direction selection for the hierarchy theorem

Theorem 5.1 and Lemma 5.5 of Huang, Li, Lutz, and Lutz,
*Multi-Head Finite-State Dimension*, arXiv:2509.22912v2.

This module isolates the finite rational separation argument from
the prime-exponent uniqueness argument. A finite family of external
speeds and a finite list of formal slopes admit one uniform rational
margin. If each exact external slope belongs to at most one
direction, there is an unmarked direction.

The positive pivot set and its inverse-step reflexive transitive
closure are defined independently of the separation argument.
-/

namespace Agafonov.MultiheadHierarchyDirection

open scoped BigOperators

/-- A positive pivot is obtained by replacing the large-prime
power in an eligible block index with the power of the chosen
smaller prime. The cofactor is required to be large-prime-free. -/
def pivotSet {h : ℕ} (p : ℕ) (primes : Fin h → ℕ)
    (j : Fin h) (d b n : ℕ) : Set ℕ :=
  {v | ∃ e s : ℕ, e ≤ d ∧ 0 < s ∧ ¬ p ∣ s ∧
    b ≤ s * p ^ e ∧ s * p ^ e ≤ n ∧
    v = s * (primes j) ^ e}

/-- One exact inverse prime replacement, restricted to positive
source coordinates. -/
def inverseStep {h : ℕ} (p : ℕ) (primes : Fin h → ℕ)
    (x y : ℕ) : Prop :=
  0 < x ∧ ∃ l : Fin h, primes l ∣ x ∧ y * primes l = x * p

/-- The positive integral inverse closure of the pivot set.
The relation is reflexive and transitive, not a one-step image. -/
def inverseClosure {h : ℕ} (p : ℕ) (primes : Fin h → ℕ)
    (j : Fin h) (d b n : ℕ) : Set ℕ :=
  {x | 0 < x ∧ ∃ v, v ∈ pivotSet p primes j d b n ∧
    Relation.ReflTransGen (inverseStep p primes) v x}

/-- Every pivot belongs to its inverse closure. -/
theorem pivot_mem_inverseClosure {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ) (j : Fin h)
    (d b n : ℕ) (hj : 0 < primes j) :
    pivotSet p primes j d b n ⊆
      inverseClosure p primes j d b n := by
  intro x hx
  rcases hx with ⟨e, s, he, hs, hcoprime, hb, hn, hval⟩
  have hxpos : 0 < x := by
    rw [hval]
    exact Nat.mul_pos hs (pow_pos hj e)
  have hpivot : x ∈ pivotSet p primes j d b n :=
    ⟨e, s, he, hs, hcoprime, hb, hn, hval⟩
  exact ⟨hxpos, x, hpivot, Relation.ReflTransGen.refl⟩

/-- An exact inverse step preserves positive membership in
the inverse closure when the large prime is positive. -/
theorem inverseClosure_closed {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ) (j : Fin h)
    (d b n : ℕ) (hp : 0 < p) (x y : ℕ)
    (hx : x ∈ inverseClosure p primes j d b n)
    (hxy : inverseStep p primes x y) :
    y ∈ inverseClosure p primes j d b n := by
  rcases hx with ⟨_hxpos, v, hv, hpath⟩
  have hproduct : 0 < x * p := Nat.mul_pos hxy.1 hp
  have hypos : 0 < y := by
    by_contra hy
    have hyzero : y = 0 := Nat.eq_zero_of_not_pos hy
    obtain ⟨l, _hdiv, heq⟩ := hxy.2
    rw [hyzero, Nat.zero_mul] at heq
    omega
  exact ⟨hypos, v, hv, Relation.ReflTransGen.tail hpath hxy⟩

/-- The interval associated with one rational formal slope. -/
def formalCorridor (gamma tau : ℚ) (n : ℕ) : Set ℕ :=
  {x | gamma * tau * (n : ℚ) < (x : ℚ) ∧
    (x : ℚ) ≤ tau * (n : ℚ)}

/-- The signed finite box for depth at most d and multiplicities
at most K. -/
noncomputable def finiteSlopeValues {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ) (j : Fin h)
    (d K : ℕ) : Finset ℚ := by
  classical
  exact
    ((Finset.range (d + 1)).product
      (Finset.univ : Finset (Fin h → Fin (K + 1)))).image
        (fun ea => MultiheadHierarchySlopes.formalSlope
          p primes j ea.1 (fun l => (ea.2 l).val))

/-- Retain the formal slopes that can potentially meet an
index at most n once gamma is greater than one half. -/
noncomputable def boundedSlopeValues {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ) (j : Fin h)
    (d K : ℕ) : Finset ℚ := by
  classical
  exact (finiteSlopeValues p primes j d K).filter (fun tau => tau ≤ 2)

/-- Any slope whose depth and multiplicities fit in the
finite box occurs in the explicit finite list. -/
theorem formalSlope_mem_finiteSlopeValues {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ) (j : Fin h)
    (d K e : ℕ) (a : Fin h → ℕ)
    (he : e ≤ d) (ha : ∀ l, a l ≤ K) :
    MultiheadHierarchySlopes.formalSlope p primes j e a ∈
      finiteSlopeValues p primes j d K := by
  classical
  unfold finiteSlopeValues
  let fa : Fin h → Fin (K + 1) :=
    fun l => ⟨a l, Nat.lt_succ_of_le (ha l)⟩
  apply Finset.mem_image.mpr
  refine ⟨(e, fa), ?_, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he), Finset.mem_univ _⟩
  · rfl

/-- Formal slopes are strictly positive for positive prime data. -/
theorem formalSlope_pos {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ) (j : Fin h)
    (e : ℕ) (a : Fin h → ℕ)
    (hp : 0 < p) (hpr : ∀ l, 0 < primes l) :
    0 < MultiheadHierarchySlopes.formalSlope p primes j e a := by
  unfold MultiheadHierarchySlopes.formalSlope
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hjq : (0 : ℚ) < (primes j : ℚ) := by
    exact_mod_cast hpr j
  apply mul_pos (pow_pos (div_pos hjq hpq) e)
  apply Finset.prod_pos
  intro l _hl
  have hlq : (0 : ℚ) < (primes l : ℚ) := by
    exact_mod_cast hpr l
  exact pow_pos (div_pos hpq hlq) (a l)

/-- The truncated finite slope set consists of positive
rational numbers at most two. -/
theorem boundedSlopeValues_bounds {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ) (j : Fin h)
    (d K : ℕ) (hp : 0 < p) (hpr : ∀ l, 0 < primes l) :
    ∀ tau ∈ boundedSlopeValues p primes j d K,
      0 < tau ∧ tau ≤ 2 := by
  intro tau ht
  change tau ∈ (finiteSlopeValues p primes j d K).filter
    (fun x => x ≤ 2) at ht
  obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp ht
  unfold finiteSlopeValues at hmem
  obtain ⟨ea, _hea, heq⟩ := Finset.mem_image.mp hmem
  subst tau
  exact ⟨formalSlope_pos p primes j ea.1
    (fun l => (ea.2 l).val) hp hpr, hle⟩

/-- A finite set of distinct rational pairs has one strictly
positive gap smaller than one quarter of every unequal distance. -/
theorem finitePairGap (pairs : Finset (ℚ × ℚ)) :
    ∃ delta : ℚ, 0 < delta ∧
      ∀ q ∈ pairs, q.1 ≠ q.2 →
        4 * delta < |q.1 - q.2| := by
  classical
  induction pairs using Finset.induction_on with
  | empty =>
      refine ⟨1 / 8, by norm_num, ?_⟩
      intro q hq
      simp at hq
  | @insert q s _ ih =>
      obtain ⟨delta, hdelta, hsep⟩ := ih
      by_cases hq : q.1 = q.2
      · refine ⟨delta, hdelta, ?_⟩
        intro u hu hne
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact (hne hq).elim
        · exact hsep u hus hne
      · have hqpos : (0 : ℚ) < |q.1 - q.2| :=
          abs_pos.mpr (sub_ne_zero.mpr hq)
        let eps : ℚ := min delta (|q.1 - q.2| / 8)
        have heps : 0 < eps := by
          dsimp [eps]
          exact lt_min hdelta (div_pos hqpos (by norm_num))
        refine ⟨eps, heps, ?_⟩
        intro u hu hne
        rcases Finset.mem_insert.mp hu with rfl | hus
        · have hepsle : eps ≤ |u.1 - u.2| / 8 :=
            min_le_right _ _
          have hupos : 0 < |u.1 - u.2| := by
            have hu_ne : u.1 - u.2 ≠ 0 := sub_ne_zero.mpr hne
            exact abs_pos.mpr hu_ne
          linarith
        · have hepsle : eps ≤ delta := min_le_left _ _
          have hbound := hsep u hus hne
          nlinarith

/-- Given finitely many rational bounds strictly below one,
choose a rational larger than all of them and still below one. -/
theorem chooseRationalGamma (lower : ℚ) (hlower : lower < 1)
    (S : Finset ℚ) (hS : ∀ s ∈ S, s < 1) :
    ∃ gamma : ℚ, lower < gamma ∧ gamma < 1 ∧
      ∀ s ∈ S, s < gamma := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty =>
      intro _hS
      refine ⟨(lower + 1) / 2, by linarith, by linarith, ?_⟩
      intro s hs
      simp at hs
  | @insert a s _ ih =>
      intro hS
      have hs : ∀ x ∈ s, x < 1 := by
        intro x hx
        exact hS x (Finset.mem_insert_of_mem hx)
      obtain ⟨gamma, hglow, hgup, hgs⟩ := ih hs
      have ha : a < 1 := hS a (Finset.mem_insert_self a s)
      have hmax : max gamma a < 1 := max_lt hgup ha
      refine ⟨(max gamma a + 1) / 2, ?_, by linarith, ?_⟩
      · have hgmax : gamma ≤ max gamma a := le_max_left _ _
        linarith
      · intro x hx
        rcases Finset.mem_insert.mp hx with heq | hxs
        · subst x
          have hamax : a ≤ max gamma a := le_max_right _ _
          linarith
        · have hgmax : gamma ≤ max gamma a := le_max_left _ _
          have hxgamma := hgs x hxs
          linarith

/-- A single gamma and delta separate all unequal external
speeds and all slopes in one finite list. -/
theorem chooseSeparatedGamma
    (speeds slopes : Finset ℚ) (lower : ℚ)
    (hlower : lower < 1)
    (hspeeds : ∀ s ∈ speeds, 0 ≤ s ∧ s < 1)
    (hslopes : ∀ tau ∈ slopes, 0 < tau ∧ tau ≤ 2) :
    ∃ gamma delta : ℚ,
      lower < gamma ∧ gamma < 1 ∧ 0 < delta ∧
      (∀ s ∈ speeds, s < gamma) ∧
      ∀ s ∈ speeds, ∀ tau ∈ slopes, s ≠ tau →
        s + delta < gamma * tau ∨
          tau + delta < gamma * s := by
  let pairs : Finset (ℚ × ℚ) := speeds.product slopes
  obtain ⟨delta, hdelta, hsep⟩ := finitePairGap pairs
  have hbase : max lower (1 - delta) < 1 := by
    apply max_lt hlower
    linarith
  obtain ⟨gamma, hglow, hgup, hgs⟩ :=
    chooseRationalGamma (max lower (1 - delta)) hbase speeds
      (by
        intro s hs
        exact (hspeeds s hs).2)
  refine ⟨gamma, delta, ?_, hgup, hdelta, hgs, ?_⟩
  · exact lt_of_le_of_lt (le_max_left _ _) hglow
  intro s hs tau ht hne
  have hpairs : (s, tau) ∈ pairs :=
    Finset.mem_product.mpr ⟨hs, ht⟩
  have hgap := hsep (s, tau) hpairs hne
  have hnear : 1 - gamma < delta := by
    have h := lt_of_le_of_lt
      (le_max_right lower (1 - delta)) hglow
    linarith
  have hsnonneg : 0 ≤ s := (hspeeds s hs).1
  have hsone : s ≤ 1 := (hspeeds s hs).2.le
  have htpos : 0 < tau := (hslopes tau ht).1
  have htwo : tau ≤ 2 := (hslopes tau ht).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have habs : |s - tau| = tau - s := by
      rw [abs_of_neg (by linarith : s - tau < 0)]
      ring
    rw [habs] at hgap
    have hmul : (1 - gamma) * tau ≤ delta * 2 := by
      calc
        (1 - gamma) * tau ≤ delta * tau :=
          mul_le_mul_of_nonneg_right hnear.le htpos.le
        _ ≤ delta * 2 :=
          mul_le_mul_of_nonneg_left htwo hdelta.le
    left
    nlinarith
  · have habs : |s - tau| = s - tau := by
      apply abs_of_pos
      linarith
    rw [habs] at hgap
    have hmul : (1 - gamma) * s ≤ delta * 1 := by
      calc
        (1 - gamma) * s ≤ delta * s :=
          mul_le_mul_of_nonneg_right hnear.le hsnonneg
        _ ≤ delta * 1 :=
          mul_le_mul_of_nonneg_left hsone hdelta.le
    right
    nlinarith

/-- A report inside the block cannot fall into a separated
slope corridor when its additive error is small enough. -/
theorem noCorridorOfSeparated
    (sigma tau gamma delta : ℚ) (c n t z : ℕ)
    (hsigma : 0 ≤ sigma) (hn : 1 ≤ n) (htn : t ≤ n)
    (hstart : gamma * (n : ℚ) < (t : ℚ))
    (happrox :
      |(z : ℚ) - sigma * (t : ℚ)| ≤ (c : ℚ))
    (hsmall : (c : ℚ) < delta * (n : ℚ))
    (hsep : sigma + delta < gamma * tau ∨
      tau + delta < gamma * sigma) :
    z ∉ formalCorridor gamma tau n := by
  change ¬(gamma * tau * (n : ℚ) < (z : ℚ) ∧
    (z : ℚ) ≤ tau * (n : ℚ))
  intro hmem
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rcases hsep with hleft | hright
  · have htq : (t : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast htn
    have hmul := mul_le_mul_of_nonneg_left htq hsigma
    have hgap := mul_lt_mul_of_pos_right hleft hnq
    have hupper := (abs_le.mp happrox).2
    nlinarith
  · have hmul := mul_le_mul_of_nonneg_left hstart.le hsigma
    have hgap := mul_lt_mul_of_pos_right hright hnq
    have hlower := (abs_le.mp happrox).1
    nlinarith

/-- A rational positive margin eventually dominates a fixed
integral approximation error, uniformly beyond one cutoff. -/
theorem eventuallyLargeProduct (delta : ℚ) (c : ℕ)
    (hdelta : 0 < delta) :
    ∃ n0 : ℕ, 1 ≤ n0 ∧
      ∀ n : ℕ, n0 ≤ n → (c : ℚ) < delta * (n : ℚ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℚ) / delta)
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  intro n hn
  have hNn : N ≤ n := (le_max_right 1 N).trans hn
  have hNnq : (N : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast hNn
  have hmul := mul_le_mul_of_nonneg_right hNnq hdelta.le
  have hbound : (c : ℚ) < (N : ℚ) * delta :=
    (div_lt_iff₀ hdelta).mp hN
  nlinarith

/-- The speeds of precisely the external trailing heads,
without assuming distinctness or positivity. -/
noncomputable def externalSpeeds {k : ℕ}
    (sigma : Fin k → ℚ) : Finset ℚ := by
  classical
  exact ((Finset.univ : Finset (Fin k)).filter
    (fun i => sigma i < 1)).image sigma

/-- Every speed strictly below one occurs in the external list. -/
theorem externalSpeed_mem {k : ℕ}
    (sigma : Fin k → ℚ) (i : Fin k) (hi : sigma i < 1) :
    sigma i ∈ externalSpeeds sigma := by
  classical
  unfold externalSpeeds
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- For a finite slope list, a single rational gamma and a
single endpoint cutoff exclude every unequal external speed
from the corresponding corridor throughout each late block. -/
theorem finiteCorridorAvoidance {k : ℕ}
    (sigma : Fin k → ℚ) (z : Fin k → ℕ → ℕ)
    (c : ℕ) (slopes : Finset ℚ) (lower : ℚ)
    (hlower : lower < 1)
    (hsigma : ∀ i, 0 ≤ sigma i ∧ sigma i ≤ 1)
    (hslopes : ∀ tau ∈ slopes, 0 < tau ∧ tau ≤ 2)
    (happrox : ∀ i t,
      |(z i t : ℚ) - sigma i * (t : ℚ)| ≤ (c : ℚ)) :
    ∃ (gamma delta : ℚ) (n0 : ℕ),
      lower < gamma ∧ gamma < 1 ∧ 0 < delta ∧ 1 ≤ n0 ∧
      (∀ i, sigma i < 1 → sigma i < gamma) ∧
      ∀ n : ℕ, n0 ≤ n →
        ∀ (i : Fin k) (t : ℕ),
          sigma i < 1 →
          gamma * (n : ℚ) < (t : ℚ) →
          t ≤ n →
          ∀ tau ∈ slopes, sigma i ≠ tau →
            z i t ∉ formalCorridor gamma tau n := by
  classical
  have hspeeds : ∀ s ∈ externalSpeeds sigma, 0 ≤ s ∧ s < 1 := by
    intro s hs
    change s ∈
      ((Finset.univ : Finset (Fin k)).filter
        (fun i => sigma i < 1)).image sigma at hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(hsigma i).1, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨gamma, delta, hglow, hgup, hdelta, hgs, hsep⟩ :=
    chooseSeparatedGamma (externalSpeeds sigma) slopes lower
      hlower hspeeds hslopes
  obtain ⟨n0, hn0, hnlarge⟩ :=
    eventuallyLargeProduct delta c hdelta
  refine ⟨gamma, delta, n0, hglow, hgup, hdelta, hn0, ?_, ?_⟩
  · intro i hi
    exact hgs (sigma i) (externalSpeed_mem sigma i hi)
  · intro n hn i t hi hstart htn tau ht hneq
    have hgap :=
      hsep (sigma i) (externalSpeed_mem sigma i hi) tau ht hneq
    exact noCorridorOfSeparated (sigma i) tau gamma delta
      c n t (z i t) (hsigma i).1 (hn0.trans hn) htn hstart
      (happrox i t) (hnlarge n hn) hgap

/-- A head moving with speed smaller than gamma reports
strictly before a proposed block starting above gamma*n,
once the additive error is dominated by the speed gap. -/
theorem externalReportBeforeBlock
    (sigma gamma : ℚ) (c n t z b : ℕ)
    (hsigma : 0 ≤ sigma) (htn : t ≤ n)
    (hstart : gamma * (n : ℚ) < (b : ℚ))
    (happrox :
      |(z : ℚ) - sigma * (t : ℚ)| ≤ (c : ℚ))
    (hsmall : (c : ℚ) < (gamma - sigma) * (n : ℚ)) :
    z < b := by
  have htq : (t : ℚ) ≤ (n : ℚ) := by exact_mod_cast htn
  have hmul := mul_le_mul_of_nonneg_left htq hsigma
  have hupper := (abs_le.mp happrox).2
  have hz : (z : ℚ) < (b : ℚ) := by
    nlinarith
  exact_mod_cast hz

/-- With one fewer external heads than directions, uniqueness
of the direction carrying an exact external slope ensures that
some direction is unmarked. Repeated speeds are allowed. -/
theorem chooseUnmarkedDirection
    (h : ℕ) (hh : 1 ≤ h)
    (sigma : Fin (h - 1) → ℚ)
    (slopes : Fin h → Finset ℚ)
    (hunique :
      ∀ (i : Fin (h - 1)) (j j' : Fin h),
        sigma i < 1 →
        sigma i ∈ slopes j →
        sigma i ∈ slopes j' → j = j') :
    ∃ j : Fin h, ∀ i : Fin (h - 1),
      sigma i < 1 → sigma i ∉ slopes j := by
  classical
  by_contra hnone
  have hwitness :
      ∀ j : Fin h, ∃ i : Fin (h - 1),
        sigma i < 1 ∧ sigma i ∈ slopes j := by
    intro j
    by_contra hnonej
    apply hnone
    refine ⟨j, ?_⟩
    intro i hi hmem
    exact hnonej ⟨i, hi, hmem⟩
  choose index hindex using hwitness
  have hinj : Function.Injective index := by
    intro j j' heq
    have hmem : sigma (index j) ∈ slopes j' := by
      rw [heq]
      exact (hindex j').2
    exact hunique (index j) j j' (hindex j).1
      (hindex j).2 hmem
  have hcard : h ≤ h - 1 := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective index hinj)
  omega

/-- Finite-list form of the missing-direction conclusion.
The arithmetic uniqueness obligation is explicit; this theorem
does not assume integrality of the formal slopes. -/
theorem finiteMissingDirection
    (h : ℕ) (hh : 1 ≤ h)
    (sigma : Fin (h - 1) → ℚ)
    (z : Fin (h - 1) → ℕ → ℕ)
    (c : ℕ) (slopes : Fin h → Finset ℚ)
    (lower : ℚ) (hlower : lower < 1)
    (hsigma : ∀ i, 0 ≤ sigma i ∧ sigma i ≤ 1)
    (happrox : ∀ i t,
      |(z i t : ℚ) - sigma i * (t : ℚ)| ≤ (c : ℚ))
    (hslopes : ∀ j, ∀ tau ∈ slopes j,
      0 < tau ∧ tau ≤ 2)
    (hunique :
      ∀ (i : Fin (h - 1)) (j j' : Fin h),
        sigma i < 1 →
        sigma i ∈ slopes j →
        sigma i ∈ slopes j' → j = j') :
    ∃ (gamma : ℚ) (j : Fin h) (n0 : ℕ),
      lower < gamma ∧ gamma < 1 ∧ 1 ≤ n0 ∧
      (∀ i, sigma i < 1 → sigma i < gamma) ∧
      ∀ n : ℕ, n0 ≤ n →
        ∀ (i : Fin (h - 1)) (t : ℕ),
          sigma i < 1 →
          gamma * (n : ℚ) < (t : ℚ) →
          t ≤ n →
          ∀ tau ∈ slopes j,
            z i t ∉ formalCorridor gamma tau n := by
  classical
  let S : Finset ℚ := (Finset.univ : Finset (Fin h)).biUnion slopes
  have hS : ∀ tau ∈ S, 0 < tau ∧ tau ≤ 2 := by
    intro tau ht
    obtain ⟨j, _hj, hmem⟩ := Finset.mem_biUnion.mp ht
    exact hslopes j tau hmem
  obtain ⟨gamma, _delta, n0, hglow, hgup, _hdelta, hn0,
      hspeed, havoid⟩ :=
    finiteCorridorAvoidance sigma z c S lower
      hlower hsigma hS happrox
  obtain ⟨j, hunmarked⟩ :=
    chooseUnmarkedDirection h hh sigma slopes hunique
  refine ⟨gamma, j, n0, hglow, hgup, hn0, hspeed, ?_⟩
  intro n hn i t hi hstart htn tau ht
  have hfull : tau ∈ S :=
    Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, ht⟩
  have hneq : sigma i ≠ tau := by
    intro heq
    apply hunmarked i hi
    rw [heq]
    exact ht
  exact havoid n hn i t hi hstart htn tau hfull hneq

end Agafonov.MultiheadHierarchyDirection

#print axioms Agafonov.MultiheadHierarchyDirection.pivot_mem_inverseClosure
#print axioms Agafonov.MultiheadHierarchyDirection.inverseClosure_closed
#print axioms Agafonov.MultiheadHierarchyDirection.formalSlope_mem_finiteSlopeValues
#print axioms Agafonov.MultiheadHierarchyDirection.formalSlope_pos
#print axioms Agafonov.MultiheadHierarchyDirection.boundedSlopeValues_bounds
#print axioms Agafonov.MultiheadHierarchyDirection.finitePairGap
#print axioms Agafonov.MultiheadHierarchyDirection.chooseRationalGamma
#print axioms Agafonov.MultiheadHierarchyDirection.chooseSeparatedGamma
#print axioms Agafonov.MultiheadHierarchyDirection.noCorridorOfSeparated
#print axioms Agafonov.MultiheadHierarchyDirection.eventuallyLargeProduct
#print axioms Agafonov.MultiheadHierarchyDirection.externalSpeed_mem
#print axioms Agafonov.MultiheadHierarchyDirection.finiteCorridorAvoidance
#print axioms Agafonov.MultiheadHierarchyDirection.externalReportBeforeBlock
#print axioms Agafonov.MultiheadHierarchyDirection.chooseUnmarkedDirection
#print axioms Agafonov.MultiheadHierarchyDirection.finiteMissingDirection
