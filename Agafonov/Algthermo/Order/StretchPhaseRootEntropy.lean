module
public import Agafonov.Algthermo.Order.StretchPhaseLimits
public import Agafonov.Algthermo.Order.StretchRootObservations
@[expose] public section

/-!
# Limiting entropy of the active root tape

Item 7, Theorem 4 bounds the root entropy of a phase by the totients
of its active divisors. Every denominator that divides an active
stretch is active as well.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The number of normalized root coordinates that can vary in a phase. -/
def stretchPhaseRoots {L s : ℕ} {g : Fin s → AffineForm} (a : StretchPhase L.divisors)
    : Finset (StretchRoot L g) := Finset.univ.filter (stretchRootActive a.val)

/-- A constant depending only on the input mask forms bounds the
root count in terms of the active totients. -/
def stretchRootBudget {s : ℕ} (g : Fin s → AffineForm) : ℕ :=
  ∑ i, 2*((g i).slope + (g i).offset.natAbs+2)

/-- At a downward-closed phase, the active roots are controlled by
the totients of the active divisors. -/
theorem stretchPhaseRoots_card_bound {L s : ℕ} (hL : 0 < L) (g : Fin s → AffineForm)
    (a : StretchPhase L.divisors)
    (hclosed : ∀ d c : ℕ, c ∈ a.val → d ∣ c → d ∈ a.val) :
    (stretchPhaseRoots (g := g) a).card ≤ stretchRootBudget g * ∑ d ∈ a.val, d.totient := by
  let V (i : Fin s) := stretchRootOffsets L (g i).slope (g i).offset a.val
  let D := (Finset.univ : Finset (Fin s)).sigma V
  have H : (stretchPhaseRoots (g := g) a).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun z : StretchRoot L g => (⟨z.1,z.2.val⟩ : Σ _ : Fin s, ℤ))
    · intro z hz
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h
      change (⟨i, x.val⟩ : Σ _ : Fin s, ℤ) = ⟨j, y.val⟩ at h
      have hi : i = j := congrArg Sigma.fst h
      subst j
      have hxy : x.val = y.val := by
        exact congrArg (fun z : Σ _ : Fin s, ℤ => z.2) h
      have hxy' : x = y := Subtype.ext hxy
      cases hxy'
      rfl
  apply H.trans
  change ((Finset.univ : Finset (Fin s)).sigma V).card ≤ _
  rw [Finset.card_sigma, stretchRootBudget, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (stretchRootOffsets_card_le hL (g i).slope (g i).offset _ (fun d hd =>
    Nat.dvd_of_mem_divisors (Finset.mem_powerset.mp a.property hd))).trans
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro d hd
  obtain ⟨_, c, hc, hdc⟩ := Finset.mem_filter.mp hd
  exact hclosed d c hc hdc

/-- The limiting conditional root law in each positive phase is
supported on tapes whose inactive coordinates are zero. -/
theorem stretch_phase_root_entropy {L s : ℕ} (hL : 0 < L) (g : Fin s → AffineForm)
    (m : ℕ → Fin 2) {X : Type*} [Fintype X] (x : ℕ → X) {n : ℕ → ℕ}
    {p : StretchPhase L.divisors × (X × (StretchRoot L g → Fin 2)) → ℝ} (hp : ∀ z, 0 ≤ p z)
    (hlim : ∀ z, Tendsto (fun k => stretchEmpiricalLaw
      (fun N t => (stretchPhaseAt L.divisors N t,
        (x t, stretchRootTape hL g (fullActiveStretches L.divisors N t) m t))) (n k) z)
      atTop (𝓝 (p z)))
    (a : StretchPhase L.divisors) (ha : 0 < stretchPhaseMass p a) :
    logarithmic_entropy (projected_law (stretchPhaseLaw p a) Prod.snd) ≤
      ((stretchRootBudget g : ℝ) * Real.log 2) * ∑ d ∈ a.val, (d.totient : ℝ) := by
  let y (N t : ℕ) := (stretchPhaseAt L.divisors N t,
    (x t, stretchRootTape hL g (fullActiveStretches L.divisors N t) m t))
  have hz (v : X) (w : StretchRoot L g → Fin 2) (H : ∀ N t, y N t ≠ (a,(v,w))) :
      p (a,(v,w)) = 0 := by
    apply tendsto_nhds_unique (hlim _)
    apply tendsto_const_nhds.congr
    intro k
    change 0 = frequency (fun t => y (n k) t = (a,(v,w))) (n k)
    simp [frequency, H]
  have hclosed (d c : ℕ) (hc : c ∈ a.val) (hdc : d ∣ c) : d ∈ a.val := by
    by_contra hd
    have H (N t : ℕ) : (stretchPhaseAt L.divisors N t) ≠ a := by
      intro he
      have he' : fullActiveStretches L.divisors N t = a.val := congrArg Subtype.val he
      have hca := Finset.mem_filter.mp (he'.symm ▸ hc)
      have hdL := Nat.mem_divisors.mpr ⟨hdc.trans (Nat.dvd_of_mem_divisors hca.1), hL.ne'⟩
      have hdc' : d ≤ c := Nat.le_of_dvd (Nat.pos_of_mem_divisors hca.1) hdc
      apply hd
      rw [← he']
      exact Finset.mem_filter.mpr ⟨hdL, (Nat.mul_le_mul_right _ hdc').trans hca.2⟩
    have hc' : stretchPhaseMass p a = 0 := by
      unfold stretchPhaseMass
      apply Finset.sum_eq_zero
      intro z _
      exact hz z.1 z.2 (fun N t he => H N t (congrArg Prod.fst he))
    exact ha.ne' hc'
  let q := projected_law (stretchPhaseLaw p a) Prod.snd
  have hq : ∀ w, 0 ≤ q w := projected_law_nonneg _ _ (stretchPhaseLaw_nonneg p hp a)
  have hqsum : ∑ w, q w = 1 := (projected_law_sum _ _).trans (stretchPhaseLaw_sum ha)
  have hqsupport (w : StretchRoot L g → Fin 2) (hw : q w ≠ 0)
      (i : StretchRoot L g) (hi : i ∉ stretchPhaseRoots a) : w i = 0 := by
    by_contra hwi
    have hinactive : ¬ stretchRootActive a.val i := by
      simpa only [stretchPhaseRoots, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hzero (v : X) : p (a,(v,w)) = 0 := by
      apply hz
      intro N t he
      have hphase : fullActiveStretches L.divisors N t = a.val :=
        congrArg Subtype.val (congrArg Prod.fst he)
      have hroot := congrFun (congrArg (fun z => z.2.2) he) i
      change stretchRootTape hL g (fullActiveStretches L.divisors N t) m t i = w i at hroot
      rw [hphase, stretchRootTape, ite_eq_right hinactive] at hroot
      exact hwi hroot.symm
    apply hw
    unfold q projected_law
    apply Finset.sum_eq_zero
    rintro ⟨v, w'⟩ _
    change @ite ℝ (w' = w) (Classical.propDecidable _) (stretchPhaseLaw p a (v, w')) 0 = 0
    by_cases he : w' = w
    · subst w'
      rw [ite_eq_left rfl, stretchPhaseLaw, hzero v, zero_div]
    · rw [ite_eq_right he]
  have ht := stretch_root_entropy_le q hq hqsum (stretchPhaseRoots a) hqsupport
  apply ht.trans
  calc
    _ ≤ ((stretchRootBudget g : ℝ) * ∑ d ∈ a.val, (d.totient : ℝ))*Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast stretchPhaseRoots_card_bound hL g a hclosed)
        (Real.log_nonneg (by norm_num))
    _ = _ := by ring

end

end Agafonov.Algthermo.Order
