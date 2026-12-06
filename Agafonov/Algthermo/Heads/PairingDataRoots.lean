module
public import Agafonov.Algthermo.Heads.PairingPrefix
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# Data roots of the asynchronous pairing tape

The adaptive three-head separation (§7.2–3) distinguishes a copy
whose source is inside the observed prefix from a copy with a
fresh data root. Separate copies have separate roots. Internal
pairs are decided by the flag prefix through their two endpoints.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical ENNReal

/-- A synchronized round gives the indicated source and copy indices. -/
def pairingLink (A B : ℕ → Fin 2) (i j : ℕ) : Prop :=
  ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).1 = i ∧
    (pairingRun A B (r+1)).2.1 = j

/-- All internal links are determined by the old flags at either
end, even if a non-internal copy could depend on later flags. -/
theorem pairingLink_prefix_eq (A B A' B' : ℕ → Fin 2) (N i j : ℕ)
    (hi : i < N) (hj : j < N) (hA : ∀ n < N, A n = A' n)
    (hB : ∀ n < N, B n = B' n) :
    pairingLink A B i j ↔ pairingLink A' B' i j := by
  have htransfer (X Y U V : ℕ → Fin 2)
      (hX : ∀ n < N, X n = U n) (hY : ∀ n < N, Y n = V n)
      (h : pairingLink X Y i j) : pairingLink U V i j := by
    obtain ⟨r,hs,ha,hb⟩ := h
    have hmeta := pairingInternal_prefix_eq X Y U V N r hX hY
      (ha.symm ▸ hi) (hb.symm ▸ hj)
    exact ⟨r,hmeta.1.mp hs,(congrArg Prod.fst hmeta.2).symm.trans ha,
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hmeta.2).symm.trans hb⟩
  exact ⟨htransfer A B A' B' hA hB,
    htransfer A' B' A B (fun n hn => (hA n hn).symm) (fun n hn => (hB n hn).symm)⟩

private theorem pairingLink_round_unique {A B : ℕ → Fin 2} {j r s : ℕ}
    (hr : pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j)
    (hs : pairingSync A B s ∧ (pairingRun A B (s+1)).2.1 = j) : r = s := by
  rcases lt_trichotomy r s with hrs | hrs | hrs
  · have H := (pairingEndpoints_strict A B hrs hs.1).2
    rw [hr.2,hs.2] at H
    omega
  · exact hrs
  · have H := (pairingEndpoints_strict A B hrs hr.1).2
    rw [hr.2,hs.2] at H
    omega

/-- A copy uses the source root at its paired first coordinate
or its own separate root if the second coordinate is unpaired. -/
noncomputable def pairingDataAddress (A B : ℕ → Fin 2) (j : ℕ) : Sum ℕ ℕ :=
  if h : ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j then
    Sum.inl (pairingRun A B (Classical.choose h+1)).1
  else Sum.inr j

/-- The additive bit of a copy is zero unless its pair rank is a power
of two, in which case the bit is the corresponding first-column flag. -/
noncomputable def pairingDataMask (A B : ℕ → Fin 2) (j : ℕ) : Fin 2 :=
  if h : ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j then
    if ∃ m : ℕ, (pairingRun A B (Classical.choose h+1)).2.2 = 2^m
    then A (Classical.choose h+2) else 0
  else 0

/-- The data address of a paired copy is the first index of the same round. -/
theorem pairingDataAddress_link (A B : ℕ → Fin 2) (i j : ℕ) :
    pairingDataAddress A B j = Sum.inl i ↔ pairingLink A B i j := by
  unfold pairingDataAddress pairingLink
  by_cases h : ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j
  · rw [dite_eq_left h,Sum.inl.injEq]
    constructor
    · intro hval
      exact ⟨Classical.choose h,(Classical.choose_spec h).1,hval,(Classical.choose_spec h).2⟩
    · rintro ⟨r,hr,hi,hj⟩
      rw [pairingLink_round_unique (Classical.choose_spec h) ⟨hr,hj⟩]
      exact hi
  · rw [dite_eq_right h]
    constructor
    · intro he
      cases he
    · rintro ⟨r,hr,_,hj⟩
      exact (h ⟨r,hr,hj⟩).elim

/-- Distinct copy addresses use distinct data roots. -/
theorem pairingDataAddress_injective (A B : ℕ → Fin 2) :
    Function.Injective (pairingDataAddress A B) := by
  intro i j h
  unfold pairingDataAddress at h
  split at h
  · rename_i hi
    split at h
    · rename_i hj
      have hr₁ := Classical.choose_spec hi
      have hr₂ := Classical.choose_spec hj
      have hsource := Sum.inl.inj h
      have he : Classical.choose hi = Classical.choose hj := by
        rcases lt_trichotomy (Classical.choose hi) (Classical.choose hj) with hlt | he | hgt
        · exact False.elim ((pairingEndpoints_strict A B hlt hr₂.1).1.ne hsource)
        · exact he
        · exact False.elim ((pairingEndpoints_strict A B hgt hr₁.1).1.ne hsource.symm)
      rw [he] at hr₁
      exact hr₁.2.symm.trans hr₂.2
    · cases h
  · split at h
    · cases h
    · exact Sum.inr.inj h

/-- Each second-coordinate data letter uses its data root plus its
predetermined additive mask. -/
theorem pairingCopy_dataAddress (A B U V : ℕ → Fin 2) (j : ℕ) :
    pairingCopy A B U V j = Sum.elim U V (pairingDataAddress A B j)+pairingDataMask A B j := by
  by_cases h : ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j
  · rw [pairingDataAddress,dite_eq_left h,pairingDataMask,dite_eq_left h]
    conv_lhs => rw [← (Classical.choose_spec h).2]
    exact pairingCopy_of_sync A B U V _ (Classical.choose_spec h).1
  · rw [pairingDataAddress,dite_eq_right h,pairingDataMask,dite_eq_right h]
    simp only [Sum.elim_inr,add_zero]
    unfold pairingCopy
    exact dite_eq_right h

/-- At fixed flags and fixed observed first-column data, the exterior
copies add one independent fair constraint per observed copy address. -/
theorem pairingData_exterior_mass (A B : ℕ → Fin 2) (a b : Finset ℕ)
    (u : a → Fin 2) (v : b → Fin 2)
    (hfresh : ∀ i : a, ∀ j : b, ¬ pairingLink A B i.val j.val) :
    let U (z : Sum ℕ ℕ → Fin 2) (i : ℕ) := z (Sum.inl i)
    let V (z : Sum ℕ ℕ → Fin 2) (i : ℕ) := z (Sum.inr i)
    fairRootLaw (Sum ℕ ℕ) {z |
      (∀ i : a, U z i.val = u i) ∧ (∀ j : b, pairingCopy A B (U z) (V z) j.val = v j)} =
      fairRootLaw (Sum ℕ ℕ) {z | ∀ i : a, U z i.val = u i} * ((2 : ℝ≥0∞)⁻¹)^b.card := by
  intro U V
  let left (i : a) : Sum ℕ ℕ := Sum.inl i.val
  let right (j : b) := pairingDataAddress A B j.val
  let value (j : b) := v j-pairingDataMask A B j.val
  have hinj : Function.Injective right := fun _ _ h =>
    Subtype.ext (pairingDataAddress_injective A B h)
  have hd (i : a) (j : b) : left i ≠ right j := fun h =>
    hfresh i j ((pairingDataAddress_link A B i.val j.val).mp h.symm)
  have he (z : Sum ℕ ℕ → Fin 2) (j : b) :
      pairingCopy A B (U z) (V z) j.val = v j ↔ z (right j) = value j := by
    rw [pairingCopy_dataAddress]
    have he : Sum.elim (U z) (V z) (right j) = z (right j) := by
      cases right j <;> rfl
    rw [he]
    exact eq_sub_iff_add_eq.symm
  have hset :
      {z : Sum ℕ ℕ → Fin 2 | (∀ i : a, U z i.val = u i) ∧
        (∀ j : b, pairingCopy A B (U z) (V z) j.val = v j)} =
      {z : Sum ℕ ℕ → Fin 2 | (∀ i : a, z (left i) = u i) ∧ (∀ j : b, z (right j) = value j)} := by
    ext z
    exact and_congr Iff.rfl (forall_congr' (he z))
  rw [hset]
  simpa only [Fintype.card_coe] using fairRoot_query_mass left right u value hinj hd

end Agafonov.Algthermo.Heads
