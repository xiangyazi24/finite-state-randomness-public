module
public import Agafonov.Algthermo.Heads.PairingDataRoots
@[expose] public section

/-!
# Reference copies with fresh power-of-two masks

For the flag-column estimate in the adaptive three-head
separation (§7.2), a reference copy at a power-of-two rank uses
its own independent fair letter. Every remaining internal copy
constraint depends only on the flag prefix.
-/

namespace Agafonov.Algthermo.Heads

open scoped Classical

/-- The copy ending at the given second-column index has a
power-of-two synchronized pair rank. -/
def pairingPowerCopy (A B : ℕ → Fin 2) (j : ℕ) : Prop :=
  ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j ∧
    ∃ e : ℕ, (pairingRun A B (r+1)).2.2 = 2^e

/-- An unmasked internal link fixes the indicated data root
and has zero additive mask. -/
theorem pairingDataMask_zero_of_unmasked (A B : ℕ → Fin 2) (j : ℕ)
    (h : ¬ pairingPowerCopy A B j) : pairingDataMask A B j = 0 := by
  unfold pairingDataMask
  split
  · rename_i he
    have hp : ¬ ∃ e : ℕ, (pairingRun A B (Classical.choose he+1)).2.2 = 2^e :=
      fun hpow => h ⟨Classical.choose he,(Classical.choose_spec he).1,
        (Classical.choose_spec he).2,hpow⟩
    rw [ite_eq_right hp]
  · rfl

/-- The reference address removes a power-of-two copy from the
first-column root and replaces it by its own fair root. -/
noncomputable def pairingReferenceAddress (A B : ℕ → Fin 2) (j : ℕ) : Sum ℕ ℕ :=
  if pairingPowerCopy A B j then Sum.inr j else pairingDataAddress A B j

/-- A reference copy is an internal link exactly when the link
exists and its completed rank is not a power of two. -/
theorem pairingReferenceAddress_link (A B : ℕ → Fin 2) (i j : ℕ) :
    pairingReferenceAddress A B j = Sum.inl i ↔
      pairingLink A B i j ∧ ¬ pairingPowerCopy A B j := by
  unfold pairingReferenceAddress
  by_cases h : pairingPowerCopy A B j
  · simp [h]
  · simp [h,pairingDataAddress_link]

/-- A reference copy whose source is not a first-column root
uses its own second-column root. -/
theorem pairingReferenceAddress_own (A B : ℕ → Fin 2) (j b : ℕ)
    (h : pairingReferenceAddress A B j = Sum.inr b) : j = b := by
  unfold pairingReferenceAddress at h
  split at h
  · exact Sum.inr.inj h
  · unfold pairingDataAddress at h
    split at h
    · cases h
    · exact Sum.inr.inj h

/-- No two reference copies use the same data root. -/
theorem pairingReferenceAddress_injective (A B : ℕ → Fin 2) :
    Function.Injective (pairingReferenceAddress A B) := by
  intro i j h
  cases he : pairingReferenceAddress A B i with
  | inl b =>
    have hi := (pairingReferenceAddress_link A B b i).1 he
    have hj := (pairingReferenceAddress_link A B b j).1 (h.symm.trans he)
    exact pairingDataAddress_injective A B
      (((pairingDataAddress_link A B b i).2 hi.1).trans ((pairingDataAddress_link A B b j).2 hj.1).symm)
  | inr b =>
    exact (pairingReferenceAddress_own A B i b he).trans
      (pairingReferenceAddress_own A B j b (h.symm.trans he)).symm

private theorem pairingPowerCopy_of_link {A B : ℕ → Fin 2} (r j : ℕ)
    (hs : pairingSync A B r)
    (hj : (pairingRun A B (r+1)).2.1 = j) :
    pairingPowerCopy A B j ↔ ∃ e : ℕ, (pairingRun A B (r+1)).2.2 = 2^e := by
  constructor
  · rintro ⟨v,hv,hvj,hpow⟩
    have hv' : v = r := by
      rcases lt_trichotomy v r with hlt | he | hgt
      · have H := (pairingEndpoints_strict A B hlt hs).2
        rw [hvj,hj] at H
        omega
      · exact he
      · have H := (pairingEndpoints_strict A B hgt hv).2
        rw [hvj,hj] at H
        omega
    exact hv' ▸ hpow
  · exact fun h => ⟨r,hs,hj,h⟩

/-- A reference copy's internal link test is determined by the
flag prefix containing both endpoints. No assertion about an
exterior copy's address is needed. -/
theorem pairingReferenceAddress_prefix_eq (A B A' B' : ℕ → Fin 2) (N i j : ℕ)
    (hi : i < N) (hj : j < N) (hA : ∀ n < N, A n = A' n)
    (hB : ∀ n < N, B n = B' n) :
    pairingReferenceAddress A B j = Sum.inl i ↔
      pairingReferenceAddress A' B' j = Sum.inl i := by
  rw [pairingReferenceAddress_link,pairingReferenceAddress_link]
  have he := pairingLink_prefix_eq A B A' B' N i j hi hj hA hB
  rw [← he]
  apply and_congr_right
  rintro ⟨r,hs,hri,hrj⟩
  have ht := pairingInternal_prefix_eq A B A' B' N r hA hB (by rwa [hri]) (by rwa [hrj])
  have hr' : pairingSync A' B' r := ht.1.mp hs
  have hrj' : (pairingRun A' B' (r+1)).2.1 = j := by rwa [← ht.2]
  rw [pairingPowerCopy_of_link r j hs hrj,pairingPowerCopy_of_link r j hr' hrj',ht.2]

end Agafonov.Algthermo.Heads
