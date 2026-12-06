module
public import Agafonov.Algthermo.SelectorLagBands
@[expose] public section

/-!
# Contacts with a monotone lag over a centered physical range

The paired physical clock in *Selection-based multi-head
Kamae–Weiss* (§3.14.12) has a signed duration difference. A uniform
range estimate reduces the number of relevant delay bands while the
local row estimate retains its original width.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- Centering the signed relative duration and clipping the shifted
monotone tracker reduces the adaptive contact count to the bounded
natural lag estimate. -/
theorem selectorSignedLag_contacts_le (eligible : ℕ → Prop)
    (lag g : ℕ → ℤ) (N w R : ℕ) (hw : 0 < w) (hg : Monotone g)
    (hRange : ∀ i < N, eligible i → |lag i| ≤ (R : ℤ))
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ a L : ℕ, ∀ z : ℤ, a+L ≤ N → |z| ≤ (R : ℤ) →
      (((Finset.Ico a (a+L)).filter (fun i => eligible i ∧ z ≤ lag i ∧ lag i < z+4*(w : ℤ))).card : ℝ) ≤ p*L+e) :
    (((Finset.range N).filter (fun i => eligible i ∧ |lag i-g i| ≤ (w : ℤ))).card : ℝ) ≤
      p*N+((2*R/(2*w)+1 : ℕ) : ℝ)*e := by
  let d (i : ℕ) := (lag i+R).toNat
  let h (i : ℕ) := (g i+R).toNat
  have hmono : Monotone h := fun i j hij => Int.toNat_le_toNat (add_le_add_left (hg hij) _)
  have hcast (i : ℕ) (hi : i < N) (hE : eligible i) : (d i : ℤ) = lag i+R := by
    have H := (abs_le.mp (hRange i hi hE)).1
    exact Int.toNat_of_nonneg (by omega)
  have hbound (i : ℕ) (hi : i < N) (hE : eligible i) : d i ≤ 2*R := by
    have H := (abs_le.mp (hRange i hi hE)).2
    have hc := hcast i hi hE
    omega
  have hnat : ∀ a L z : ℕ, a+L ≤ N →
      (((Finset.Ico a (a+L)).filter (fun i => eligible i ∧ z ≤ d i ∧ d i < z+4*w)).card : ℝ) ≤ p*L+e := by
    intro a L z ha
    by_cases hz : z ≤ 2*R
    · have hsub : (Finset.Ico a (a+L)).filter (fun i => eligible i ∧ z ≤ d i ∧ d i < z+4*w) ⊆
          (Finset.Ico a (a+L)).filter (fun i => eligible i ∧ (z : ℤ)-R ≤ lag i ∧ lag i < (z : ℤ)-R+4*(w : ℤ)) := by
        intro i hi
        obtain ⟨hi,hE,hlo,hhi⟩ := Finset.mem_filter.mp hi
        have hc := hcast i (by have H := (Finset.mem_Ico.mp hi).2; omega) hE
        exact Finset.mem_filter.mpr ⟨hi,hE,by omega,by omega⟩
      have hz' : |(z : ℤ)-R| ≤ (R : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hlocal a L ((z : ℤ)-R) ha hz')
    · have hempty : (Finset.Ico a (a+L)).filter (fun i => eligible i ∧ z ≤ d i ∧ d i < z+4*w) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,hE,hlo,_⟩ := Finset.mem_filter.mp hi
        have hd := hbound i (by have H := (Finset.mem_Ico.mp hi).2; omega) hE
        omega
      rw [hempty,Finset.card_empty,Nat.cast_zero]
      positivity
  have hsub : (Finset.range N).filter (fun i => eligible i ∧ |lag i-g i| ≤ (w : ℤ)) ⊆
      (Finset.range N).filter (fun i => eligible i ∧ d i ≤ h i+w ∧ h i ≤ d i+w) := by
    intro i hi
    obtain ⟨hi,hE,hnear⟩ := Finset.mem_filter.mp hi
    have hc := hcast i (Finset.mem_range.mp hi) hE
    obtain ⟨hlo,hhi⟩ := abs_le.mp hnear
    by_cases hnon : 0 ≤ g i+R
    · have he : (h i : ℤ) = g i+R := Int.toNat_of_nonneg hnon
      exact Finset.mem_filter.mpr ⟨hi,hE,by omega,by omega⟩
    · have he : h i = 0 := Int.toNat_of_nonpos (by omega)
      exact Finset.mem_filter.mpr ⟨hi,hE,by omega,by omega⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (selectorLag_contacts_le eligible d h N w (2*R) hw hmono hbound p e hp he hnat)

/-- The union of finitely many monotone trackers incurs the sum of
their individual signed contact bounds. -/
theorem selectorSignedLag_anyContacts_le {k : ℕ} (eligible : ℕ → Prop)
    (lag : ℕ → ℤ) (g : Fin k → ℕ → ℤ) (N w R : ℕ) (hw : 0 < w) (hg : ∀ i, Monotone (g i))
    (hRange : ∀ i < N, eligible i → |lag i| ≤ (R : ℤ))
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ a L : ℕ, ∀ z : ℤ, a+L ≤ N → |z| ≤ (R : ℤ) →
      (((Finset.Ico a (a+L)).filter (fun i => eligible i ∧ z ≤ lag i ∧ lag i < z+4*(w : ℤ))).card : ℝ) ≤ p*L+e) :
    (((Finset.range N).filter (fun j => eligible j ∧ ∃ i : Fin k, |lag j-g i j| ≤ (w : ℤ))).card : ℝ) ≤
      (k : ℝ)*(p*N+((2*R/(2*w)+1 : ℕ) : ℝ)*e) := by
  let E (i : Fin k) := (Finset.range N).filter (fun j => eligible j ∧ |lag j-g i j| ≤ (w : ℤ))
  have hset : (Finset.range N).filter (fun j => eligible j ∧ ∃ i : Fin k, |lag j-g i j| ≤ (w : ℤ)) =
      Finset.univ.biUnion E := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and,E]
    constructor
    · rintro ⟨hj,he,i,hi⟩
      exact ⟨i,hj,he,hi⟩
    · rintro ⟨i,hj,he,hi⟩
      exact ⟨hj,he,i,hi⟩
  rw [hset]
  calc
    _ ≤ ∑ i : Fin k, ((E i).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := E))
    _ ≤ ∑ _i : Fin k, (p*(N : ℝ)+((2*R/(2*w)+1 : ℕ) : ℝ)*e) :=
      Finset.sum_le_sum (fun i _ => selectorSignedLag_contacts_le eligible lag (g i) N w R hw (hg i) hRange p e hp he hlocal)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Agafonov.Algthermo.Heads
