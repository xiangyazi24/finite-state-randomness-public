module
public import Agafonov.Algthermo.Heads.SelectorCompletedClockAtoms
@[expose] public section

/-!
# Completed physical-clock delay bands and their cylinder estimates

In *Selection-based multi-head Kamae–Weiss* (§3.14.10–12)
physical contacts require the signed relative duration to hit a
short integer band at a shared rank. Bounds hold uniformly for
both reached marked entrances and any finite horizon.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

/-- The signed duration difference of two complete physical words. -/
def selectorClockWordsDelta (w : SelectorClockWords) : ℤ := (w.2.length : ℤ)-w.1.length

/-- A completed shared rank whose physical duration difference is in a given band. -/
def selectorClockBand {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (k H : ℕ) (lo : ℤ) (width : ℕ) : Set (SelectorPairedRoots → Fin 2) :=
  {x | ∃ w : SelectorClockWords, selectorClockWordsValid R s k H w ∧
    lo ≤ selectorClockWordsDelta w ∧ selectorClockWordsDelta w < lo+width ∧ x ∈ selectorClockWordEvent R s w}

/-- Each finite prescribed physical-clock band is measurable. -/
theorem selectorClockBand_measurable {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (k H : ℕ) (lo : ℤ) (width : ℕ) :
    MeasurableSet (selectorClockBand R s k H lo width) := by
  let K := {w : SelectorClockWords // selectorClockWordsValid R s k H w ∧
    lo ≤ selectorClockWordsDelta w ∧ selectorClockWordsDelta w < lo+width}
  have he : selectorClockBand R s k H lo width = ⋃ w : K, selectorClockWordEvent R s w.val := by
    ext x
    simp only [selectorClockBand,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨w,hw,hlo,hhi,hx⟩
      exact ⟨⟨w,hw,hlo,hhi⟩,hx⟩
    · rintro ⟨w,hx⟩
      exact ⟨w.val,w.property.1,w.property.2.1,w.property.2.2,hx⟩
  rw [he]
  exact MeasurableSet.iUnion (fun w => by rw [← selectorClockWordPrescription_eq]; exact rootPrescription_measurable _)

/-- A uniform completed-clock atom estimate gives the band bound by
summing over the band's integer values. -/
theorem selectorClockBand_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (k H : ℕ) (lo : ℤ) (width : ℕ) (κ : ℝ≥0∞)
    (hatom : ∀ y : ℤ, fairRootLaw SelectorPairedRoots {x | ∃ w : SelectorClockWords,
      selectorClockWordsValid R s k H w ∧ selectorClockWordsDelta w = y ∧ x ∈ selectorClockWordEvent R s w} ≤ κ) :
    fairRootLaw SelectorPairedRoots (selectorClockBand R s k H lo width) ≤ width*κ := by
  let A (i : Fin width) : Set (SelectorPairedRoots → Fin 2) := {x | ∃ w : SelectorClockWords,
    selectorClockWordsValid R s k H w ∧ selectorClockWordsDelta w = lo+i.val ∧ x ∈ selectorClockWordEvent R s w}
  have hcover : selectorClockBand R s k H lo width ⊆ ⋃ i, A i := by
    rintro x ⟨w,hw,hlo,hhi,hx⟩
    have hn : 0 ≤ selectorClockWordsDelta w-lo := by omega
    let i := (selectorClockWordsDelta w-lo).toNat
    have hi : (i : ℤ) = selectorClockWordsDelta w-lo := Int.toNat_of_nonneg hn
    have hlt : i < width := by omega
    exact Set.mem_iUnion.mpr ⟨⟨i,hlt⟩,w,hw,by change selectorClockWordsDelta w = lo+(i : ℤ); omega,hx⟩
  calc
    _ ≤ fairRootLaw SelectorPairedRoots (⋃ i, A i) := measure_mono hcover
    _ ≤ ∑' i, fairRootLaw SelectorPairedRoots (A i) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin width, κ := tsum_le_tsum (fun i => hatom (lo+i.val))
    _ = _ := by rw [tsum_fintype]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The realized common-rank cut before a later stop is determined
by the later complete physical words. -/
theorem selectorClockWords_split {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (a b H : ℕ) (w : SelectorClockWords)
    (hw : selectorClockWordsValid R s (a+b) H w) :
    ∃ u v : SelectorClockWords, w = (u.1++v.1,u.2++v.2) ∧
      selectorClockWordsValid R s a H u ∧
      selectorClockWordsValid R (selectorClockControlsNext R s u) b H v := by
  obtain ⟨u₀,v₀,h₀,hu₀,hv₀⟩ := selectorClockBoundary_split R s.1 false a b w.1 hw.2.2.1
  obtain ⟨u₁,v₁,h₁,hu₁,hv₁⟩ := selectorClockBoundary_split R s.2 true a b w.2 hw.2.2.2
  have hlen₀ := hw.1
  have hlen₁ := hw.2.1
  rw [h₀,List.length_append] at hlen₀
  rw [h₁,List.length_append] at hlen₁
  exact ⟨(u₀,u₁),(v₀,v₁),Prod.ext h₀ h₁,⟨by change u₀.length ≤ H; omega,by change u₁.length ≤ H; omega,hu₀,hu₁⟩,
    ⟨by change v₀.length ≤ H; omega,by change v₁.length ≤ H; omega,hv₀,hv₁⟩⟩

/-- Any band at an earlier or equal rank is fixed by the observed later cut. -/
theorem selectorClockBand_stable {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (a k H : ℕ) (lo : ℤ) (width : ℕ) (hle : a ≤ k)
    (u : SelectorClockWords) (hu : selectorClockWordsValid R s k H u)
    (x y : SelectorPairedRoots → Fin 2) (hx : x ∈ selectorClockWordEvent R s u) (hy : y ∈ selectorClockWordEvent R s u) :
    x ∈ selectorClockBand R s a H lo width ↔ y ∈ selectorClockBand R s a H lo width := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨v,w,he,hv,_⟩ := selectorClockWords_split R s a b H u (hb ▸ hu)
  have hx' : x ∈ selectorClockWordEvent R s v := selectorClockWordEvent_prefix R s v w x (he ▸ hx)
  have hy' : y ∈ selectorClockWordEvent R s v := selectorClockWordEvent_prefix R s v w y (he ▸ hy)
  have H (x y : SelectorPairedRoots → Fin 2) (hx : x ∈ selectorClockWordEvent R s v)
      (hy : y ∈ selectorClockWordEvent R s v) : x ∈ selectorClockBand R s a H lo width →
      y ∈ selectorClockBand R s a H lo width := by
    rintro ⟨w,hw,hlo,hhi,hw'⟩
    have h := selectorClockWord_unique R s a H w v hw hv x hw' hx
    exact ⟨v,hv,h ▸ hlo,h ▸ hhi,hy⟩
  exact ⟨H x y hx' hy',H y x hy' hx'⟩

end Agafonov.Algthermo.Heads
