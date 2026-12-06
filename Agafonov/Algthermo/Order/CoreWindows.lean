module
public import Agafonov.Algthermo.MaskKernelCorrelation
public import Agafonov.Algthermo.SelectedLetterBias
@[expose] public section

/-!
# Selected windows with a prescribed mask pattern

In item 7, Lemma X a pattern with selected endpoints accounts for exactly
one consecutive selected window whenever its physical translate occurs.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973
open scoped BigOperators

/-- Matching a mask word means agreeing with the mask at every listed index. -/
theorem rangeMaskMatches_iff_getElem (e : ℕ → ℕ) (n : ℕ) (u : List Bool) :
    rangeMaskMatches e n u ↔
      ∀ i < u.length, u[i]? = some (rangeIndicator e (n + i)) := by
  induction u generalizing n with
  | nil => simp [rangeMaskMatches]
  | cons a u ih =>
    rw [rangeMaskMatches, ih]
    constructor
    · rintro ⟨hzero, htail⟩ (i | i) hi
      · simpa using hzero.symm
      · simpa [Nat.add_assoc, Nat.add_comm 1 i] using
          htail i (by simpa using hi)
    · intro H
      constructor
      · simpa using (H 0 (by simp)).symm
      · intro i hi
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using H (i + 1) (by simpa using hi)

/-- Slots of a translated mask pattern at which a cell is selected. -/
def activeSlots (P : ℕ) (u : List Bool) : Finset (Fin P) :=
  Finset.univ.filter (fun i => u[i.val]? = some true)

/-- A selected head belongs to the active slots. -/
theorem activeSlots_zero {P : ℕ} (hP : 0 < P) {u : List Bool}
    (h : u.head? = some true) : (⟨0, hP⟩ : Fin P) ∈ activeSlots P u := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  cases u with
  | nil => simp at h
  | cons a u => exact h

/-- A selected last slot at the end of the word belongs to the active slots. -/
theorem activeSlots_last {P : ℕ} {u : List Bool}
    (hlen : u.length ≤ P) (h : u.getLast? = some true) :
    ∃ i ∈ activeSlots P u, i.val = u.length - 1 := by
  have hu : 0 < u.length := by cases u <;> simp_all
  refine ⟨⟨u.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  simpa [List.getLast?_eq_getElem?] using h

/-- Every active slot is an index of the mask word. -/
theorem activeSlots_val_lt {P : ℕ} {u : List Bool} {i : Fin P} (hi : i ∈ activeSlots P u) :
    i.val < u.length := by
  have h := (Finset.mem_filter.mp hi).2
  by_contra! hge
  simp [List.getElem?_eq_none hge] at h

/-- The physical cells of the translated active set. -/
def coreCells {P : ℕ} (u : List Bool) (n : ℕ) : Finset ℕ :=
  (activeSlots P u).image (fun i => n + i.val)

/-- Physical addresses of a consecutive selected window. -/
def rankCells (e : ℕ → ℕ) (t r : ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin r => e (t + i.val))

/-- Membership in the translated core is membership at a translated active slot. -/
theorem mem_coreCells {P : ℕ} {u : List Bool} {n x : ℕ} :
    x ∈ coreCells (P := P) u n ↔
      ∃ i : Fin P, i ∈ activeSlots P u ∧ n + i.val = x := Finset.mem_image

/-- Membership in a selected window means occurrence at one of its consecutive ranks. -/
theorem mem_rankCells {e : ℕ → ℕ} {t r x : ℕ} :
    x ∈ rankCells e t r ↔ ∃ i : Fin r, e (t + i.val) = x := by
  simp [rankCells]

private theorem coreCells_card {P : ℕ} (u : List Bool) (n : ℕ) :
    (coreCells (P := P) u n).card = (activeSlots P u).card := by
  unfold coreCells
  apply Finset.card_image_of_injective
  intro i j h
  apply Fin.ext
  change n + i.val = n + j.val at h
  omega

private theorem rankCells_card {e : ℕ → ℕ} (he : StrictMono e) (t r : ℕ) :
    (rankCells e t r).card = r := by
  unfold rankCells
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    have hh := he.injective h
    apply Fin.ext
    omega

private theorem coreCells_eq_selected_iff {P : ℕ} {u : List Bool} (hlen : u.length ≤ P)
    (e : ℕ → ℕ) (n : ℕ) :
    coreCells (P := P) u n =
      (Finset.Ico n (n + u.length)).filter (fun x => rangeIndicator e x = true) ↔
        rangeMaskMatches e n u := by
  classical
  rw [rangeMaskMatches_iff_getElem]
  have hs (i : ℕ) (hi : i < u.length) :
      n + i ∈ coreCells (P := P) u n ↔ u[i]? = some true := by
    rw [mem_coreCells]
    constructor
    · rintro ⟨j, hj, he⟩
      have he' : j.val = i := by omega
      simpa only [he'] using (Finset.mem_filter.mp hj).2
    · intro he
      exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  constructor
  · intro H i hi
    have hmem : n + i ∈ Finset.Ico n (n + u.length) := Finset.mem_Ico.mpr (by omega)
    have iffTrue : u[i]? = some true ↔ rangeIndicator e (n + i) = true := by
      rw [← hs i hi, H, Finset.mem_filter]
      exact and_iff_right hmem
    rw [List.getElem?_eq_getElem hi]
    apply congrArg some
    exact Bool.eq_iff_iff.mpr (by
      simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using iffTrue)
  · intro H
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_coreCells.mp hx
      have hlt := activeSlots_val_lt hi
      have htrue := (H i.val hlt).symm.trans (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), Option.some.inj htrue⟩
    · intro hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨hn, hm⟩ := Finset.mem_Ico.mp hx₁
      have hlt : x - n < u.length := by omega
      have he := H (x - n) hlt
      rw [show n + (x - n) = x by omega, hx₂] at he
      exact mem_coreCells.mpr ⟨⟨x - n, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, by change n + (x - n) = x; omega⟩

private theorem rankCells_eq_image_Ico (e : ℕ → ℕ) (t r : ℕ) :
    rankCells e t r = (Finset.Ico t (t + r)).image e := by
  ext x
  rw [mem_rankCells, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨t + i.val, Finset.mem_Ico.mpr (by have := i.isLt; omega), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    exact ⟨⟨j - t, by omega⟩, by change e (t + (j - t)) = e j; congr 1; omega⟩

/-- A complete active group is a consecutive selected window precisely
when it starts at the given rank and the mask pattern occurs. -/
theorem rankCells_eq_coreCells_iff {e : ℕ → ℕ} (he : StrictMono e) {P : ℕ}
    (hP : 0 < P) {u : List Bool} (hlen : u.length ≤ P)
    (hhead : u.head? = some true) (hlast : u.getLast? = some true) (n t : ℕ) :
    rankCells e t (activeSlots P u).card = coreCells (P := P) u n ↔
      e t = n ∧ rangeMaskMatches e n u := by
  classical
  let r := (activeSlots P u).card
  have hzero := activeSlots_zero hP hhead
  have hr : 0 < r := Finset.card_pos.mpr ⟨_, hzero⟩
  have hlenpos : 0 < u.length := activeSlots_val_lt hzero
  constructor
  · intro H
    have H₀ : e t = n := by
      have hn : n ∈ coreCells (P := P) u n :=
        mem_coreCells.mpr ⟨⟨0, hP⟩, hzero, by simp⟩
      have ht : e t ∈ rankCells e t r :=
        mem_rankCells.mpr ⟨⟨0, hr⟩, by simp⟩
      rw [← H] at hn
      change e t ∈ rankCells e t (activeSlots P u).card at ht
      rw [H] at ht
      obtain ⟨i, hi⟩ := mem_rankCells.mp hn
      obtain ⟨j, hj⟩ := mem_coreCells.mp ht
      exact le_antisymm (hi ▸ he.monotone (Nat.le_add_right t i.val)) (by omega)
    have H₁ : e (t + (r - 1)) = n + u.length - 1 := by
      obtain ⟨j, hj, hval⟩ := activeSlots_last hlen hlast
      have hlast' : n + u.length - 1 ∈ coreCells (P := P) u n :=
        mem_coreCells.mpr ⟨j, hj, by omega⟩
      have hret : e (t + (r - 1)) ∈ rankCells e t r :=
        mem_rankCells.mpr ⟨⟨r - 1, by omega⟩, rfl⟩
      rw [← H] at hlast'
      change e (t + (r - 1)) ∈ rankCells e t (activeSlots P u).card at hret
      rw [H] at hret
      obtain ⟨i, hi⟩ := mem_rankCells.mp hlast'
      obtain ⟨i', hi', haddr⟩ := mem_coreCells.mp hret
      have hle : e (t + i.val) ≤ e (t + (r - 1)) :=
        he.monotone (by have := i.isLt; change i.val < r at this; omega)
      have hlt := activeSlots_val_lt hi'
      omega
    refine ⟨H₀, (coreCells_eq_selected_iff hlen e n).mp ?_⟩
    rw [← H]
    ext x
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := mem_rankCells.mp hx
      have hlow := he.monotone (Nat.le_add_right t i.val)
      have hhi : e (t + i.val) ≤ e (t + (r - 1)) :=
        he.monotone (by have := i.isLt; change i.val < r at this; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),
        (rangeIndicator_eq_true_iff _ _).mpr ⟨_, rfl⟩⟩
    · intro hx
      obtain ⟨hx, hm⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, rfl⟩ := (rangeIndicator_eq_true_iff _ _).mp hm
      obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hx
      have hj₀ : t ≤ j := he.le_iff_le.mp (by omega)
      have hj₁ : j ≤ t + (r - 1) := he.le_iff_le.mp (by omega)
      exact mem_rankCells.mpr ⟨⟨j - t, by change j - t < r; omega⟩,
        by change e (t + (j - t)) = e j; congr 1; omega⟩
  · rintro ⟨hstart, hpat⟩
    let m := rangeOneCount e (n + u.length)
    have hcut := (selectedRange_arbitrary_cutoff he (n + u.length)).2.1
    have htm : t < m := (hcut t).mp (by omega)
    have hset : coreCells (P := P) u n = (Finset.Ico t m).image e := by
      rw [(coreCells_eq_selected_iff hlen e n).mpr hpat]
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn, hlt⟩, hx⟩
        obtain ⟨j, rfl⟩ := (rangeIndicator_eq_true_iff _ _).mp hx
        exact ⟨j, ⟨he.le_iff_le.mp (by omega), (hcut j).mp hlt⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
        exact ⟨⟨hstart ▸ he.monotone hj, (hcut j).mpr hlt⟩,
          (rangeIndicator_eq_true_iff _ _).mpr ⟨j, rfl⟩⟩
    have hcard := coreCells_card (P := P) u n
    rw [hset, Finset.card_image_of_injective _ he.injective, Nat.card_Ico] at hcard
    change m - t = r at hcard
    change rankCells e t r = _
    rw [rankCells_eq_image_Ico, hset, show t + r = m by omega]

end Agafonov.Algthermo.Order
