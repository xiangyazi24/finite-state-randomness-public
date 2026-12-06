module
public import Agafonov.Algthermo.Order.ActiveQueryMoments
public import Agafonov.Algthermo.Order.PeriodicTape
public import Agafonov.Algthermo.Order.CoreWindows
@[expose] public section

/-!
# Selected contrast moments of a periodic group sampler

Item 7, Lemma X reads a consecutive output window. Its expected contrast
is supported on starts where the entire active mask pattern is selected.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem slots_eq_active_iff {e : ℕ → ℕ} (he : StrictMono e) {P : ℕ}
    (hP : 0 < P) (o : ℕ) (u : List Bool) (t j : ℕ) (ht : o ≤ e t) :
    let r := (activeSlots P u).card
    let L (i : Fin r) := periodicLabel P o (e (t + i.val))
    let K (i : Fin r) := periodicSlot hP o (e (t + i.val))
    activeSlots P u = queriedSlots L K j ↔
      rankCells e t r = coreCells (P := P) u (j * P + o) := by
  classical
  dsimp only
  let r := (activeSlots P u).card
  let L (i : Fin r) := periodicLabel P o (e (t + i.val))
  let K (i : Fin r) := periodicSlot hP o (e (t + i.val))
  have hrec (i : Fin r) : L i * P + o + (K i).val = e (t + i.val) :=
    periodicLabel_slot_reconstruct hP o _ (ht.trans (he.monotone (Nat.le_add_right _ _)))
  have hInjective : Function.Injective (fun i => (L i, K i)) := by
    intro i i' h
    apply Fin.ext
    have hL : L i = L i' := congrArg Prod.fst h
    have hK : K i = K i' := congrArg Prod.snd h
    have heq := (hrec i).symm.trans (by rw [hL, hK, hrec i'])
    have hin := he.injective heq
    omega
  have hfiber (i : Fin r) : i ∈ queryFiber L j ↔ L i = j := by simp [queryFiber]
  have hslot : Set.InjOn K (queryFiber L j) := by
    intro i hi i' hi' H
    exact hInjective (Prod.ext (((hfiber i).mp hi).trans ((hfiber i').mp hi').symm) H)
  change activeSlots P u = queriedSlots L K j ↔
    rankCells e t r = coreCells (P := P) u (j * P + o)
  constructor
  · intro H
    have hcard : (queryFiber L j).card = r := by
      change (queryFiber L j).card = (activeSlots P u).card
      rw [H, queriedSlots, Finset.card_image_of_injOn hslot]
    have hfull : queryFiber L j = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using hcard
    have hlabel (i : Fin r) : L i = j := (hfiber i).mp (by rw [hfull]; exact Finset.mem_univ _)
    ext x
    rw [mem_rankCells, mem_coreCells]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨K i, ?_, ?_⟩
      · rw [H]
        exact Finset.mem_image_of_mem _ ((hfiber i).mpr (hlabel i))
      · rw [← hlabel i, hrec]
    · rintro ⟨k, hk, rfl⟩
      rw [H] at hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i, by rw [← hlabel i, hrec]⟩
  · intro H
    ext k
    constructor
    · intro hk
      have hx : j * P + o + k.val ∈ rankCells e t r := by
        rw [H]
        exact mem_coreCells.mpr ⟨k, hk, rfl⟩
      obtain ⟨i, hi⟩ := mem_rankCells.mp hx
      refine Finset.mem_image.mpr ⟨i, (hfiber i).mpr ?_, ?_⟩
      · exact congrArg (periodicLabel P o) hi |>.trans (periodicLabel_block hP o j k)
      · exact congrArg (periodicSlot hP o) hi |>.trans (periodicSlot_block hP o j k)
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hx : e (t + i.val) ∈ coreCells (P := P) u (j * P + o) :=
        H ▸ mem_rankCells.mpr ⟨i, rfl⟩
      obtain ⟨k, hk, heq⟩ := mem_coreCells.mp hx
      have hslot' : k = K i := (periodicSlot_block hP o j k).symm.trans
        (congrArg (periodicSlot hP o) heq)
      rwa [← hslot']

/-- The expectation at an output rank equals the group bias times the
normalized contrast moment when its mask pattern is selected. -/
theorem selected_periodic_contrast_mean {e : ℕ → ℕ} (he : StrictMono e)
    {P b : ℕ} [Nonempty (Fin b)] (hP : 0 < P) (o : ℕ) (u : List Bool)
    (hlen : u.length ≤ P) (hhead : u.head? = some true) (hlast : u.getLast? = some true)
    (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hb : ∀ a, |d a| ≤ 1)
    (v : ℕ → ℝ) (hv : ∀ m, |v m| ≤ 1) (t : ℕ) (ht : o ≤ e t) :
    let S := activeSlots P u
    let hS : S.Nonempty := ⟨_, activeSlots_zero hP hhead⟩
    let p (m : ℕ) := (activeGroupPMF S hS d hd hb (v m) (hv m)).toMeasure
    let g := periodicLabel P o (e t)
    (∫ z, (∏ i : Fin S.card, d (periodicTape hP o z (e (t + i.val)))) ∂Measure.infinitePi p) =
      ((∑ a, (d a)^2) / (b : ℝ))^S.card *
        (if e t = g * P + o ∧ rangeMaskMatches e (g * P + o) u then v g else 0) := by
  classical
  dsimp only
  let S := activeSlots P u
  let r := S.card
  have hr : 0 < r := Finset.card_pos.mpr ⟨_, activeSlots_zero hP hhead⟩
  let L (i : Fin r) := periodicLabel P o (e (t + i.val))
  let K (i : Fin r) := periodicSlot hP o (e (t + i.val))
  let g := periodicLabel P o (e t)
  have hrec (i : Fin r) : L i * P + o + (K i).val = e (t + i.val) :=
    periodicLabel_slot_reconstruct hP o _ (ht.trans (he.monotone (Nat.le_add_right _ _)))
  have hInjective : Function.Injective (fun i => (L i, K i)) := by
    intro i i' h
    apply Fin.ext
    have hL : L i = L i' := congrArg Prod.fst h
    have hK : K i = K i' := congrArg Prod.snd h
    have heq := (hrec i).symm.trans (by rw [hL, hK, hrec i'])
    have hin := he.injective heq
    omega
  unfold periodicTape
  have H := activeQuery_contrast S ⟨_, activeSlots_zero hP hhead⟩ d hd hb v hv L K
    hInjective (by simp [r])
  simp only [Fintype.card_fin] at H
  rw [H]
  congr 1
  have hgroup (j : ℕ) : S = queriedSlots L K j ↔
      e t = j * P + o ∧ rangeMaskMatches e (j * P + o) u :=
    (slots_eq_active_iff he hP o u t j ht).trans
      (rankCells_eq_coreCells_iff he hP hlen hhead hlast _ _)
  have hmem : g ∈ Finset.univ.image L :=
    Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, by simp [g, L]⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hnone (j : ℕ) (hj : j ∈ (Finset.univ.image L).erase g) :
      (if S = queriedSlots L K j then v j else 0) = 0 := by
    apply ite_eq_right
    intro H'
    have heq := (hgroup j).mp H' |>.1
    have hlabel := congrArg (periodicLabel P o) heq
    have hb' := periodicLabel_block hP o j (⟨0, hP⟩ : Fin P)
    change periodicLabel P o (j * P + o + 0) = j at hb'
    rw [add_zero] at hb'
    rw [hb'] at hlabel
    exact (Finset.mem_erase.mp hj).1 hlabel.symm
  rw [Finset.sum_eq_zero hnone, add_zero]
  exact if_congr (hgroup g) rfl rfl

/-- A mask match with true head starts at a selected position. -/
theorem match_start_in_range {e : ℕ → ℕ} {u : List Bool} {o : ℕ}
    (hhead : u.head? = some true) (h : rangeMaskMatches e o u) : o ∈ Set.range e := by
  cases u with
  | nil => simp at hhead
  | cons b u =>
      have hb : b = true := by simpa using hhead
      exact (rangeIndicator_eq_true_iff _ _).mp (hb ▸ h.1)

/-- Sum the biased physical starts over the corresponding selected rank
prefix after the grid's origin. -/
theorem selected_grid_bias_sum {e : ℕ → ℕ} (he : StrictMono e)
    {P : ℕ} (hP : 0 < P) (o : ℕ) (u : List Bool) (hhead : u.head? = some true)
    (v : ℕ → ℝ) (M : ℕ) :
    let C := rangeOneCount e
    let n₀ := C o
    let cut := C (M * P + o) - n₀
    (∑ t ∈ Finset.range cut,
      let n := e (n₀ + t)
      let j := periodicLabel P o n
      if n = j * P + o ∧ rangeMaskMatches e (j * P + o) u then v j else 0) =
    ∑ j ∈ Finset.range M, if rangeMaskMatches e (j * P + o) u then v j else 0 := by
  classical
  dsimp only
  let C := rangeOneCount e
  let n₀ := C o
  let y (t : ℕ) := e (n₀ + t)
  let g (t : ℕ) := periodicLabel P o (y t)
  let cut := C (M * P + o) - n₀
  let J := (Finset.range M).filter (fun j => rangeMaskMatches e (j * P + o) u)
  let T := (Finset.range cut).filter
    (fun t => y t = g t * P + o ∧ rangeMaskMatches e (g t * P + o) u)
  have hbot (k : ℕ) : o ≤ e k ↔ n₀ ≤ k := by
    simpa only [not_lt] using not_congr ((selectedRange_arbitrary_cutoff he o).2.1 k)
  have htop (k : ℕ) : e k < M * P + o ↔ k < C (M * P + o) :=
    (selectedRange_arbitrary_cutoff he _).2.1 k
  have hCmono : n₀ ≤ C (M * P + o) := by
    by_contra! H
    have B := (hbot (C (M * P + o))).not.mpr (by omega)
    have A := (htop (C (M * P + o))).not.mpr (by omega)
    omega
  have hlabel (j : ℕ) : periodicLabel P o (j * P + o) = j := by
    simpa using periodicLabel_block hP o j (⟨0, hP⟩ : Fin P)
  have hnext (j : ℕ) (h : j ∈ J) : e (C (j * P + o)) = j * P + o := by
    obtain ⟨k, hk⟩ := match_start_in_range hhead (Finset.mem_filter.mp h).2
    change e k = j * P + o at hk
    rw [← hk]
    change e (rangeOneCount e (e k)) = e k
    rw [rangeIndicator_count_below he]
  change (∑ t ∈ Finset.range cut,
      if y t = g t * P + o ∧ rangeMaskMatches e (g t * P + o) u then v (g t) else 0) =
      ∑ j ∈ Finset.range M, if rangeMaskMatches e (j * P + o) u then v j else 0
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ t ∈ T, v (g t)) = ∑ j ∈ J, v j
  apply Finset.sum_bij (fun t _ => g t)
  · intro t ht
    obtain ⟨hi, hstart, hpat⟩ := Finset.mem_filter.mp ht
    have hsmall : y t < M * P + o := (htop _).mpr (by
      have := Finset.mem_range.mp hi
      change t < C (M * P + o) - n₀ at this
      omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpat⟩
    by_contra! h
    have hmul := Nat.mul_le_mul_right P h
    omega
  · intro t ht t' ht' H
    have h₁ := (Finset.mem_filter.mp ht).2.1
    have h₂ := (Finset.mem_filter.mp ht').2.1
    have hy : y t = y t' := by rw [h₁, h₂, H]
    have hi := he.injective hy
    omega
  · intro j hj
    let k := C (j * P + o)
    have hk : e k = j * P + o := hnext j hj
    have hlo : n₀ ≤ k := (hbot k).mp (by omega)
    have hhi : k < C (M * P + o) := (htop k).mp (by
      rw [hk]
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hj' hP) _)
    let t := k - n₀
    have hy : y t = j * P + o := by
      change e (n₀ + (k - n₀)) = _
      rw [show n₀ + (k - n₀) = k by omega, hk]
    have hg : g t = j := by dsimp only [g]; rw [hy, hlabel]
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, hg⟩
    · change k - n₀ < C (M * P + o) - n₀
      omega
    · rw [hy, hg]
      exact ⟨rfl, (Finset.mem_filter.mp hj).2⟩
  · intro t _
    rfl

end

end Agafonov.Algthermo.Order
