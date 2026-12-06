module
public import Agafonov.Algthermo.Heads.PairingDataRoots
public import Agafonov.Algthermo.Heads.PairingRankGeometry
public import Agafonov.Algthermo.Heads.PairingWindowContacts
@[expose] public section

/-!
# Physical data classes of the pairing tape

The finite-window proof of the adaptive three-head separation
(§§6.2–3) conditions on the flags. A duplicated data root is
exactly a paired source and copy, so every repeated leader root
can be counted at its later endpoint.
-/

namespace Agafonov.Algthermo.Heads

open scoped Classical

/-- Flag cells have no data root, while the source and copy cells
are addressed in the same data-root namespace. -/
noncomputable def pairingCellAddress (A B : ℕ → Fin 2) (n : ℕ) : Option (Sum ℕ ℕ) :=
  if n%4 = 2 then some (Sum.inl (n/4)) else
    if n%4 = 3 then some (pairingDataAddress A B (n/4)) else none

/-- The copy's fixed flag mask, and zero on the other physical cells. -/
noncomputable def pairingCellMask (A B : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if n%4 = 3 then pairingDataMask A B (n/4) else 0

/-- The data cells are precisely the last two columns of each row. -/
theorem pairingCellAddress_isSome (A B : ℕ → Fin 2) (n : ℕ) :
    (pairingCellAddress A B n).isSome = true ↔ 2 ≤ n%4 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 4)
  generalize h : n%4 = j at hlt ⊢
  interval_cases j <;> simp [pairingCellAddress,h]

/-- Conditional on the flags, a data cell reads its root plus a
fixed additive bit. -/
theorem pairingTape_data_cell (A B U V : ℕ → Fin 2) {n : ℕ} {r : Sum ℕ ℕ}
    (h : pairingCellAddress A B n = some r) :
    pairingTape A B U V n = Sum.elim U V r+pairingCellMask A B n := by
  by_cases h₂ : n%4 = 2
  · have hr : Sum.inl (n/4) = r := by simpa [pairingCellAddress,h₂] using h
    have hn : 4*(n/4)+2=n := by omega
    have H := (congrArg (pairingTape A B U V) hn.symm).trans (pairingTape_roles A B U V (n/4)).2.2.1
    simpa only [← hr,Sum.elim_inl,pairingCellMask,ite_eq_right (by omega : n%4 ≠ 3),add_zero] using H
  · by_cases h₃ : n%4 = 3
    · have hr : pairingDataAddress A B (n/4) = r := by simpa [pairingCellAddress,h₂,h₃] using h
      have hn : n = 4*(n/4)+3 := by omega
      rw [← hr,pairingCellMask,ite_eq_left h₃]
      calc
        pairingTape A B U V n = pairingCopy A B U V (n/4) := by
          exact (congrArg (pairingTape A B U V) hn).trans (pairingTape_roles A B U V _).2.2.2
        _ = _ := pairingCopy_dataAddress A B U V (n/4)
    · simp [pairingCellAddress,h₂,h₃] at h

private theorem pairingCells_of_link {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    {i j : ℕ} (hlink : pairingLink A B i j) :
    ∃ r, pairingFirstCell h r = 4*i+2 ∧ pairingSecondCell h r = 4*j+3 := by
  obtain ⟨s,hs,hi,hj⟩ := hlink
  let d := (pairingRun A B (s+1)).2.2
  have hd : 0 < d := by
    dsimp [d]
    rw [pairingCount_succ,ite_eq_left hs]
    positivity
  let r := d-1
  have hr : (pairingRun A B (s+1)).2.2 = r+1 := by dsimp [r]; omega
  have he := pairingProductionRound_eq h hs hr
  exact ⟨r,by rw [pairingFirstCell,he,hi],by rw [pairingSecondCell,he,hj]⟩

/-- If two physical cells use the same data root, the earlier and later
cells are precisely the two endpoints of one pair. -/
theorem pairingCell_collision {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    {x y : ℕ} (hxy : x < y) {p : Sum ℕ ℕ}
    (hx : pairingCellAddress A B x = some p) (hy : pairingCellAddress A B y = some p) :
    ∃ r, pairingEarlierCell h r = x ∧ pairingLaterCell h r = y := by
  have hkind (n : ℕ) (hn : pairingCellAddress A B n = some p) :
      (n%4 = 2 ∧ Sum.inl (n/4) = p) ∨
      (n%4 = 3 ∧ pairingDataAddress A B (n/4) = p) := by
    by_cases h₂ : n%4 = 2
    · exact Or.inl ⟨h₂,by simpa [pairingCellAddress,h₂] using hn⟩
    · by_cases h₃ : n%4 = 3
      · exact Or.inr ⟨h₃,by simpa [pairingCellAddress,h₂,h₃] using hn⟩
      · simp [pairingCellAddress,h₂,h₃] at hn
  rcases hkind x hx with ⟨hx₂,hpₓ⟩ | ⟨hx₃,hpₓ⟩ <;>
    rcases hkind y hy with ⟨hy₂,hpᵧ⟩ | ⟨hy₃,hpᵧ⟩
  · have hval : x/4 = y/4 := Sum.inl.inj (hpₓ.trans hpᵧ.symm)
    omega
  · obtain ⟨r,hr₁,hr₂⟩ := pairingCells_of_link h
      ((pairingDataAddress_link A B (x/4) (y/4)).mp (hpᵧ.trans hpₓ.symm))
    have ha : pairingFirstCell h r = x := hr₁.trans (by omega)
    have hb : pairingSecondCell h r = y := hr₂.trans (by omega)
    exact ⟨r,by simp [pairingEarlierCell,ha,hb, min_eq_left hxy.le],
      by simp [pairingLaterCell,ha,hb,max_eq_right hxy.le]⟩
  · obtain ⟨r,hr₁,hr₂⟩ := pairingCells_of_link h
      ((pairingDataAddress_link A B (y/4) (x/4)).mp (hpₓ.trans hpᵧ.symm))
    have ha : pairingFirstCell h r = y := hr₁.trans (by omega)
    have hb : pairingSecondCell h r = x := hr₂.trans (by omega)
    exact ⟨r,by simp [pairingEarlierCell,ha,hb,min_eq_right hxy.le],
      by simp [pairingLaterCell,ha,hb,max_eq_left hxy.le]⟩
  · have hval : x/4 = y/4 := pairingDataAddress_injective A B (hpₓ.trans hpᵧ.symm)
    omega

/-- A leader data cell is skipped if its root appeared earlier in the
current block or in the old portion of a trailing head's window. -/
def pairingSkippedLeader {k : ℕ} (A B : ℕ → Fin 2) (start : ℕ → ℕ)
    (pos : Fin k → ℕ → ℕ) (w n : ℕ) : Prop :=
  ∃ p : Sum ℕ ℕ, pairingCellAddress A B n = some p ∧
    ∃ t < n, pairingCellAddress A B t = some p ∧
      (start n ≤ t ∨ ∃ i : Fin k, pos i (start n) ≤ t ∧
        t < pos i (start n)+w ∧ t < start n)

/-- Each skipped data cell can be charged to its unique later endpoint
in the contact count. -/
theorem pairingSkippedLeader_card {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    {k : ℕ} (start : ℕ → ℕ) (pos : Fin k → ℕ → ℕ) (w N : ℕ) :
    ((Finset.range N).filter (pairingSkippedLeader A B start pos w)).card ≤
      ((Finset.range N).filter (fun r => pairingLaterCell h r < N ∧
        pairingWindowContact (pairingEarlierCell h) (pairingLaterCell h) start pos w r)).card := by
  classical
  let S := (Finset.range N).filter (fun r => pairingLaterCell h r < N ∧
    pairingWindowContact (pairingEarlierCell h) (pairingLaterCell h) start pos w r)
  have he : (Finset.range N).filter (pairingSkippedLeader A B start pos w) ⊆
      S.image (pairingLaterCell h) := by
    intro n hn
    obtain ⟨hnN,p,hp,t,ht,hp',hcontact⟩ := Finset.mem_filter.mp hn
    obtain ⟨r,hr,hr'⟩ := pairingCell_collision h ht hp' hp
    have htN := Finset.mem_range.mp hnN
    have hrN : pairingLaterCell h r < N := by rwa [hr']
    apply Finset.mem_image.mpr
    refine ⟨r,?_,hr'⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (((pairingLaterCell_strictMono h).id_le r).trans_lt hrN),hrN,?_⟩
    simpa only [pairingWindowContact,hr,hr'] using hcontact
  exact (Finset.card_le_card he).trans Finset.card_image_le

end Agafonov.Algthermo.Heads
