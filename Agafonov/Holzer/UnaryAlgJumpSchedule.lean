import Agafonov.Holzer.UnaryAlgJumpGeometry

/-!
# Scheduling affine slot updates at a jump (Holzer, Theorem 17)

When the winner is physical, each other slot reads the old winner's position. The
winner's slot is written only after those updates, with the old anchor's new position.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim

variable {n : ℕ}

private theorem JumpGeometryPre.frame {B W M : ℕ} {a : JumpGeometry n}
    {s₀ s : RMState (Rn n) n} {J : Fin n → Prop}
    (h : JumpGeometryPre B W M a s₀) (hf : FrameT n W a.Z JumpSlotWrites J s₀ s) :
    JumpGeometryPre B W M a s := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have h2 := hf.reg 2 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)
  have h6 := hf.reg 6 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)
  have h39 := hf.reg 39 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)
  have h52 := hf.reg 52 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)
  have h53 := hf.reg 53 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)
  have h68 := hf.reg 68 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)
  have h70 := hf.reg 70 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)
  refine { h with
    width := h6.trans h.width
    old_offset := h2.trans h.old_offset
    magnitude := h68.trans h.magnitude
    new_offset := h70.trans h.new_offset
    drift := ?_
    divisor := ?_ }
  · intro j
    have hj := j.isLt
    rw [hf.reg (80 + 8 * j.val + 5) (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega),
      hf.reg (80 + 8 * j.val + 6) (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)]
    exact h.drift j
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h39]; exact h.divisor.positive
    · rw [h39, h53, h68]; exact h.divisor.product
    · rw [h39, h52]; exact h.divisor.inverse
    · rw [h39]; exact h.divisor.coprime

/-- The original geometry and register file used throughout a slot jump. -/
structure JumpScheduleInput (n : ℕ) where
  geometry : JumpGeometry n
  entry : RMState (Rn n) n

/-- The initial geometry and the old head and slot locations. -/
structure JumpSchedulePre (B W M : ℕ) (a : JumpScheduleInput n) : Prop where
  geometry : JumpGeometryPre B W M a.geometry a.entry
  switch_bound : n + 1 ≤ W
  heads : ∀ j : Fin (n + 1), a.entry.reg (rHd n j.val) = (a.geometry.old.f.symm j).val
  slots : ∀ j : Fin n, a.entry.slot j = a.geometry.old.xs j

/-- A physical destination's target position, using the old location of the represented head. -/
noncomputable def JumpScheduleInput.target (B W : ℕ) (a : JumpScheduleInput n) (loc : Fin (n + 1)) : ℕ :=
  jNew (B ^ W) a.geometry.tab a.geometry.old a.geometry.head (a.geometry.old.f.symm loc)

private theorem jumpAtHead (B : ℕ) (hB : 2 ≤ B) (loc : Fin (n + 1)) (l : JumpLayout)
    (j : Fin n) (source : Option (Fin n)) (hne : j ∉ source) :
    RT (S := n) B
      (fun W M (a : JumpScheduleInput n) s => s = a.entry ∧ Good n W a.geometry.Z s.reg ∧
        n + 1 ≤ W ∧ s.reg (rHd n loc.val) = (a.geometry.old.f.symm loc).val ∧
        JumpSlotPre B W M (a.geometry.old.f.symm loc) l j source
          (a.geometry.slotInput B W (a.geometry.old.f.symm loc) s))
      (fun W _ a s => FrameT n W a.geometry.Z JumpSlotWrites (fun i => i = j) a.entry s ∧
        s.slot j = a.target B W loc) := by
  have hloc := loc.isLt
  let P := fun W M (a : JumpScheduleInput n) (s : RMState (Rn n) n) =>
    s = a.entry ∧ Good n W a.geometry.Z s.reg ∧
      n + 1 ≤ W ∧ s.reg (rHd n loc.val) = (a.geometry.old.f.symm loc).val ∧
      JumpSlotPre B W M (a.geometry.old.f.symm loc) l j source
        (a.geometry.slotInput B W (a.geometry.old.f.symm loc) s)
  let Q := fun W (_ : ℕ) (a : JumpScheduleInput n) (s : RMState (Rn n) n) =>
    FrameT n W a.geometry.Z JumpSlotWrites (fun i => i = j) a.entry s ∧ s.slot j = a.target B W loc
  refine RT.mono (RT.switch0 (P := P) (Q := Q) (envR n) (rFl n) (rHd n loc.val) (n + 1)
    (fun _ _ _ _ _ h => h.2.2.1) (plain_arr (h := loc.val) (c := 1) (by omega) (by omega))
    (plain_fl n) (rg_ne (by omega) (by omega) (by omega)) (by change 5 ≤ 12; decide)
    (fun _ _ _ _ _ h => h.2.1.hc) (fun _ _ _ _ _ h => h.2.1.hf) ?_) ?_
    (fun _ _ _ _ _ h => h)
  · intro i hi
    obtain ⟨c, hc⟩ := jumpSlot B hB ⟨i, hi⟩ l j source hne
    refine ⟨c, ?_⟩
    rintro W M a s hs ⟨⟨hs₀, hg, _, hr, hj⟩, hreg⟩
    have he : (a.geometry.old.f.symm loc) = ⟨i, hi⟩ := Fin.ext (hr.symm.trans hreg)
    rw [he] at hj
    obtain ⟨u, ⟨hf, hval⟩, hex⟩ := hc W M (a.geometry.slotInput B W ⟨i, hi⟩ s) s hs ⟨rfl, hg, hj⟩
    refine ⟨u, ⟨?_, ?_⟩, hex⟩
    · show FrameT n W a.geometry.Z JumpSlotWrites (fun k => k = j) a.entry u
      rw [← hs₀]
      exact hf
    · show u.slot j = a.target B W loc
      unfold JumpScheduleInput.target
      rw [he]
      exact hval
  · intro W M a s hs hp
    refine ⟨hp, ?_⟩
    rw [hp.2.2.2.1]
    exact (a.geometry.old.f.symm loc).isLt

/-- Agreement with original positions at unread slots and with target positions at updated slots. -/
def JumpScheduleI (B : ℕ) (loc : Fin n → Fin (n + 1)) (seen : List (Fin n))
    (W M : ℕ) (a : JumpScheduleInput n) (s : RMState (Rn n) n) : Prop :=
  JumpSchedulePre B W M a ∧
  FrameT n W a.geometry.Z JumpSlotWrites (fun j => j ∈ seen) a.entry s ∧
  ∀ j ∈ seen, s.slot j = a.target B W (loc j)

private theorem JumpScheduleI.oldSlot {B W M : ℕ} {loc : Fin n → Fin (n + 1)} {seen : List (Fin n)}
    {a : JumpScheduleInput n} {s : RMState (Rn n) n} (h : JumpScheduleI B loc seen W M a s)
    {j : Fin n} (hj : j ∉ seen) : s.slot j = a.geometry.old.xs j :=
  (h.2.1.slot j hj).trans (h.1.slots j)

private theorem jumpListStep (B : ℕ) (hB : 2 ≤ B) (loc : Fin n → Fin (n + 1))
    (seen : List (Fin n)) (l : JumpLayout) (j : Fin n) (source : Option (Fin n)) (hne : j ∉ source)
    {P : ℕ → ℕ → JumpScheduleInput n → RMState (Rn n) n → Prop}
    (hp : ∀ W M a s, P W M a s → JumpScheduleI B loc seen W M a s)
    (hk : ∀ W M a s, P W M a s → JumpSlotPre B W M (a.geometry.old.f.symm (loc j)) l j source
      (a.geometry.slotInput B W (a.geometry.old.f.symm (loc j)) s)) :
    RT B P (JumpScheduleI B loc (seen ++ [j])) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨c, hc⟩ := jumpAtHead B hB (loc j) l j source hne
  refine ⟨c, ?_⟩
  intro W M a s hs h
  have hi := hp W M a s h
  have hj := (loc j).isLt
  have hh := (hi.2.1.reg (80 + 8 * (loc j).val + 1) (by omega)
    (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)).trans (hi.1.heads (loc j))
  obtain ⟨t, ⟨hf, hval⟩, hex⟩ := hc W M ⟨a.geometry, s⟩ s hs
    ⟨rfl, hi.2.1.good, hi.1.switch_bound, hh, hk W M a s h⟩
  refine ⟨t, ⟨hi.1, (hi.2.1.trans hf).mono (fun _ h => h.elim id id) ?_, ?_⟩, hex⟩
  · intro k hk
    rcases hk with hk | rfl
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ (by simp)
  · intro k hk
    by_cases he : k = j
    · subst k; exact hval
    · exact (hf.slot k he).trans (hi.2.2 k ((List.mem_append.mp hk).resolve_right (by simpa using he)))

private theorem jumpFresh {slots seen rest : List (Fin n)} {j : Fin n}
    (hn : slots.Nodup) (he : slots = seen ++ j :: rest) : j ∉ seen := by
  rw [he] at hn
  have hp : List.Pairwise (fun x y : Fin n => x ≠ y) (seen ++ j :: rest) := hn
  exact fun h => (List.pairwise_append.mp hp).2.2 j h j (by simp) rfl

/-- Update every physical slot when the winner is the virtual head. The directions are
fixed by the caller's register branches. -/
theorem jumpScheduleVirtual (B : ℕ) (hB : 2 ≤ B) (right side : Bool) :
    RT (S := n) B
      (fun W M (a : JumpScheduleInput n) s => s = a.entry ∧ Good n W a.geometry.Z s.reg ∧
        JumpSchedulePre B W M a ∧ a.geometry.old.f a.geometry.head = Fin.last n ∧
        a.geometry.side = right ∧ a.geometry.old.α = side)
      (fun W _ a s => FrameT n W a.geometry.Z JumpSlotWrites (fun _ => True) a.entry s ∧
        ∀ j : Fin n, s.slot j = a.target B W j.castSucc) := by
  let slots := List.finRange n
  let static := fun (_ : ℕ) (_ : ℕ) (a : JumpScheduleInput n) =>
    a.geometry.old.f a.geometry.head = Fin.last n ∧ a.geometry.side = right ∧ a.geometry.old.α = side
  let I := fun seen W M (a : JumpScheduleInput n) s => JumpScheduleI B Fin.castSucc seen W M a s ∧ static W M a
  have hn : slots.Nodup := List.nodup_finRange _
  have loop : RT (S := n) B (I []) (I slots) := by
    refine RT.forEach slots I ?_
    intro seen j rest he
    have hstatic := RT.guard' static
      (jumpListStep (n := n) B hB Fin.castSucc seen (.anchorWinner right side) j none (by simp)
        (P := I seen) (fun _ _ _ _ h => h.1) ?_)
    · exact RT.mono hstatic (fun _ _ _ _ _ h => ⟨h, h.2⟩) (fun _ _ _ _ _ h => h)
    · intro W M a s h
      have hg := h.1.1.geometry.frame h.1.2.1
      have horig := h.1.oldSlot (jumpFresh hn he)
      have hk := jumpSlotPre_virtual hg h.2.1 j horig
      rw [h.2.2.1, h.2.2.2] at hk
      exact hk
  refine RT.mono loop ?_ ?_
  · rintro W M a s hs ⟨rfl, hg, hp, hwin, hright, hside⟩
    exact ⟨⟨hp, FrameT.refl hg, fun _ hj => (List.not_mem_nil hj).elim⟩, hwin, hright, hside⟩
  · intro W M a s hs h
    exact ⟨h.1.2.1.mono (fun _ h => h) (fun _ _ => trivial), fun j => h.1.2.2 j (by simp [slots])⟩

/-- Update the physical winner's slot last, after every other update has read it. -/
theorem jumpSchedulePhysical (B : ℕ) (hB : 2 ≤ B) (right side : Bool) (winner : Fin n) :
    RT B
      (fun W M (a : JumpScheduleInput n) s => s = a.entry ∧ Good n W a.geometry.Z s.reg ∧
        JumpSchedulePre B W M a ∧ a.geometry.old.f a.geometry.head = winner.castSucc ∧
        a.geometry.side = right ∧ a.geometry.old.α = side)
      (fun W _ a s => FrameT n W a.geometry.Z JumpSlotWrites (fun _ => True) a.entry s ∧
        ∀ j : Fin n, s.slot j = a.target B W (if j = winner then Fin.last n else j.castSucc)) := by
  let slots := (List.finRange n).filter (fun j => j ≠ winner)
  let loc := fun j : Fin n => if j = winner then Fin.last n else j.castSucc
  let static := fun (_ : ℕ) (_ : ℕ) (a : JumpScheduleInput n) =>
    a.geometry.old.f a.geometry.head = winner.castSucc ∧ a.geometry.side = right ∧ a.geometry.old.α = side
  let I := fun seen W M (a : JumpScheduleInput n) s => JumpScheduleI B loc seen W M a s ∧ static W M a
  have hmem (j : Fin n) : j ∈ slots ↔ j ≠ winner := by simp [slots]
  have hn : slots.Nodup := (List.nodup_finRange _).filter _
  have loop : RT B (I []) (I slots) := by
    refine RT.forEach slots I ?_
    intro seen j rest he
    have hj : j ∈ slots := by rw [he]; exact List.mem_append_right _ (by simp)
    have hne := (hmem j).mp hj
    have hwin : winner ∉ seen := by
      intro hw
      have hw' : winner ∈ slots := by
        rw [he]
        exact List.mem_append_left (j :: rest) hw
      exact (hmem winner).mp hw' rfl
    have heLoc : loc j = j.castSucc := if_neg hne
    have hstep := RT.guard' static
      (jumpListStep (n := n) B hB loc seen (.slotWinner right) j (some winner)
        (by simpa using hne.symm) (P := I seen) (fun _ _ _ _ h => h.1) ?_)
    · exact RT.mono hstep (fun _ _ _ _ _ h => ⟨h, h.2⟩) (fun _ _ _ _ _ h => h)
    · intro W M a s h
      have hg := h.1.1.geometry.frame h.1.2.1
      have hp := jumpSlotPre_other hg h.2.1 j (h.1.oldSlot (jumpFresh hn he)) (h.1.oldSlot hwin)
      rw [heLoc, ← h.2.2.1]
      exact hp
  have last : RT B (I slots) (JumpScheduleI B loc (slots ++ [winner])) := by
    refine jumpListStep B hB loc slots (.oldAnchor right side) winner none (by simp)
      (fun _ _ _ _ h => h.1) ?_
    intro W M a s h
    have hg := h.1.1.geometry.frame h.1.2.1
    have hwin : winner ∉ slots := by rw [hmem]; simp
    have hp := jumpSlotPre_winner hg h.2.1 (h.1.oldSlot hwin)
    rw [show loc winner = Fin.last n from if_pos rfl, ← h.2.2.1, ← h.2.2.2]
    exact hp
  refine RT.mono (RT.seq loop last) ?_ ?_
  · rintro W M a s hs ⟨rfl, hg, hp, hwin, hright, hside⟩
    exact ⟨⟨hp, FrameT.refl hg, fun _ hj => (List.not_mem_nil hj).elim⟩, hwin, hright, hside⟩
  · intro W M a s hs h
    refine ⟨h.2.1.mono (fun _ h => h) (fun _ _ => trivial), fun j => h.2.2 j ?_⟩
    by_cases he : j = winner
    · exact List.mem_append_right _ (by simpa using he)
    · exact List.mem_append_left _ ((hmem j).mpr he)

#print axioms jumpScheduleVirtual
#print axioms jumpSchedulePhysical

end Agafonov.Holzer.Alg
