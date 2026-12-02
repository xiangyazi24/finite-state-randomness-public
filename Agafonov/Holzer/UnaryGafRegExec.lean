import Agafonov.Holzer.UnaryGafReg
import Agafonov.Holzer.UnaryGafExec

/-!
# Affine passes with register coefficients: slot-level specifications (Theorem 17)

`gPass2R_exec` (two slots) and `gPass1R_exec` (one slot) specify the passes built from
`gCoreR`; the coefficients and the offset sit in registers `L 7 .. L 11` and are unchanged.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace Agafonov.Holzer

open Finset Aff Classical

variable {R S B W M : ℕ}

local notation "upd" => Function.update

theorem gCoreR2 (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i)) (hD : 6 ≤ E.D)
    (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (hB : 0 < B) (hp : p1 + p2 ≤ K) (hm : m1 + m2 ≤ K)
    (hcap : p1 * B + p2 * B + K * B + m1 * B + m2 * B + 2 * B + 2 * K ≤ W) :
    Core2 B W M (asgCmd E (gCoreR L B wr) : RMCmd R S) (L 0) (L 1) (L 2) (L 3)
      (L 4) (L 5) {L 3, L 4, L 5, L 6} (gδ B K p1 m1 p2 m2 wr) (gInvR E L K p1 m1 p2 m2 W) := by
  intro ρ a b hI ha hb
  obtain ⟨hcl, hc, hW, i7, i8, i9, i10, i11⟩ := hI
  set ρ' := upd (upd (upd ρ (L 0) (ρ (L 0) - 1)) (L 1) a) (L 2) b with hρ'
  have h1 : ρ' (L 1) = a := by simp [hρ', Function.update_apply, L.injective.eq_iff]
  have h2 : ρ' (L 2) = b := by simp [hρ']
  have h5 : ρ' (L 5) = ρ (L 5) := by simp [hρ', Function.update_apply, L.injective.eq_iff]
  have h7 : ρ' (L 7) = p1 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i7]
  have h8 : ρ' (L 8) = m1 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i8]
  have h9 : ρ' (L 9) = p2 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i9]
  have h10 : ρ' (L 10) = m2 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i10]
  have h11 : ρ' (L 11) = K := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i11]
  have hcl' : Ex.Clean E 0 ρ' := by
    refine clean_of_frameR hpl hcl ?_
    intro r hr
    simp [hρ', Function.update_apply, hr 0, hr 1, hr 2]
  obtain ⟨hrun, e5, e3, e4, ef, hinv⟩ := gStepR (M := M) (S := S) E L hpl hD B K p1 m1 p2 m2 wr
    hB hp hm hcap ρ' hcl' (by rw [h1]; exact ha) (by rw [h2]; exact hb) (by rw [h5]; exact hc)
    h7 h8 h9 h10 h11
  simp only [h1, h2, h5] at e5 e3 e4
  refine ⟨_, hrun, ?_, ?_, ?_, ?_, hinv⟩
  · simp only [gδ]; exact e5
  · simp only [gδ]; exact e3
  · simp only [gδ]; exact e4
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ef r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

theorem gCoreR1 (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i)) (hD : 6 ≤ E.D)
    (B K p1 m1 : ℕ) (wr : Bool) (hB : 0 < B) (hp : p1 ≤ K) (hm : m1 ≤ K)
    (hcap : p1 * B + 0 * B + K * B + m1 * B + 0 * B + 2 * B + 2 * K ≤ W) :
    Core1 B W M (asgCmd E (gCoreR L B wr) : RMCmd R S) (L 0) (L 1) (L 3)
      (L 5) {L 3, L 4, L 5, L 6} (gδ1 B K p1 m1 wr)
      (fun ρ => gInvR E L K p1 m1 0 0 W ρ ∧ ρ (L 2) = 0) := by
  intro ρ a hI ha
  obtain ⟨⟨hcl, hc, hW, i7, i8, i9, i10, i11⟩, h20⟩ := hI
  set ρ' := upd (upd ρ (L 0) (ρ (L 0) - 1)) (L 1) a with hρ'
  have h1 : ρ' (L 1) = a := by simp [hρ']
  have h2 : ρ' (L 2) = 0 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, h20]
  have h5 : ρ' (L 5) = ρ (L 5) := by simp [hρ', Function.update_apply, L.injective.eq_iff]
  have h7 : ρ' (L 7) = p1 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i7]
  have h8 : ρ' (L 8) = m1 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i8]
  have h9 : ρ' (L 9) = 0 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i9]
  have h10 : ρ' (L 10) = 0 := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i10]
  have h11 : ρ' (L 11) = K := by
    simp [hρ', Function.update_apply, L.injective.eq_iff, i11]
  have hcl' : Ex.Clean E 0 ρ' := by
    refine clean_of_frameR hpl hcl ?_
    intro r hr
    simp [hρ', Function.update_apply, hr 0, hr 1]
  obtain ⟨hrun, e5, e3, e4, ef, hinv⟩ := gStepR (M := M) (S := S) E L hpl hD B K p1 m1 0 0 wr hB
    (by omega) (by omega) hcap ρ' hcl' (by rw [h1]; exact ha) (by rw [h2]; exact hB)
    (by rw [h5]; exact hc) h7 h8 h9 h10 h11
  simp only [h1, h2, h5] at e5 e3 e4
  have hy4 : asgRun (gCoreR L B wr) ρ' (L 4) = 0 := by rw [e4]
  have hy2 : asgRun (gCoreR L B wr) ρ' (L 2) = 0 := by
    obtain ⟨_, _, _, e2, _⟩ := gCoreR_eval L B K p1 m1 0 0 wr ρ' h7 h8 h9 h10 h11
    rw [e2, h2]
  have heq : upd (upd (asgRun (gCoreR L B wr) ρ') (L 3) 0) (L 4) 0 =
      upd (asgRun (gCoreR L B wr) ρ') (L 3) 0 := by
    funext r
    by_cases hr : r = L 4
    · subst hr; simp [hy4, L.injective.eq_iff]
    · simp [Function.update_apply, hr]
  rw [heq] at hinv
  refine ⟨_, hrun, ?_, ?_, ?_, ⟨hinv, ?_⟩⟩
  · simp only [gδ1]; exact e5
  · simp only [gδ1]; exact e3
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ef r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  · simp [Function.update_apply, L.injective.eq_iff, hy2]

/-- Two-slot general affine pass, coefficients in registers. -/
theorem gPass2R_exec (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B K p1 m1 p2 m2 : ℕ) (wr : Bool) (hB : 2 ≤ B) (hp : p1 + p2 ≤ K)
    (hm : m1 + m2 ≤ K)
    (hcap : p1 * B + p2 * B + K * B + m1 * B + m2 * B + 2 * B + 2 * K ≤ W)
    {w x1 x2 : ℕ} (j1 j2 : Fin S) (hj : j1 ≠ j2) (hw : 0 < w) (hM : M = B ^ (w - 1))
    (hx1 : x1 < B ^ w) (hx2 : x2 < B ^ w) (ρ0 : Fin R → ℕ)
    (hI : gInvR E L K p1 m1 p2 m2 W ρ0)
    (hcnt : ρ0 (L 0) = w) (slot : Fin S → ℕ) (hs1 : slot j1 = x1) (hs2 : slot j2 = x2) :
    ∃ ρf : Fin R → ℕ, gInvR E L K p1 m1 p2 m2 W ρf ∧
      ρf (L 5) = gC B K p1 m1 p2 m2 (ρ0 (L 5)) x1 x2 w ∧
      ρf (L 0) = 0 ∧
      (∀ r, r ∉ ({L 3, L 4, L 5, L 6} : Finset (Fin R)) → r ≠ L 0 → r ≠ L 1 → r ≠ L 2 →
        ρf r = ρ0 r) ∧
      RMExec B W M (pass2 j1 j2 (L 0) (L 1) (L 2) (L 3) (L 4)
          (asgCmd E (gCoreR L B wr) : RMCmd R S)) ⟨ρ0, slot⟩
        ⟨ρf, upd (upd slot j1 (if wr then ∑ l ∈ range w, gD B K p1 m1 p2 m2 (ρ0 (L 5)) x1 x2 l *
            B ^ l else x1)) j2 x2⟩ := by
  have hB0 : 0 < B := by omega
  have hne : ∀ i j : Fin 12, i ≠ j → L i ≠ L j := fun i j h => L.injective.ne h
  have hO1 : ∀ l, trO1 (gδ B K p1 m1 p2 m2 wr) B x1 x2 (ρ0 (L 5)) l =
      if wr then gD B K p1 m1 p2 m2 (ρ0 (L 5)) x1 x2 l else dg B x1 l := by
    intro l; cases wr <;> simp [trO1, gδ, trSt_g, gD]
  have hO2 : ∀ l, trO2 (gδ B K p1 m1 p2 m2 wr) B x1 x2 (ρ0 (L 5)) l = dg B x2 l := by
    intro l; simp [trO2, gδ]
  obtain ⟨ρf, hIf, hcf, hc0, hfr, hex⟩ := pass2_trans (B := B) (W := W) (M := M) j1 j2
    (gCoreR2 (M := M) (S := S) (W := W) E L hpl hD B K p1 m1 p2 m2 wr hB0 hp hm hcap)
    (fun s a b ha hb => by
      simp only [gδ]; split_ifs
      · exact Nat.mod_lt _ hB0
      · exact ha)
    (fun s a b ha hb => hb)
    (by simp) (by simp)
    (by simp [hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide),
      hne 0 6 (by decide)])
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 5 3 (by decide)) (hne 5 4 (by decide))
    hj (hne 3 4 (by decide)) hB hw hM hx1 hx2 (by omega) ρ0 hI hcnt slot hs1 hs2
  refine ⟨ρf, hIf, ?_, hc0, hfr, ?_⟩
  · rw [hcf, trSt_g]
  · have e1 : ∑ l ∈ range w, trO1 (gδ B K p1 m1 p2 m2 wr) B x1 x2 (ρ0 (L 5)) l * B ^ l =
        if wr then ∑ l ∈ range w, gD B K p1 m1 p2 m2 (ρ0 (L 5)) x1 x2 l * B ^ l else x1 := by
      cases wr
      · simp only [hO1, Bool.false_eq_true, if_false]
        rw [sum_dg, Nat.mod_eq_of_lt hx1]
      · simp only [hO1, if_true]
    have e2 : ∑ l ∈ range w, trO2 (gδ B K p1 m1 p2 m2 wr) B x1 x2 (ρ0 (L 5)) l * B ^ l = x2 := by
      simp only [hO2]; rw [sum_dg, Nat.mod_eq_of_lt hx2]
    rw [e1, e2] at hex
    exact hex

/-- One-slot general affine pass, coefficients in registers. -/
theorem gPass1R_exec (E : Env R) (L : Fin 12 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B K p1 m1 : ℕ) (wr : Bool) (hB : 2 ≤ B) (hp : p1 ≤ K) (hm : m1 ≤ K)
    (hcap : p1 * B + 0 * B + K * B + m1 * B + 0 * B + 2 * B + 2 * K ≤ W)
    {w x : ℕ} (j : Fin S) (hw : 0 < w) (hM : M = B ^ (w - 1)) (hx : x < B ^ w)
    (ρ0 : Fin R → ℕ) (hI : gInvR E L K p1 m1 0 0 W ρ0 ∧ ρ0 (L 2) = 0)
    (hcnt : ρ0 (L 0) = w) (slot : Fin S → ℕ) (hs : slot j = x) :
    ∃ ρf : Fin R → ℕ, (gInvR E L K p1 m1 0 0 W ρf ∧ ρf (L 2) = 0) ∧
      ρf (L 5) = gC B K p1 m1 0 0 (ρ0 (L 5)) x 0 w ∧ ρf (L 0) = 0 ∧
      (∀ r, r ∉ ({L 3, L 4, L 5, L 6} : Finset (Fin R)) → r ≠ L 0 → r ≠ L 1 →
        ρf r = ρ0 r) ∧
      RMExec B W M (pass1 j (L 0) (L 1) (L 3)
          (asgCmd E (gCoreR L B wr) : RMCmd R S)) ⟨ρ0, slot⟩
        ⟨ρf, upd slot j (if wr then ∑ l ∈ range w, gD B K p1 m1 0 0 (ρ0 (L 5)) x 0 l *
            B ^ l else x)⟩ := by
  have hB0 : 0 < B := by omega
  have hne : ∀ i j : Fin 12, i ≠ j → L i ≠ L j := fun i j h => L.injective.ne h
  have hO : ∀ l, trO (gδ1 B K p1 m1 wr) B x (ρ0 (L 5)) l =
      if wr then gD B K p1 m1 0 0 (ρ0 (L 5)) x 0 l else dg B x l := by
    intro l; cases wr <;> simp [trO, gδ1, trSt1_g, gD, dg_zero]
  obtain ⟨ρf, hIf, hcf, hc0, hfr, hex⟩ := pass1_trans (B := B) (W := W) (M := M) j
    (gCoreR1 (M := M) (S := S) (W := W) E L hpl hD B K p1 m1 wr hB0 hp hm hcap)
    (fun s a ha => by
      simp only [gδ1]; split_ifs
      · exact Nat.mod_lt _ hB0
      · exact ha)
    (by simp) (by simp [hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide),
      hne 0 6 (by decide)])
    (hne 0 1 (by decide)) (hne 5 3 (by decide)) hB hw hM hx (by omega) ρ0 hI hcnt slot hs
  refine ⟨ρf, hIf, ?_, hc0, hfr, ?_⟩
  · rw [hcf, trSt1_g]
  · have e1 : ∑ l ∈ range w, trO (gδ1 B K p1 m1 wr) B x (ρ0 (L 5)) l * B ^ l =
        if wr then ∑ l ∈ range w, gD B K p1 m1 0 0 (ρ0 (L 5)) x 0 l * B ^ l else x := by
      cases wr
      · simp only [hO, Bool.false_eq_true, if_false]
        rw [sum_dg, Nat.mod_eq_of_lt hx]
      · simp only [hO, if_true]
    rw [e1] at hex
    exact hex

end Agafonov.Holzer
