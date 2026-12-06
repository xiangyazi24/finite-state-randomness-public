module
public import Agafonov.Algthermo.Heads.BlindSlots
public import Agafonov.Algthermo.Heads.BlindTransport
@[expose] public section

/-!
# Neutral copying in the target corridor

In the restricted blind separator (§2.2), transport starts the target
with phase zero. Each modified target center has a fixed guard. The
virtual target determines every guard and source address, and the
modified target has exactly the same toggle trajectory and source
qualification list.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- From an idle phase, the next toggle trajectory depends on the
relative continuation word and the initial physical address. -/
theorem toggleRun_shift_phase_zero (x : ℕ → Fin 2) (start p : ℕ)
    (hstart : toggleRun x start = (false,p)) (n : ℕ) :
    let r := toggleRun (fun i => x (start+i)) n
    toggleRun x (start+n) = (r.1,p+r.2) := by
  induction n with
  | zero => simpa only [Nat.add_zero,toggleRun] using hstart
  | succ n ih =>
    simp only [toggleRun]
    change toggleRun x (start.add n) = _ at ih
    rw [ih]
    have he : start.add n = start+n := rfl
    rw [he]
    by_cases h : x (start+n) = 1 <;> simp [h,Nat.add_assoc]

/-- Overwriting guarded target centers leaves the toggle path, every
guard, and the four-flank qualifications of earlier source cells fixed. -/
theorem blindTarget_overwrite_neutral (x y : ℕ → Fin 2) (start m : ℕ)
    (hold : ∀ i<m, blindSlotGuard x start i → blindSlotSource x start i+2 < start)
    (hchange : ∀ n, (¬ ∃ i<m, blindSlotGuard x start i ∧ n = start+16*i+7) → x n = y n) :
    (∀ n, toggleRun x n = toggleRun y n) ∧
    (∀ i, blindSlotGuard x start i ↔ blindSlotGuard y start i) ∧
    ∀ i<m, blindSlotRetained x start i ↔ blindSlotRetained y start i := by
  let F := ((Finset.range m).filter (blindSlotGuard x start)).image (fun i => start+16*i+7)
  have hF n : n ∈ F ↔ ∃ i<m, blindSlotGuard x start i ∧ n = start+16*i+7 := by
    simp only [F,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨i,⟨hi,hg⟩,rfl⟩
      exact ⟨i,hi,hg,rfl⟩
    · rintro ⟨i,hi,hg,rfl⟩
      exact ⟨i,⟨hi,hg⟩,rfl⟩
  have hrun : ∀ n, toggleRun x n = toggleRun y n := by
    apply toggle_neutral_centers F x y
    · intro c hc
      obtain ⟨i,_,h,rfl⟩ := (hF c).mp hc
      have h₀ := h.1 5 le_rfl
      have h₁ := h.2
      refine ⟨by omega,?_,?_⟩
      · simpa only [show start+16*i+7-2 = start+16*i+5 by omega] using h₀
      · simpa only [show start+16*i+7-1 = start+16*i+6 by omega] using h₁
    · intro c hc d hd hcd
      obtain ⟨i,_,_,rfl⟩ := (hF c).mp hc
      obtain ⟨j,_,_,rfl⟩ := (hF d).mp hd
      omega
    · exact fun n hn => hchange n (fun h => hn ((hF n).mpr h))
  have hguard (i : ℕ) : blindSlotGuard x start i ↔ blindSlotGuard y start i := by
    have H (j : ℕ) (hj : j ≤ 6) : x (start+16*i+j) = y (start+16*i+j) := by
      apply hchange
      rintro ⟨l,_,_,he⟩
      omega
    unfold blindSlotGuard
    constructor
    · intro hx
      exact ⟨fun j hj => (H j (hj.trans (by decide))).symm.trans (hx.1 j hj),
        (H 6 le_rfl).symm.trans hx.2⟩
    · intro hy
      exact ⟨fun j hj => (H j (hj.trans (by decide))).trans (hy.1 j hj),
        (H 6 le_rfl).trans hy.2⟩
  refine ⟨hrun,hguard,?_⟩
  intro i hi
  have hsource : blindSlotSource x start i = blindSlotSource y start i := congrArg Prod.snd (hrun _)
  unfold blindSlotRetained
  rw [← hsource,← hguard i]
  apply and_congr_right
  intro hg
  let s := blindSlotSource x start i
  have H (n : ℕ) (hn : n ≤ s+2) : x n = y n := by
    have hbefore := hold i hi hg
    apply hchange
    rintro ⟨l,_,_,hl⟩
    omega
  change (2 ≤ s ∧ x (s-2) = 0 ∧ x (s-1) = 1 ∧ x (s+1) = 1 ∧ x (s+2) = 0) ↔
    (2 ≤ s ∧ y (s-2) = 0 ∧ y (s-1) = 1 ∧ y (s+1) = 1 ∧ y (s+2) = 0)
  rw [H (s-2) (by omega),H (s-1) (by omega),H (s+1) (by omega),H (s+2) (by omega)]

end Agafonov.Algthermo.Heads
