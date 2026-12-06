module
public import Agafonov.Algthermo.Heads.ToggleNeutrality
@[expose] public section

/-!
# Guarded slots and independent source-center coordinates

The physical stage of the restricted blind separator (§2.2)
uses sixteen-cell target slots. Their seven-bit guard spaces
the corresponding source centers. The source retention rule
checks four flank bits, so arbitrary flips at retained centers
preserve the toggle trajectory and the entire retained list.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The seven-bit prefix of a physical slot is the guard `0000001`. -/
def blindSlotGuard (x : ℕ → Fin 2) (start i : ℕ) : Prop :=
  (∀ j ≤ 5, x (start+16*i+j) = 0) ∧ x (start+16*i+6) = 1

/-- Source address read by the toggle at the potential target center. -/
def blindSlotSource (x : ℕ → Fin 2) (start i : ℕ) : ℕ :=
  (toggleRun x (start+16*i+7)).2

/-- A source address is retained only when both flanks match. The
source-center bit is absent from this test. -/
def blindSlotRetained (x : ℕ → Fin 2) (start i : ℕ) : Prop :=
  blindSlotGuard x start i ∧
    let s := blindSlotSource x start i
    2 ≤ s ∧ x (s-2) = 0 ∧ x (s-1) = 1 ∧ x (s+1) = 1 ∧ x (s+2) = 0

private theorem slot_toggle_position_mono (x : ℕ → Fin 2) : Monotone (fun n => (toggleRun x n).2) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [toggleRun]
  by_cases h : x n = 1 <;> simp [h]

/-- Two ordered guarded slots have source centers at least five cells apart. -/
theorem blindSlotSource_separated (x : ℕ → Fin 2) (start i j : ℕ) (hij : i < j)
    (hj : blindSlotGuard x start j) :
    blindSlotSource x start i+5 ≤ blindSlotSource x start j := by
  have htime : start+16*i+7 ≤ start+16*j := by omega
  have ha := slot_toggle_position_mono x htime
  have hb := toggle_guard_address_separation x (start+16*j) hj.1 hj.2
  exact (Nat.add_le_add_right ha 5).trans hb

/-- Flips on separated centers preceded by `01` preserve the toggle run. -/
theorem toggle_neutral_centers (F : Finset ℕ) (x y : ℕ → Fin 2)
    (hx : ∀ c ∈ F, 2 ≤ c ∧ x (c-2) = 0 ∧ x (c-1) = 1)
    (hspace : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → c+5 ≤ d ∨ d+5 ≤ c)
    (hxy : ∀ n ∉ F, x n = y n) :
    ∀ n, toggleRun x n = toggleRun y n := by
  induction F using Finset.induction_on generalizing x y with
  | empty => exact fun n => congrArg (fun f => toggleRun f n) (funext (fun i => hxy i (by simp)))
  | @insert c F hc ih =>
    let z (n : ℕ) := if n = c then y n else x n
    obtain ⟨hc₂,hc₀,hc₁⟩ := hx c (Finset.mem_insert_self _ _)
    have hcpos : c-2+2 = c := by omega
    have hcone : c-2+1 = c-1 := by omega
    have hfirst := toggle_center_flip_invariant x z (c-2) hc₀
      (by rwa [hcone]) (by
        intro i hi
        simp [z, show i ≠ c by omega])
    have hguard (d : ℕ) (hd : d ∈ F) : 2 ≤ d ∧ z (d-2) = 0 ∧ z (d-1) = 1 := by
      obtain ⟨hd₂,hd₀,hd₁⟩ := hx d (Finset.mem_insert_of_mem hd)
      have hne : c ≠ d := fun h => hc (h.symm ▸ hd)
      have hdist := hspace c (Finset.mem_insert_self _ _) d (Finset.mem_insert_of_mem hd) hne
      have hn₂ : d-2 ≠ c := by omega
      have hn₁ : d-1 ≠ c := by omega
      exact ⟨hd₂,by simpa [z,hn₂] using hd₀,by simpa [z,hn₁] using hd₁⟩
    have htail := ih z y hguard
      (fun a ha b hb h => hspace a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) h)
      (fun i hi => by
        by_cases he : i = c
        · simp [z,he]
        · simpa [z,he] using hxy i (by simp [he,hi]))
    exact fun n => (hfirst n).trans (htail n)

private noncomputable def slotCenters (x : ℕ → Fin 2) (start m : ℕ) : Finset ℕ :=
  ((Finset.range m).filter (blindSlotRetained x start)).image (blindSlotSource x start)

/-- Changing any retained source signs in the source corridor leaves
all physical toggle states and all retained slots unchanged. -/
theorem blindSlotRetained_center_fiber (x y : ℕ → Fin 2) (start m : ℕ)
    (hbefore : ∀ i < m, blindSlotGuard x start i → blindSlotSource x start i < start)
    (hxy : ∀ n, (¬ ∃ i < m, blindSlotRetained x start i ∧ n = blindSlotSource x start i) → x n = y n) :
    (∀ n, toggleRun x n = toggleRun y n) ∧
      ∀ i < m, blindSlotRetained x start i ↔ blindSlotRetained y start i := by
  let F := slotCenters x start m
  have hF (n : ℕ) : n ∈ F ↔ ∃ i < m, blindSlotRetained x start i ∧ n = blindSlotSource x start i := by
    simp only [F,slotCenters,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨i,⟨hi,hr⟩,he⟩
      exact ⟨i,hi,hr,he.symm⟩
    · rintro ⟨i,hi,hr,he⟩
      exact ⟨i,⟨hi,hr⟩,he.symm⟩
  have hspace (i j : ℕ) (hi : blindSlotGuard x start i) (hj : blindSlotGuard x start j)
      (hne : i ≠ j) :
      blindSlotSource x start i+5 ≤ blindSlotSource x start j ∨
        blindSlotSource x start j+5 ≤ blindSlotSource x start i := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (blindSlotSource_separated x start i j h hj)
    · exact Or.inr (blindSlotSource_separated x start j i h hi)
  have hsame : ∀ n, toggleRun x n = toggleRun y n := by
    apply toggle_neutral_centers F x y
    · intro c hc
      obtain ⟨i,_,⟨_,hr⟩,rfl⟩ := (hF c).mp hc
      exact ⟨hr.1,hr.2.1,hr.2.2.1⟩
    · intro c hc d hd hcd
      obtain ⟨i,_,hi,rfl⟩ := (hF c).mp hc
      obtain ⟨j,_,hj,rfl⟩ := (hF d).mp hd
      exact hspace i j hi.1 hj.1 (fun h => hcd (congrArg _ h))
    · exact fun n hn => hxy n (fun h => hn ((hF n).mpr h))
  have ht (i : ℕ) : blindSlotSource x start i = blindSlotSource y start i :=
    congrArg Prod.snd (hsame _)
  have htail (n : ℕ) (hn : start ≤ n) : x n = y n := by
    apply hxy
    rintro ⟨i,hi,h,rfl⟩
    exact (hbefore i hi h.1).not_ge hn
  have hguard (i : ℕ) : blindSlotGuard x start i ↔ blindSlotGuard y start i := by
    unfold blindSlotGuard
    have he (j : ℕ) : x (start+16*i+j) = y (start+16*i+j) := htail _ (by omega)
    simp only [he]
  refine ⟨hsame,?_⟩
  intro i _
  unfold blindSlotRetained
  rw [← ht]
  let s := blindSlotSource x start i
  have hflank (hg : blindSlotGuard x start i) (n : ℕ)
      (hn : n ≠ s) (h₁ : n ≤ s+2) (h₂ : s ≤ n+2) : x n = y n := by
    apply hxy
    rintro ⟨j,_,hj,hne⟩
    by_cases hij : i = j
    · subst j
      exact hn hne
    · have hdist := hspace i j hg hj.1 hij
      change s+5 ≤ blindSlotSource x start j ∨ blindSlotSource x start j+5 ≤ s at hdist
      omega
  rw [← hguard i]
  apply and_congr_right
  intro h
  change (2 ≤ s ∧ x (s-2) = 0 ∧ x (s-1) = 1 ∧ x (s+1) = 1 ∧ x (s+2) = 0) ↔
    (2 ≤ s ∧ y (s-2) = 0 ∧ y (s-1) = 1 ∧ y (s+1) = 1 ∧ y (s+2) = 0)
  apply and_congr_right
  intro hs
  rw [hflank h (s-2) (by omega) (by omega) (by omega),
    hflank h (s-1) (by omega) (by omega) (by omega),
    hflank h (s+1) (by omega) (by omega) (by omega),
    hflank h (s+2) (by omega) (by omega) (by omega)]


end Agafonov.Algthermo.Heads
