module
public import Agafonov.Algthermo.BlindFeedback
public import Mathlib.Data.Finset.Max
@[expose] public section

/-!
# The toggle has no centered potential in a blind record chain

The blind-separator permission estimate requires nondegenerate relative
motion (§2.3). In a closed class of the erased record chain, any potential
identity forces its drift to zero. At a maximum of the potential, a run
of ones then consists of holds. The record erases the toggle phase on
this run, but a common zero gives different relative movements.
-/

namespace Agafonov.Algthermo.Heads

open scoped Classical

/-- A recent leader-and-movement record and the toggle phase. The most
recent record is the first list entry. -/
abbrev BlindDriftState := List (Fin 2 × Bool) × Bool

/-- Shift the erased record and update the toggle phase using the same
leader letter. The blind table sees just the recent list. -/
def blindDriftStep (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (b : Fin 2) : BlindDriftState :=
  (((b,F s.1 b)::s.1).take k, if b = 1 then !s.2 else false)

/-- Relative one-step movement of the blind trailer minus the toggle. -/
def blindDriftIncrement (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (b : Fin 2) : ℝ :=
  ((F s.1 b).toNat : ℝ) - if b = 1 then 0 else ((!s.2).toNat : ℝ)

private theorem take_cons_take_eq {α : Type*} (k : ℕ) (a : α) (w : List α) :
    (a::w.take k).take k = (a::w).take k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [List.take_succ_cons, List.take_take, min_eq_left (Nat.le_succ k)]

/-- No drift and potential can represent the relative increments on every
supported edge in a finite nonempty closed class of a blind record rule. -/
theorem blindDrift_no_potential (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (C : Finset BlindDriftState) (hne : C.Nonempty)
    (hC : ∀ s ∈ C, ∀ b, blindDriftStep k F s b ∈ C) :
    ¬ ∃ drift : ℝ, ∃ H : BlindDriftState → ℝ, ∀ s ∈ C, ∀ b,
      blindDriftIncrement F s b = drift + H (blindDriftStep k F s b) - H s := by
  rintro ⟨d,H,hH⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image C H hne
  let reset := C.filter (fun s => s.2 = false)
  have hreset : ∀ s ∈ C, blindDriftStep k F s 0 ∈ reset := by
    intro s hs
    exact Finset.mem_filter.mpr ⟨hC s hs 0, by simp [blindDriftStep]⟩
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image reset H ⟨_,hreset M hM⟩
  have hmC := (Finset.mem_filter.mp hm).1
  have hmphase := (Finset.mem_filter.mp hm).2
  have hd0 : 0 ≤ d := by
    have hle := hmax (blindDriftStep k F M 1) (hC M hM 1)
    have hinc : 0 ≤ blindDriftIncrement F M 1 := by simp [blindDriftIncrement]
    linarith only [hle,hinc,hH M hM 1]
  have hd1 : d ≤ 0 := by
    have hle := hmin (blindDriftStep k F m 0) (hreset m hmC)
    have hinc : blindDriftIncrement F m 0 ≤ 0 := by
      unfold blindDriftIncrement
      cases h : F m.1 0 <;> norm_num [h,hmphase]
    linarith only [hle,hinc,hH m hmC 0]
  have hd : d = 0 := le_antisymm hd1 hd0
  let run : ℕ → BlindDriftState := Nat.rec M (fun _ s => blindDriftStep k F s 1)
  have hrun (n : ℕ) : run (n+1) = blindDriftStep k F (run n) 1 := rfl
  have hrunC (n : ℕ) : run n ∈ C := by
    induction n with
    | zero => exact hM
    | succ n ih => exact hC (run n) ih 1
  have hrunH (n : ℕ) : H (run n) = H M := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := hH (run n) (hrunC n) 1
      rw [hd, ← hrun n, ih] at h
      have hle := hmax (run (n+1)) (hrunC (n+1))
      have hp : 0 ≤ blindDriftIncrement F (run n) 1 := by simp [blindDriftIncrement]
      linarith only [h,hle,hp]
  have hhold (n : ℕ) : F (run n).1 1 = false := by
    have h := hH (run n) (hrunC n) 1
    rw [hd,← hrun n,hrunH n,hrunH (n+1)] at h
    by_contra hne
    have htrue : F (run n).1 1 = true := by
      cases ht : F (run n).1 1 <;> simp_all
    norm_num [blindDriftIncrement,htrue] at h
  let row : Fin 2 × Bool := (1,false)
  have hrecord (n : ℕ) : (run (n+1)).1 = (List.replicate (n+1) row ++ M.1).take k := by
    induction n with
    | zero =>
      rw [hrun 0]
      change (((1,F (run 0).1 1)::(run 0).1).take k) = _
      rw [hhold 0]
      rfl
    | succ n ih =>
      rw [hrun (n+1)]
      change (((1,F (run (n+1)).1 1)::(run (n+1)).1).take k) = _
      rw [hhold (n+1)]
      change (row::(run (n+1)).1).take k = _
      rw [ih, take_cons_take_eq]
      simp only [List.replicate_succ, List.cons_append]
  have hfill (n : ℕ) (hn : k ≤ n+1) : (run (n+1)).1 = List.replicate k row := by
    rw [hrecord, List.take_append_of_le_length (by simpa using hn), List.take_replicate,
      min_eq_left hn]
  let A := run (k+1)
  let B := run (k+2)
  have hab : A.1 = B.1 := (hfill k (Nat.le_succ k)).trans (hfill (k+1) (by omega)).symm
  have hphase : B.2 = !A.2 := by
    change (run (k+1+1)).2 = !(run (k+1)).2
    rw [hrun (k+1)]
    simp [blindDriftStep]
  have hcommon : blindDriftStep k F A 0 = blindDriftStep k F B 0 := by
    simp only [blindDriftStep,hab,show (0 : Fin 2) ≠ 1 by decide,ite_false]
  have hA := hH A (hrunC (k+1)) 0
  have hB := hH B (hrunC (k+2)) 0
  have hpot : H A = H B := (hrunH (k+1)).trans (hrunH (k+2)).symm
  rw [hcommon, hpot] at hA
  have hinc := hA.trans hB.symm
  unfold blindDriftIncrement at hinc
  rw [hab,hphase] at hinc
  cases h : A.2 <;> norm_num [h] at hinc
  linarith

end Agafonov.Algthermo.Heads
