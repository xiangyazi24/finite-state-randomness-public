module
public import Agafonov.Algthermo.Affine.WindowVectors
@[expose] public section

/-!
# Activity phases of truncated affine windows

Each activity phase is an interval of starting parameters. The prefix
laws for joint affine normality can therefore be restricted to these
phases (KR, §6.2).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo
noncomputable section

/-- The lower endpoint for a specified active set. -/
def activityLower (D S : Finset ℕ) (N : ℕ) : ℕ :=
  (D \ S).sup (fun a => N / a)

/-- The upper endpoint for a specified active set, clipped to N. -/
def activityUpper (S : Finset ℕ) (N : ℕ) : ℕ :=
  (insert N (S.image (fun a => N / a))).min' (by simp)

/-- The finite-sample fiber of an achievable activity phase. -/
theorem affineWindowActivity_sample_eq (D S : Finset ℕ) (N : ℕ)
    (hpos : ∀ a ∈ D, 0 < a) (hS : S ⊆ D) :
    (Finset.Icc 1 N).filter (fun t => affineWindowActivity D N t = S) =
      Finset.Ioc (activityLower D S N) (activityUpper S N) := by
  classical
  have hi : (insert N (S.image (fun a => N / a))).Nonempty := by simp
  have huN : activityUpper S N ≤ N :=
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hUpper {a : ℕ} (ha : a ∈ S) : activityUpper S N ≤ N / a :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
  have cut (a t : ℕ) (ha : a ∈ D) : a * t ≤ N ↔ t ≤ N / a := by
    rw [mul_comm, Nat.le_div_iff_mul_le (hpos a ha)]
  ext n
  constructor
  · intro h
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp h
    apply Finset.mem_Ioc.mpr
    constructor
    · have hL : activityLower D S N ≤ n - 1 := by
        apply Finset.sup_le_iff.mpr
        intro a ha
        obtain ⟨haD, haS⟩ := Finset.mem_sdiff.mp ha
        have hbad : ¬ a * n ≤ N := fun h =>
          haS (he ▸ Finset.mem_filter.mpr ⟨haD, h⟩)
        have hlt : N/a < n := lt_of_not_ge (fun hh => hbad ((cut a n haD).mpr hh))
        omega
      have hposN := (Finset.mem_Icc.mp hn).1
      omega
    · apply (Finset.le_min'_iff _ hi).mpr
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (Finset.mem_Icc.mp hn).2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        have hac : a ∈ affineWindowActivity D N n := he.symm ▸ ha
        exact (cut a n (hS ha)).mp (Finset.mem_filter.mp hac).2
  · intro hn
    obtain ⟨hL, hU⟩ := Finset.mem_Ioc.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hU.trans huN⟩, ?_⟩
    ext a
    simp only [affineWindowActivity, Finset.mem_filter]
    constructor
    · rintro ⟨ha, han⟩
      by_contra hh
      have hl := Finset.le_sup (f := fun a : ℕ => N/a)
        (Finset.mem_sdiff.mpr ⟨ha, hh⟩ : a ∈ D \ S)
      exact hL.not_ge (((cut a n ha).mp han).trans hl)
    · intro ha
      exact ⟨hS ha, (cut a n (hS ha)).mpr (hU.trans (hUpper ha))⟩

/-- A finite Boolean code for the active dilation set. -/
def windowPhaseCode (D : Finset ℕ) (N t : ℕ) (a : D) : Bool :=
  decide (a.val * t ≤ N)

/-- The actual dilation set corresponding to a phase code. -/
def windowPhaseDecode (D : Finset ℕ) (s : D → Bool) : Finset ℕ := by
  classical
  exact D.filter (fun a => if ha : a ∈ D then s ⟨a, ha⟩ = true else False)

/-- The finite phase code recovers exactly the active dilation set. -/
theorem windowPhaseDecode_code (D : Finset ℕ) (N t : ℕ) :
    windowPhaseDecode D (windowPhaseCode D N t) = affineWindowActivity D N t := by
  classical
  ext a
  by_cases ha : a ∈ D <;> simp [windowPhaseDecode, windowPhaseCode, affineWindowActivity, ha]

/-- The phase code has the same fibers as the set-valued activity. -/
theorem windowPhaseCode_eq_iff (D : Finset ℕ) (N t : ℕ) (s : D → Bool) :
    windowPhaseCode D N t = s ↔ affineWindowActivity D N t = windowPhaseDecode D s := by
  classical
  constructor
  · intro h
    rw [← h, windowPhaseDecode_code]
  · intro h
    funext a
    have hm := Finset.ext_iff.mp h a.val
    have hp : a.val*t ≤ N ↔ s a = true := by
      simpa [windowPhaseDecode, affineWindowActivity, a.2] using hm
    cases he : s a <;> simp [windowPhaseCode, he] at hp ⊢ <;> exact hp

/-- The upper endpoint of an activity interval is bounded by the sample horizon. -/
theorem activityUpper_le (S : Finset ℕ) (N : ℕ) : activityUpper S N ≤ N :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

end

end Agafonov.Algthermo.Affine
