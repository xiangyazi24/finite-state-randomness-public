import Agafonov.Algthermo.QuotaTiming

/-!
# Output ranks at aligned affine block boundaries

The selected prefix preceding the quota alignment is retained.
Aligned blocks of several original quota periods have exactly the
corresponding multiple of the quota, including their rank offset.
-/

namespace Agafonov.Algthermo

open scoped Classical

noncomputable section

/-- A physical interval contributes precisely its own selected word
after the preceding selected prefix. -/
theorem selectedWord_interval_append {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (a d : ℕ) :
    selectedWord x P (a + d) =
      selectedWord x P a ++
        selectedWord (fun j => x (a + j)) (fun j => P (a + j)) d := by
  induction d with
  | zero => simp [selectedWord]
  | succ d ih =>
      rw [show a + (d + 1) = a + d + 1 by omega,
        selectedWord_succ x P (a + d), ih,
        selectedWord_succ (fun j => x (a + j)) (fun j => P (a + j)) d,
        List.append_assoc]

/-- A retained increment identifies the entire selected interval
with the corresponding contiguous output-rank word. -/
theorem selectedWord_interval_rank {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (a d k : ℕ)
    (hk : retained P (a + d) = retained P a + k) :
    selectedWord (fun j => x (a + j)) (fun j => P (a + j)) d =
      prefixList (fun j => output x P (retained P a + j)) k := by
  have he := selectedWord_interval_append x P a d
  rw [selectedWord_eq_output x P (a + d), selectedWord_eq_output x P a,
    hk, prefix_add] at he
  exact List.append_cancel_left he.symm

/-- Aligned affine physical boundaries have affine output rank with
the exact finite-prefix offset. -/
theorem quotaRetained_affineBoundary (P : ℕ → Prop) (N L k : ℕ)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) (j a t : ℕ) :
    retained P (N + (j + a * t) * L) =
      retained P N + j * k + (a * k) * t := by
  rw [quotaBoundaryCount P N L k hq]
  ring

/-- A block consisting of several consecutive quota periods emits
the corresponding contiguous output macro word. The starting
phase j and slope a may be chosen independently for each copy. -/
theorem quotaSelected_affineBlock {b : ℕ} (x : ℕ → Fin b)
    (P : ℕ → Prop) (N L k : ℕ)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) (j a t : ℕ) :
    selectedWord (fun u => x (N + (j + a * t) * L + u))
      (fun u => P (N + (j + a * t) * L + u)) (a * L) =
      prefixList (fun u => output x P
        (retained P N + j * k + (a * k) * t + u)) (a * k) := by
  have he : N + (j + a * t) * L + a * L = N + (j + a * (t + 1)) * L := by
    ring
  have hk : retained P (N + (j + a * t) * L + a * L) =
      retained P (N + (j + a * t) * L) + a * k := by
    rw [he, quotaBoundaryCount P N L k hq, quotaBoundaryCount P N L k hq]
    ring
  rw [selectedWord_interval_rank x P _ _ _ hk,
    quotaRetained_affineBoundary P N L k hq]

/-- Grouping a positive number of periods into a longer period
preserves universal aligned boundary counts on the designated run. -/
theorem quota_groupedPeriods (P : ℕ → Prop) (N L k : ℕ)
    (hq : ∀ j, retained P (N + (j + 1) * L) =
      retained P (N + j * L) + k) (m : ℕ) :
    ∀ j, retained P (N + (j + 1) * (m * L)) =
      retained P (N + j * (m * L)) + m * k := by
  intro j
  rw [show N + (j + 1) * (m * L) = N + ((j + 1) * m) * L by ring,
    show N + j * (m * L) = N + (j * m) * L by ring,
    quotaBoundaryCount P N L k hq, quotaBoundaryCount P N L k hq]
  ring

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectedWord_interval_append
#print axioms Agafonov.Algthermo.selectedWord_interval_rank
#print axioms Agafonov.Algthermo.quotaRetained_affineBoundary
#print axioms Agafonov.Algthermo.quotaSelected_affineBlock
#print axioms Agafonov.Algthermo.quota_groupedPeriods
