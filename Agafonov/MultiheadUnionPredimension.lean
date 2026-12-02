import Agafonov.MultiheadUnionSuccess
import Agafonov.MultiheadGamblerReindex
import Agafonov.MultiheadPredimension

/-!
# Union stability of the multi-head predimensions

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*
(arXiv:2509.22912v2), Theorem 7.1 and Corollary 7.2.

For every shift epsilon in (0, 1), a single product machine with
h1 + h2 - 1 heads, built from the two common machines of the two sets
and independent of the parameter s, succeeds at s + epsilon on the union of
the two sets whenever s is a success parameter of both. Hence
dimH (h1 + h2 - 1) (X1 ∪ X2) is at most the larger of the two fixed-head
dimensions, and the unrestricted-head dimension of a union is the
maximum of the two (also for the strong versions).
-/

namespace Agafonov
namespace Multihead

open MultiheadGambler

/-- One machine, built before any stream is chosen, serves both sets. -/
theorem exists_unionGambler {b h₁ h₂ t₁ t₂ q₁ q₂ : ℕ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (G₁ : MultiheadGambler (Fin b) (Fin t₁) (Fin q₁) (h₁ - 1))
    (G₂ : MultiheadGambler (Fin b) (Fin t₂) (Fin q₂) (h₂ - 1))
    (ε : ℝ) (he₀ : 0 < ε) (he₁ : ε < 1) :
    ∃ t q : ℕ, 0 < t ∧ 0 < q ∧
      ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) ((h₁ + h₂ - 1) - 1),
        ∀ (s : ℝ) (x : ℕ → Fin b) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
          ((Success (G₁.gale c₁ s) x ∨ Success (G₂.gale c₂ s) x) →
            Success (G.gale 1 (s + ε)) x) ∧
          ((StrongSuccess (G₁.gale c₁ s) x ∨
              StrongSuccess (G₂.gale c₂ s) x) →
            StrongSuccess (G.gale 1 (s + ε)) x) := by
  obtain ⟨D, hD, upd, j₀, hshift⟩ := union_success_shift G₁ G₂ ε he₀ he₁
  exact exists_unionGambler_of_shift hh₁ hh₂ G₁ G₂ ε D hD upd j₀ hshift

theorem union_successParameters_shift {b h₁ h₂ : ℕ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (X₁ X₂ : Set (ℕ → Fin b)) (ε : ℝ) (he₀ : 0 < ε) (he₁ : ε < 1) :
    (fun s : ℝ => s + ε) '' (successParameters h₁ X₁ ∩ successParameters h₂ X₂)
      ⊆ successParameters (h₁ + h₂ - 1) (X₁ ∪ X₂) := by
  rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
  obtain ⟨_, hs0, t₁, q₁, ht₁, hq₁, G₁, c₁, hc₁, hS₁⟩ := hs₁
  obtain ⟨_, _, t₂, q₂, ht₂, hq₂, G₂, c₂, hc₂, hS₂⟩ := hs₂
  obtain ⟨t, q, ht, hq, G, hG⟩ := exists_unionGambler hh₁ hh₂ G₁ G₂ ε he₀ he₁
  refine ⟨by omega, by linarith, t, q, ht, hq, G, 1, zero_le_one, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · exact (hG s x c₁ c₂ hc₁ hc₂).1 (Or.inl (hS₁ x hx))
  · exact (hG s x c₁ c₂ hc₁ hc₂).1 (Or.inr (hS₂ x hx))

theorem union_strongSuccessParameters_shift {b h₁ h₂ : ℕ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (X₁ X₂ : Set (ℕ → Fin b)) (ε : ℝ) (he₀ : 0 < ε) (he₁ : ε < 1) :
    (fun s : ℝ => s + ε) ''
        (strongSuccessParameters h₁ X₁ ∩ strongSuccessParameters h₂ X₂)
      ⊆ strongSuccessParameters (h₁ + h₂ - 1) (X₁ ∪ X₂) := by
  rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
  obtain ⟨_, hs0, t₁, q₁, ht₁, hq₁, G₁, c₁, hc₁, hS₁⟩ := hs₁
  obtain ⟨_, _, t₂, q₂, ht₂, hq₂, G₂, c₂, hc₂, hS₂⟩ := hs₂
  obtain ⟨t, q, ht, hq, G, hG⟩ := exists_unionGambler hh₁ hh₂ G₁ G₂ ε he₀ he₁
  refine ⟨by omega, by linarith, t, q, ht, hq, G, 1, zero_le_one, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · exact (hG s x c₁ c₂ hc₁ hc₂).2 (Or.inl (hS₁ x hx))
  · exact (hG s x c₁ c₂ hc₁ hc₂).2 (Or.inr (hS₂ x hx))

theorem dimH_union_le {b h₁ h₂ : ℕ} (hb : 2 ≤ b)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (X₁ X₂ : Set (ℕ → Fin b)) :
    dimH (h₁ + h₂ - 1) (X₁ ∪ X₂) ≤ max (dimH h₁ X₁) (dimH h₂ X₂) := by
  apply le_of_forall_pos_le_add
  intro η hη
  set δ : ℝ := min (η / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδη : δ ≤ η / 2 := min_le_left _ _
  obtain ⟨s₁, hs₁, hs₁lt⟩ := exists_lt_of_csInf_lt
    (parameters_nonempty hb hh₁ X₁) (lt_add_of_pos_right (dimH h₁ X₁) hδ0)
  obtain ⟨s₂, hs₂, hs₂lt⟩ := exists_lt_of_csInf_lt
    (parameters_nonempty hb hh₂ X₂) (lt_add_of_pos_right (dimH h₂ X₂) hδ0)
  have hm₁ : dimH h₁ X₁ ≤ max (dimH h₁ X₁) (dimH h₂ X₂) := le_max_left _ _
  have hm₂ : dimH h₂ X₂ ≤ max (dimH h₁ X₁) (dimH h₂ X₂) := le_max_right _ _
  have hmem : max s₁ s₂ + δ ∈ successParameters (h₁ + h₂ - 1) (X₁ ∪ X₂) :=
    union_successParameters_shift hh₁ hh₂ X₁ X₂ δ hδ0 hδ1
      ⟨max s₁ s₂, ⟨parameters_upward X₁ (le_max_left _ _) hs₁,
        parameters_upward X₂ (le_max_right _ _) hs₂⟩, rfl⟩
  have hle := dimH_le_of_mem hmem
  have hmax : max s₁ s₂ ≤ max (dimH h₁ X₁) (dimH h₂ X₂) + δ :=
    max_le (by linarith) (by linarith)
  linarith

theorem DimH_union_le {b h₁ h₂ : ℕ} (hb : 2 ≤ b)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (X₁ X₂ : Set (ℕ → Fin b)) :
    DimH (h₁ + h₂ - 1) (X₁ ∪ X₂) ≤ max (DimH h₁ X₁) (DimH h₂ X₂) := by
  apply le_of_forall_pos_le_add
  intro η hη
  set δ : ℝ := min (η / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδη : δ ≤ η / 2 := min_le_left _ _
  obtain ⟨s₁, hs₁, hs₁lt⟩ := exists_lt_of_csInf_lt
    (strongParameters_nonempty hb hh₁ X₁) (lt_add_of_pos_right (DimH h₁ X₁) hδ0)
  obtain ⟨s₂, hs₂, hs₂lt⟩ := exists_lt_of_csInf_lt
    (strongParameters_nonempty hb hh₂ X₂) (lt_add_of_pos_right (DimH h₂ X₂) hδ0)
  have hm₁ : DimH h₁ X₁ ≤ max (DimH h₁ X₁) (DimH h₂ X₂) := le_max_left _ _
  have hm₂ : DimH h₂ X₂ ≤ max (DimH h₁ X₁) (DimH h₂ X₂) := le_max_right _ _
  have hmem : max s₁ s₂ + δ ∈
      strongSuccessParameters (h₁ + h₂ - 1) (X₁ ∪ X₂) :=
    union_strongSuccessParameters_shift hh₁ hh₂ X₁ X₂ δ hδ0 hδ1
      ⟨max s₁ s₂, ⟨strongParameters_upward X₁ (le_max_left _ _) hs₁,
        strongParameters_upward X₂ (le_max_right _ _) hs₂⟩, rfl⟩
  have hle := DimH_le_of_mem hmem
  have hmax : max s₁ s₂ ≤ max (DimH h₁ X₁) (DimH h₂ X₂) + δ :=
    max_le (by linarith) (by linarith)
  linarith

/-- Corollary 7.2: the unrestricted-head dimension of a finite union is the
maximum. -/
theorem dimMH_union {b : ℕ} (hb : 2 ≤ b) (X Y : Set (ℕ → Fin b)) :
    dimMH (X ∪ Y) = max (dimMH X) (dimMH Y) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨_, ⟨h₁, hh₁, rfl⟩, hlt₁⟩ := exists_lt_of_csInf_lt
      (dimHeadRange_nonempty X) (lt_add_of_pos_right (dimMH X) hη)
    obtain ⟨_, ⟨h₂, hh₂, rfl⟩, hlt₂⟩ := exists_lt_of_csInf_lt
      (dimHeadRange_nonempty Y) (lt_add_of_pos_right (dimMH Y) hη)
    have h1 := dimMH_le_dimH (X ∪ Y) (by omega : 0 < h₁ + h₂ - 1)
    have h2 := dimH_union_le hb hh₁ hh₂ X Y
    have h3 : max (dimH h₁ X) (dimH h₂ Y) ≤ max (dimMH X) (dimMH Y) + η :=
      max_le (by linarith [le_max_left (dimMH X) (dimMH Y)])
        (by linarith [le_max_right (dimMH X) (dimMH Y)])
    linarith
  · exact max_le (dimMH_mono hb Set.subset_union_left)
      (dimMH_mono hb Set.subset_union_right)

theorem DimMH_union {b : ℕ} (hb : 2 ≤ b) (X Y : Set (ℕ → Fin b)) :
    DimMH (X ∪ Y) = max (DimMH X) (DimMH Y) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨_, ⟨h₁, hh₁, rfl⟩, hlt₁⟩ := exists_lt_of_csInf_lt
      (strongDimHeadRange_nonempty X) (lt_add_of_pos_right (DimMH X) hη)
    obtain ⟨_, ⟨h₂, hh₂, rfl⟩, hlt₂⟩ := exists_lt_of_csInf_lt
      (strongDimHeadRange_nonempty Y) (lt_add_of_pos_right (DimMH Y) hη)
    have h1 := DimMH_le_DimH (X ∪ Y) (by omega : 0 < h₁ + h₂ - 1)
    have h2 := DimH_union_le hb hh₁ hh₂ X Y
    have h3 : max (DimH h₁ X) (DimH h₂ Y) ≤ max (DimMH X) (DimMH Y) + η :=
      max_le (by linarith [le_max_left (DimMH X) (DimMH Y)])
        (by linarith [le_max_right (DimMH X) (DimMH Y)])
    linarith
  · exact max_le (DimMH_mono hb Set.subset_union_left)
      (DimMH_mono hb Set.subset_union_right)

end Multihead
end Agafonov

#print axioms Agafonov.Multihead.exists_unionGambler
#print axioms Agafonov.Multihead.dimH_union_le
#print axioms Agafonov.Multihead.DimH_union_le
#print axioms Agafonov.Multihead.dimMH_union
#print axioms Agafonov.Multihead.DimMH_union
