module
public import Agafonov.Algthermo.Order.RankPatchWeights
public import Agafonov.Algthermo.FiniteOrthogonality
@[expose] public section

/-!
# Weighted sums over affine rank patches

In item 7, Theorem S, chosen patches partition the covered ranks. A
patch sum is a weighted source average at a physical cutoff, and the
linear-growth hypothesis controls the change of normalization.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem progression_strictMono {D s : ℕ} (hD : 0 < D) :
    StrictMono (fun n : ℕ => D * n + s) := by
  intro m n h
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hD) _

/-- The chart parameter of a prescribed residue is unique. -/
theorem rankPatch_anchor_unique {D a b n m : ℕ} (ha : a < D) (hb : b < D)
    (h : D * n + a = D * m + b) : a = b ∧ n = m := by
  have H := congrArg (fun x => x % D) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at H
  refine ⟨H, ?_⟩
  subst b
  have H' : D * n = D * m := Nat.add_right_cancel h
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ha) H'

/-- A weighted source sum over chosen charts is the rank sum over their
union. At each rank, at most one chosen chart contributes. -/
theorem rankPatch_sum_cover {e : ℕ → ℕ} (he : StrictMono e)
    {r D k : ℕ} (hD : 0 < D) (p : Fin k → RankPatch r)
    (hp : ∀ i, (p i).residue < D) (f : Fin r → AffineForm)
    {A B : Type*} [AddCommMonoid B] (x : ℕ → A) (U : (Fin r → A) → B) (T : ℕ) :
    let g := fun i n => D * n + (p i).residue
    let Q := fun i => rangeOneCount (g i) (e T)
    let covered := fun t => ∃ (i : Fin k) (n : ℕ), e t = g i n ∧
      firstEffectivePatch (D := D) p e f i n
    (∑ t ∈ (Finset.range T).filter covered, U (fun j => x (e ((f j).cell t)))) =
      ∑ i, ∑ n ∈ (Finset.range (Q i)).filter (firstEffectivePatch (D := D) p e f i),
        U (fun j => x (((p i).queries j).cell n)) := by
  dsimp only
  let g (i : Fin k) (n : ℕ) := D * n + (p i).residue
  let Q (i : Fin k) := rangeOneCount (g i) (e T)
  let V (i : Fin k) := (Finset.range (Q i)).filter (firstEffectivePatch (D := D) p e f i)
  let R := fun t => ∃ (i : Fin k) (n : ℕ), e t = g i n ∧
    firstEffectivePatch (D := D) p e f i n
  have hcut (i : Fin k) (n : ℕ) : g i n < e T ↔ n < Q i :=
    ((selectedRange_arbitrary_cutoff (progression_strictMono (s := (p i).residue) hD) (e T)).2.1 n)
  change (∑ t ∈ (Finset.range T).filter R, U (fun j => x (e ((f j).cell t)))) =
    ∑ i, ∑ n ∈ V i, U (fun j => x (((p i).queries j).cell n))
  rw [Finset.sum_sigma' (σ := fun _ => ℕ) (Finset.univ : Finset (Fin k)) V
    (fun i n => U (fun j => x (((p i).queries j).cell n)))]
  symm
  apply Finset.sum_bij (fun a _ => rangeOneCount e (g a.1 a.2))
  · intro a ha
    obtain ⟨_, ha⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hn, hm⟩ := Finset.mem_filter.mp ha
    obtain ⟨t, ht⟩ := (rangeIndicator_eq_true_iff _ _).mp hm.1.1
    change e t = g a.1 a.2 at ht
    have hlt : g a.1 a.2 < e T := (hcut a.1 a.2).mpr (Finset.mem_range.mp hn)
    have htT : t < T := he.lt_iff_lt.mp (by rwa [ht])
    rw [← ht, rangeIndicator_count_below he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, a.1, a.2, ht, hm⟩
  · intro a ha b hb hab
    obtain ⟨_, ha⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_, hb⟩ := Finset.mem_sigma.mp hb
    have hfa := (Finset.mem_filter.mp ha).2
    have hfb := (Finset.mem_filter.mp hb).2
    obtain ⟨ta, hta⟩ := (rangeIndicator_eq_true_iff _ _).mp hfa.1.1
    obtain ⟨tb, htb⟩ := (rangeIndicator_eq_true_iff _ _).mp hfb.1.1
    change e ta = g a.1 a.2 at hta
    change e tb = g b.1 b.2 at htb
    change rangeOneCount e (g a.1 a.2) = rangeOneCount e (g b.1 b.2) at hab
    rw [← hta, ← htb, rangeIndicator_count_below he, rangeIndicator_count_below he] at hab
    have hs : g a.1 a.2 = g b.1 b.2 := hta.symm.trans ((congrArg e hab).trans htb)
    obtain ⟨hr, hn⟩ := rankPatch_anchor_unique (hp a.1) (hp b.1) hs
    have hi := firstEffectivePatch_unique p e f hfa (hn.symm ▸ hfb) hr
    obtain ⟨ai, an⟩ := a
    obtain ⟨bi, bn⟩ := b
    dsimp only at hi hn
    subst bi
    subst bn
    rfl
  · intro t ht
    obtain ⟨ht, i, n, han, hfirst⟩ := Finset.mem_filter.mp ht
    have hlt : g i n < e T := han ▸ he (Finset.mem_range.mp ht)
    have hn := (hcut i n).mp hlt
    refine ⟨⟨i, n⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hn, hfirst⟩⟩, ?_⟩
    change rangeOneCount e (g i n) = t
    rw [← han, rangeIndicator_count_below he]
  · intro a ha
    obtain ⟨_, ha⟩ := Finset.mem_sigma.mp ha
    have h := rankPatch_describes_of_effective he (Finset.mem_filter.mp ha).2.1
    obtain ⟨n, hn, hcell⟩ := h
    obtain ⟨t, ht⟩ := (rangeIndicator_eq_true_iff _ _).mp (Finset.mem_filter.mp ha).2.1.1
    change e t = g a.1 a.2 at ht
    change ∀ j, e ((f j).cell (rangeOneCount e (g a.1 a.2))) = ((p a.1).queries j).cell n at hcell
    change e (rangeOneCount e (g a.1 a.2)) = g a.1 n at hn
    rw [← ht, rangeIndicator_count_below he, ht] at hn
    obtain ⟨_, hsame⟩ := rankPatch_anchor_unique (hp a.1) (hp a.1) hn
    subst n
    congr 1
    funext j
    rw [hcell j]

/-- A cutoff in a progression is cofinal, and its quotient by the
selected rank is eventually bounded. -/
theorem rankPatch_average_at_cutoff {e : ℕ → ℕ} (he : StrictMono e) (hg : HasLinearGrowth e)
    {D s : ℕ} (hD : 0 < D) {u : ℕ → ℝ}
    (hu : Tendsto (scalarCesaro u) atTop (𝓝 0)) :
    Tendsto (fun T => (∑ n ∈ Finset.range (rangeOneCount (fun n => D * n + s) (e T)), u n) /
      (T : ℝ)) atTop (𝓝 0) := by
  let g := fun n : ℕ => D * n + s
  let Q := fun T => rangeOneCount g (e T)
  obtain ⟨C, hC⟩ := hg
  let K := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ : Tendsto Q atTop atTop :=
    (rangeOneCount_tendsto_atTop g (progression_strictMono hD)).comp he.tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := hQ.eventually (Metric.tendsto_nhds.mp hu (ε / K) (div_pos hε hK))
  filter_upwards [hsmall, hC, hQ.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1]
    with T hsmallT hCT hQT hT
  have hQpos : 0 < (Q T : ℝ) := by exact_mod_cast (show 0 < Q T by omega)
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hratio : (Q T : ℝ) / T ≤ K := by
    apply (div_le_iff₀ hTpos).mpr
    exact ((Nat.cast_le.mpr (rangeOneCount_le g (e T))).trans hCT).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hTpos.le)
  have hle : 0 ≤ (Q T : ℝ) / T := div_nonneg hQpos.le hTpos.le
  have H : (∑ n ∈ Finset.range (Q T), u n) / (T : ℝ) =
      scalarCesaro u (Q T) * ((Q T : ℝ) / T) := by
    simp only [scalarCesaro]
    field_simp
  change dist ((∑ n ∈ Finset.range (Q T), u n) / (T : ℝ)) 0 < ε
  rw [H, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hle]
  rw [Real.dist_eq, sub_zero] at hsmallT
  exact ((mul_le_mul_of_nonneg_left hratio (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hsmallT hK)).trans_eq (div_mul_cancel₀ _ hK.ne')

end

end Agafonov.Algthermo.Order
