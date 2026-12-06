module
public import Agafonov.Algthermo.Order.AffineGroupTape
public import Agafonov.Algthermo.Order.DilationChartGeometry
public import Agafonov.Algthermo.Order.RankPatchClock
@[expose] public section

/-!
# Selected contrast moments of a disjoint affine group

In item 7, Theorem P a full group is read in the output precisely
at an effective chart anchor. Ordering the physical cells identifies
the corresponding position of each selected query.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem chart_eq_of_anchor_effective {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} (hD : 0 < D) (p : RankPatch r) (f : Fin r → AffineForm)
    {t n : ℕ} (ha : e t = D*n+p.residue) (h : p.effective D e f n) :
    ∀ i, e ((f i).cell t) = (p.queries i).cell n := by
  have H := rankPatch_describes_of_effective he h
  rw [← ha, rangeIndicator_count_below he] at H
  obtain ⟨m, hm, HH⟩ := H
  have hn : m = n := Nat.eq_of_mul_eq_mul_left hD (Nat.add_right_cancel (hm.symm.trans ha))
  exact hn ▸ HH

private theorem affineGroup_fullSlots_iff {r : ℕ} (hr : 0 < r) (g : Fin r → AffineForm)
    (hg : Function.Injective (fun a : ℕ × Fin r => (g a.2).cell a.1))
    (hordered : ∀ n, StrictMono (fun i => (g i).cell n))
    (x : Fin r → ℕ) (hx : StrictMono x) (n : ℕ) :
    Finset.univ = queriedSlots (fun j => (affineGroupAddress hr g (x j)).1)
      (fun j => (affineGroupAddress hr g (x j)).2) (Sum.inl n) ↔
      ∀ i, x i = (g i).cell n := by
  let L (j : Fin r) := (affineGroupAddress hr g (x j)).1
  let slot (j : Fin r) := (affineGroupAddress hr g (x j)).2
  apply Iff.intro
  · intro h
    let V := Finset.univ.image x
    have hV : V.card = r := by simp [V, Finset.card_image_of_injective _ hx.injective]
    have hin (i : Fin r) : (g i).cell n ∈ V := by
      have hs : i ∈ queriedSlots L slot (.inl n) := h ▸ Finset.mem_univ i
      obtain ⟨j, hj, hi⟩ := Finset.mem_image.mp hs
      have hl := (Finset.mem_filter.mp hj).2
      have hA : affineGroupAddress hr g (x j) = (.inl n, i) := Prod.ext hl hi
      have he := (affineGroupAddress_in_group hr g hg n i).trans hA.symm
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (affineGroupAddress_injective hr g he).symm⟩
    have h1 := Finset.orderEmbOfFin_unique hV (fun i => Finset.mem_image_of_mem x (Finset.mem_univ i)) hx
    have h2 := Finset.orderEmbOfFin_unique hV hin (hordered n)
    exact fun i => congrFun (h1.trans h2.symm) i
  · intro h
    apply Finset.Subset.antisymm _ (Finset.subset_univ _)
    intro i _
    have hA : affineGroupAddress hr g (x i) = (.inl n, i) := by
      rw [h i, affineGroupAddress_in_group hr g hg]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hA⟩,
      congrArg Prod.snd hA⟩

/-- The mean contrast on the selected dilation test is the group bias
at an effective anchor, times a positive single-slot coefficient. -/
theorem affineGroup_selected_contrast {b r D : ℕ} [Nonempty (Fin b)]
    {e : ℕ → ℕ} (he : StrictMono e) (hr : 0 < r) (hD : 0 < D) (p : RankPatch r)
    (hg : Function.Injective (fun a : ℕ × Fin r => (p.queries a.2).cell a.1))
    (hord : ∀ n, StrictMono (fun i => (p.queries i).cell n))
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (hmon : StrictMono q)
    (h₀ : q ⟨0, hr⟩ = 1) (hanchor : ∀ n, (p.queries ⟨0, hr⟩).cell n = D*n+p.residue)
    (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hB : ∀ a, |d a| ≤ 1)
    (v : ℕ → ℝ) (hV : ∀ n, |v n| ≤ 1) (t : ℕ) (ht : 0 < t) :
    let n := (e t - p.residue) / D
    let μ := Measure.infinitePi (affineGroupLaw hr d hd hB v hV)
    (∫ z, ∏ i : Fin r, d (affineGroupTape hr p.queries z (e (q i*t))) ∂μ) =
      ((∑ a, (d a)^2) / (b : ℝ))^r *
        (if e t = D*n+p.residue ∧ p.effective D e (dilationForms q hq) n then v n else 0) := by
  classical
  dsimp only
  let n := (e t - p.residue) / D
  let x (i : Fin r) := e (q i*t)
  let L (j : Fin r) := (affineGroupAddress hr p.queries (x j)).1
  let slot (j : Fin r) := (affineGroupAddress hr p.queries (x j)).2
  let g := p.queries
  let T := Finset.univ.image L
  let ok (m : ℕ) := e t = D*m+p.residue ∧ p.effective D e (dilationForms q hq) m
  have hx : StrictMono x := fun i j hij => he (Nat.mul_lt_mul_of_pos_right (hmon hij) ht)
  have hA : Function.Injective (fun j => (L j, slot j)) := fun i j h =>
    hx.injective (affineGroupAddress_injective hr g h)
  have hslots (m : ℕ) : Finset.univ = queriedSlots L slot (.inl m) ↔ ok m := by
    rw [affineGroup_fullSlots_iff hr g hg hord x hx]
    constructor
    · intro H
      have ha : e t = D * m + p.residue := by
        have hzero : e (q ⟨0, hr⟩ * t) = (p.queries ⟨0, hr⟩).cell m := H ⟨0, hr⟩
        simpa only [h₀, one_mul, hanchor] using hzero
      have hnonneg (i : Fin r) :
          0 ≤ ((dilationForms q hq i).slope : ℤ) * (t : ℤ) + (dilationForms q hq i).offset := by
        dsimp [dilationForms]
        positivity
      exact ⟨ha, rankPatch_effective_of_describes he (t := t) hnonneg ha
        (fun i => by simpa only [dilationForms_cell, x, g] using H i)⟩
    · rintro ⟨ha, h⟩ i
      simpa only [dilationForms_cell] using chart_eq_of_anchor_effective he hD p _ ha h i
  have H := activeQuery_contrast (Finset.univ : Finset (Fin r))
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩ d hd hB (affineGroupBias v)
    (fun a => by cases a with | inl n => exact hV n | inr _ => simp [affineGroupBias]) L slot hA
    (by simp : Fintype.card (Fin r) = (Finset.univ : Finset (Fin r)).card)
  have hE : (∫ z, ∏ i : Fin r, d (affineGroupTape hr g z (x i))
      ∂Measure.infinitePi (affineGroupLaw hr d hd hB v hV)) =
      ((∑ a, (d a)^2) / (b : ℝ))^r *
        ∑ a ∈ T, if Finset.univ = queriedSlots L slot a then affineGroupBias v a else 0 := by
    unfold affineGroupTape affineGroupLaw
    simpa only [Fintype.card_fin, Finset.card_univ, g, T, L, slot] using H
  rw [hE]
  congr 1
  let F (a : ℕ ⊕ ℕ) := if Finset.univ = queriedSlots L slot a then affineGroupBias v a else 0
  change (∑ a ∈ T, F a) = if ok n then v n else 0
  have hterm (m : ℕ) : F (.inl m) = if ok m then v m else 0 := by
    unfold F
    exact if_congr (hslots m) rfl rfl
  have hzero (a : ℕ ⊕ ℕ) (ha : a ≠ .inl n) : F a = 0 := by
    cases a with
    | inr m => simp [F, affineGroupBias]
    | inl m =>
      rw [hterm m]
      apply ite_eq_right
      intro hm
      have Hm : n = m := by
        dsimp only [n]
        rw [hm.1, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hD]
      exact ha (congrArg Sum.inl Hm.symm)
  rw [Finset.sum_eq_single (Sum.inl n)]
  · exact hterm n
  · exact fun a _ ha => hzero a ha
  · intro hn
    rw [hterm n]
    apply ite_eq_right
    intro hok
    have Hq : x ⟨0, hr⟩ = (g ⟨0, hr⟩).cell n :=
      (affineGroup_fullSlots_iff hr g hg hord x hx n).mp ((hslots n).mpr hok) ⟨0, hr⟩
    have Hlabel : L ⟨0, hr⟩ = .inl n := by
      have H' := congrArg Prod.fst (affineGroupAddress_in_group hr g hg n ⟨0, hr⟩)
      simpa only [L, Hq] using H'
    exact hn (Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, Hlabel⟩)

end

end Agafonov.Algthermo.Order
