module
public import Agafonov.Algthermo.Order.PhaseChartCover
public import Agafonov.Algthermo.Order.RankMatching
public import Agafonov.Algthermo.Order.AffineGroupSlopeBudget
@[expose] public section

/-!
# Recurrent affine charts with disjoint groups

Theorem P of item 7 refines each recurrent chart by a large prime.
Outside the exceptional residues and finitely many ranks, the
refined charts remain effective and have disjoint affine groups.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The features of a disjoint affine chart needed in the kernel argument. -/
def GoodDilationPatch {r : ℕ} (hr : 0 < r) (h D : ℕ) (p : RankPatch r) : Prop :=
  StrictMono (fun i => (p.queries i).slope) ∧
  (∀ n, (p.queries ⟨0, hr⟩).cell n = D*n+p.residue) ∧
  (∃ T : ℕ, Function.Injective (fun a : ℕ × Fin r => (p.queries a.2).cell (a.1+T))) ∧
  AffineGroupSlopeBudget p.queries h

/-- A finite family of effective refined charts covers all but an
arbitrarily small proportion of the ranks of a dilation test. -/
theorem recurrent_phase_cover {e : ℕ → ℕ} (he : StrictMono e)
    (hg : HasLinearGrowth e) (hcomp : ComparableRanks e) {r h : ℕ} (hr : 0 < r)
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (hmon : StrictMono q) (h₀ : q ⟨0, hr⟩ = 1)
    (hb : ∀ D, 0 < D → ∀ p : RankPatch r,
      (∃ᶠ t : ℕ in atTop, p.describes D e (dilationForms q hq) t) →
      ∀ P (hP : 0 < P) (a : Fin P), AffineGroupSlopeBudget (p.onPhase D P hP a).queries h)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (D : Fin k → ℕ) (p : Fin k → RankPatch r),
      (∀ i, 0 < D i ∧ (p i).residue < D i ∧ GoodDilationPatch hr h (D i) (p i)) ∧
      ∀ᶠ N : ℕ in atTop, frequency (fun t => ¬ ∃ i n, e t = D i*n+(p i).residue ∧
        (p i).effective (D i) e (dilationForms q hq) n) N < δ := by
  let f := dilationForms q hq
  obtain ⟨D, P, hD, hp, hgood⟩ := finite_rank_patch_cover he hg hcomp f (by linarith : 0 < δ/4)
  let R := P.filter (fun p => ∃ᶠ t : ℕ in atTop, p.describes D e f t)
  let I := (R : Type)
  have hrP (i : I) : i.val ∈ P := (Finset.mem_filter.mp i.property).1
  have hrF (i : I) : ∃ᶠ t : ℕ in atTop, i.val.describes D e f t := (Finset.mem_filter.mp i.property).2
  have hsl (i : I) : StrictMono (fun j => (i.val.queries j).slope) :=
    recurrent_dilationChart_slopes he hD i.val q hq hmon (hrF i)
  let η := δ / (4 * ((Fintype.card I : ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  choose M hM hdis hrare using fun i : I =>
    exists_prime_with_rare_chart_collisions he hg (D := D) i.val (hsl i).injective hη
  let A (i : I) := {a : Fin (M i) // a ∉ affineCollisionPhases (M i) i.val.queries}
  let J := Σ i : I, A i
  let k := Fintype.card J
  let Eqv : Fin k ≃ J := (Fintype.equivFin J).symm
  let phaseStep (a : J) := D * M a.1
  let phaseChart (a : J) := a.1.val.onPhase D (M a.1) (hM a.1).pos a.2.val
  let Bad (i : I) (t : ℕ) := let n := (e t-i.val.residue)/D
    e t = D*n+i.val.residue ∧ (⟨n%(M i), Nat.mod_lt _ (hM i).pos⟩ : Fin (M i)) ∈
      affineCollisionPhases (M i) i.val.queries
  refine ⟨k, phaseStep ∘ Eqv, phaseChart ∘ Eqv, ?_, ?_⟩
  · intro j
    let i := (Eqv j).1
    let a : Fin (M i) := (Eqv j).2.val
    have ha : a ∉ affineCollisionPhases (M i) i.val.queries := (Eqv j).2.property
    have hres := (hp i.val (hrP i)).1
    have hres' : D*a.val+i.val.residue < D*M i := by
      have H := Nat.mul_le_mul_left D (Nat.succ_le_of_lt a.isLt)
      rw [Nat.mul_succ] at H
      omega
    refine ⟨Nat.mul_pos hD (hM i).pos, hres', ?_, ?_, hdis i a ha,
      hb D hD i.val (hrF i) (M i) (hM i).pos a⟩
    · intro u v huv
      exact Nat.mul_lt_mul_of_pos_left (hsl i huv) (hM i).pos
    · intro n
      have ha₀ := recurrent_dilationChart_anchor he hD i.val q hq ⟨0, hr⟩ h₀ (hrF i)
      change ((i.val.onPhase D (M i) (hM i).pos a).queries ⟨0, hr⟩).cell n = _
      rw [RankPatch.onPhase_cell, ha₀, rankChartAnchorForm_cell]
      change D * (M i*n+a.val)+i.val.residue = (D * M i)*n+(D*a.val+i.val.residue)
      ring
  · have htail : ∀ᶠ t : ℕ in atTop, ∀ p ∈ P, p.describes D e f t → p ∈ R := by
      have H (a : P) : ∀ᶠ t : ℕ in atTop, a.val.describes D e f t → a.val ∈ R := by
        by_cases h : ∃ᶠ t : ℕ in atTop, a.val.describes D e f t
        · exact Eventually.of_forall fun _ _ => Finset.mem_filter.mpr ⟨a.property, h⟩
        · exact (not_frequently.mp h).mono (fun _ h' hh => (h' hh).elim)
      exact (eventually_all.mpr H).mono (fun t ht p hp' => ht ⟨p, hp'⟩)
    obtain ⟨C, hC⟩ := eventually_atTop.mp htail
    have hsort : ∀ᶠ N : ℕ in atTop, ∀ i : I, frequency (Bad i) N < η := eventually_all.mpr hrare
    have hrem := (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).eventually
      (Iio_mem_nhds (by linarith : 0 < δ/4))
    let uncovered (t : ℕ) := ¬ ∃ p ∈ P, p.describes D e f t
    let allbad (t : ℕ) := ∃ i : I, Bad i t
    filter_upwards [hgood, hsort, hrem] with N hN hB hrem'
    have hfine : frequency (fun t => ¬ ∃ j n,
        e t = phaseStep (Eqv j)*n+(phaseChart (Eqv j)).residue ∧
        (phaseChart (Eqv j)).effective (phaseStep (Eqv j)) e f n) N ≤
        frequency (fun t => uncovered t ∨ allbad t) N + (C : ℝ)/N := by
      apply frequency_le_frequency_add_initial
      intro t _ hnot ht
      by_contra H
      have hcovered : ∃ p ∈ P, p.describes D e f t :=
        not_not.mp (fun hu => H (Or.inl hu))
      obtain ⟨p, hp', n, han, hquery⟩ := hcovered
      let i : I := ⟨p, hC t ht p hp' ⟨n, han, hquery⟩⟩
      have hnp : (e t-p.residue)/D = n := by
        rw [han, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hD]
      let a : Fin (M i) := ⟨n%M i, Nat.mod_lt _ (hM i).pos⟩
      have ha : a ∉ affineCollisionPhases (M i) p.queries := by
        intro ha
        apply H
        refine Or.inr ⟨i, ?_⟩
        change e t = D*((e t-p.residue)/D)+p.residue ∧ _
        rw [hnp]
        exact ⟨han, ha⟩
      let b : J := ⟨i, ⟨a, ha⟩⟩
      let j := Eqv.symm b
      let m := n / M i
      have hparam : n = M i*m+a.val := (Nat.div_add_mod _ _).symm
      have han' : e t = phaseStep b*m+(phaseChart b).residue := by
        rw [han, hparam]
        change D*(M i*m+a.val)+p.residue = D*M i*m+(D*a.val+p.residue)
        ring
      have hqs (l : Fin r) : e ((f l).cell t) = ((phaseChart b).queries l).cell m := by
        change e ((f l).cell t) = ((p.onPhase D (M i) (hM i).pos a).queries l).cell m
        rw [RankPatch.onPhase_cell, ← hparam]
        exact hquery l
      apply hnot
      refine ⟨j, m, ?_, ?_⟩
      · simpa [j] using han'
      · simp only [j, Equiv.apply_symm_apply]
        exact rankPatch_effective_of_describes he (fun l => by dsimp [f, dilationForms]; positivity) han' hqs
    have hbSum := frequency_exists_le_sum Bad N
    have hsum : (∑ i : I, frequency (Bad i) N) ≤ δ/4 := by
      calc
        _ ≤ ∑ _i : I, η := Finset.sum_le_sum (fun i _ => (hB i).le)
        _ = (Fintype.card I : ℝ)*η := by simp
        _ ≤ _ := by
          dsimp [η]
          field_simp
          nlinarith
    have htot := frequency_or_le_sum uncovered allbad N
    exact hfine.trans_lt (by change (C : ℝ)/N < δ/4 at hrem'; linarith)

end

end Agafonov.Algthermo.Order
