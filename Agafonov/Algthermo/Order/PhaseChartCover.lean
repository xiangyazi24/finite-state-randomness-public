module
public import Agafonov.Algthermo.Order.DilationChartGeometry
public import Agafonov.Algthermo.Order.AffineGroupGeometry
public import Agafonov.Algthermo.Order.RankPatchClock
@[expose] public section

/-!
# Refining a recurrent chart by parameter phases

In item 7, Theorem P a large prime parameter modulus makes all but
finitely many residue classes disjoint affine group placements. The
excluded classes occupy an arbitrarily small density of selected ranks.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Restrict a chart to the parameter phase a modulo P. -/
def RankPatch.onPhase {r : ℕ} (p : RankPatch r) (D P : ℕ) (hP : 0 < P) (a : Fin P) : RankPatch r :=
  ⟨D*a.val+p.residue, fun i => ⟨P*(p.queries i).slope,
    Nat.mul_pos hP (p.queries i).positive, (p.queries i).slope * (a.val : ℤ) + (p.queries i).offset⟩⟩

/-- A refined chart reads the original chart at the phase parameter. -/
theorem RankPatch.onPhase_cell {r : ℕ} (p : RankPatch r) (D P : ℕ) (hP : 0 < P)
    (a : Fin P) (i : Fin r) (t : ℕ) :
    ((p.onPhase D P hP a).queries i).cell t = (p.queries i).cell (P*t+a.val) := by
  unfold RankPatch.onPhase AffineForm.cell
  congr 1
  push_cast
  ring

/-- Discarding an initial part of a chart shifts both its anchor and queries. -/
def RankPatch.shift {r : ℕ} (p : RankPatch r) (D T : ℕ) : RankPatch r :=
  ⟨D*T+p.residue, fun i => ⟨(p.queries i).slope, (p.queries i).positive,
    (p.queries i).slope * (T : ℤ) + (p.queries i).offset⟩⟩

/-- The shifted chart reads the original chart at the translated parameter. -/
theorem RankPatch.shift_cell {r : ℕ} (p : RankPatch r) (D T : ℕ) (i : Fin r) (n : ℕ) :
    ((p.shift D T).queries i).cell n = (p.queries i).cell (n+T) := by
  unfold RankPatch.shift AffineForm.cell
  congr 1
  push_cast
  ring

/-- The effective indicator of a shifted chart is the tail of the
original effective indicator. -/
theorem RankPatch.effective_shift {r : ℕ} (p : RankPatch r) (D T : ℕ) (e : ℕ → ℕ)
    (f : Fin r → AffineForm) (n : ℕ) :
    (p.shift D T).effective D e f n ↔ p.effective D e f (n+T) := by
  have H : D*n+(p.shift D T).residue = D*(n+T)+p.residue := by
    unfold RankPatch.shift
    ring
  simp only [RankPatch.effective, rankPatchClock, RankPatch.shift_cell, H]

/-- On a chart the excluded parameter phases can be
counted by phase and quotient below a physical cutoff. -/
theorem bad_chart_phase_count {e : ℕ → ℕ} (he : StrictMono e) {D P s : ℕ}
    (hP : 0 < P) (B : Finset (Fin P)) (N : ℕ) :
    let nAt (t : ℕ) := (e t-s)/D
    (((Finset.range N).filter (fun t => e t = D*nAt t+s ∧
      (⟨nAt t%P, Nat.mod_lt _ hP⟩ : Fin P) ∈ B)).card) ≤
      B.card * (e N / P + 1) := by
  dsimp only
  let nAt (t : ℕ) := (e t-s)/D
  let A := (Finset.range N).filter (fun t => e t = D*nAt t+s ∧
    (⟨nAt t%P, Nat.mod_lt _ hP⟩ : Fin P) ∈ B)
  calc
    A.card ≤ (B ×ˢ Finset.range (e N/P+1)).card := by
      apply Finset.card_le_card_of_injOn (fun t => ((⟨nAt t%P, Nat.mod_lt _ hP⟩ : Fin P), nAt t/P))
      · intro t ht
        obtain ⟨htN, han, hb⟩ := Finset.mem_filter.mp ht
        have H : nAt t ≤ e N := (Nat.div_le_self _ _).trans
          ((Nat.sub_le _ _).trans (he.monotone (Finset.mem_range.mp htN).le))
        exact Finset.mem_product.mpr ⟨hb, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right H))⟩
      · intro t ht u hu heq
        have htA := (Finset.mem_filter.mp ht).2.1
        have huA := (Finset.mem_filter.mp hu).2.1
        have H₁ := congrArg (fun w => w.1.val) heq
        have H₂ := congrArg Prod.snd heq
        have h₁ := Nat.div_add_mod (nAt t) P
        have h₂ := Nat.div_add_mod (nAt u) P
        have hE : nAt t = nAt u := by
          change nAt t % P = nAt u % P at H₁
          change nAt t / P = nAt u / P at H₂
          rw [H₁, H₂] at h₁
          exact h₁.symm.trans h₂
        apply he.injective
        rw [htA, huA, hE]
    _ = _ := by simp

/-- A single recurrent chart can choose a prime with arbitrarily small
upper-density loss from the collision phases. -/
theorem exists_prime_with_rare_chart_collisions {e : ℕ → ℕ} (he : StrictMono e) (hg : HasLinearGrowth e)
    {r D : ℕ} (p : RankPatch r)
    (hs : Function.Injective (fun i => (p.queries i).slope)) {η : ℝ} (hη : 0 < η) :
    ∃ P : ℕ, ∃ hP : P.Prime,
      (∀ a : Fin P, a ∉ affineCollisionPhases P p.queries →
        ∃ T : ℕ, Function.Injective (fun i : ℕ × Fin r =>
          ((p.onPhase D P hP.pos a).queries i.2).cell (i.1+T))) ∧
      ∀ᶠ N : ℕ in atTop,
        frequency (fun t => let n := (e t-p.residue)/D
          e t = D*n+p.residue ∧ (⟨n%P, Nat.mod_lt _ hP.pos⟩ : Fin P) ∈
            affineCollisionPhases P p.queries) N < η := by
  obtain ⟨C, hC, hlin⟩ := exists_positive_linear_bound e hg
  obtain ⟨B, hB⟩ := exists_nat_gt ((r*r : ℕ) * C / (η/2))
  obtain ⟨P, hBP, hp, hsl, _, hbad, _⟩ := exists_large_prime_affine_phases p.queries hs B
  refine ⟨P, hp, ?_, ?_⟩
  · intro a ha
    obtain ⟨T, hT⟩ := affine_phase_injective p.queries hp.pos a ha
    exact ⟨T, by simpa only [RankPatch.onPhase_cell] using hT⟩
  · have hP : (0 : ℝ) < P := by exact_mod_cast hp.pos
    have hη' : 0 < η/2 := by positivity
    have hsmall : ((r*r : ℕ) : ℝ) * C / P < η/2 := by
      apply (div_lt_iff₀ hP).mpr
      have hBP' : (B : ℝ) < P := by exact_mod_cast hBP
      simpa only [mul_comm] using (div_lt_iff₀ hη').mp (hB.trans hBP')
    have htail := (tendsto_const_div_atTop_nhds_zero_nat (((r*r : ℕ) : ℝ))).eventually
      (Iio_mem_nhds hη')
    filter_upwards [hlin, htail, eventually_ge_atTop (1 : ℕ)] with N hN htailN hNpos
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    let Bad (t : ℕ) := let n := (e t-p.residue)/D
      e t = D*n+p.residue ∧ (⟨n%P, Nat.mod_lt _ hp.pos⟩ : Fin P) ∈
        affineCollisionPhases P p.queries
    let A := (Finset.range N).filter Bad
    have hFreq : frequency Bad N = (A.card : ℝ) / N := by
      unfold frequency
      apply congrArg (fun S : Finset ℕ => (S.card : ℝ) / N)
      ext t
      simp only [A, Finset.mem_filter]
    have hCount : A.card ≤ (affineCollisionPhases P p.queries).card * (e N/P+1) := by
      have H := bad_chart_phase_count he (D := D) (s := p.residue) hp.pos
        (affineCollisionPhases P p.queries) N
      exact H
    have H := hCount.trans (Nat.mul_le_mul_right _ hbad)
    change frequency Bad N < η
    rw [hFreq]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr H) hn.le)
    have hdiv := (Nat.cast_div_le (α := ℝ) (m := e N) (n := P)).trans
      (div_le_div_of_nonneg_right hN hP.le)
    have hcalc : (((r*r : ℕ) : ℝ) * (((e N/P : ℕ) : ℝ) + 1)) / N ≤
        (((r*r : ℕ) : ℝ) * C) / P + (((r*r : ℕ) : ℝ) / N) := by
      calc
        _ ≤ ((((r*r : ℕ) : ℝ) * (C * (N : ℝ) / P + 1))) / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left hdiv _) (Nat.cast_nonneg _)) hn.le
        _ = _ := by field_simp
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcalc.trans_lt (by linarith)

end

end Agafonov.Algthermo.Order
