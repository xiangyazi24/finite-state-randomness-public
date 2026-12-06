module
public import Agafonov.Algthermo.Heads.BlindCenteredPhysical
@[expose] public section

/-!
# Simultaneous maximal centered tests for the finite packet

The same finite sample is tested against the toggle
coefficient and every active blind record coefficient.
The two maximal scores are controlled before the physical
endpoints and target cutoffs are used.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

/-- A failed centered pilot or target maximum in the finite test packet. -/
def blindStageCenteredBad {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    {I : Type*} (coeff : I → (ℕ → Fin 2) → ℕ → ℝ) (hH : N/2 ≤ H)
    (old : ℕ → Fin 2) (b R : ℕ) (V : ℝ) : Set (BlindFiniteStageSample H N d) :=
  {z | ∃ j : I,
    let pilot := blindTransportPilot old (finiteEmissionDraws z.1.2) (finiteEmissionDraws z.2) N
    (∃ n ≤ N/2+4*N, V < |∑ i ∈ Finset.range n, coeff j pilot (N+i)*bitSign (pilot (N+i))|) ∨
    (∃ n ≤ N/2-5, V < |blindFiniteTargetTrace k F hH old b R (coeff j) z n|)}

/-- The centered packet failure probability is the sum of the
two finite maximal tails times the packet's cardinality. -/
theorem blindStageCentered_uniform {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    {I : Type*} [Fintype I] (coeff : I → (ℕ → Fin 2) → ℕ → ℝ) (hH : N/2 ≤ H)
    (habs : ∀ j x n, |coeff j x n| ≤ 1)
    (hpref : ∀ j x y n, (∀ i < n, x i = y i) → coeff j x n = coeff j y n)
    (old : ℕ → Fin 2) (b R : ℕ) (hd : 0 < d) (hb : b ≤ d) (V : ℝ) (hV : 0 < V) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    let D := N/2+4*N
    let L := N/2-5
    finiteUniformLaw (BlindFiniteStageSample H N d) (blindStageCenteredBad k F coeff hH old b R V) ≤
      (Fintype.card I : ℝ≥0∞)*
        ((2*(D+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ))))+
          (2*(L+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(8*(L : ℝ))))) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro D L
  let μ := finiteUniformLaw (BlindFiniteStageSample H N d)
  let A (j : I) : Set (BlindFiniteStageSample H N d) := {z |
    let pilot := blindTransportPilot old (finiteEmissionDraws z.1.2) (finiteEmissionDraws z.2) N
    ∃ n ≤ D, V < |∑ i ∈ Finset.range n, coeff j pilot (N+i)*bitSign (pilot (N+i))|}
  let B (j : I) : Set (BlindFiniteStageSample H N d) := {z | ∃ n ≤ L,
    V < |blindFiniteTargetTrace k F hH old b R (coeff j) z n|}
  let p := (2*(D+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ))))
  let q := (2*(L+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(8*(L : ℝ))))
  have ha (j : I) : μ (A j) ≤ p :=
    blindFinitePilot_centered_tail hH hd old (coeff j) (habs j) (hpref j) V hV
  have hb' (j : I) : μ (B j) ≤ q :=
    blindFiniteTarget_centered_tail k F hH old hd b R hb (coeff j) (habs j) V hV
  have hsub : blindStageCenteredBad k F coeff hH old b R V ⊆ ⋃ j, A j ∪ B j := by
    rintro z ⟨j,h⟩
    exact Set.mem_iUnion.mpr ⟨j,h⟩
  calc
    _ ≤ ∑ j, μ (A j ∪ B j) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _j : I, (p+q) := Finset.sum_le_sum (fun j _ =>
      (measure_union_le _ _).trans (add_le_add (ha j) (hb' j)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,p,q]

/-- On a good centered event every actual cutoff of the closed stage
has the same centered budget. -/
theorem blindStageCentered_actual {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) {I : Type*} (coeff : I → (ℕ → Fin 2) → ℕ → ℝ) (hH : N/2 ≤ H)
    (habs : ∀ j x n, |coeff j x n| ≤ 1)
    (hpref : ∀ j x y n, (∀ i < n, x i = y i) → coeff j x n = coeff j y n)
    (old : ℕ → Fin 2) (b R : ℕ) (hd : 0 < d) (V : ℝ) (hV : 0 ≤ V)
    (z : BlindFiniteStageSample H N d) (hgood : z ∉ blindStageCenteredBad k F coeff hH old b R V) :
    let L := N/2-5
    let src := finiteEmissionDraws z.1.2
    let transport := finiteEmissionDraws z.2
    let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
    let pilot := blindTransportPilot old src transport N
    let start := N+N/2+blindTransportCut pilot N
    let x := blindPhysicalWrittenTape k F old src transport input N R
    let y (i : ℕ) := if i = start+L then 0 else x i
    let C := blindStageCopyTimes k F y start R (L/16)
    let η := (b : ℝ)/d
    toggleRun x start = (false,N+2) →
    ∀ j n, N ≤ n → n ≤ start+L+1 →
      |∑ i ∈ Finset.Ico N n, coeff j y i*
        (bitSign (y i)-blindSignedMean η y (fun i => (toggleRun y i).2) (fun i => i ∈ C) i)| ≤ 2*V+1 := by
  intro L src transport input pilot start x y C η hstart j n hn hn'
  have hp (n : ℕ) (hn : n ≤ N/2+4*N) :
      |∑ i ∈ Finset.range n, coeff j pilot (N+i)*bitSign (pilot (N+i))| ≤ V := by
    by_contra! h
    exact hgood ⟨j,Or.inl ⟨n,hn,h⟩⟩
  have ht (n : ℕ) (hn : n ≤ L) : |blindFiniteTargetTrace k F hH old b R (coeff j) z n| ≤ V := by
    by_contra! h
    exact hgood ⟨j,Or.inr ⟨n,hn,h⟩⟩
  exact blindFiniteCentered_physical k F hF hH hd old b R (coeff j) (habs j) (hpref j) z V hV
    hstart hp ht n hn hn'

end
end Agafonov.Algthermo.Heads
