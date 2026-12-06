module
public import Agafonov.Algthermo.Heads.BlindStageBudget
public import Agafonov.Algthermo.Heads.BlindPhysicalExperiment
public import Agafonov.Algthermo.Heads.BlindStageRecordBudget
@[expose] public section

/-!
# Existence of a prepared stage with the full finite packet

A successful joint sample writes the source corridor,
stops at the exact prepared transport entrance, and writes
the guarded noisy target followed by a closing zero.
The same sample supplies the toggle correlation increment
and every blind record discrepancy estimate.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical BigOperators

noncomputable section

/-- For each finite packet and rational copy probability,
every sufficiently long prepared physical prefix has an
extension satisfying the simultaneous quantitative tests. -/
theorem blindPreparedPhysical_exists {m : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) (b d : ℕ) (hd : 0 < d) (hb : b ≤ d)
    (hηeq : η = (b : ℝ)/d) :
    ∃ T : ℕ, ∀ (old : ℕ → Fin 2) (N : ℕ), T ≤ N → 100 ≤ N →
      5*(toggleRun old N).2 ≤ 3*N →
      ∃ (y : ℕ → Fin 2) (E : ℕ),
        (∀ i < N, y i = old i) ∧ N < E ∧ (toggleRun y E).1 = false ∧
        5*(toggleRun y E).2 ≤ 3*E ∧ E-N ≤ 13*N ∧
        η/(2:ℝ)^20/26*((E : ℝ)-N) ≤ toggleCorrelation y E-toggleCorrelation y N ∧
        ∀ j n, N ≤ n → n ≤ E →
          |blindRecordDiscrepancy (F j) (w j) (letter j) y n-
            blindRecordDiscrepancy (F j) (w j) (letter j) y N| ≤ ε*((E : ℝ)-N) := by
  let δ := min (η/(2:ℝ)^22) (ε/8)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,B,hMB,J,hJ,hsample⟩ := blindStageJoint_exists k l F w letter δ hδ
  obtain ⟨J',hJ',hbud⟩ := blindStage_budget_scale l M B (fun j => (hMB j).2.le) η ε hη hε
  let J₀ := max J J'
  refine ⟨2*(J₀^16+5),?_⟩
  intro old N hN₀ hN hprep
  let L := N/2-5
  have hlarge : J₀^16 ≤ L := by unfold L; omega
  obtain ⟨K,hK,hscale,hscale'⟩ := blindStage_has_scale L J₀ hlarge
  have hK₂ : 2 ≤ K := hJ.trans ((le_max_left _ _).trans hK)
  have hKJ' : J' ≤ K := (le_max_right _ _).trans hK
  obtain ⟨hM,hl,hO,hcenter,hrecord⟩ := hbud K hKJ' N hscale
  let R := K^4
  let S := N/2/R+1
  let H := max (N/2) (S*R+2)
  have hS : N/2 ≤ S*R := by
    have H' := Nat.mod_add_div (N/2) R
    have hRpos : 0 < R := by
      unfold R
      exact pow_pos (by omega : 0 < K) 4
    have H'' := Nat.mod_lt (N/2) hRpos
    unfold S
    rw [Nat.add_mul,one_mul,Nat.mul_comm (N/2/R) R]
    omega
  have hH : N/2 ≤ H := le_max_left _ _
  obtain ⟨z,hraw,hocc,hvis,hcent⟩ :=
    hsample K ((le_max_left _ _).trans hK) N d b hN hscale hscale' hM hd hb old
  let src := finiteEmissionDraws z.1.2
  let transport := finiteEmissionDraws z.2
  let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
  let pilot := blindTransportPilot old src transport N
  let start := N+N/2+blindTransportCut pilot N
  let x := blindPhysicalWrittenTape k F old src transport input N R
  let y (i : ℕ) := if i = start+L then 0 else x i
  let E := start+L+1
  let C := blindStageCopyTimes k F y start R (L/16)
  have hrawEq : (fun i => (input i).2) = (blindFiniteStageStreams b z).1.1 := by
    funext i
    by_cases h : i < N/2-5
    · simp only [input,blindFiniteStageStreams,finiteEmissionDraws,dite_eq_left h]
    · simp only [input,blindFiniteStageStreams,finiteEmissionDraws,dite_eq_right h]
      rfl
  have hraw' : blindStageSupplyGood (toggleRun old N) N (((fun i => (input i).2),src),transport) := by
    rw [hrawEq]
    exact hraw
  obtain ⟨hprefix,hentrance,hphase,hpos,hE,hsize,hsupply⟩ :=
    blindPhysicalWritten_geometry k F old src transport input N R hN hprep hraw'
  have hstartN : N ≤ start := by unfold start; omega
  have hL32 : 32 ≤ L := by
    have H' := Nat.pow_le_pow_left hK₂ 16
    norm_num at H'
    exact (by omega : 32 ≤ 65536).trans (H'.trans hscale)
  have hxy (i : ℕ) (hi : i < start+L) : x i = y i := by simp only [y,ite_eq_right (ne_of_lt hi)]
  have hstart : toggleRun x start = (false,N+2) := by
    rw [blindStage_toggle_eq x y start (fun i hi => hxy i (by omega))]
    exact hentrance
  have hO' := blindStageOccupation_actual k F hF M B old b K z hocc hstart
  have hsum : (∑ j, (((Finset.range (L/16)).filter (fun i => ¬ blindRadiusAway R
      (feedbackRun (F j) y (start+16*i+7)).1 (blindSlotSource y start i))).card : ℝ)) ≤
      ((L/16 : ℕ) : ℝ)/16384 :=
    (Finset.sum_le_sum (fun j _ => hO' j)).trans hO
  let coeff := blindStagePacketCoefficient k l F w letter
  have hcent' := blindStageCentered_actual k F hF coeff hH (blindStagePacketCoefficient_abs k l F w letter)
    (blindStagePacketCoefficient_prefix k l F w letter) old b R hd (δ*(L : ℝ)) (by positivity) z hcent hstart
  have htoggle := hcent' none E (by unfold E; omega) le_rfl
  rw [← hηeq] at htoggle
  have hcor : η/(2:ℝ)^20/26*((E : ℝ)-N) ≤ toggleCorrelation y E-toggleCorrelation y N := by
    apply blindStage_correlation_gain k F y N start L R E hstartN (by unfold E; omega) hL32 hsize η hη.le hsupply hsum
    have H' := neg_le_of_abs_le htoggle
    have Hbudget : -η*(L : ℝ)/(2:ℝ)^20 ≤ -(2*(δ*(L : ℝ))+1) := by
      calc
        _ = -(η*(L : ℝ)/(2:ℝ)^20) := by ring
        _ ≤ -(2*δ*(L : ℝ)+1) := neg_le_neg hcenter
        _ = _ := by ring
    exact Hbudget.trans H'
  have hvis' := blindStageVisibility_actual k l F hF w letter old b K S hK₂ hH hS hl z hvis hstart
  have hE₀ : N < E := by unfold E start; omega
  refine ⟨y,E,hprefix,hE₀,hphase,hpos,(hsize.trans (Nat.mul_le_mul_left 13 (show N/2-5 ≤ N by omega))),hcor,?_⟩
  intro j n hn hn'
  have hc := hcent' (some j) n hn hn'
  rw [← hηeq] at hc
  have hv := hvis' j n hn hn'
  have H' := blindStageRecord_budget (F j) (w j) (letter j) y (fun i => (toggleRun y i).2)
    C N start n hstartN hn (fun i hi => (blindStageCopyTimes_bounds k F y start L R i hi).1)
    η (2*δ*(L : ℝ)+1) (3*(S : ℝ)*(K : ℝ)^3) hη.le
    (by simpa only [coeff,blindStagePacketCoefficient,mul_assoc] using hc) hv
  refine H'.trans ((hrecord j).trans ?_)
  have hlen : (L : ℝ) ≤ (E : ℝ)-N := by
    have H' : N+L ≤ E := by unfold E; omega
    exact (le_sub_iff_add_le).mpr (by exact_mod_cast (by omega : L+N ≤ E))
  exact mul_le_mul_of_nonneg_left hlen hε.le

end
end Agafonov.Algthermo.Heads
