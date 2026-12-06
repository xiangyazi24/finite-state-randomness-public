module
public import Agafonov.Algthermo.Heads.BlindFinitePermission
public import Agafonov.Algthermo.Heads.BlindStageScales
public import Agafonov.Algthermo.Heads.BlindWrittenPrefix
@[expose] public section

/-!
# Uniform radius occupation for the actual finite stage

The watched entrance family is finite. Every guessed entrance
has the same fair target occupation bound. Their finite union
makes the estimate valid at the actual source-dependent stop
without conditioning on that stop.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

/-- The target for a prescribed entrance tuple on the common
finite stage sample. -/
def blindFiniteStageTarget {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) (6*N)) (b R : ℕ)
    (z : BlindFiniteStageSample H N d) : ℕ → Fin 2 :=
  let src := finiteEmissionDraws z.1.2
  let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
  let raw := fun i => (input i).2
  let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
  let slots := (N/2-5)/16
  blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)

/-- A failed radius occupation estimate for some guessed
entrance and watched table. -/
def blindStageOccupationBad {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (M : Fin m → ℕ) (B : Fin m → ℝ) (b K : ℕ) : Set (BlindFiniteStageSample H N d) :=
  {z | ∃ e : ∀ j, BlindBehavioralEntrance (k j) (6*N), ∃ j : Fin m,
    let L := N/2-5
    let target := blindFiniteStageTarget k F e b (K^4) z
    ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2 <
      (blindPermissionCount (k j) (blindDriftTable (F j)) ((e j).2.1.val,(e j).2.2)
        (e j).1.val (N+2) (K^4) (L/16) (prefixList target L) : ℝ)}

/-- Class constants work simultaneously for all physical
horizons; the union cost is polynomial in the horizon. -/
theorem blindStageOccupation_uniform {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j)) :
    ∃ M : Fin m → ℕ, ∃ B : Fin m → ℝ,
      (∀ j, 0 < M j ∧ 0 < B j) ∧
      ∀ H N d b K : ℕ, 100 ≤ N → N/2 ≤ H → ∀ hd : 0 < d, b ≤ d → 0 < K →
      K^16 ≤ N/2-5 → (∀ j, M j ≤ K) →
      letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
      finiteUniformLaw (BlindFiniteStageSample H N d) (blindStageOccupationBad k F M B b K) ≤
        (Fintype.card (∀ j, BlindBehavioralEntrance (k j) (6*N)) : ℝ≥0∞)*
        ∑ j, ((1-((2 : ℝ≥0∞)⁻¹)^(M j))^K+(K^12 : ℕ)*ENNReal.ofReal ((2 : ℝ)^(-(K : ℝ)))) := by
  have H (j : Fin m) := blindFiniteStage_permission_tail k F j
  choose M hM B hB hprob using H
  refine ⟨M,B,fun j => ⟨hM j,hB j⟩,?_⟩
  intro H N d b K hN hH hd hb hK hscale hMmax
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let L := N/2-5
  let μ := finiteUniformLaw (BlindFiniteStageSample H N d)
  let E (e : ∀ j, BlindBehavioralEntrance (k j) (6*N)) (j : Fin m) : Set (BlindFiniteStageSample H N d) :=
    {z | ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2 <
      (blindPermissionCount (k j) (blindDriftTable (F j)) ((e j).2.1.val,(e j).2.2)
        (e j).1.val (N+2) (K^4) (L/16) (prefixList (blindFiniteStageTarget k F e b (K^4) z) L) : ℝ)}
  have hrow (e : ∀ j, BlindBehavioralEntrance (k j) (6*N)) (j : Fin m) :
      μ (E e j) ≤ (1-((2 : ℝ≥0∞)⁻¹)^(M j))^K+(K^12 : ℕ)*ENNReal.ofReal ((2 : ℝ)^(-(K : ℝ))) := by
    let n := L-K*M j
    have hKM : K*M j ≤ L := by
      have h₀ := Nat.mul_le_mul_left K (hMmax j)
      have h₁ : K^2 ≤ K^16 := pow_le_pow_right₀ (by omega : 1 ≤ K) (by decide)
      exact h₀.trans (by rw [← pow_two]; exact h₁.trans hscale)
    have hsum : K*M j+n = L := Nat.add_sub_of_le hKM
    let κ := ((4*K^4-1 : ℕ) : ℝ)*B j/Real.sqrt (((K^12 : ℕ) : ℝ)+1)
    have hκ : 0 ≤ κ := by
      unfold κ
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB j).le) (Real.sqrt_nonneg _)
    have hcoef : (K : ℝ)*(M j : ℝ)+2*κ*(L : ℝ)+((K^12 : ℕ) : ℝ)*((K : ℝ)+1) ≤
        ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2 :=
      blindStage_occupation_scale K L (M j) (by omega) hscale (B j) (hB j).le
    have hcoef' : ((K*M j : ℕ) : ℝ)+2*κ*n+((K^12 : ℕ) : ℝ)*((K : ℝ)+1) ≤
        ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2 := by
      have hnR : (n : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (show n ≤ L from Nat.sub_le _ _)
      have hmono := mul_le_mul_of_nonneg_left hnR (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)
      rw [Nat.cast_mul]
      exact (add_le_add_left (add_le_add_right hmono _) _).trans hcoef
    refine (measure_mono ?_).trans (hprob j H N d b hN hH hd hb e (K^4) K n (K^12)
      (by positivity) (by positivity) hsum (K : ℝ) (by positivity))
    intro z hz
    exact hcoef'.trans_lt hz
  have hsub : blindStageOccupationBad (H := H) (N := N) (d := d) k F M B b K ⊆ ⋃ e, ⋃ j, E e j := by
    rintro z ⟨e,j,h⟩
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨j,h⟩⟩
  calc
    _ ≤ ∑ e, μ (⋃ j, E e j) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _e : ∀ j, BlindBehavioralEntrance (k j) (6*N),
        ∑ j, ((1-((2 : ℝ≥0∞)⁻¹)^(M j))^K+(K^12 : ℕ)*ENNReal.ofReal ((2 : ℝ)^(-(K : ℝ)))) :=
      Finset.sum_le_sum (fun e _ => (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum (fun j _ => hrow e j)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- The actual physical stage has the uniform occupation charge,
and the closing zero preserves it. -/
theorem blindStageOccupation_actual {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (M : Fin m → ℕ) (B : Fin m → ℝ)
    (old : ℕ → Fin 2) (b K : ℕ) (z : BlindFiniteStageSample H N d)
    (hgood : z ∉ blindStageOccupationBad k F M B b K) :
    let L := N/2-5
    let src := finiteEmissionDraws z.1.2
    let transport := finiteEmissionDraws z.2
    let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
    let pilot := blindTransportPilot old src transport N
    let start := N+N/2+blindTransportCut pilot N
    let x := blindPhysicalWrittenTape k F old src transport input N (K^4)
    let y (i : ℕ) := if i = start+L then 0 else x i
    toggleRun x start = (false,N+2) →
    ∀ j, (((Finset.range (L/16)).filter (fun i => ¬ blindRadiusAway (K^4)
      (feedbackRun (F j) y (start+16*i+7)).1 (blindSlotSource y start i))).card : ℝ) ≤
      ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2 := by
  intro L src transport input pilot start x y hstart j
  have hs : start ≤ 6*N := by have H' := blindTransportCut_le pilot N; unfold start; omega
  let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hs
  obtain ⟨hpilot,_,hwrite⟩ := blindPhysicalWritten_parts k F old src transport input N (K^4)
  have he : (fun j => blindBehavioralEntranceAt (F j) x start (6*N) hs) = e := by
    funext j
    exact blindBehavioralEntrance_prefix_eq (F j) x pilot start _ hs hpilot
  have hcount := blindPermissionCount_matches (F j) (hF j) x start (K^4) (L/16) L (by omega)
  have hm : blindPermissionCount (k j) (blindDriftTable (F j)) ((e j).2.1.val,(e j).2.2)
        (e j).1.val (N+2) (K^4) (L/16) (prefixList (blindFiniteStageTarget k F e b (K^4) z) L) =
      ((Finset.range (L/16)).filter (fun i => ¬ blindRadiusAway (K^4)
        (feedbackRun (F j) x (start+16*i+7)).1 (blindSlotSource x start i))).card := by
    -- All fields of the guessed entrance agree with the actual pre-read state.
    have hwrite' : (fun i => x (start+i)) = blindFiniteStageTarget k F e b (K^4) z := hwrite
    rw [← hwrite',← he]
    change blindPermissionCount (k j) (blindDriftTable (F j)) (blindDriftStateOf (F j) x start)
      (feedbackRun (F j) x start).1 (N+2) (K^4) (L/16)
      (prefixList (fun i => x (start+i)) L) = _
    rwa [hstart] at hcount
  have hbound : (blindPermissionCount (k j) (blindDriftTable (F j)) ((e j).2.1.val,(e j).2.2)
        (e j).1.val (N+2) (K^4) (L/16) (prefixList (blindFiniteStageTarget k F e b (K^4) z) L) : ℝ) ≤
      ((M j : ℝ)+8*B j+2)*(L : ℝ)/(K : ℝ)^2 := by
    by_contra! h
    exact hgood ⟨e,j,h⟩
  rw [hm] at hbound
  have hxy (i : ℕ) (hi : i < start+L) : x i = y i := by simp only [y,ite_eq_right (ne_of_lt hi)]
  have hfilter : (Finset.range (L/16)).filter (fun i => ¬ blindRadiusAway (K^4)
      (feedbackRun (F j) y (start+16*i+7)).1 (blindSlotSource y start i)) =
      (Finset.range (L/16)).filter (fun i => ¬ blindRadiusAway (K^4)
      (feedbackRun (F j) x (start+16*i+7)).1 (blindSlotSource x start i)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    apply and_congr_right
    intro hi
    have hprefix (i' : ℕ) (hi' : i' < start+16*i+7) : x i' = y i' := hxy _ (by omega)
    unfold blindSlotSource
    rw [← blindFeedback_prefix_eq (F j) x y _ hprefix,← blindStage_toggle_eq x y _ hprefix]
  rwa [hfilter]

end
end Agafonov.Algthermo.Heads
