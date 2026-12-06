module
public import Agafonov.Algthermo.Heads.BlindCorrelation
public import Agafonov.Algthermo.Heads.BlindDiagonal
public import Agafonov.Algthermo.Heads.BlindPrefixTests
public import Agafonov.Algthermo.Heads.BlindHoldNormal
@[expose] public section

/-!
# A finite extension criterion for the blind separator

The delayed diagonal of the restricted separator (§2.5) needs
one finite successful extension for each sufficiently long
prepared prefix and active packet. The same extension controls
within-stage discrepancy and adds a fixed endpoint correlation.
-/

namespace Agafonov.Algthermo.Heads

open Agafonov Algthermo Filter Multihead Topology

noncomputable section

/-- A prefix long enough for transport with an idle phase and
the required toggle position bound. -/
def blindPreparedWord (w : List (Fin 2)) : Prop :=
  let s := toggleRun (blindWordTape w) w.length
  100 ≤ w.length ∧ s.1 = false ∧ 5*s.2 ≤ 3*w.length

/-- The joint success conditions for one finite extension. -/
def blindStagePass (η : ℚ) (k : ℕ) (u v : List (Fin 2)) : Prop :=
  let x := blindWordTape v
  let d := (v.length : ℝ)-u.length
  d ≤ 13*(u.length : ℝ) ∧
  ((η : ℝ)/(2:ℝ)^20/26)*d ≤ toggleCorrelation x v.length-toggleCorrelation x u.length ∧
  ∀ t, (∃ record, t = Sum.inr record) → blindStageCode t ≤ k → ∀ n, u.length ≤ n → n ≤ v.length →
    |blindStageTestDiscrepancy t x n-blindStageTestDiscrepancy t x u.length| ≤
      (1/((k : ℝ)+1))*d

private theorem blindPreparedWord_seed (n : ℕ) :
    ∃ w, n ≤ w.length ∧ blindPreparedWord w := by
  let m := max n 100
  let w : List (Fin 2) := List.replicate (2*m) 1
  let x : ℕ → Fin 2 := fun _ => 1
  have hlen : w.length = 2*m := List.length_replicate
  have hconst (j : ℕ) : toggleRun x (2*j) = (false,0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [show 2*(j+1) = (2*j+1)+1 by omega,toggleRun,toggleRun,ih]
        rfl
  have he : prefixList x w.length = w := by
    rw [hlen]
    simp [prefixList,x,w,List.ofFn_const]
  have hz : toggleRun (blindWordTape w) w.length = (false,0) := by
    rw [blindStage_toggle_eq _ x _ (blindWordTape_eq_of_prefix w x he),hlen,hconst]
  have hm₁ : n ≤ 2*m := (le_max_left n 100).trans (show m ≤ 2*m by omega)
  have hm₂ : 100 ≤ 2*m := (le_max_right n 100).trans (show m ≤ 2*m by omega)
  refine ⟨w,hlen ▸ hm₁,?_⟩
  dsimp only [blindPreparedWord]
  rw [hz,hlen]
  exact ⟨hm₂,rfl,Nat.zero_le _⟩

/-- Uniform finite prepared-word extensions give the exact
restricted separator via the delayed diagonal. -/
theorem blindSeparator_of_prepared_extensions
    (h : ∀ η : ℚ, 0 < η → η ≤ 1/4 → ∃ threshold : ℕ → ℕ,
      ∀ k u, blindPreparedWord u → threshold k ≤ u.length →
        ∃ v, blindPreparedWord (u++v) ∧ 0 < v.length ∧ blindStagePass η k u (u++v)) :
    BlindSeparatorStatement := by
  apply blindSeparator_iff_cofinalCorrelation.mpr
  intro η hη hηmax
  obtain ⟨T,hT⟩ := h η hη hηmax
  obtain ⟨seed,hlen,hseed⟩ := blindPreparedWord_seed (T 0)
  obtain ⟨x,w,k,_,hword,hN,hpass,hk⟩ :=
    blindDelayed_prefix_chain blindPreparedWord T (blindStagePass η) seed hseed hlen hT
  let N (i : ℕ) := (w i).length
  let c := (η : ℝ)/(2:ℝ)^20/26
  have hc : 0 < c := by
    have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
    unfold c
    positivity
  have hsize : ∀ᶠ i : ℕ in atTop, (N (i+1) : ℝ)-(N i : ℝ) ≤ 13*(N i : ℝ) :=
    Eventually.of_forall (fun i => (hpass i).2.1)
  have hlocal (i n : ℕ) (hn : n ≤ N i) (t : BlindStageTest) :
      blindStageTestDiscrepancy t (blindWordTape (w i)) n = blindStageTestDiscrepancy t x n :=
    blindStageTest_prefix_eq t _ _ n (fun j hj => blindWordTape_eq_of_prefix (w i) x (hword i) j
      (hj.trans_le hn))
  have hcorr (i n : ℕ) (hn : n ≤ N i) :
      toggleCorrelation (blindWordTape (w i)) n = toggleCorrelation x n :=
    blindToggleCorrelation_prefix_eq _ _ n (fun j hj => blindWordTape_eq_of_prefix (w i) x (hword i) j
      (hj.trans_le hn))
  have hstage : ∀ᶠ i : ℕ in atTop, c*((N (i+1) : ℝ)-(N i : ℝ)) ≤
      toggleCorrelation x (N (i+1))-toggleCorrelation x (N i) := by
    refine Eventually.of_forall (fun i => ?_)
    have H := (hpass i).2.2.1
    change c*((N (i+1) : ℝ)-(N i : ℝ)) ≤ toggleCorrelation (blindWordTape (w (i+1))) (N (i+1))-
      toggleCorrelation (blindWordTape (w (i+1))) (N i) at H
    rwa [hcorr _ _ le_rfl,hcorr _ _ (hN.monotone (Nat.le_succ i))] at H
  have hrate (t : BlindStageTest) (hrecord : ∃ record, t = Sum.inr record) : Tendsto
      (fun n => blindStageTestDiscrepancy t x n/(n : ℝ)) atTop (𝓝 0) := by
    apply blindStage_prefix_rate _ N hN 13 (by norm_num) hsize
    intro ε hε
    obtain ⟨a,ha⟩ := exists_nat_one_div_lt hε
    filter_upwards [(tendsto_atTop.1 hk) (max a (blindStageCode t))] with i hi
    intro n hlow hhigh
    have H := (hpass i).2.2.2 t hrecord ((le_max_right _ _).trans hi) n hlow hhigh
    change |blindStageTestDiscrepancy t (blindWordTape (w (i+1))) n-
      blindStageTestDiscrepancy t (blindWordTape (w (i+1))) (N i)| ≤ _ at H
    rw [hlocal _ _ hhigh,hlocal _ _ (hN.monotone (Nat.le_succ i))] at H
    have haK : a+1 ≤ k i+1 := Nat.add_le_add_right ((le_max_left _ _).trans hi) 1
    have haKR : (a : ℝ)+1 ≤ (k i : ℝ)+1 := by exact_mod_cast haK
    have hε' : 1/((k i : ℝ)+1) ≤ ε :=
      (one_div_le_one_div_of_le (by positivity) haKR).trans ha.le
    exact H.trans (mul_le_mul_of_nonneg_right hε' (sub_nonneg.mpr
      (Nat.cast_le.mpr (hN.monotone (Nat.le_succ i)))))
  have hb : IsNormal x := blindIsNormal_of_holdRecordRates x (fun w a =>
    hrate (.inr ⟨1,w.length,⟨blindHoldTable,blindHoldTable_sourceBlind⟩,blindHoldWindow (x 0) w,a⟩) ⟨_,rfl⟩)
  have hl : BlindLocalNormal x := blindLocalNormal_of_testRates x
    (fun a _ F hF b _ v c => hrate (.inr ⟨a,b,⟨F,hF⟩,v,c⟩) ⟨_,rfl⟩)
  refine ⟨x,N,hb,hl,hN,hN.tendsto_atTop,?_⟩
  have H := blindStage_endpoint_rate (toggleCorrelation x) N hN c hc hstage
  have he : (((η/(2^20)/52 : ℚ) : ℝ)) = c/2 := by
    unfold c
    push_cast
    ring
  rwa [he]

end
end Agafonov.Algthermo.Heads
