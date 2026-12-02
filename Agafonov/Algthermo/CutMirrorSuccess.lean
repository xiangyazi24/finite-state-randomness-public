-- Agafonov/Algthermo/CutMirrorSuccess.lean
import Agafonov.Algthermo.CutMirrorSchedule
import Agafonov.Algthermo.FiniteTurnSnapshots
import Mathlib.Data.ENNReal.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# Interpolation of mirror-stage betting costs

A uniformly positive wager table controls every incomplete stage.
The cost estimate at completed stages therefore gives strong success
rather than just success along the completed-stage subsequence.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Classical ENNReal
noncomputable section

/-- The actual pre-read probability at its own finite tape horizon. -/
def cutReadProbability (G : PushdownGambler) (x : Tape) (r : ℕ) : ℝ :=
  ((G.toPushdown.control.snapshot G.timing (prefixList x r) r).map
    (fun c => ((G.bet c.state c.top).weight (x r) : ℝ))).getD 0

/-- Total snapshots make the mass a product of probabilities indexed
by the physical read rank, for either timing convention. -/
theorem cutReadProbability_mass (G : PushdownGambler) (x : Tape)
    (hd : ∀ n,G.toPushdown.control.Defined G.timing (prefixList x n))
    (n : ℕ) :
    G.wordMass (prefixList x n)=∏ r ∈ Finset.range n,cutReadProbability G x r := by
  unfold PushdownGambler.wordMass mass
  rw [if_pos (hd n)]
  calc
    _=∏ i : Fin (prefixList x n).length,cutReadProbability G x i.val := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : i.val≤n :=
        i.isLt.le.trans (le_of_eq (prefix_length x n))
      have hletter : (prefixList x n).get i=x i.val := by simp [prefixList]
      rw [hletter]
      exact congrArg
        (fun o : Option G.toPushdown.Config =>
          (o.map (fun c => ((G.bet c.state c.top).weight (x i.val):ℝ))).getD 0)
        (Control.snapshot_window_eq G.toPushdown.control G.timing x
          n i.val i.val hi le_rfl)
    _=∏ i : Fin n,cutReadProbability G x i.val :=
      congrArg (fun k : ℕ => ∏ i : Fin k,cutReadProbability G x i.val)
        (prefix_length x n)
    _=_ := (Finset.prod_range (cutReadProbability G x)).symm

/-- Every positive rational table has a common positive lower bound.
The minimum is taken over all control states, top symbols and bits. -/
theorem pushdown_positive_wager_floor (G : PushdownGambler)
    (hpos : ∀ q a b,0<((G.bet q a).weight b : ℝ)) :
    ∃ β : ℝ,0<β ∧ β≤1 ∧ ∀ q a b,β≤((G.bet q a).weight b : ℝ) := by
  let I := Fin G.states × Fin G.symbols × Bit
  let f (i : I) : ℝ := ((G.bet i.1 i.2.1).weight i.2.2 : ℝ)
  let S := (Finset.univ : Finset I).image f
  let i : I := (G.start.state,G.start.top,0)
  have hi : f i∈S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hS : S.Nonempty := ⟨f i,hi⟩
  let β := S.min' hS
  have hβmem : β∈S := S.min'_mem hS
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hβmem
  have hβ : 0<β := by
    rw [← hj]
    exact hpos j.1 j.2.1 j.2.2
  have hle (q : Fin G.states) (a : Fin G.symbols) (b : Bit) :
      β≤((G.bet q a).weight b : ℝ) :=
    S.min'_le _ (Finset.mem_image.mpr ⟨(q,a,b),Finset.mem_univ _,rfl⟩)
  have hone : ((G.bet i.1 i.2.1).weight i.2.2 : ℝ)≤1 := by
    exact_mod_cast wager_weight_le_one (G.bet i.1 i.2.1) i.2.2
  exact ⟨β,hβ,(hle i.1 i.2.1 i.2.2).trans hone,hle⟩

theorem cutReadProbability_lower (G : PushdownGambler) (x : Tape)
    (hd : ∀ n,G.toPushdown.control.Defined G.timing (prefixList x n))
    (β : ℝ) (hβ : ∀ q a b,β≤((G.bet q a).weight b : ℝ)) (r : ℕ) :
    β≤cutReadProbability G x r := by
  have H := hd r r (by simp)
  cases hs : G.toPushdown.control.snapshot G.timing (prefixList x r) r with
  | none => simp [hs] at H
  | some c =>
      unfold cutReadProbability
      rw [hs]
      exact hβ c.state c.top (x r)

theorem cutReadProbability_mass_pos (G : PushdownGambler) (x : Tape)
    (hd : ∀ n,G.toPushdown.control.Defined G.timing (prefixList x n))
    (β : ℝ) (hβ : 0<β)
    (hbet : ∀ q a b,β≤((G.bet q a).weight b : ℝ)) (n : ℕ) :
    0<G.wordMass (prefixList x n) := by
  rw [cutReadProbability_mass G x hd n]
  exact Finset.prod_pos (fun r _ => hβ.trans_le
    (cutReadProbability_lower G x hd β hbet r))

/-- A finite continuation loses at most one factor of the common
positive wager floor for each additional read. -/
theorem cutReadProbability_mass_extension (G : PushdownGambler) (x : Tape)
    (hd : ∀ n,G.toPushdown.control.Defined G.timing (prefixList x n))
    (β : ℝ) (hβ : 0<β)
    (hbet : ∀ q a b,β≤((G.bet q a).weight b : ℝ)) (n k : ℕ) :
    G.wordMass (prefixList x n)*β^k≤G.wordMass (prefixList x (n+k)) := by
  rw [cutReadProbability_mass G x hd (n+k),Finset.prod_range_add,
    ← cutReadProbability_mass G x hd n]
  apply mul_le_mul_of_nonneg_left _ (cutReadProbability_mass_pos G x hd β hβ hbet n).le
  calc
    β^k=∏ _r ∈ Finset.range k,β := by simp
    _≤_ := Finset.prod_le_prod (fun _ _ => hβ.le)
      (fun r _ => cutReadProbability_lower G x hd β hbet (n+r))

/-- The physical read cost uses the mass of the full word, with no
assumption that the sequence is successful at any exponent. -/
def cutReadCost (G : PushdownGambler) (x : Tape) (n : ℕ) : ℝ :=
  logBits (1/G.wordMass (prefixList x n))

theorem cutReadCost_extension (G : PushdownGambler) (x : Tape)
    (hd : ∀ n,G.toPushdown.control.Defined G.timing (prefixList x n))
    (β : ℝ) (hβ : 0<β)
    (hbet : ∀ q a b,β≤((G.bet q a).weight b : ℝ)) (n k : ℕ) :
    cutReadCost G x (n+k)≤cutReadCost G x n+
      logBits (1/β)*(k:ℝ) := by
  have hp := cutReadProbability_mass_pos G x hd β hβ hbet n
  have H := Real.log_le_log (mul_pos hp (pow_pos hβ _))
    (cutReadProbability_mass_extension G x hd β hβ hbet n k)
  rw [Real.log_mul hp.ne' (pow_ne_zero _ hβ.ne'),Real.log_pow] at H
  unfold cutReadCost logBits
  simp only [one_div,Real.log_inv]
  calc
    _≤ -(Real.log (G.wordMass (prefixList x n))+(k:ℝ)*Real.log β)/Real.log 2 :=
      div_le_div_of_nonneg_right (neg_le_neg H)
        (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    _=_ := by ring

private theorem cutCost_constant_div (D : ℝ) :
    Tendsto (fun n : ℕ => D/(n:ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul D

/-- An endpoint cost bound with a fixed intercept and a uniform
linear continuation bound yield the same asymptotic upper rate at
every physical horizon. -/
theorem cutHorizon_cost_eventually_le (f : ℕ → ℝ) (ρ C D : ℝ)
    (hρ : 0≤ρ) (hC : 0≤C) (J₀ : ℕ)
    (hend : ∀ J≥J₀,f (cutHorizon J)≤ρ*(cutHorizon J:ℝ)+D)
    (hext : ∀ n k,f (n+k)≤f n+C*(k:ℝ))
    {s : ℝ} (hs : ρ<s) :
    ∀ᶠ n : ℕ in atTop,f n≤s*(n:ℝ) := by
  let ε := (s-ρ)/2
  have hε : 0<ε := half_pos (sub_pos.mpr hs)
  have hgap : Tendsto
      (fun J : ℕ => C*((2*(cutSize (J+1):ℝ))/(cutHorizon J:ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using cutHorizon_relative.const_mul C
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (hgap.eventually (eventually_lt_nhds hε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((cutCost_constant_div D).eventually (eventually_lt_nhds hε))
  let K' := max J₀ (max K 1)
  filter_upwards [eventually_ge_atTop (max N (cutHorizon K'))] with n hn
  obtain ⟨J,hJn,hnJ⟩ := cutHorizon_bracket n
  have hKJ : K'≤J := cutHorizon_bracket_index
    ((le_max_right N (cutHorizon K')).trans hn) hnJ
  have hJ₀ : J₀≤J := (le_max_left _ _).trans hKJ
  have hKJ' : K≤J :=
    (le_max_left K 1).trans ((le_max_right J₀ (max K 1)).trans hKJ)
  have hJpos : 0<J := Nat.zero_lt_one.trans_le
    ((le_max_right K 1).trans ((le_max_right J₀ (max K 1)).trans hKJ))
  have hHpos : (0:ℝ)<cutHorizon J :=
    Nat.cast_pos.mpr (hJpos.trans_le (cutHorizon_ge_rank J))
  have hnpos : (0:ℝ)<n := hHpos.trans_le (Nat.cast_le.mpr hJn)
  have hD : D≤ε*(n:ℝ) :=
    ((div_lt_iff₀ hnpos).mp (hN n ((le_max_left _ _).trans hn))).le
  have hstage : C*(2*(cutSize (J+1):ℝ))≤ε*(cutHorizon J:ℝ) := by
    have H := hK J hKJ'
    rw [← mul_div_assoc] at H
    exact ((div_lt_iff₀ hHpos).mp H).le
  have hlen : n-cutHorizon J≤2*cutSize (J+1) := by
    rw [cutHorizon_succ] at hnJ
    omega
  have hlenR : ((n-cutHorizon J:ℕ):ℝ)≤2*(cutSize (J+1):ℝ) := by
    exact_mod_cast hlen
  have hfrag : C*((n-cutHorizon J:ℕ):ℝ)≤ε*(n:ℝ) :=
    (mul_le_mul_of_nonneg_left hlenR hC).trans
      (hstage.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJn) hε.le))
  calc
    f n=f (cutHorizon J+(n-cutHorizon J)) :=
      congrArg f (Nat.add_sub_of_le hJn).symm
    _≤f (cutHorizon J)+C*((n-cutHorizon J:ℕ):ℝ) := hext _ _
    _≤ρ*(cutHorizon J:ℝ)+D+C*((n-cutHorizon J:ℕ):ℝ) :=
      add_le_add (hend J hJ₀) le_rfl
    _≤ρ*(n:ℝ)+ε*(n:ℝ)+ε*(n:ℝ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJn) hρ) hD) hfrag
    _=s*(n:ℝ) := by dsimp only [ε]; ring

/-- A uniform strict margin in logarithmic cost gives strong success
for a positive mass. -/
theorem storageStrongSuccess_of_cost (μ : Mass) (x : Tape)
    (hpos : ∀ n,0<μ (prefixList x n)) (u s : ℝ) (hus : u<s)
    (hcost : ∀ᶠ n : ℕ in atTop,
      logBits (1/μ (prefixList x n))≤u*(n:ℝ)) :
    succeeds true μ s x := by
  change Tendsto (fun n : ℕ => gale μ s (prefixList x n)) atTop atTop
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  let a := Real.log 2*(s-u)
  have ha : 0<a := mul_pos hlog (sub_pos.mpr hus)
  have hlin : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (b/a))] with n hn
    exact ((div_le_iff₀ ha).mp hn).trans_eq (mul_comm _ _)
  have hpow : Tendsto (fun n : ℕ => (2:ℝ)^((s-u)*(n:ℝ))) atTop atTop := by
    apply (Real.tendsto_exp_atTop.comp hlin).congr
    intro n
    change Real.exp (a*(n:ℝ))=(2:ℝ)^((s-u)*(n:ℝ))
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact congrArg Real.exp (mul_assoc (Real.log 2) (s-u) (n:ℝ))
  apply tendsto_atTop_mono' atTop _ hpow
  filter_upwards [hcost] with n hn
  have H : Real.log (1/μ (prefixList x n))≤u*(n:ℝ)*Real.log 2 :=
    (div_le_iff₀ hlog).mp hn
  rw [one_div,Real.log_inv] at H
  have hneg : -(u*(n:ℝ)*Real.log 2)≤Real.log (μ (prefixList x n)) := by
    simpa only [neg_neg] using neg_le_neg H
  have hmass : (2:ℝ)^(-u*(n:ℝ))≤μ (prefixList x n) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
      (hpos n)).mp
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
    calc
      _= -(u*(n:ℝ)*Real.log 2) := by ring
      _≤_ := hneg
  calc
    (2:ℝ)^((s-u)*(n:ℝ))=(2:ℝ)^(s*(n:ℝ))*(2:ℝ)^(-u*(n:ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      ring
    _≤(2:ℝ)^(s*(n:ℝ))*μ (prefixList x n) :=
      mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg (by norm_num) _)
    _=gale μ s (prefixList x n) := by rw [gale,prefix_length]

/-- Positive rational wagers and a completed-stage cost estimate
are sufficient for strong success on the cut mirror. This isolates
the estimate needed from a concrete macro implementation. -/
theorem cutMirror_strong_of_endpoint_cost (G : PushdownGambler)
    (hd : ∀ n,G.toPushdown.control.Defined G.timing (prefixList cutMirrorTape n))
    (hbet : ∀ q a b,0<((G.bet q a).weight b:ℝ))
    (ρ D : ℝ) (hρ : 0≤ρ) (J₀ : ℕ)
    (hend : ∀ J≥J₀,cutReadCost G cutMirrorTape (cutHorizon J)≤
      ρ*(cutHorizon J:ℝ)+D) {s : ℝ} (hs : ρ<s) :
    succeeds true G.wordMass s cutMirrorTape := by
  obtain ⟨β,hβ,hβone,hfloor⟩ := pushdown_positive_wager_floor G hbet
  let C := logBits (1/β)
  have hC : 0≤C := by
    dsimp only [C,logBits]
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ hβ).mpr (by
      rw [one_mul]
      exact hβone))) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  obtain ⟨u,hu,hus⟩ := exists_between hs
  have hcost := cutHorizon_cost_eventually_le
    (cutReadCost G cutMirrorTape) ρ C D hρ hC J₀ hend
    (cutReadCost_extension G cutMirrorTape hd β hβ hfloor) hu
  exact storageStrongSuccess_of_cost G.wordMass cutMirrorTape
    (cutReadProbability_mass_pos G cutMirrorTape hd β hβ hfloor) u s hus hcost

/-- Strong success implies ordinary success for the same mass and
the same exponent. -/
theorem storageSuccess_of_strong (μ : Mass) (s : ℝ) (x : Tape)
    (h : succeeds true μ s x) : succeeds false μ s x := by
  change Tendsto (fun n : ℕ => gale μ s (prefixList x n)) atTop atTop at h
  change ∀ B : ℝ,∃ n : ℕ,B≤gale μ s (prefixList x n)
  intro B
  exact (tendsto_atTop.1 h B).exists

/-- A witnessed nonnegative success exponent bounds the real
dimension, regardless of the timing or boundedness convention. -/
theorem pushdownDimension_le_success (G : PushdownGambler)
    (τ : Timing) (bounded strong : Bool) (hG : G.InClass τ bounded)
    (x : Tape) (s : ℝ) (hs : 0≤s) (hwin : succeeds strong G.wordMass s x) :
    pdDim τ bounded strong x≤s := by
  have H : extendedDim strong (pdMasses τ bounded) x≤ENNReal.ofReal s := by
    unfold extendedDim
    apply sInf_le
    exact ⟨s,G.wordMass,⟨G,hG,rfl⟩,hs,hwin,rfl⟩
  have K := ENNReal.toReal_mono (show ENNReal.ofReal s≠⊤ by simp) H
  simpa only [pdDim,dimension,ENNReal.toReal_ofReal hs] using K

/-- A positive, total, class-qualified gambler with the endpoint
bound supplies the same upper dimension bound in both success modes. -/
theorem cutMirrorDimension_le_endpoint_rate (G : PushdownGambler)
    (τ : Timing) (bounded : Bool) (hG : G.InClass τ bounded)
    (hd : ∀ n,G.toPushdown.control.Defined G.timing (prefixList cutMirrorTape n))
    (hbet : ∀ q a b,0<((G.bet q a).weight b:ℝ))
    (ρ D : ℝ) (hρ : 0≤ρ) (J₀ : ℕ)
    (hend : ∀ J≥J₀,cutReadCost G cutMirrorTape (cutHorizon J)≤
      ρ*(cutHorizon J:ℝ)+D) (strong : Bool) :
    pdDim τ bounded strong cutMirrorTape≤ρ := by
  apply le_of_not_gt
  intro h
  obtain ⟨s,hs,hslt⟩ := exists_between h
  have hwin := cutMirror_strong_of_endpoint_cost G hd hbet ρ D hρ J₀ hend hs
  have hmode : succeeds strong G.wordMass s cutMirrorTape := by
    cases strong with
    | false => exact storageSuccess_of_strong G.wordMass s cutMirrorTape hwin
    | true => exact hwin
  exact (not_le_of_gt hslt) (pushdownDimension_le_success G τ bounded strong hG cutMirrorTape s
    (hρ.trans hs.le) hmode)

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.cutReadProbability_mass
#print axioms Agafonov.Algthermo.Storage.pushdown_positive_wager_floor
#print axioms Agafonov.Algthermo.Storage.cutReadProbability_lower
#print axioms Agafonov.Algthermo.Storage.cutReadProbability_mass_pos
#print axioms Agafonov.Algthermo.Storage.cutReadProbability_mass_extension
#print axioms Agafonov.Algthermo.Storage.cutReadCost_extension
#print axioms Agafonov.Algthermo.Storage.cutHorizon_cost_eventually_le
#print axioms Agafonov.Algthermo.Storage.storageStrongSuccess_of_cost
#print axioms Agafonov.Algthermo.Storage.cutMirror_strong_of_endpoint_cost
#print axioms Agafonov.Algthermo.Storage.storageSuccess_of_strong
#print axioms Agafonov.Algthermo.Storage.pushdownDimension_le_success
#print axioms Agafonov.Algthermo.Storage.cutMirrorDimension_le_endpoint_rate
