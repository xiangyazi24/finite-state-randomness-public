import Agafonov.Algthermo.AdaptiveTrialGambler
import Agafonov.Algthermo.AdaptiveTrailerSteering
import Agafonov.Algthermo.AdaptiveLagRecurrence

/-!
# Positive density of recurrent adaptive states

A sparse target vertex and linearly many arrival candidates yield
a one-trailer gambler with positive exponential growth along a
cofinal sequence of horizons. The bounded clock cases reduce to
finite automata on a normal tape.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators Classical
noncomputable section

/-- A linear logarithmic reward minus a fixed multiple of a sparse
visit count gives a cofinal exponential gain. -/
theorem exponentialGain_of_sparseVisit_cost (V : ℕ → Prop)
    (hV : ¬ PositiveDensity V) (d : ℕ → ℝ) (hpos : ∀ n, 0<d n)
    (A E C : ℝ) (hA : 0<A) (hE : 0≤E)
    (hbound : ∀ᶠ n : ℕ in atTop,
      A*(n : ℝ)-E*(retained V n : ℝ)+C≤Real.log (d n)) :
    ExponentialGain d := by
  obtain ⟨u,hu,_,hlim⟩ := sparseFrequency_subsequence hV
  let ε := A/4/(E+1)
  have he : 0<E+1 := add_pos_of_nonneg_of_pos hE zero_lt_one
  have hε : 0<ε := div_pos (div_pos hA (by norm_num)) he
  have heps : E*ε≤A/4 := by
    calc
      E*ε≤(E+1)*ε := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hε.le
      _ = A/4 := by
        dsimp [ε]
        rw [mul_comm,div_mul_cancel₀ _ he.ne']
  obtain ⟨J,hJ⟩ := exists_nat_gt (4*|C|/A)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hbound
  have hsmall : ∀ᶠ j : ℕ in atTop, frequency V (u j)<ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨I,hI⟩ := eventually_atTop.mp hsmall
  have hu' : ∀ j, j≤u j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        exact Nat.succ_le_of_lt (ih.trans_lt (hu (Nat.lt_succ_self j)))
  refine ⟨Real.exp (A/2), ?_, ?_⟩
  · rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_pos hA (by norm_num))
  intro N
  let j := max I (max K (max N (max J 1)))
  let n := u j
  have hjI : I≤j := le_max_left _ _
  have hjK : K≤j := (le_max_left K _).trans (le_max_right I _)
  have hjN : N≤j := (le_max_left N _).trans
    ((le_max_right K _).trans (le_max_right I _))
  have hjJ : J≤j := (le_max_left J 1).trans
    ((le_max_right N _).trans ((le_max_right K _).trans (le_max_right I _)))
  have hjone : 1≤j := (le_max_right J 1).trans
    ((le_max_right N _).trans ((le_max_right K _).trans (le_max_right I _)))
  have hnpos : (0 : ℝ)<n := Nat.cast_pos.mpr
    (Nat.zero_lt_one.trans_le (hjone.trans (hu' j)))
  have hnJ : J≤n := hjJ.trans (hu' j)
  have hfreq := hI j hjI
  change frequency V n<ε at hfreq
  rw [frequency_eq_retained] at hfreq
  have hv : (retained V n : ℝ)≤ε*(n : ℝ) :=
    ((div_lt_iff₀ hnpos).mp hfreq).le
  have hcost : E*(retained V n : ℝ)≤A*(n : ℝ)/4 := by
    calc
      _ ≤ E*(ε*(n : ℝ)) := mul_le_mul_of_nonneg_left hv hE
      _ = (E*ε)*(n : ℝ) := by ring
      _ ≤ (A/4)*(n : ℝ) := mul_le_mul_of_nonneg_right heps hnpos.le
      _ = _ := by ring
  have hconst : -(A*(n : ℝ)/4)≤C := by
    have hjr : 4*|C|/A≤(n : ℝ) :=
      hJ.le.trans (by exact_mod_cast hnJ)
    have hc : |C|≤A*(n : ℝ)/4 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ)<4)).mpr
      calc
        abs C * 4 = 4 * abs C := mul_comm _ _
        _ ≤ (n : ℝ)*A := (div_le_iff₀ hA).mp hjr
        _ = _ := mul_comm _ _
    exact (neg_le_neg hc).trans (neg_abs_le C)
  have hrate : (A/2)*(n : ℝ)≤Real.log (d n) := by
    calc
      _ = A*(n : ℝ)-A*(n : ℝ)/4 + -(A*(n : ℝ)/4) := by ring
      _ ≤ A*(n : ℝ)-E*(retained V n : ℝ)+C :=
        add_le_add (sub_le_sub_left hcost _) hconst
      _ ≤ _ := hK n (hjK.trans (hu' j))
  refine ⟨n,hjN.trans (hu' j),?_⟩
  calc
    (Real.exp (A/2))^n=Real.exp ((A/2)*(n : ℝ)) := by
      rw [mul_comm,Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log (d n)) := Real.exp_le_exp.mpr hrate
    _ = d n := Real.exp_log (hpos n)

/-- Positive-density candidates and a sparse target bound imply an
exponential winner for the actual one-trailer trial controller. -/
theorem trialCandidates_exponentialGain {b q M : ℕ}
    (hb : 2≤b) (hM : 0<M)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (L K : ℕ) (hK : 0<K)
    (hfit : G.position x K 0+(L+1)≤K)
    (U : List (Fin b)) (W : Fin q → Fin M → Fin b)
    (V : ℕ → Prop) (hV : ¬ PositiveDensity V)
    (hP : PositiveDensity (trialCandidate G x L K U))
    (hword : ∀ t, trialCandidate G x L K U t →
      (∀ j : Fin M, x (t+j.val)=W (G.betState x t) j) →
      ∃ j≤M, V (t+j)) :
    ∃ r, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin r) 1,
      ExponentialGain (fun n => H.finiteNormalizedCapital (prefixList x n)) := by
  classical
  let P := trialCandidate G x L K U
  let p := trialPlan hM W P (G.betState x) x
  let m := trialMemoryRun hM W P (G.betState x) x
  let F : ℕ → Prop := fun t => trialFinishes (p t)
  let B : ℕ → Prop := fun t => trialFails W (p t) (x t)
  let g := Real.log (trialBalance b M M false : ℝ)
  let d := Real.log (trialBalance b M M true : ℝ)-g
  let e := |d|
  have hg : 0<g := Real.log_pos (by
    exact_mod_cast trialBalance_good_gt_one hb hM)
  have hMR : (0 : ℝ)<M := Nat.cast_pos.mpr hM
  obtain ⟨δ,hδ,hδbound⟩ := positiveDensity_retained_lower P hP
  obtain ⟨r,H,hpos,C,hcap⟩ := exists_trialLogCapital hb hM G x L K hK hfit U W
  have hfail (t : ℕ) (ht : B t) : F t := by
    obtain ⟨z,hz,he,_⟩ := ht
    exact ⟨z,hz,he⟩
  have hcharge (n : ℕ) : retained B n≤2*retained V (n+1) := by
    apply retained_disjoint_window_charge B V M n hM
    · intro t u htu ht hu
      exact trialCompletion_spacing hM W P (G.betState x) x t u htu
        (hfail t ht) (hfail u hu)
    · intro t _ ht
      obtain ⟨a,ha,hPa,hw⟩ := trialFails_word hM W P (G.betState x) x t ht
      obtain ⟨j,hj,hv⟩ := hword a hPa hw
      exact ⟨a+j,by omega,by omega,hv⟩
  let A := δ*g/(M : ℝ)
  have hA : 0<A := div_pos (mul_pos hδ hg) hMR
  refine ⟨r,H,exponentialGain_of_sparseVisit_cost V hV _ hpos
    A (2*e) (C-g-2*e) hA (mul_nonneg (by norm_num) (abs_nonneg d)) ?_⟩
  filter_upwards [hδbound,eventually_ge_atTop K] with n hn hkn
  have hc : retained P n≤M*retained F n+trialProgress (m n) :=
    trialCompleted_count_lower hM W P (G.betState x) x n
  have hpr : trialProgress (m n)<M := trialProgress_lt hM _
  have hc' : (retained P n : ℝ)≤(M : ℝ)*(retained F n : ℝ)+(M : ℝ) := by
    exact_mod_cast (hc.trans (Nat.add_le_add_left hpr.le _))
  have hT : δ*(n : ℝ)/(M : ℝ)-1≤(retained F n : ℝ) := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hMR).mpr
    calc
      _ ≤ (M : ℝ)*(retained F n : ℝ)+(M : ℝ) := hn.trans hc'
      _ = _ := by ring
  have hgood : A*(n : ℝ)-g≤(retained F n : ℝ)*g := by
    calc
      _ = (δ*(n : ℝ)/(M : ℝ)-1)*g := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT hg.le
  have hvisit : retained V (n+1)≤retained V n+1 := by
    rw [retained_succ]
    split <;> omega
  have hbcount : (retained B n : ℝ)≤2*((retained V n : ℝ)+1) := by
    exact_mod_cast ((hcharge n).trans (Nat.mul_le_mul_left 2 hvisit))
  have hbad : -(2*((retained V n : ℝ)+1)*e)≤(retained B n : ℝ)*d := by
    calc
      _ ≤ -((retained B n : ℝ)*e) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hbcount (abs_nonneg d))
      _ = (retained B n : ℝ)*(-e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le d) (Nat.cast_nonneg _)
  have hlog : C+(retained F n : ℝ)*g+(retained B n : ℝ)*d≤
      Real.log (H.finiteNormalizedCapital (prefixList x n)) := hcap n hkn
  calc
    A*(n : ℝ)-(2*e)*(retained V n : ℝ)+(C-g-2*e) =
      C+(A*(n : ℝ)-g)+ -(2*((retained V n : ℝ)+1)*e) := by ring
    _ ≤ C+(retained F n : ℝ)*g+(retained B n : ℝ)*d :=
      add_le_add (add_le_add le_rfl hgood) hbad
    _ ≤ _ := hlog

/-- A sparse recurrent trailer vertex with both clocks unbounded
produces an exponential winner on a normal tape. -/
theorem sparseTrailerVertex_exponentialGain {b q : ℕ}
    (hb : 2≤b) (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (hx : IsNormal x) (v : Fin q × Fin b)
    (hun : ∀ K, ∃ n, K≤G.position x n 0)
    (hgap : ¬ ∃ B, ∀ n, trailerGap G x n≤B)
    (hr : ∀ K, ∃ n≥K, trailerVertex G x n=v)
    (hs : ¬ PositiveDensity (fun n => trailerVertex G x n=v)) :
    ∃ r, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin r) 1,
      ExponentialGain (fun n => H.finiteNormalizedCapital (prefixList x n)) := by
  classical
  obtain ⟨U,M,hU,hM,hsteer⟩ :=
    exists_actual_trailer_steering G x v hun hr v.2
  choose w hwlen hw using hsteer
  let W (s : Fin q) (i : Fin M) : Fin b :=
    (w s).get (Fin.cast (hwlen s).symm i)
  have hword (s : Fin q) : List.ofFn (W s)=w s := by
    apply List.ext_getElem
    · simp [hwlen s]
    · intro i hi hj
      simp [W]
  let L := U.length-1
  have hUlen : U.length=L+1 := by
    have hlen : 0 < U.length := by
      cases U with
      | nil => exact (hU rfl).elim
      | cons a us => exact Nat.succ_pos us.length
    dsimp [L]
    omega
  obtain ⟨K₀,hK₀⟩ := unboundedMonotoneClock (trailerGap_monotone G x)
    hgap (L+1)
  let K := max K₀ 1
  have hK : 0<K := Nat.zero_lt_one.trans_le (le_max_right _ _)
  have hfit : G.position x K 0+(L+1)≤K := by
    have h := hK₀ K (le_max_left _ _)
    change L+1≤K-G.position x K 0 at h
    have hp := G.position_le x K 0
    omega
  have hd : PositiveDensity (trialCandidate G x L K U) :=
    trailerWindowArrival_positiveDensity hb G x hx hun L K U hUlen
  apply trialCandidates_exponentialGain hb hM G x L K hK hfit U W
    (fun n => trailerVertex G x n=v) hs hd
  intro t ht hlead
  have hside : prefixList (fun j => x (G.position x t 0+j)) U.length=U := by
    rw [hUlen]
    exact ht.2.2
  have hlead' : prefixList (fun j => x (t+j)) M=w (G.betState x t) := by
    calc
      _ = List.ofFn (W (G.betState x t)) := congrArg List.ofFn (funext hlead)
      _ = _ := hword _
  exact hw (G.betState x t) t rfl hside hlead'

/-- Every recurrent pre-read state of a two-head controller on a
full-dimensional tape has positive lower visit density. -/
theorem stateRecurrence : StateRecurrenceStatement := by
  intro b hb x hx q G s hr
  by_cases hbounded : (∃ B, ∀ n, G.position x n 0≤B) ∨
      (∃ B, ∀ n, trailerGap G x n≤B)
  · exact boundedClockRecurrence hb x hx G s hr hbounded
  · by_cases hs : PositiveDensity (fun n => G.betState x n=s)
    · exact hs
    · exfalso
      have hp : ¬ ∃ B, ∀ n, G.position x n 0≤B :=
        fun h => hbounded (Or.inl h)
      have hg : ¬ ∃ B, ∀ n, trailerGap G x n≤B :=
        fun h => hbounded (Or.inr h)
      have hun : ∀ K, ∃ n, K≤G.position x n 0 := by
        intro K
        obtain ⟨N,hN⟩ := unboundedMonotoneClock
          (trailerPosition_monotone G x) hp K
        exact ⟨N,hN N le_rfl⟩
      obtain ⟨a,ha,hsa⟩ := sparseRecurrentTrailerLetter G x s hr hs
      have hrec : ∀ K, ∃ n≥K, trailerVertex G x n=(s,a) := by
        intro K
        obtain ⟨n,hn,hstate,hletter⟩ := ha K
        exact ⟨n,hn,Prod.ext hstate hletter⟩
      have hsparse : ¬ PositiveDensity (fun n => trailerVertex G x n=(s,a)) := by
        intro hd
        apply hsa
        exact positiveDensity_mono hd (fun n hn =>
          ⟨congrArg Prod.fst hn,congrArg Prod.snd hn⟩)
      obtain ⟨r,H,hgain⟩ := sparseTrailerVertex_exponentialGain hb G x
        (dimensionNormal_isNormal hb x hx) (s,a) hun hg hrec hsparse
      have hlt : adim 2 {x}<1 :=
        adim_lt_one_of_adaptiveExponentialGain (h:=2) hb (by decide) H x hgain
      change adim 2 {x}=1 at hx
      rw [hx] at hlt
      exact (lt_irrefl (1 : ℝ)) hlt

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.exponentialGain_of_sparseVisit_cost
#print axioms Agafonov.Algthermo.trialCandidates_exponentialGain
#print axioms Agafonov.Algthermo.sparseTrailerVertex_exponentialGain
#print axioms Agafonov.Algthermo.stateRecurrence
