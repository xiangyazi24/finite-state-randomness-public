module
public import Agafonov.Algthermo.Energy.ActiveMix
public import Agafonov.Algthermo.Energy.ActiveMixSeparation
public import Agafonov.Algthermo.Energy.BoundedChannelVariance
public import Agafonov.Algthermo.Energy.ReturnBoundedMix
public import Agafonov.Algthermo.Energy.ReturnVarianceWindow
public import Agafonov.Algthermo.Energy.ReturnDeficits
@[expose] public section

/-!
# The active-channel variance criterion

Theorem C and Lemma V in §4 of *Partition functions of finite-state
energies and loss of normality*. The word bound yields a nonnegative
active combination by separation, and then its expectation bound forces
uniform boundedness. The other direction uses disjoint-window variance.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

/-- The weighted tuple mean is exactly the mean in the frozen contract. -/
theorem firstReturnVarianceMean_eq {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ [])
    (f : List (Fin b) → ℝ) (n : ℕ) :
    returnVarianceMean (firstReturnLaw hb hv) (fun Y => f (Y.map Subtype.val).flatten) n =
      returnExpectation v n f := by
  unfold returnVarianceMean returnExpectation
  apply tsum_congr
  intro Y
  change (∏ i, firstReturnWeight (Y i)) * f ((List.ofFn Y).map Subtype.val).flatten =
    ((b : ℝ) ^ (List.ofFn fun i => (Y i).val).flatten.length)⁻¹ *
      f (List.ofFn fun i => (Y i).val).flatten
  rw [← List.ofFn_comp' Y Subtype.val, firstReturnWeight_prod_eq]

/-- The iid variance uses the same tuples, weights and centering as the
frozen variance observable. -/
theorem firstReturnVarianceAt_eq {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ [])
    (f : List (Fin b) → ℝ) (n : ℕ) :
    returnVarianceAt (firstReturnLaw hb hv) (fun Y => f (Y.map Subtype.val).flatten) n =
      returnExpectation v n (fun w => (f w - returnExpectation v n f)^2) := by
  calc
    _ = returnVarianceMean (firstReturnLaw hb hv)
        (fun Y => (f (Y.map Subtype.val).flatten -
          returnVarianceMean (firstReturnLaw hb hv) (fun Z => f (Z.map Subtype.val).flatten) n)^2) n := rfl
    _ = returnVarianceMean (firstReturnLaw hb hv)
        (fun Y => (f (Y.map Subtype.val).flatten - returnExpectation v n f)^2) n := by
      rw [firstReturnVarianceMean_eq hb hv f n]
    _ = _ := firstReturnVarianceMean_eq hb hv (fun w => (f w - returnExpectation v n f)^2) n

private theorem firstReturnLaw_pos {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) (x : ReturnLetter v) : 0 < (firstReturnLaw hb hv).mass x := by
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  exact inv_pos.mpr (pow_pos hb0 _)

/-- The active simplex from the word bound yields a bounded centered
observable and hence the sublinear variance of the frozen contract. -/
theorem sublinearChannelVariance_of_wordBound {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hb : 2 ≤ b) (hM : M.Complete) {v : List (Fin b)}
    (hv : M.ReturnMarker v) (hword : ∀ w : List (Fin b),
      uniformMeanEnergy (M.energy mode) * w.length ≤ M.energy mode w) :
    M.SublinearChannelVariance mode v := by
  classical
  let S := Finset.univ.filter (M.ActiveOrbit mode v)
  obtain ⟨σ,hσ,hσnorm,hσF⟩ := exists_activeSimplex_of_wordBound M mode hb hM hv hword
  let τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ :=
    fun c => if hc : c ∈ S then σ ⟨c,hc⟩ else 0
  have hτsub (c : ↥S) : τ c.val = σ c := by
    change (if hc : c.val ∈ S then σ ⟨c.val,hc⟩ else 0) = σ c
    exact dite_eq_left c.property
  have hτ (c) (hc : c ∈ S) : 0 ≤ τ c := by
    rw [hτsub ⟨c,hc⟩]
    exact hσ _
  have hnorm : ∑ c ∈ S, τ c = 1 := by
    rw [← Finset.sum_attach S]
    have h' : (∑ c ∈ S.attach, τ c.val) = ∑ c : ↥S, σ c := by
      rw [Finset.univ_eq_attach]
      apply Finset.sum_congr rfl
      intro c _
      exact hτsub c
    exact h'.trans hσnorm
  let g := activeChannelDeficit M mode v τ
  let F (Y : List (ReturnLetter v)) := g (Y.map Subtype.val).flatten
  have hF (Y) : 0 ≤ F Y := by
    change 0 ≤ activeChannelDeficit M mode v τ (Y.map Subtype.val).flatten
    rw [activeChannelDeficit_eq_sum M mode v τ hnorm]
    change 0 ≤ ∑ c ∈ S, τ c *
      (M.orbitEnergy mode c.1 c.2 (Y.map Subtype.val).flatten -
        uniformMeanEnergy (M.energy mode)*((Y.map Subtype.val).flatten.length : ℝ))
    rw [← Finset.sum_attach S]
    have h' : (∑ c ∈ S.attach, τ c.val *
        (M.orbitEnergy mode c.val.1 c.val.2 (Y.map Subtype.val).flatten -
        uniformMeanEnergy (M.energy mode)*((Y.map Subtype.val).flatten.length : ℝ))) =
        ∑ c : ↥S, σ c *
          (M.orbitEnergy mode c.val.1 c.val.2 (Y.map Subtype.val).flatten -
          uniformMeanEnergy (M.energy mode)*((Y.map Subtype.val).flatten.length : ℝ)) := by
      rw [Finset.univ_eq_attach]
      apply Finset.sum_congr rfl
      intro c _
      rw [hτsub c]
    rw [h']
    exact hσF Y
  obtain ⟨B,K,_,hK,_,hlen,hcut⟩ := activeChannelDeficit_flat_bounds M mode hM hv τ hτ hnorm
  obtain ⟨K',hK',hE⟩ := activeChannelDeficit_expect_bounds M mode hb hM hv τ hτ hnorm
  let C := max K K'
  let Q := firstReturnLaw hb hv.1
  have hlen' : PlantingLengthBound (fun x : ReturnLetter v => (x.val.length : ℝ)) F :=
    ⟨0,B,fun X => by simpa only [zero_add] using hlen X⟩
  have hMean (n : ℕ) : (∑' Y : Fin n → ReturnLetter v, plantingTupleWeight Q Y * F (List.ofFn Y)) ≤ C := by
    change returnVarianceMean (firstReturnLaw hb hv.1) (fun Y => g (Y.map Subtype.val).flatten) n ≤ C
    rw [firstReturnVarianceMean_eq hb hv.1 g n]
    exact (hE n).2.trans (le_max_right K K')
  have hUpper (W : List (ReturnLetter v)) : F W ≤ 2*C :=
    returnMix_le_two_mul_of_lengthBound Q (fun _ => Nat.cast_nonneg _) F C
      (fun U V => by
        have h := (hcut U V).2
        change F U + F V - K ≤ F (U ++ V) at h
        have hkc : K ≤ C := le_max_left _ _
        linarith only [h,hkc]) hF hlen' hMean W (fun x _ => firstReturnLaw_pos hb hv.1 x)
  apply sublinearChannelVariance_of_boundedMix hb M mode hv.1 τ (2*C)
    (fun c hc => hτ c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)) hnorm
  change ∀ (n : ℕ) (Y : Fin n → ReturnLetter v),
    0 ≤ g (List.ofFn fun i => (Y i).val).flatten ∧
    g (List.ofFn fun i => (Y i).val).flatten ≤ 2*C
  intro n Y
  have he : ((List.ofFn Y).map Subtype.val).flatten = (List.ofFn fun i => (Y i).val).flatten :=
    congrArg List.flatten (List.ofFn_comp' Y Subtype.val).symm
  rw [← he]
  exact ⟨hF (List.ofFn Y), hUpper (List.ofFn Y)⟩

/-- A finite-word deficit can be amplified to return boundaries,
where the active combination would be negative. -/
theorem wordBound_of_nonnegativeActiveMix {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hM : M.Complete) {v : List (Fin b)} (hv : M.ReturnMarker v)
    (τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ)
    (hnonneg : ∀ c ∈ activeReturnClasses M mode v, 0 ≤ τ c)
    (hnorm : ∑ c ∈ activeReturnClasses M mode v, τ c = 1)
    (hF : ∀ Y : List (ReturnLetter v),
      0 ≤ activeChannelDeficit M mode v τ (Y.map Subtype.val).flatten) :
    ∀ w : List (Fin b), uniformMeanEnergy (M.energy mode) * w.length ≤ M.energy mode w := by
  classical
  let A := M.energy mode
  have hA : IsWordEnergy A := by
    cases mode with
    | matrixProduct => exact matrixWordEnergy M hM
    | tropical => exact M.tropical_isWordEnergy hM
  intro w
  by_contra! hbad
  obtain ⟨Y, _, hret, hdef⟩ := exists_returnConcatenation_deficit A hA hv.1 w hbad 0
  let W : List (ReturnLetter v) := Y.attach.map (fun y => ⟨y.val,hret y.val y.property⟩)
  have hW : W.map Subtype.val = Y := by
    change (Y.attach.map (fun y => (⟨y.val,hret y.val y.property⟩ : ReturnLetter v))).map Subtype.val = Y
    rw [List.map_map]
    exact List.attach_map_subtype_val Y
  have hle (c) (hc : c ∈ activeReturnClasses M mode v) :
      M.orbitEnergy mode c.1 c.2 Y.flatten ≤ A Y.flatten := by
    obtain ⟨hJ,⟨C,hC,he⟩,_⟩ := (Finset.mem_filter.mp hc).2
    let C' : ↥(M.columnClusters c.1 v) := ⟨C,hC⟩
    rw [he]
    exact orbitEnergy_le_energy M mode c.1 (M.returnOrbit c.1 v C'.val)
      ⟨C,returnOrbit_self_mem M hJ hv C'⟩ Y.flatten
      (fun D hD => returnOrbit_permitted_run M hJ hv C' Y hret hD)
  have h := hF W
  rw [hW] at h
  change 0 ≤ (∑ c ∈ activeReturnClasses M mode v,
    τ c * M.orbitEnergy mode c.1 c.2 Y.flatten) - uniformMeanEnergy A * (Y.flatten.length : ℝ) at h
  have hsum : (∑ c ∈ activeReturnClasses M mode v,
      τ c * M.orbitEnergy mode c.1 c.2 Y.flatten) ≤ A Y.flatten := by
    calc
      _ ≤ ∑ c ∈ activeReturnClasses M mode v, τ c * A Y.flatten :=
        Finset.sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hle c hc) (hnonneg c hc))
      _ = _ := by rw [← Finset.sum_mul,hnorm,one_mul]
  linarith only [h,hsum,hdef]

/-- A negative active-combination deficit would force variance linear
in the number of returns by the disjoint-window lower bound. -/
theorem wordBound_of_sublinearChannelVariance {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hb : 2 ≤ b) (hM : M.Complete) {v : List (Fin b)}
    (hv : M.ReturnMarker v) (hs : M.SublinearChannelVariance mode v) :
    ∀ w : List (Fin b), uniformMeanEnergy (M.energy mode) * w.length ≤ M.energy mode w := by
  obtain ⟨τ, hτ, hnorm, hvar⟩ := hs
  let g := activeChannelDeficit M mode v τ
  let F := fun Y : List (ReturnLetter v) => g (Y.map Subtype.val).flatten
  let Q := firstReturnLaw hb hv.1
  let ℓ := fun x : ReturnLetter v => (x.val.length : ℝ)
  obtain ⟨L,K,hL,hK,hzero,hlen,hcut⟩ :=
    activeChannelDeficit_flat_bounds M mode hM hv τ hτ hnorm
  obtain ⟨B,_,hmean⟩ := activeChannelDeficit_expect_bounds M mode hb hM hv τ hτ hnorm
  have hF : PlantingLengthBound ℓ F := ⟨0,L,fun Y => by simpa only [zero_add] using hlen Y⟩
  have he (n : ℕ) : 0 ≤ returnVarianceMean Q F n ∧ returnVarianceMean Q F n ≤ B := by
    change 0 ≤ returnVarianceMean (firstReturnLaw hb hv.1) (fun Y => g (Y.map Subtype.val).flatten) n ∧
      returnVarianceMean (firstReturnLaw hb hv.1) (fun Y => g (Y.map Subtype.val).flatten) n ≤ B
    rw [firstReturnVarianceMean_eq hb hv.1 g n]
    exact hmean n
  have hsubvar : liminf (fun n : ℕ => returnVarianceAt Q F n / (n : ℝ)) atTop = 0 := by
    have hAt (n : ℕ) : returnVarianceAt Q F n = returnExpectation v n (fun w =>
        (g w - returnExpectation v n g)^2) := firstReturnVarianceAt_eq hb hv.1 g n
    calc
      _ = liminf (fun n : ℕ => returnExpectation v n (fun w =>
          (g w - returnExpectation v n g)^2) / (n : ℝ)) atTop :=
        congrArg (fun H : ℕ → ℝ => liminf H atTop)
          (funext fun n => congrArg (fun t : ℝ => t / (n : ℝ)) (hAt n))
      _ = 0 := hvar
  have hsingle (x : ReturnLetter v) : |F [x]| ≤ L * ℓ x := by
    have h := hlen [x]
    change |F [x]| ≤ L * ([x].map ℓ).sum at h
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h
  have hrep := activeChannelDeficit_replacement_bound (ℓ := ℓ) F K L hcut hsingle
  refine wordBound_of_nonnegativeActiveMix M mode hM hv τ hτ hnorm ?_
  intro W
  change 0 ≤ F W
  exact returnVariance_nonneg_of_liminf_zero Q (fun _ => Nat.cast_nonneg _)
    (firstReturnLaw_pos hb hv.1) (firstReturnWeight_length_sq_summable hb hv.1) F hF
    L K B hL hK hzero (fun U V => (hcut U V).1) hrep he hsubvar W


end Agafonov.Algthermo.Energy

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Energy

/-- The common-marker and active-channel variance classification for
both energy aggregations. -/
theorem ChannelVarianceCriterion_holds : ChannelVarianceCriterionStatement := by
  intro b d hb M hM
  refine ⟨exists_commonReturnMarker (by omega) M, ?_⟩
  intro v hv mode
  exact ⟨wordBound_of_sublinearChannelVariance M mode hb hM hv,
    sublinearChannelVariance_of_wordBound M mode hb hM hv⟩


end Agafonov.Algthermo
