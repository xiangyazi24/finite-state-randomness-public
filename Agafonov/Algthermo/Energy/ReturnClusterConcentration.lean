module
public import Agafonov.Algthermo.Energy.ReturnClusterMeanRates
public import Agafonov.Algthermo.Energy.ChannelBlockRates
public import Agafonov.Algthermo.Energy.TupleProbabilities
public import Agafonov.Algthermo.Energy.ReturnTupleUngrouping
@[expose] public section

/-!
# Concentration of grouped return-cluster energies

This gives the finite-horizon concentration in Lemma Rates(a).

A further fixed grouping makes every one-block mean close to the same
orbit rate. The accumulated channel increments then concentrate under
the independent group law. Ungrouping preserves both the event and its
probability, and a finite union handles every initial cluster.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem summable_nonneg_product {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun z : α × β => f z.1 * g z.2) := by
  apply (summable_prod_of_nonneg (fun z => mul_nonneg (hf0 z.1) (hg0 z.2))).mpr
  refine ⟨fun a => hg.mul_left (f a), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

/-- The sum of the slot lengths has a finite second moment under the
iid product law if each slot has a finite second moment. -/
theorem plantingIIDTupleLaw_length_sq_summable {Ω : Type*} {ℓ : Ω → ℝ}
    (μ : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (h₂ : Summable (fun x => μ.mass x * (ℓ x)^2)) (n : ℕ) :
    Summable (fun x : Fin n → Ω =>
      (plantingIIDTupleLaw μ hℓ n).mass x * ((List.ofFn x).map ℓ).sum ^ 2) := by
  classical
  induction n with
  | zero =>
    simpa only [List.ofFn_zero, List.map_nil, List.sum_nil, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero] using (summable_zero : Summable (fun _ : Fin 0 → Ω => (0 : ℝ)))
  | succ n ih =>
    let q (x : Fin n → Ω) := plantingTupleWeight μ x
    let L (x : Fin n → Ω) := ((List.ofFn x).map ℓ).sum
    have hq (x : Fin n → Ω) : 0 ≤ q x := plantingTupleWeight_nonneg μ x
    have hqs : Summable q := (plantingIIDTupleLaw μ hℓ n).total.summable
    have hleft : Summable (fun z : Ω × (Fin n → Ω) =>
        (μ.mass z.1 * (ℓ z.1)^2) * q z.2) :=
      summable_nonneg_product h₂ hqs (fun x => mul_nonneg (μ.nonneg x) (sq_nonneg _)) hq
    have hhead : Summable μ.mass := μ.total.summable
    have htail : Summable (fun x : Fin n → Ω => q x * (L x)^2) := ih
    have hright : Summable (fun z : Ω × (Fin n → Ω) =>
        μ.mass z.1 * (q z.2 * (L z.2)^2)) :=
      summable_nonneg_product (f := μ.mass) (g := fun x : Fin n → Ω => q x * (L x)^2)
        hhead htail μ.nonneg (fun x => mul_nonneg (hq x) (sq_nonneg (L x)))
    have hpairs : Summable (fun z : Ω × (Fin n → Ω) =>
        (μ.mass z.1 * q z.2) * (ℓ z.1 + L z.2)^2) := by
      apply ((hleft.add hright).mul_left 2).of_nonneg_of_le
      · exact fun z => mul_nonneg (mul_nonneg (μ.nonneg z.1) (hq z.2)) (sq_nonneg _)
      · intro z
        calc
          _ ≤ (μ.mass z.1 * q z.2) * (2 * ((ℓ z.1)^2 + (L z.2)^2)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (ℓ z.1 - L z.2)])
              (mul_nonneg (μ.nonneg z.1) (hq z.2))
          _ = _ := by ring
    let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) := Fin.consEquiv (fun _ => Ω)
    apply e.summable_iff.mp
    have he (z : Ω × (Fin n → Ω)) :
        (plantingIIDTupleLaw μ hℓ (n + 1)).mass (e z) * ((List.ofFn (e z)).map ℓ).sum ^ 2 =
          (μ.mass z.1 * q z.2) * (ℓ z.1 + L z.2)^2 := by
      rcases z with ⟨x, y⟩
      simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, plantingIIDTupleLaw, plantingTupleWeight,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
        List.map_cons, List.sum_cons, q, L]
    simpa only [Function.comp_def, he] using hpairs

/-- Grouping consecutive iid slots preserves event probabilities after
reading all slots in their original order. -/
theorem tupleProbability_ungrouping {Ω : Type*} {ℓ : Ω → ℝ}
    (μ : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (n k : ℕ)
    (P : (Fin (n * k) → Ω) → Prop) :
    tupleProbability μ (n * k) P =
      tupleProbability (plantingIIDTupleLaw μ hℓ k) n
        (fun X => P (returnTupleUngrouping n k X)) := by
  classical
  unfold tupleProbability
  rw [← (returnTupleUngrouping n k).tsum_eq]
  apply tsum_congr
  intro X
  by_cases h : P (returnTupleUngrouping n k X)
  · simp only [h, ite_true, plantingTupleWeight, plantingIIDTupleLaw]
    exact (returnTupleUngrouping_prod μ.mass X).symm
  · simp only [h, ite_false]

private theorem centered_length_sq_summable {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (h₂ : Summable (fun x => p.mass x * (ℓ x)^2))
    (f : Ω → ℝ) (B m : ℝ) (hB : ∀ x, |f x| ≤ B * ℓ x) :
    Summable (fun x => p.mass x * (f x - m)^2) := by
  have hm : Summable (fun x => (2 * B^2) * (p.mass x * (ℓ x)^2) +
      p.mass x * (2 * m^2)) := (h₂.mul_left _).add (p.total.summable.mul_right _)
  apply hm.of_nonneg_of_le (fun x => mul_nonneg (p.nonneg x) (sq_nonneg _))
  intro x
  have hsq : (f x)^2 ≤ (B * ℓ x)^2 := by
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  calc
    _ ≤ p.mass x * (2 * ((f x)^2 + m^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x + m)]) (p.nonneg x)
    _ ≤ p.mass x * (2 * ((B * ℓ x)^2 + m^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left hsq _) (by norm_num)) (p.nonneg x)
    _ = _ := by ring

private theorem finiteChannel_deviation_on_multiples {Ω I : Type*} [Fintype I] {ℓ : Ω → ℝ}
    (μ : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (h₂ : Summable (fun x => μ.mass x * (ℓ x)^2))
    (σ : Ω → Equiv.Perm I) (A : List Ω → I → ℝ)
    (B K θ ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ s, A [] s = 0) (hA : ∀ X s, |A X s| ≤ B * (X.map ℓ).sum)
    (hcut : ∀ X Y s,
      A (X ++ Y) s ≤ A X s + A Y (permutationWordAction σ X s) ∧
      A X s + A Y (permutationWordAction σ X s) ≤ A (X ++ Y) s + K)
    (k : ℕ) (hk : 0 < k) (hK : K ≤ (k : ℝ) * (ε / 4))
    (hmean : ∀ s,
      (k : ℝ) * (θ - ε/4) ≤ plantingWeightedExpect (List.replicate k μ) (fun Y => A Y s) ∧
      plantingWeightedExpect (List.replicate k μ) (fun Y => A Y s) ≤
        (k : ℝ) * (θ + ε/4)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ n : ℕ, 0 < n →
      tupleProbability μ (n * k) (fun Y => ∃ s,
        ε * ((n * k : ℕ) : ℝ) ≤ |A (List.ofFn Y) s - θ * ((n * k : ℕ) : ℝ)|) ≤
          V / (n : ℝ) := by
  classical
  let Λ := Fin k → Ω
  let len (x : Λ) := ((List.ofFn x).map ℓ).sum
  let ν : PlantingLaw Λ len := plantingIIDTupleLaw μ hℓ k
  let G (X : List Λ) (s : I) := A (X.map List.ofFn).flatten s
  let step (s : I) (x : Λ) := permutationWordAction σ (List.ofFn x) s
  let m (s : I) := plantingWeightedExpect (List.replicate k μ) (fun Y => A Y s)
  let lo := (k : ℝ) * (θ - ε/4)
  let hi := (k : ℝ) * (θ + ε/4)
  let δ := (k : ℝ) * (ε/4)
  have hδ : 0 < δ := mul_pos (Nat.cast_pos.mpr hk) (div_pos hε (by norm_num))
  have hlen (x : Λ) : 0 ≤ len x := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact hℓ y
  have hsingle (x : Λ) (s : I) : G [x] s = A (List.ofFn x) s := by
    simp only [G, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hzeroG (s : I) : G [] s = 0 := hzero s
  have hcutG (x : Λ) (xs : List Λ) (s : I) :
      G (x :: xs) s ≤ G [x] s + G xs (step s x) ∧
      G [x] s + G xs (step s x) ≤ G (x :: xs) s + K := by
    simpa only [G, step, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil] using
      hcut (List.ofFn x) (xs.map List.ofFn).flatten s
  have hcenter (s : I) : (∑' x, ν.mass x * (G [x] s - m s)) = 0 := by
    have hs : HasSum (fun x => ν.mass x * G [x] s) (m s) := by
      have hlength : PlantingLengthBound ℓ (fun Y => A Y s) :=
        ⟨0, B, fun Y => by simpa only [zero_add] using hA Y s⟩
      simpa only [ν, plantingIIDTupleLaw, hsingle, m] using
        (plantingWeightedExpect_iid_hasSum μ k (fun Y => A Y s) hlength).2
    have ht := hs.sub (ν.total.mul_right (m s))
    simpa only [Pi.sub_apply, mul_sub, one_mul, sub_self] using ht.tsum_eq
  have hsq (s : I) : Summable (fun x => ν.mass x * (G [x] s - m s)^2) :=
    centered_length_sq_summable ν (plantingIIDTupleLaw_length_sq_summable μ hℓ h₂ k)
      (fun x => G [x] s) B (m s) (fun x => by rw [hsingle]; exact hA _ s)
  let var (s : I) := ∑' x, ν.mass x * (G [x] s - m s)^2
  let V := ∑ s, var s
  have hvar (s : I) : 0 ≤ var s := tsum_nonneg fun x => mul_nonneg (ν.nonneg x) (sq_nonneg _)
  have hV : 0 ≤ V := Finset.sum_nonneg fun s _ => hvar s
  have hvarV (s : I) : var s ≤ V :=
    Finset.single_le_sum (fun j _ => hvar j) (Finset.mem_univ s)
  have hlo : (k : ℝ) * (θ - ε) ≤ lo - K - δ := by
    dsimp [lo, δ]
    nlinarith only [hK, mul_nonneg (Nat.cast_nonneg k) hε.le]
  have hhi : hi + δ ≤ (k : ℝ) * (θ + ε) := by
    dsimp [hi, δ]
    nlinarith only [mul_nonneg (Nat.cast_nonneg k) hε.le]
  refine ⟨(Fintype.card I : ℝ) * V / δ^2,
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hV) (sq_nonneg _), ?_⟩
  intro n hn
  let Q (s : I) (X : Fin n → Λ) :=
    G (List.ofFn X) s ≤ (n : ℝ) * (lo - K - δ) ∨
      (n : ℝ) * (hi + δ) ≤ G (List.ofFn X) s
  have hQ (s : I) : tupleProbability ν n (Q s) ≤ V / (δ^2 * n) := by
    calc
      _ = ∑' y : Fin n → Λ,
          if G (List.ofFn y) s ≤ (n : ℝ) * (lo - K - δ) ∨
            (n : ℝ) * (hi + δ) ≤ G (List.ofFn y) s then plantingTupleWeight ν y else 0 := by
        unfold tupleProbability
        apply tsum_congr
        intro y
        by_cases hy : G (List.ofFn y) s ≤ (n : ℝ) * (lo - K - δ) ∨
            (n : ℝ) * (hi + δ) ≤ G (List.ofFn y) s
        · simp only [Q, hy, ite_true]
        · simp only [Q, hy, ite_false]
      _ ≤ _ := channelBlockRate_deviation ν hlen step G m lo hi K V δ hδ hzeroG hmean
        hcenter hsq hvarV hcutG n hn s
  rw [tupleProbability_ungrouping μ hℓ n k]
  change tupleProbability ν n _ ≤ _
  calc
    _ ≤ tupleProbability ν n (fun X => ∃ s ∈ (Finset.univ : Finset I), Q s X) := by
      apply tupleProbability_mono ν hlen n
      intro X hX
      obtain ⟨s, hs⟩ := hX
      refine ⟨s, Finset.mem_univ _, ?_⟩
      have he : A (List.ofFn (returnTupleUngrouping n k X)) s = G (List.ofFn X) s := by
        rw [returnTupleUngrouping_ofFn]
        exact congrArg (fun words : List (List Ω) => A words.flatten s)
          (List.ofFn_comp' X List.ofFn)
      rw [he, Nat.cast_mul] at hs
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      change G (List.ofFn X) s ≤ (n : ℝ) * (lo - K - δ) ∨
        (n : ℝ) * (hi + δ) ≤ G (List.ofFn X) s
      by_cases hsign : 0 ≤ G (List.ofFn X) s - θ * ((n : ℝ) * (k : ℝ))
      · right
        rw [abs_of_nonneg hsign] at hs
        exact (mul_le_mul_of_nonneg_left hhi hn0).trans (by nlinarith only [hs])
      · left
        rw [abs_of_nonpos (le_of_not_ge hsign)] at hs
        exact (show G (List.ofFn X) s ≤ (n : ℝ) * ((k : ℝ) * (θ - ε)) by
          nlinarith only [hs]).trans (mul_le_mul_of_nonneg_left hlo hn0)
    _ ≤ ∑ s : I, tupleProbability ν n (Q s) :=
      tupleProbability_union_le ν hlen n Finset.univ Q
    _ ≤ ∑ _s : I, V / (δ^2 * (n : ℝ)) := Finset.sum_le_sum fun s _ => hQ s
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, mul_inv_rev,
        mul_assoc, mul_comm (δ ^ 2)⁻¹ ((n : ℝ)⁻¹)]

/-- Under a full-support macro law with finite second length moment,
the cluster rates concentrate simultaneously along the multiples of a
fixed comparison block size for each tolerance. -/
theorem groupedReturnCluster_concentration {b d p : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hM : M.Complete) {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (C : ↥(M.columnClusters J v)) (hp : 0 < p)
    (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (hfull : ∀ x, 0 < μ.mass x)
    (h₂ : Summable (fun x => μ.mass x * (returnMacroLength x)^2)) :
    ∃ θ : ℝ,
      Tendsto (fun n : ℕ => plantingWeightedExpect (List.replicate n μ)
        (groupedReturnOrbitEnergy M mode J C) / n) atTop (𝓝 θ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (V : ℝ), 0 < k ∧ 0 ≤ V ∧
        ∀ n : ℕ, 0 < n →
          tupleProbability μ (n * k) (fun Y => ∃ D : ↥(M.returnOrbit J v C.val),
            ε * ((n * k : ℕ) : ℝ) ≤
              |groupedReturnClusterEnergy M mode J D.val (List.ofFn Y) -
                θ * ((n * k : ℕ) : ℝ)|) ≤ V / (n : ℝ) := by
  classical
  let Ω := Fin p → ReturnLetter v
  let I := ↥(M.returnOrbit J v C.val)
  let A (Y : List Ω) (D : I) := groupedReturnClusterEnergy M mode J D.val Y
  let u (n : ℕ) (D : I) := plantingWeightedExpect (List.replicate n μ) (fun Y => A Y D)
  let σ := returnMacroAction M hJ hv C (p := p)
  have hℓ (x : Ω) : 0 ≤ returnMacroLength x := Nat.cast_nonneg _
  obtain ⟨B, _, hA⟩ := exists_groupedReturnClusterEnergy_lengthBound M mode hM hJ hv C
  obtain ⟨K, _, hClusterCut⟩ := exists_returnClusterEnergy_cut M mode hJ hv
  have hcut (U W : List Ω) (D : I) :
      A (U ++ W) D ≤ A U D + A W (permutationWordAction σ U D) ∧
      A U D + A W (permutationWordAction σ U D) ≤ A (U ++ W) D + K := by
    have h := hClusterCut C (U.map List.ofFn).flatten (W.map List.ofFn).flatten D
    have hmove : permutationWordAction σ U D =
        returnOrbitWordAction M hJ hv C (U.map List.ofFn).flatten D :=
      congrArg (fun e : Equiv.Perm I => e D) (returnMacroWordAction_eq_flatten M hJ hv C U)
    rw [hmove]
    simpa only [A, groupedReturnClusterEnergy,
      List.map_append, List.flatten_append] using h
  obtain ⟨θ, _, _, hθ, hOrbit, _⟩ := groupedReturnClusterMeanRates M mode hM hJ hv C hp μ hfull
  refine ⟨θ, hOrbit, ?_⟩
  intro ε hε
  have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
  have hnear (D : I) : ∀ᶠ k : ℕ in atTop,
      θ - ε/4 < u k D / k ∧ u k D / k < θ + ε/4 :=
    ((tendsto_order.1 (hθ D)).1 _ (sub_lt_self _ hε4)).and
      ((tendsto_order.1 (hθ D)).2 _ (lt_add_of_pos_right _ hε4))
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (ε/4))
  have hchoice : ∀ᶠ k : ℕ in atTop, 0 < k ∧ K ≤ (k : ℝ) * (ε/4) ∧
      ∀ D : I, (k : ℝ) * (θ - ε/4) ≤ u k D ∧ u k D ≤ (k : ℝ) * (θ + ε/4) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop N,
      Filter.eventually_all.mpr hnear] with k hk hNk hknear
    have hk0 : 0 < k := Nat.succ_le_iff.mp hk
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    refine ⟨hk0, ?_, fun D => ?_⟩
    · exact (le_of_lt ((div_lt_iff₀ hε4).1 hN)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNk) hε4.le)
    · obtain ⟨hlo, hhi⟩ := hknear D
      exact ⟨by simpa only [mul_comm] using (le_of_lt ((lt_div_iff₀ hkR).1 hlo)),
        by simpa only [mul_comm] using (le_of_lt ((div_lt_iff₀ hkR).1 hhi))⟩
  obtain ⟨k, hk, hK, hmean⟩ := hchoice.exists
  have hzero (D : I) : A [] D = 0 := by
    simp [A, groupedReturnClusterEnergy, returnClusterEnergy]
  obtain ⟨V, hV, hbound⟩ := finiteChannel_deviation_on_multiples μ hℓ h₂ σ A B K θ ε hε
    hzero hA hcut k hk hK hmean
  exact ⟨k, V, hk, hV, hbound⟩

end
end Agafonov.Algthermo.Energy
