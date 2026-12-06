module
public import Agafonov.Algthermo.Order.StretchDivisorRatio
public import Agafonov.Algthermo.Order.StretchPhaseRootEntropy
public import Agafonov.Algthermo.Order.StretchWeightedInformation
public import Agafonov.Algthermo.Order.StretchWindowSums
@[expose] public section

/-!
# Affine orthogonality of multiplicative signs

Item 7, Theorem 4 bounds any nonzero correlation by the average
entropy of the roots of a finite set of stretches. The ratio of
that entropy to the number of stretches can be made arbitrarily small.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem stretchPhaseLaw_sum_le {P X : Type*} [Fintype X]
    (p : P × X → ℝ) (hp : ∀ z, 0 ≤ p z) (a : P) : (∑ x, stretchPhaseLaw p a x) ≤ 1 := by
  by_cases h : 0 < stretchPhaseMass p a
  · rw [stretchPhaseLaw_sum h]
  · have h' : stretchPhaseMass p a = 0 :=
      le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun x _ => hp (a,x))
    simp [stretchPhaseLaw, h']

private theorem finite_product_abs_le_one {α β : Type*}
    (F : α → ℝ) (G : β → ℝ) (hF : ∀ a, |F a| ≤ 1) (hG : ∀ b, |G b| ≤ 1)
    (a : α) (b : β) : |F a * G b| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul (hF a) (hG b) (abs_nonneg _) zero_le_one

private theorem stretch_correlation_limit_bound {b r s L : ℕ} (hb : 2 ≤ b) (hL : 0 < L)
    (x : ℕ → Fin b) (hx : JointAll x) (m : ℕ → Fin 2)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → m (a*b) = m a + m b)
    (f : Fin r → AffineForm) (hf : Function.Injective f) (g : Fin s → AffineForm)
    (F : (Fin r → Fin b) → ℝ) (G : (Fin s → Fin 2) → ℝ)
    (hF : ∀ w, |F w| ≤ 1) (hG : ∀ w, |G w| ≤ 1) (hcenter : ∑ w, F w = 0)
    (n : ℕ → ℕ) (hn : StrictMono n) (hnpos : ∀ k, 0 < n k) {δ ε : ℝ} (hε : 0 < ε)
    (hlim : Tendsto (scalarCesaro (fun t => F (fun i => x ((f i).cell t)) *
      G (fun i => m ((g i).cell t))) ∘ n) atTop (𝓝 δ)) :
    |(L.divisors.card : ℝ)*δ| ≤ ε*(L.divisors.card : ℝ) +
      (2*(r : ℝ)/ε^2) * ((stretchRootBudget g : ℝ)*Real.log 2) *
        ∑ d ∈ L.divisors, (d.totient : ℝ)/d := by
  let : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  let D := L.divisors
  let hD (a : ℕ) (ha : a ∈ D) := Nat.pos_of_mem_divisors ha
  let W : Type := ↥(stretchWindows D hD)
  let P := StretchPhase D
  let Y := StretchRoot L g → Fin 2
  have hOne : 1 ∈ D := Nat.mem_divisors.mpr ⟨one_dvd _, hL.ne'⟩
  obtain ⟨k, master, embed, hmaster, hembed, hinj, hoverlap⟩ :=
    exists_stretchMaster f hf (stretchWindows D hD)
  let X := Fin k → Fin b
  let source (t : ℕ) (i : Fin k) := x ((master i).cell t)
  let tape (N t : ℕ) : Y := stretchRootTape hL g (fullActiveStretches D N t) m t
  let y (N t : ℕ) : P × (X × Y) := (stretchPhaseAt D N t,(source t,tape N t))
  let active (a : P) := activeStretchWindows (hD := hD) a
  let aAt (w : W) := w.val.1.val
  let haAt (w : W) : aAt w ∈ D := (mem_stretchWindows.mp w.property).1
  let cAt (w : W) : Fin (aAt w) := ⟨w.val.2,(mem_stretchWindows.mp w.property).2⟩
  let H (a : P) (w : W) (z : Y) : ℝ := if aAt w ∈ a.val then
    G (fun i => m (L/aAt w) + z (stretchRootAt g (haAt w) (cAt w) i)) else 0
  let score (z : P × (X × Y)) : ℝ := ∑ w : W, F (z.2.1 ∘ embed w)*H z.1 w z.2.2
  let u (t : ℕ) := F (fun i => x ((f i).cell t))*G (fun i => m ((g i).cell t))
  have hu (t : ℕ) : |u t| ≤ 1 := finite_product_abs_le_one F G hF hG _ _
  have hH (a : P) (w : W) (z : Y) : |H a w z| ≤ 1 := by
    by_cases h : aAt w ∈ a.val <;> simp [H, h, hG]
  have hzero (a : P) (w : W) (z : Y) (hw : w ∉ active a) : H a w z = 0 := by
    have h : aAt w ∉ a.val := by simpa only [active, activeStretchWindows, Finset.mem_filter,
      Finset.mem_univ, true_and] using hw
    simp only [H, ite_eq_right h]
  obtain ⟨φ, hφ, p, hp, _, hpLim⟩ := stretch_empiricalLaw_subsequence y n hnpos
  let N := n ∘ φ
  have hN : Tendsto N atTop atTop := (hn.comp hφ).tendsto_atTop
  have hlim' : Tendsto (scalarCesaro u ∘ N) atTop (𝓝 δ) := hlim.comp hφ.tendsto_atTop
  let weight := stretchPhaseMass p
  let law := stretchPhaseLaw p
  have hw (a : P) : 0 ≤ weight a := Finset.sum_nonneg (fun z _ => hp (a,z))
  have hactive (a : ℕ) (ha : a ∈ D) :
      (∑ j, if a ∈ j.val then weight j else 0) = 1/(a : ℝ) :=
    stretch_phase_active_mass (fun N t => (source t,tape N t)) hN hpLim ha (hD a ha)
  have hweights := weighted_activeStretchWindows_card (hD := hD) weight hactive
  have htotient := weighted_phase_totient_sum weight hactive
  have hsource (w : X) :
      Tendsto (frequency (fun t => source t = w)) atTop (𝓝 (((b : ℝ)^k)⁻¹)) :=
    jointAll_stretch_master_uniform (by omega) hx master hmaster w
  have hus (a : P) (ha : 0 < weight a) (w : X) :
      projected_law (law a) Prod.fst w = 1/(Fintype.card (Fin b) : ℝ)^k := by
    have hfactor := stretch_phase_source_factor hOne hD source tape hN hpLim
      (fun _ => (((b : ℝ)^k)⁻¹)) hsource a
    simpa only [Fintype.card_fin, one_div] using
      stretchPhaseLaw_first_uniform p a ha hfactor w
  let E (a : P) := ((stretchRootBudget g : ℝ)*Real.log 2)*∑ d ∈ a.val, (d.totient : ℝ)
  have hE (a : P) (ha : 0 < weight a) : logarithmic_entropy (projected_law (law a) Prod.snd) ≤ E a :=
    stretch_phase_root_entropy hL g m source hp hpLim a ha
  have ac := stretch_weighted_information_bound law (stretchPhaseLaw_nonneg p hp) weight hw
    (stretchPhaseLaw_sum_le p hp) (fun _ ha => stretchPhaseLaw_sum ha) hus embed hinj hoverlap
    F hF hcenter H hH active hzero E hE hε
  dsimp only at ac
  have hscore : (∑ z, p z*score z) =
      ∑ a, weight a * ∑ w, stretchWindowCorrelation (law a) (embed w) F (H a w) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [score, stretchWindowCorrelation, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (X × Y)))]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro z _
    have hmass : weight a * law a z = p (a,z) := stretchPhaseLaw_mul_mass p hp a z
    rw [← mul_assoc (weight a) (law a z), hmass]
  have hdec (w : W) (i : Fin s) := stretchRootTape_decodes hL g m hm (haAt w) (cAt w) i
  have hall := eventually_all.mpr (fun w : W => eventually_all.mpr (fun i : Fin s => hdec w i))
  obtain ⟨M,hM⟩ := eventually_atTop.mp hall
  let actual (N t : ℕ) :=
    ∑ w : W, if aAt w ∈ (stretchPhaseAt D N t).val then u (aAt w*t+w.val.2) else 0
  have htail (N t : ℕ) (ht : M ≤ t) : score (y N t) = actual N t := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : aAt w ∈ (stretchPhaseAt D N t).val
    · have hs : source t ∘ embed w = fun i => x ((f i).cell (aAt w*t+w.val.2)) := by
        funext i
        dsimp only [source, Function.comp_apply, aAt]
        rw [hembed w i, affineAtWindow_cell]
      have hg : (fun i => m ((g i).cell (aAt w*t+w.val.2))) =
          fun i => m (L/aAt w) + tape N t (stretchRootAt g (haAt w) (cAt w) i) := by
        funext i
        exact hM t ht w i _ h
      change F (source t ∘ embed w) * H (stretchPhaseAt D N t) w (tape N t) = _
      simp only [H, ite_eq_left h, u, hs, hg]
    · change F (source t ∘ embed w) * H (stretchPhaseAt D N t) w (tape N t) = _
      simp only [H, ite_eq_right h, mul_zero]
  have hbound (N t : ℕ) : |score (y N t)-actual N t| ≤ 2*(Fintype.card W : ℝ) := by
    change |(∑ w : W, F (source t ∘ embed w) * H (stretchPhaseAt D N t) w (tape N t)) -
      (∑ w : W, if aAt w ∈ (stretchPhaseAt D N t).val then u (aAt w*t+w.val.2) else 0)| ≤ _
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : W, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        apply (abs_sub _ _).trans
        have h1 := finite_product_abs_le_one F (H (stretchPhaseAt D N t) w) hF
          (hH _ _) (source t ∘ embed w) (tape N t)
        have h2 : |if aAt w ∈ (stretchPhaseAt D N t).val then u (aAt w*t+w.val.2) else 0| ≤ 1 := by
          by_cases h : aAt w ∈ (stretchPhaseAt D N t).val <;> simp [h, hu]
        linarith
      _ = _ := by simp [mul_comm]
  let avg (j : ℕ) (v : ℕ → ℕ → ℝ) :=
    (∑ t ∈ Finset.range (N j), v (N j) t) / (N j : ℝ)
  let scored (N t : ℕ) := score (y N t)
  have hdiff : Tendsto (fun j => avg j scored - avg j actual) atTop (𝓝 0) :=
    (stretch_empirical_initial_error (by positivity) hbound M htail).comp hN
  have hscoreLim : Tendsto (fun j => avg j scored) atTop (𝓝 (∑ z, p z * score z)) :=
    stretch_empiricalLaw_score hpLim score
  have hactual : Tendsto (fun j => avg j actual) atTop (𝓝 (∑ z, p z * score z)) := by
    simpa only [sub_zero, sub_sub_cancel] using hscoreLim.sub hdiff
  have horiginal := fullStretchAverage_sum_tendsto zero_le_one hu D hD hN hlim'
  have heq := tendsto_nhds_unique horiginal (hactual.congr (fun j =>
    stretch_window_score_eq (hD := hD) u (N j)))
  rw [← hscore, ← heq, hweights] at ac
  have hEntropy : (∑ a, weight a * E a) =
      ((stretchRootBudget g : ℝ)*Real.log 2) * ∑ d ∈ D, (d.totient : ℝ)/d := by
    let K := (stretchRootBudget g : ℝ) * Real.log 2
    change (∑ a, weight a * (K * ∑ d ∈ a.val, (d.totient : ℝ))) =
      K * ∑ d ∈ D, (d.totient : ℝ)/d
    calc
      _ = ∑ a, K * (weight a * ∑ d ∈ a.val, (d.totient : ℝ)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact mul_left_comm _ _ _
      _ = _ := by rw [← Finset.mul_sum, htotient]
  rw [hEntropy] at ac
  simpa only [mul_assoc] using ac

private theorem scalarCesaro_abs_le_one (u : ℕ → ℝ) (hu : ∀ t, |u t| ≤ 1) (N : ℕ) :
    |scalarCesaro u N| ≤ 1 := by
  unfold scalarCesaro
  by_cases h : N = 0
  · simp [h]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  rw [abs_div, abs_of_pos hN, div_le_one hN]
  calc
    _ ≤ ∑ t ∈ Finset.range N, |u t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hu t)
    _ = _ := by simp

private theorem bounded_multiplicative_correlation_tendsto {b r s : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : JointAll x) (m : ℕ → Fin 2)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → m (a*b) = m a + m b)
    (f : Fin r → AffineForm) (hf : Function.Injective f) (g : Fin s → AffineForm)
    (F : (Fin r → Fin b) → ℝ) (G : (Fin s → Fin 2) → ℝ)
    (hF : ∀ w, |F w| ≤ 1) (hG : ∀ w, |G w| ≤ 1) (hcenter : ∑ w, F w = 0) :
    Tendsto (scalarCesaro (fun t => F (fun i => x ((f i).cell t)) *
      G (fun i => m ((g i).cell t)))) atTop (𝓝 0) := by
  let u (t : ℕ) := F (fun i => x ((f i).cell t))*G (fun i => m ((g i).cell t))
  have hu (t : ℕ) := finite_product_abs_le_one F G hF hG (fun i => x ((f i).cell t))
    (fun i => m ((g i).cell t))
  change Tendsto (scalarCesaro u) atTop (𝓝 0)
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨η,hη,hbad⟩ := h
  have hfreq : ∃ᶠ n : ℕ in atTop, 0 < n ∧ η ≤ |scalarCesaro u n| := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,hd⟩ := hbad (max 1 N)
    exact ⟨n,(le_max_right 1 N).trans hn, by omega,
      by simpa only [Real.dist_eq, sub_zero] using hd⟩
  obtain ⟨n,hn,hsep⟩ := extraction_of_frequently_atTop hfreq
  have hmem (i : ℕ) : scalarCesaro u (n i) ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (scalarCesaro_abs_le_one u hu (n i))
  obtain ⟨δ,_,φ,hφ,hδ⟩ := isCompact_Icc.tendsto_subseq hmem
  have hδ' : Tendsto (fun j => scalarCesaro u (n (φ j))) atTop (𝓝 δ) := hδ
  have hsep' : η ≤ |δ| := ge_of_tendsto' hδ'.abs (fun j => (hsep (φ j)).2)
  let ε := |δ|/2
  have hε : 0 < ε := half_pos (hη.trans_le hsep')
  let C := (2*(r : ℝ)/ε^2) * ((stretchRootBudget g : ℝ)*Real.log 2)
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have hsmall : 0 < ε/(C+1) := div_pos hε (by linarith)
  obtain ⟨L,hL,hLsmall⟩ := exists_small_stretchTotientAverage hsmall
  have H := stretch_correlation_limit_bound hb hL x hx m hm f hf g F G hF hG hcenter
    (n ∘ φ) (hn.comp hφ) (fun j => (hsep (φ j)).1) hε hδ'
  have hCard : (0 : ℝ) < L.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (show L.divisors.Nonempty from
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hL.ne'⟩⟩)
  rw [abs_mul, abs_of_pos hCard] at H
  change (L.divisors.card : ℝ)*|δ| ≤ ε*(L.divisors.card : ℝ) +
    C*∑ d ∈ L.divisors, (d.totient : ℝ)/d at H
  have heq : |δ| = 2*ε := by dsimp only [ε]; ring
  rw [heq] at H
  have hsum : (0 : ℝ) ≤ ∑ d ∈ L.divisors, (d.totient : ℝ)/d := by positivity
  have hC1 : 0 < C+1 := by linarith
  have hcontra : (C+1)*(∑ d ∈ L.divisors, (d.totient : ℝ)/d) < ε*(L.divisors.card : ℝ) := by
    calc
      _ < (C+1)*(ε/(C+1)*(L.divisors.card : ℝ)) := mul_lt_mul_of_pos_left hLsmall hC1
      _ = _ := by rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hC1.ne']
  nlinarith

/-- Each completely multiplicative binary sign tape is orthogonal to
centered affine tests on every infinite-order normal source. -/
theorem affineOrthogonal_multiplicativeSign (m : ℕ → Fin 2)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → m (a*b) = m a + m b) :
    AffineOrthogonal m := by
  intro b hb x hx r s f g hf F G hcenter
  let A := 1 + ∑ w, |F w|
  let B := 1 + ∑ w, |G w|
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  let F' w := F w/A
  let G' w := G w/B
  have hF (w : Fin r → Fin b) : |F' w| ≤ 1 := by
    have H := Finset.single_le_sum (s := (Finset.univ : Finset (Fin r → Fin b)))
      (fun v _ => abs_nonneg (F v)) (Finset.mem_univ w)
    dsimp only [F']
    rw [abs_div, abs_of_pos hA, div_le_one hA]
    dsimp only [A]
    linarith
  have hG (w : Fin s → Fin 2) : |G' w| ≤ 1 := by
    have H := Finset.single_le_sum (s := (Finset.univ : Finset (Fin s → Fin 2)))
      (fun v _ => abs_nonneg (G v)) (Finset.mem_univ w)
    dsimp only [G']
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    dsimp only [B]
    linarith
  have hz : ∑ w, F' w = 0 := by simp only [F', ← Finset.sum_div, hcenter, zero_div]
  have H := (bounded_multiplicative_correlation_tendsto hb x hx m hm f hf g F' G' hF hG hz).const_mul (A*B)
  rw [mul_zero] at H
  apply H.congr
  intro N
  unfold scalarCesaro
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [F', G']
  field_simp [hA.ne', hB.ne']

end

end Agafonov.Algthermo.Order
