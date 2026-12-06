module
public import Agafonov.Algthermo.PushdownEmpiricalSurprisal
public import Agafonov.Algthermo.PushdownEntropyOverhead
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
@[expose] public section

/-! Subprobability weights for finite binary output words and finite
lists of descriptions, and empirical entropy bounds for decoded labels. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

/-- Uniform length in 0,...,m, followed by a uniform word of that length. -/
def compressorWordWeight (m : ℕ) (v : Word) : ℝ :=
  if v.length ≤ m then (1/2 : ℝ)^v.length / ((m : ℝ)+1) else 0

theorem compressor_word_card_le (S : Finset Word) (n : ℕ)
    (hS : ∀ v ∈ S, v.length = n) : S.card ≤ 2^n := by
  classical
  let U : Finset (Fin n → Bit) := Finset.univ
  have hsub : S ⊆ U.image List.ofFn := by
    intro v hv
    have hn := hS v hv
    have he : ∃ f : Fin n → Bit, List.ofFn f = v := by
      rw [← hn]
      exact ⟨v.get,List.ofFn_get v⟩
    obtain ⟨f,hf⟩ := he
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hf⟩
  calc
    S.card ≤ (U.image List.ofFn).card := Finset.card_le_card hsub
    _ ≤ U.card := Finset.card_image_le
    _ = 2^n := by
      change Fintype.card (Fin n → Fin 2) = _
      simp only [Fintype.card_fun, Fintype.card_fin]

theorem compressor_word_weight_nonneg (m : ℕ) (v : Word) :
    0 ≤ compressorWordWeight m v := by
  unfold compressorWordWeight
  split
  · exact div_nonneg (pow_nonneg (by norm_num) _) (by positivity)
  · exact le_rfl

theorem compressor_word_weight_sum (m : ℕ) (S : Finset Word) :
    ∑ v ∈ S, compressorWordWeight m v ≤ 1 := by
  classical
  let U := S.filter (fun v => v.length ≤ m)
  have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
  have hrestrict :
      (∑ v ∈ S, compressorWordWeight m v) =
        ∑ v ∈ U, compressorWordWeight m v := by
    unfold U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v.length ≤ m <;> simp [compressorWordWeight,h]
  have hmap : ∀ v ∈ U, v.length ∈ Finset.range (m+1) := by
    intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2)
  have hrow (n : ℕ) (hn : n ∈ Finset.range (m+1)) :
      (∑ v ∈ U.filter (fun v => v.length = n), compressorWordWeight m v) ≤
        1 / ((m : ℝ)+1) := by
    let V := U.filter (fun v => v.length = n)
    have hV (v : Word) (hv : v ∈ V) : v.length = n :=
      (Finset.mem_filter.mp hv).2
    have hn' : n ≤ m := by
      have H := Finset.mem_range.mp hn
      omega
    have hcard : (V.card : ℝ) ≤ (2 : ℝ)^n := by
      exact_mod_cast compressor_word_card_le V n hV
    have hnonneg : 0 ≤ (1/2 : ℝ)^n / ((m : ℝ)+1) :=
      div_nonneg (pow_nonneg (by norm_num) _) hm.le
    calc
      _ = ∑ _v ∈ V, (1/2 : ℝ)^n / ((m : ℝ)+1) := by
        apply Finset.sum_congr rfl
        intro v hv
        unfold compressorWordWeight
        rw [hV v hv, ite_eq_left hn']
      _ = (V.card : ℝ) * ((1/2 : ℝ)^n / ((m : ℝ)+1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ)^n * ((1/2 : ℝ)^n / ((m : ℝ)+1)) :=
        mul_le_mul_of_nonneg_right hcard hnonneg
      _ = _ := by
        rw [← mul_div_assoc, ← mul_pow]
        norm_num
  rw [hrestrict, ← Finset.sum_fiberwise_of_maps_to hmap (compressorWordWeight m)]
  calc
    _ ≤ ∑ _n ∈ Finset.range (m+1), 1 / ((m : ℝ)+1) :=
      Finset.sum_le_sum hrow
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hm.ne']

private theorem compressor_log_half :
    Real.log (1/2 : ℝ) = -Real.log 2 := by
  rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub]

theorem compressor_word_weight_score (m : ℕ) (v : Word)
    (hv : v.length ≤ m) :
    0 < compressorWordWeight m v ∧
    logBits (1 / compressorWordWeight m v) =
      (v.length : ℝ) + logBits ((m : ℝ)+1) := by
  have ha : 0 < (1/2 : ℝ)^v.length := pow_pos (by norm_num) _
  have hb : 0 < (m : ℝ)+1 := by positivity
  rw [compressorWordWeight, ite_eq_left hv]
  refine ⟨div_pos ha hb, ?_⟩
  unfold logBits
  rw [Real.log_div one_ne_zero (div_ne_zero ha.ne' hb.ne'),
    Real.log_one, Real.log_div ha.ne' hb.ne', Real.log_pow, compressor_log_half]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog]
  ring

theorem compressor_interval_prior_nonneg (t : ℕ) : 0 ≤ intervalPrior t := by
  exact (intervalPrior_cost t).1.le

theorem compressor_interval_prior_finite_sum (T : Finset ℕ) :
    ∑ t ∈ T, intervalPrior t ≤ 1 := by
  let m := ∑ t ∈ T, t
  have hsub : T ⊆ Finset.range (m+1) := by
    intro t ht
    have hle : t ≤ m :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun x _ => Nat.zero_le x) ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  calc
    _ ≤ ∑ t ∈ Finset.range (m+1), intervalPrior t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t _ _ => compressor_interval_prior_nonneg t)
    _ = 1-1/((m : ℝ)+2) := intervalPrior_sum m
    _ ≤ 1 := sub_le_self _ (by positivity)

/-- A geometric stopping probability, followed by independent entries. -/
def compressorListWeight {D : Type} (p : D → ℝ) (ds : List D) : ℝ :=
  (1/2 : ℝ)^(ds.length+1) * (ds.map p).prod

private theorem compressor_mapped_prod_nonneg {D : Type} (p : D → ℝ)
    (hp : ∀ d, 0 ≤ p d) (ds : List D) : 0 ≤ (ds.map p).prod := by
  apply List.prod_nonneg
  intro v hv
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  exact hp d

theorem compressor_fixed_list_weight_total {D : Type} (p : D → ℝ)
    (T : Finset D) (S : Finset (List D)) (n : ℕ)
    (hp : ∀ d, 0 ≤ p d)
    (hS : ∀ ds ∈ S, ds.length = n ∧ ∀ d ∈ ds, d ∈ T) :
    (∑ ds ∈ S, (ds.map p).prod) ≤ (∑ d ∈ T, p d)^n := by
  classical
  let U := Fintype.piFinset (fun _ : Fin n => T)
  let F : (Fin n → D) → List D := List.ofFn
  have hsub : S ⊆ U.image F := by
    intro ds hds
    obtain ⟨hlen,hmem⟩ := hS ds hds
    have he : ∃ f : Fin n → D, (∀ i, f i ∈ T) ∧ List.ofFn f = ds := by
      rw [← hlen]
      exact ⟨ds.get,fun i => hmem _ (List.get_mem ds i),List.ofFn_get ds⟩
    obtain ⟨f,hf,heq⟩ := he
    exact Finset.mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr hf,heq⟩
  calc
    _ ≤ ∑ ds ∈ U.image F, (ds.map p).prod :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ds _ _ => compressor_mapped_prod_nonneg p hp ds)
    _ = ∑ f ∈ U, ((F f).map p).prod :=
      Finset.sum_image List.ofFn_injective.injOn
    _ = ∑ f ∈ U, ∏ i : Fin n, p (f i) := by
      apply Finset.sum_congr rfl
      intro f _
      change ((List.ofFn f).map p).prod = _
      rw [List.map_ofFn, List.prod_ofFn]
      rfl
    _ = _ := (Finset.sum_pow' T p n).symm

theorem compressor_list_weight_nonneg {D : Type} (p : D → ℝ)
    (hp : ∀ d, 0 ≤ p d) (ds : List D) :
    0 ≤ compressorListWeight p ds := by
  unfold compressorListWeight
  exact mul_nonneg (pow_nonneg (by norm_num) _)
    (compressor_mapped_prod_nonneg p hp ds)

private theorem compressor_geometric_sum_le (n : ℕ) :
    (∑ r ∈ Finset.range n, (1/2 : ℝ)^(r+1)) ≤ 1 := by
  have h : (∑ r ∈ Finset.range n, (1/2 : ℝ)^(r+1)) =
      1-(1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [h]
  exact sub_le_self _ (pow_nonneg (by norm_num) _)

theorem compressor_list_weight_sum {D : Type} (p : D → ℝ)
    (hp : ∀ d, 0 ≤ p d)
    (hs : ∀ T : Finset D, ∑ d ∈ T, p d ≤ 1)
    (S : Finset (List D)) :
    ∑ ds ∈ S, compressorListWeight p ds ≤ 1 := by
  classical
  let T : Finset D := S.biUnion List.toFinset
  let m := ∑ ds ∈ S, ds.length
  have hmem (ds : List D) (hds : ds ∈ S) (d : D) (hd : d ∈ ds) : d ∈ T :=
    Finset.mem_biUnion.mpr ⟨ds,hds,List.mem_toFinset.mpr hd⟩
  have hmap : ∀ ds ∈ S, ds.length ∈ Finset.range (m+1) := by
    intro ds hds
    have hle : ds.length ≤ m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hds
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hsum : 0 ≤ ∑ d ∈ T, p d := Finset.sum_nonneg fun d _ => hp d
  have hpow (n : ℕ) : (∑ d ∈ T, p d)^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        calc
          _ ≤ 1 * (∑ d ∈ T, p d) := mul_le_mul_of_nonneg_right ih hsum
          _ ≤ 1 := by simpa only [one_mul] using hs T
  have hrow (n : ℕ) (_hn : n ∈ Finset.range (m+1)) :
      (∑ ds ∈ S.filter (fun ds => ds.length = n), compressorListWeight p ds) ≤
        (1/2 : ℝ)^(n+1) := by
    let V := S.filter (fun ds => ds.length = n)
    have hV (ds : List D) (hds : ds ∈ V) :
        ds.length = n ∧ ∀ d ∈ ds, d ∈ T :=
      ⟨(Finset.mem_filter.mp hds).2,hmem ds (Finset.mem_filter.mp hds).1⟩
    have hprod : (∑ ds ∈ V, (ds.map p).prod) ≤ 1 :=
      (compressor_fixed_list_weight_total p T V n hp hV).trans (hpow n)
    calc
      _ = ∑ ds ∈ V, (1/2 : ℝ)^(n+1) * (ds.map p).prod := by
        apply Finset.sum_congr rfl
        intro ds hds
        unfold compressorListWeight
        rw [(hV ds hds).1]
      _ = (1/2 : ℝ)^(n+1) * (∑ ds ∈ V, (ds.map p).prod) :=
        by rw [Finset.mul_sum]
      _ ≤ (1/2 : ℝ)^(n+1) * 1 :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg (by norm_num) _)
      _ = _ := mul_one _
  rw [← Finset.sum_fiberwise_of_maps_to hmap (compressorListWeight p)]
  exact (Finset.sum_le_sum hrow).trans (compressor_geometric_sum_le (m+1))

private theorem compressor_recip_mul_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logBits (1/(a*b)) = logBits (1/a) + logBits (1/b) := by
  simp only [logBits, one_div, Real.log_inv, Real.log_mul ha.ne' hb.ne',
    neg_add, add_div]

private theorem compressor_half_pow_cost (n : ℕ) :
    logBits (1/(1/2 : ℝ)^n) = (n : ℝ) := by
  have hp : 0 < (1/2 : ℝ)^n := pow_pos (by norm_num) _
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold logBits
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, Real.log_pow, compressor_log_half]
  field_simp [hlog]
  ring

private theorem compressor_mapped_prod_score {D : Type} (p : D → ℝ)
    (ds : List D) (hp : ∀ d ∈ ds, 0 < p d) :
    0 < (ds.map p).prod ∧
      logBits (1/(ds.map p).prod) = (ds.map fun d => logBits (1/p d)).sum := by
  induction ds with
  | nil => simp [logBits]
  | cons d ds ih =>
      have hd : 0 < p d := hp d (List.mem_cons_self ..)
      have htail : ∀ a ∈ ds, 0 < p a := fun a ha => hp a (List.mem_cons_of_mem _ ha)
      obtain ⟨hpos,hcost⟩ := ih htail
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact ⟨mul_pos hd hpos,
        (compressor_recip_mul_cost hd hpos).trans
          (congrArg (fun x => logBits (1/p d)+x) hcost)⟩

theorem compressor_list_weight_score {D : Type} (p : D → ℝ)
    (ds : List D) (hp : ∀ d ∈ ds, 0 < p d) :
    0 < compressorListWeight p ds ∧
    logBits (1 / compressorListWeight p ds) =
      (ds.length : ℝ) + 1 + (ds.map fun d => logBits (1 / p d)).sum := by
  have hp' : 0 < (ds.map p).prod ∧
      logBits (1/(ds.map p).prod) = (ds.map fun d => logBits (1/p d)).sum :=
    compressor_mapped_prod_score p ds hp
  have ha : 0 < (1/2 : ℝ)^(ds.length+1) := pow_pos (by norm_num) _
  unfold compressorListWeight
  refine ⟨mul_pos ha hp'.1, ?_⟩
  rw [compressor_recip_mul_cost ha hp'.1, compressor_half_pow_cost, hp'.2,
    Nat.cast_add,Nat.cast_one]

/-- Restrict the description type to T and apply the finite description
bound. The collision implication makes decoding well-defined on the
observations, with no decoder assumption away from the sample. -/
theorem compressor_empirical_code_bound {I A D : Type}
    (S : Finset I) (hS : S.Nonempty) (T : Finset D)
    (obs : I → A) (desc : I → D) (p : D → ℝ)
    (hmem : ∀ i ∈ S, desc i ∈ T)
    (hp : ∀ d ∈ T, 0 ≤ p d)
    (hs : ∑ d ∈ T, p d ≤ 1)
    (hpos : ∀ i ∈ S, 0 < p (desc i))
    (hdec : ∀ i ∈ S, ∀ j ∈ S, desc i = desc j → obs i = obs j) :
    empiricalSurprisal S obs ≤
      (∑ i ∈ S, logBits (1 / p (desc i))) / (S.card : ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  let B := {d : D // d ∈ T}
  let desc' (i : I) : B :=
    if hi : i ∈ S then ⟨desc i, hmem i hi⟩ else ⟨desc i₀,hmem i₀ hi₀⟩
  let weight (d : B) : ℝ := p d.val
  let decode (d : B) : Option A :=
    if h : ∃ j ∈ S, desc j = d.val then
      some (obs (Classical.choose h))
    else none
  have hd' (i : I) (hi : i ∈ S) : desc' i = ⟨desc i,hmem i hi⟩ :=
    dite_eq_left hi
  have hw (d : B) : 0 ≤ weight d := hp d.val d.property
  have hsum : (∑ d : B, weight d) ≤ 1 := by
    change (∑ d : T, p (d : D)) ≤ 1
    rw [Finset.sum_coe_sort]
    exact hs
  have hdecode (i : I) (hi : i ∈ S) : decode (desc' i) = some (obs i) := by
    rw [hd' i hi]
    let d : B := ⟨desc i,hmem i hi⟩
    change decode d = some (obs i)
    have he : ∃ j ∈ S, desc j = d.val := ⟨i,hi,rfl⟩
    have hj := Classical.choose_spec he
    unfold decode
    rw [dite_eq_left he]
    exact congrArg some (hdec (Classical.choose he) hj.1 i hi hj.2)
  have hpos' (i : I) (hi : i ∈ S) : 0 < weight (desc' i) := by
    rw [hd' i hi]
    exact hpos i hi
  have H := empiricalSurprisal_le_description_cost S ⟨i₀,hi₀⟩
    obs desc' decode weight hw hsum hdecode hpos'
  have he : (∑ i ∈ S, logBits (1 / weight (desc' i))) =
      ∑ i ∈ S, logBits (1 / p (desc i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hd' i hi]
  rw [he] at H
  exact H

end
end Agafonov.Algthermo.Storage
