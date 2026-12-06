module
public import Agafonov.Algthermo.Energy.ReturnTupleUngrouping
public import Agafonov.Algthermo.UniformProjection
@[expose] public section

/-!
# Finite-horizon cylinders of return tuples

The return code of §4 of *Partition functions of finite-state energies and
loss of normality* couples the iid law of a fixed number of return blocks
to the uniform letter law at every horizon that contains those blocks.
The same coupling bounds the mass of return-tuple families by events on
a shorter deterministic prefix.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo
open scoped BigOperators Classical

/-- The letter word encoded by a tuple of return blocks. -/
def returnTupleCylinderWord {b n : ℕ} {v : List (Fin b)}
    (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}) : List (Fin b) :=
  (List.ofFn fun i => (Y i).val).flatten

private theorem returnTupleCylinderWord_succ {b n : ℕ} {v : List (Fin b)}
    (Y : Fin (n + 1) → {y : List (Fin b) // FirstReturnWord v y}) :
    returnTupleCylinderWord Y = (Y 0).val ++ returnTupleCylinderWord (fun i => Y i.succ) := by
  simp only [returnTupleCylinderWord, List.ofFn_succ, List.flatten_cons]

/-- A finite word cannot extend two different return tuples with the
same number of return blocks. -/
theorem returnTuple_eq_of_commonPrefix {b n : ℕ} {v w : List (Fin b)}
    (Y Z : Fin n → {y : List (Fin b) // FirstReturnWord v y})
    (hY : (returnTupleCylinderWord Y).IsPrefix w)
    (hZ : (returnTupleCylinderWord Z).IsPrefix w) : Y = Z := by
  induction n generalizing w with
  | zero =>
      funext i
      exact i.elim0
  | succ n ih =>
      let y := fun i : Fin n => Y i.succ
      let z := fun i : Fin n => Z i.succ
      have hY' : ((Y 0).val ++ returnTupleCylinderWord y).IsPrefix w :=
        returnTupleCylinderWord_succ Y ▸ hY
      have hZ' : ((Z 0).val ++ returnTupleCylinderWord z).IsPrefix w :=
        returnTupleCylinderWord_succ Z ▸ hZ
      have he : (Y 0).val = (Z 0).val :=
        firstReturnPrefix_unique (Y 0).property (Z 0).property
          ((List.prefix_append _ _).trans hY') ((List.prefix_append _ _).trans hZ')
      obtain ⟨s, hs⟩ := hY'
      obtain ⟨t, ht⟩ := hZ'
      have hst : returnTupleCylinderWord y ++ s = returnTupleCylinderWord z ++ t := by
        have hc : (Z 0).val ++ (returnTupleCylinderWord y ++ s) =
            (Z 0).val ++ (returnTupleCylinderWord z ++ t) := by
          simpa only [he, List.append_assoc] using hs.trans ht.symm
        exact List.append_cancel_left hc
      have het : y = z := ih (w := returnTupleCylinderWord y ++ s) y z ⟨s, rfl⟩ ⟨t, hst.symm⟩
      funext i
      exact Fin.cases (Subtype.ext he) (fun j => congrFun het j) i

/-- The horizon-`H` words with a prescribed initial list of letters. -/
noncomputable def returnWordCylinder {b : ℕ} (H : ℕ) (w : List (Fin b)) : Finset (Fin H → Fin b) := by
  classical
  exact Finset.univ.filter fun x => w.IsPrefix (List.ofFn x)

/-- Membership is the literal list-prefix relation. -/
theorem mem_returnWordCylinder {b H : ℕ} {w : List (Fin b)} {x : Fin H → Fin b} :
    x ∈ returnWordCylinder H w ↔ w.IsPrefix (List.ofFn x) := by
  classical
  simp only [returnWordCylinder, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem returnWordCylinder_prefix_projection {b H : ℕ} {w : List (Fin b)}
    (h : w.length ≤ H) (x : Fin H → Fin b) :
    w.IsPrefix (List.ofFn x) ↔ x ∘ Fin.castLE h = w.get := by
  constructor
  · intro hp
    funext i
    obtain ⟨i, hi⟩ := i
    have he := (List.prefix_iff_getElem.mp hp).2 i hi
    simpa only [Function.comp_apply, Fin.castLE, List.get_eq_getElem, List.getElem_ofFn] using he.symm
  · intro hp
    refine List.prefix_iff_getElem.mpr ⟨by simpa only [List.length_ofFn] using h, ?_⟩
    intro i hi
    have he := congrFun hp ⟨i, hi⟩
    simpa only [Function.comp_apply, Fin.castLE, List.get_eq_getElem, List.getElem_ofFn] using he.symm

/-- A prescribed initial word leaves every suffix letter freely assignable. -/
theorem returnWordCylinder_card {b H : ℕ} {w : List (Fin b)} (h : w.length ≤ H) :
    (returnWordCylinder H w).card = b ^ (H - w.length) := by
  classical
  have hc := projection_fiber_card (Fin.castLE h) (Fin.castLE_injective h) w.get
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  simp only [Fintype.card_fin] at hc
  rw [returnWordCylinder]
  rw [Finset.filter_congr (fun x _ => returnWordCylinder_prefix_projection h x)]
  exact hc

private theorem returnCylinder_probability_scale {b H N : ℕ} (hb : 0 < b) (h : N ≤ H) :
    (b : ℝ) ^ (H - N) / (b : ℝ) ^ H = ((b : ℝ) ^ N)⁻¹ := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hp : (b : ℝ) ^ H = (b : ℝ) ^ (H - N) * (b : ℝ) ^ N := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [div_eq_mul_inv, hp, mul_inv_rev, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero (H - N) hbR.ne'), mul_one]

/-- At every horizon long enough to contain it, a cylinder has its
usual uniform probability. -/
theorem returnWordCylinder_mass {b H : ℕ} (hb : 0 < b) {w : List (Fin b)}
    (h : w.length ≤ H) :
    ((returnWordCylinder H w).card : ℝ) / (b : ℝ) ^ H = ((b : ℝ) ^ w.length)⁻¹ := by
  rw [returnWordCylinder_card h, Nat.cast_pow, returnCylinder_probability_scale hb h]

/-- The union of the uniform cylinders of a finite family. -/
noncomputable def returnTupleCylinders {b n : ℕ} {v : List (Fin b)} (H : ℕ)
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y})) :
    Finset (Fin H → Fin b) := by
  classical
  exact T.biUnion fun Y => returnWordCylinder H (returnTupleCylinderWord Y)

/-- Distinct return tuples give disjoint cylinders even when the
concatenations have different letter lengths. -/
theorem returnTupleCylinder_disjoint {b n H : ℕ} {v : List (Fin b)}
    {Y Z : Fin n → {y : List (Fin b) // FirstReturnWord v y}} (hne : Y ≠ Z) :
    Disjoint (returnWordCylinder H (returnTupleCylinderWord Y))
      (returnWordCylinder H (returnTupleCylinderWord Z)) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hx'
  exact hne (returnTuple_eq_of_commonPrefix Y Z
    (mem_returnWordCylinder.mp hx) (mem_returnWordCylinder.mp hx'))

/-- The number of horizon words in the union is the sum of the numbers
of completions of the members of the family. -/
theorem returnTupleCylinders_card {b n H : ℕ} {v : List (Fin b)}
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y}))
    (hH : ∀ Y ∈ T, (returnTupleCylinderWord Y).length ≤ H) :
    (returnTupleCylinders H T).card = ∑ Y ∈ T, b ^ (H - (returnTupleCylinderWord Y).length) := by
  classical
  have hdis : (T : Set (Fin n → {y : List (Fin b) // FirstReturnWord v y})).PairwiseDisjoint
      (fun Y => returnWordCylinder H (returnTupleCylinderWord Y)) :=
    fun _ _ _ _ hne => returnTupleCylinder_disjoint hne
  rw [returnTupleCylinders, Finset.card_biUnion hdis]
  exact Finset.sum_congr rfl fun Y hY => returnWordCylinder_card (hH Y hY)

/-- Uniform letter mass of the horizon union equals the exact iid tuple
mass of the family. -/
theorem returnTupleCylinders_mass {b n H : ℕ} (hb : 0 < b) {v : List (Fin b)}
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y}))
    (hH : ∀ Y ∈ T, (returnTupleCylinderWord Y).length ≤ H) :
    ((returnTupleCylinders H T).card : ℝ) / (b : ℝ) ^ H =
      ∑ Y ∈ T, ∏ i, firstReturnWeight (Y i) := by
  classical
  have hdis : (T : Set (Fin n → {y : List (Fin b) // FirstReturnWord v y})).PairwiseDisjoint
      (fun Y => returnWordCylinder H (returnTupleCylinderWord Y)) :=
    fun _ _ _ _ hne => returnTupleCylinder_disjoint hne
  rw [returnTupleCylinders, Finset.card_biUnion hdis, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro Y hY
  rw [returnWordCylinder_mass hb (hH Y hY)]
  exact (firstReturnWeight_prod_eq Y).symm

/-- Lift an event on the first \`N\` letters to the length-\`H\` word layer. -/
noncomputable def returnTuplePrefixEvent {b N H : ℕ} (h : N ≤ H) (E : Finset (Fin N → Fin b)) :
    Finset (Fin H → Fin b) := by
  classical
  exact Finset.univ.filter fun x => x ∘ Fin.castLE h ∈ E

theorem mem_returnTuplePrefixEvent {b N H : ℕ} {h : N ≤ H} {E : Finset (Fin N → Fin b)}
    {x : Fin H → Fin b} :
    x ∈ returnTuplePrefixEvent h E ↔ x ∘ Fin.castLE h ∈ E := by
  classical
  simp only [returnTuplePrefixEvent, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem returnWordCylinder_ofFn_mem {b N H : ℕ} (h : N ≤ H)
    (u : Fin N → Fin b) (x : Fin H → Fin b) :
    x ∈ returnWordCylinder H (List.ofFn u) ↔ x ∘ Fin.castLE h = u := by
  rw [mem_returnWordCylinder]
  constructor
  · intro hu
    funext i
    obtain ⟨i, hi⟩ := i
    have hi' : i < (List.ofFn u).length := by simpa only [List.length_ofFn] using hi
    have he := (List.prefix_iff_getElem.mp hu).2 i hi'
    simpa only [Function.comp_apply, Fin.castLE, List.getElem_ofFn] using he.symm
  · intro hu
    refine List.prefix_iff_getElem.mpr ⟨by simpa only [List.length_ofFn] using h, ?_⟩
    intro i hi
    have hh : i < N := by simpa only [List.length_ofFn] using hi
    have he := congrFun hu ⟨i, hh⟩
    simpa only [Function.comp_apply, Fin.castLE, List.getElem_ofFn] using he.symm

/-- Enlarging the horizon freely adds the unobserved letters. -/
theorem returnTuplePrefixEvent_card {b N H : ℕ} (h : N ≤ H) (E : Finset (Fin N → Fin b)) :
    (returnTuplePrefixEvent h E).card = E.card * b ^ (H - N) := by
  classical
  let f := fun u : Fin N → Fin b => returnWordCylinder H (List.ofFn u)
  have hUnion : returnTuplePrefixEvent h E = E.biUnion f := by
    ext x
    rw [mem_returnTuplePrefixEvent, Finset.mem_biUnion]
    constructor
    · intro hx
      exact ⟨x ∘ Fin.castLE h, hx, (returnWordCylinder_ofFn_mem h _ x).mpr rfl⟩
    · rintro ⟨u, hu, hx⟩
      rw [(returnWordCylinder_ofFn_mem h u x).mp hx]
      exact hu
  have hdis : (E : Set (Fin N → Fin b)).PairwiseDisjoint f := by
    intro u _ u' _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hne (((returnWordCylinder_ofFn_mem h u x).mp hx).symm.trans
      ((returnWordCylinder_ofFn_mem h u' x).mp hx'))
  rw [hUnion, Finset.card_biUnion hdis]
  have hcard (u : Fin N → Fin b) : (f u).card = b ^ (H - N) := by
    simpa only [List.length_ofFn] using
      (returnWordCylinder_card (w := List.ofFn u) (by simpa only [List.length_ofFn] using h))
  simp only [hcard, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- The lifted event has the same normalized uniform mass at either horizon. -/
theorem returnTuplePrefixEvent_mass {b N H : ℕ} (hb : 0 < b) (h : N ≤ H)
    (E : Finset (Fin N → Fin b)) :
    ((returnTuplePrefixEvent h E).card : ℝ) / (b : ℝ) ^ H = (E.card : ℝ) / (b : ℝ) ^ N := by
  rw [returnTuplePrefixEvent_card, Nat.cast_mul, Nat.cast_pow, mul_div_assoc,
    returnCylinder_probability_scale hb h, div_eq_mul_inv]

/-- A finite family whose cylinders imply a shorter prefix event has
no more return-law mass than the uniform probability of that event. -/
theorem returnTupleCylinders_mass_le_prefixEvent {b n N H : ℕ} (hb : 0 < b)
    {v : List (Fin b)} (h : N ≤ H)
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y})) (E : Finset (Fin N → Fin b))
    (hH : ∀ Y ∈ T, (returnTupleCylinderWord Y).length ≤ H)
    (hImp : ∀ Y ∈ T, ∀ x : Fin H → Fin b,
      (returnTupleCylinderWord Y).IsPrefix (List.ofFn x) → x ∘ Fin.castLE h ∈ E) :
    (∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)) ≤ (E.card : ℝ) / (b : ℝ) ^ N := by
  classical
  have hsub : returnTupleCylinders H T ⊆ returnTuplePrefixEvent h E := by
    intro x hx
    obtain ⟨Y, hY, hy⟩ := Finset.mem_biUnion.mp hx
    exact mem_returnTuplePrefixEvent.mpr (hImp Y hY x (mem_returnWordCylinder.mp hy))
  rw [← returnTupleCylinders_mass hb T hH, ← returnTuplePrefixEvent_mass hb h E]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast Finset.card_le_card hsub

/-- If the cylinders exclude a shorter prefix event, the return-law
mass of the family and the uniform mass of that event sum to at most one. -/
theorem returnTupleCylinders_mass_add_prefixEvent_le_one {b n N H : ℕ} (hb : 0 < b)
    {v : List (Fin b)} (h : N ≤ H)
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y})) (E : Finset (Fin N → Fin b))
    (hH : ∀ Y ∈ T, (returnTupleCylinderWord Y).length ≤ H)
    (hExcl : ∀ Y ∈ T, ∀ x : Fin H → Fin b,
      (returnTupleCylinderWord Y).IsPrefix (List.ofFn x) → x ∘ Fin.castLE h ∉ E) :
    (∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)) + (E.card : ℝ) / (b : ℝ) ^ N ≤ 1 := by
  classical
  have hdis : Disjoint (returnTupleCylinders H T) (returnTuplePrefixEvent h E) := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨Y, hY, hy⟩ := Finset.mem_biUnion.mp hx
    exact (hExcl Y hY x (mem_returnWordCylinder.mp hy)) (mem_returnTuplePrefixEvent.mp he)
  have hcard : (returnTupleCylinders H T).card + (returnTuplePrefixEvent h E).card ≤ b ^ H := by
    rw [← Finset.card_union_of_disjoint hdis]
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
      Finset.card_le_univ (returnTupleCylinders H T ∪ returnTuplePrefixEvent h E)
  have hDen : 0 < (b : ℝ) ^ H := pow_pos (Nat.cast_pos.mpr hb) _
  rw [← returnTupleCylinders_mass hb T hH, ← returnTuplePrefixEvent_mass hb h E, ← add_div]
  apply (div_le_iff₀ hDen).mpr
  rw [one_mul]
  exact_mod_cast hcard

/-- If the observed return tuple already reaches \`N\` letters, a
compatible horizon word has the same first \`N\` letters as the tuple. -/
theorem returnTuple_observedPrefix {b n N H : ℕ} {v : List (Fin b)}
    (h : N ≤ H) (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y})
    (x : Fin H → Fin b) (hN : N ≤ (returnTupleCylinderWord Y).length)
    (hY : (returnTupleCylinderWord Y).IsPrefix (List.ofFn x)) :
    (List.ofFn (x ∘ Fin.castLE h)).IsPrefix (returnTupleCylinderWord Y) := by
  have hp : (List.ofFn (x ∘ Fin.castLE h)).IsPrefix (List.ofFn x) :=
    mem_returnWordCylinder.mp ((returnWordCylinder_ofFn_mem h _ x).mpr rfl)
  rcases List.prefix_or_prefix_of_prefix hp hY with h1 | h2
  · exact h1
  · have hlen : (List.ofFn (x ∘ Fin.castLE h)).length ≤ (returnTupleCylinderWord Y).length := by
      simpa only [List.length_ofFn] using hN
    have he := h2.eq_of_length_le hlen
    exact ⟨[], by simpa only [List.append_nil] using he.symm⟩

/-- The mass outside a finite return-tuple family is the complement of
its horizon-cylinder mass. -/
theorem returnTupleCylinders_compl_mass {b n H : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ [])
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y}))
    (hH : ∀ Y ∈ T, (returnTupleCylinderWord Y).length ≤ H) :
    (∑' Y : Fin n → {y : List (Fin b) // FirstReturnWord v y},
      if Y ∈ T then 0 else ∏ i, firstReturnWeight (Y i)) =
      1 - ((returnTupleCylinders H T).card : ℝ) / (b : ℝ) ^ H := by
  classical
  let P : PlantingLaw {y : List (Fin b) // FirstReturnWord v y} (fun _ => 0) :=
    ⟨firstReturnWeight, firstReturnWeight_nonneg, firstReturnWeight_hasSum hb hv, by simp⟩
  let q : (Fin n → {y : List (Fin b) // FirstReturnWord v y}) → ℝ := plantingTupleWeight P
  let inside := fun Y => if Y ∈ T then q Y else 0
  let outside := fun Y => if Y ∈ T then 0 else q Y
  have hq : HasSum q 1 := (plantingIIDTupleLaw P (fun _ => le_rfl) n).total
  have hq0 : ∀ Y, 0 ≤ q Y := (plantingIIDTupleLaw P (fun _ => le_rfl) n).nonneg
  have hi : Summable inside := by
    refine hq.summable.of_nonneg_of_le (fun Y => ?_) (fun Y => ?_)
    · unfold inside
      split_ifs <;> first | exact hq0 Y | exact le_rfl
    · unfold inside
      split_ifs <;> first | exact hq0 Y | exact le_rfl
  have ho : Summable outside := by
    refine hq.summable.of_nonneg_of_le (fun Y => ?_) (fun Y => ?_)
    · unfold outside
      split_ifs <;> first | exact hq0 Y | exact le_rfl
    · unfold outside
      split_ifs <;> first | exact hq0 Y | exact le_rfl
  have hit : (∑' Y, inside Y) = ∑ Y ∈ T, q Y := by
    rw [tsum_eq_sum (s := T) (fun Y hY => by simp only [inside, ite_eq_right hY])]
    exact Finset.sum_congr rfl fun Y hY => ite_eq_left hY
  have hsum : (∑' Y, outside Y) + (∑' Y, inside Y) = 1 := by
    rw [← ho.tsum_add hi, ← hq.tsum_eq]
    exact tsum_congr fun Y => by by_cases h : Y ∈ T <;> simp only [inside, outside, h, ite_true, ite_false,
      add_zero, zero_add]
  change (∑' Y, outside Y) = _
  rw [returnTupleCylinders_mass (show 0 < b by omega) T hH]
  change (∑' Y, outside Y) = 1 - (∑ Y ∈ T, q Y)
  exact eq_sub_of_add_eq (by simpa only [hit] using hsum)


end Agafonov.Algthermo.Energy
