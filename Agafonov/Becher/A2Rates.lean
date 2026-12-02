import Agafonov.Becher.A2Records
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Emission bounds and sampling compression rates

Becher and Heiber, TCS 477 (2013), §2.2, U2 and D5.
Bound the emissions per read, and compare an arbitrary prefix with
the preceding positive-stride block boundary using a vanishing error.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped ENNReal BigOperators

private theorem total_append {a b d q : ℕ} (C : SequentialTable a b d q)
    (u v : List (Fin a)) :
    C.totalLength (u++v) = C.totalLength u +
      ∑ i : Fin d, ((C.runFrom (C.endState u) v).2 i).length := by
  unfold SequentialTable.totalLength SequentialTable.output SequentialTable.endState
    SequentialTable.record
  rw [C.runFrom_append]
  simp only [List.length_append, Finset.sum_add_distrib]

private theorem rate_prefix_succ {a : ℕ} (x : ℕ → Fin a) (n : ℕ) :
    prefixList x (n+1) = prefixList x n ++ [x n] := by
  have hs : prefixList (fun i => x (n+i)) 1 = [x n] := by
    simp [prefixList]
  rw [prefix_add, hs]

private theorem run_length_bound {a b d q : ℕ} (C : SequentialTable a b d q)
    (M : ℕ) (hM : ∀ p x, (∑ i : Fin d, ((C.step p x).2 i).length) ≤ M)
    (p : Fin q) (u : List (Fin a)) :
    (∑ i : Fin d, ((C.runFrom p u).2 i).length) ≤ M * u.length := by
  induction u generalizing p with
  | nil => simp [SequentialTable.runFrom]
  | cons x u ih =>
      change (∑ i : Fin d,
        (((C.step p x).2 i) ++ ((C.runFrom (C.step p x).1 u).2 i)).length) ≤
        M * (u.length+1)
      rw [Nat.mul_succ]
      simp only [List.length_append, Finset.sum_add_distrib]
      calc
        _ ≤ M + M * u.length := Nat.add_le_add (hM p x) (ih (C.step p x).1)
        _ = _ := Nat.add_comm _ _

private theorem prefix_ratio_bound {a b d q : ℕ} (C : SequentialTable a b d q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (M : ℕ)
    (hM : ∀ u, C.totalLength u ≤ M * u.length)
    (x : ℕ → Fin a) (n : ℕ) :
    C.prefixRatio ha hb x n ≤ (M : ℝ≥0∞) / ENNReal.ofReal (informationUnit a b) := by
  by_cases hn : n = 0
  · subst n
    rw [SequentialTable.prefixRatio_zero]
    exact zero_le
  · rw [SequentialTable.prefixRatio, if_neg hn]
    have hbound := hM (prefixList x n)
    rw [prefix_length] at hbound
    have hnz : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
    have hnt : (n : ℝ≥0∞) ≠ ∞ := by simp
    calc
      _ ≤ ((M*n : ℕ) : ℝ≥0∞) /
          ((n : ℝ≥0∞) * ENNReal.ofReal (informationUnit a b)) :=
        ENNReal.div_le_div_right (by exact_mod_cast hbound) _
      _ = _ := by
        rw [Nat.cast_mul, mul_comm (M : ℝ≥0∞) (n : ℝ≥0∞),
          ENNReal.mul_div_mul_left _ _ hnz hnt]

/-- U2: a common finite emission bound controls all lengths and rates. -/
theorem boundedEmissionStatement_holds : boundedEmissionStatement := by
  classical
  intro a b d q ha hb _hd C
  let M : ℕ := ∑ p : Fin q, ∑ x : Fin a, ∑ i : Fin d, ((C.step p x).2 i).length
  have hM (p : Fin q) (x : Fin a) :
      (∑ i : Fin d, ((C.step p x).2 i).length) ≤ M := by
    calc
      _ ≤ ∑ y : Fin a, ∑ i : Fin d, ((C.step p y).2 i).length :=
        Finset.single_le_sum
          (fun y _ => Nat.zero_le (∑ i : Fin d, ((C.step p y).2 i).length))
          (Finset.mem_univ x)
      _ ≤ M :=
        Finset.single_le_sum
          (fun s _ => Nat.zero_le
            (∑ y : Fin a, ∑ i : Fin d, ((C.step s y).2 i).length))
          (Finset.mem_univ p)
  have hword (u : List (Fin a)) : C.totalLength u ≤ M * u.length :=
    run_length_bound C M hM C.start u
  refine ⟨M,hM,hword,?_,?_⟩
  · intro x n
    have he : C.totalLength (prefixList x (n+1)) =
        C.totalLength (prefixList x n) +
          ∑ i : Fin d, ((C.step (C.endState (prefixList x n)) (x n)).2 i).length := by
      rw [rate_prefix_succ, total_append]
      simp [SequentialTable.runFrom]
    rw [he]
    have hh := hM (C.endState (prefixList x n)) (x n)
    constructor <;> omega
  · intro x
    unfold SequentialTable.streamRate
    calc
      _ ≤ liminf (fun _ : ℕ => (M : ℝ≥0∞) /
          ENNReal.ofReal (informationUnit a b)) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall
          (prefix_ratio_bound C ha hb M hword x))
      _ = _ := Filter.liminf_const _

private theorem stride_tendsto (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => r*n) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨N,fun n hn => ?_⟩
  have hh := Nat.mul_le_mul_right n (show 1 ≤ r by omega)
  rw [Nat.one_mul] at hh
  exact hn.trans hh

private theorem quotient_tendsto (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => n/r) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨N*r,fun n hn => ?_⟩
  exact (Nat.le_div_iff_mul_le hr).mpr hn

private theorem denominator_nonzero (n : ℕ) (I : ℝ≥0∞)
    (hn : 0 < n) (hI : I ≠ 0) : (n : ℝ≥0∞)*I ≠ 0 := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  exact mul_ne_zero hn' hI

private theorem denominator_finite (n : ℕ) (I : ℝ≥0∞) (hI : I ≠ ∞) :
    (n : ℝ≥0∞)*I ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) hI

/-- A preceding complete stride has rate at most the current rate
plus the contribution of at most r extra symbols at the emission bound. -/
private theorem stride_error {a b d q : ℕ} (C : SequentialTable a b d q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a)
    (M : ℕ) (hword : ∀ u, C.totalLength u ≤ M*u.length)
    (hmono : Monotone (fun n => C.totalLength (prefixList x n)))
    (r n : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    C.prefixRatio ha hb x (r*(n/r)) ≤ C.prefixRatio ha hb x n +
      ((M*r : ℕ) : ℝ≥0∞) /
        ((n : ℝ≥0∞) * ENNReal.ofReal (informationUnit a b)) := by
  let I := ENNReal.ofReal (informationUnit a b)
  have hI : I ≠ 0 := (ENNReal.ofReal_pos.mpr (informationUnit_pos ha hb)).ne'
  have hIt : I ≠ ∞ := ENNReal.ofReal_ne_top
  let m := r*(n/r)
  let s := n%r
  have hsum : m+s = n := by
    change r*(n/r)+n%r = n
    rw [Nat.add_comm, Nat.mod_add_div]
  have hs : s < r := Nat.mod_lt _ hr
  have hm : 0 < m := Nat.mul_pos hr (Nat.div_pos hn hr)
  have hn' : 0 < n := hr.trans_le hn
  have hmle : m ≤ n := by omega
  let P := C.prefixRatio ha hb x m
  have hP : P ≤ (M : ℝ≥0∞)/I := prefix_ratio_bound C ha hb M hword x m
  have hmul : P * ((m : ℝ≥0∞)*I) =
      (C.totalLength (prefixList x m) : ℝ≥0∞) := by
    change C.prefixRatio ha hb x m * ((m : ℝ≥0∞)*I) = _
    rw [SequentialTable.prefixRatio, if_neg (Nat.ne_of_gt hm)]
    exact ENNReal.div_mul_cancel (denominator_nonzero m I hm hI)
      (denominator_finite m I hIt)
  have hrem : P * ((s : ℝ≥0∞)*I) ≤ ((M*r : ℕ) : ℝ≥0∞) := by
    have hsr : (s : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hs.le
    calc
      _ ≤ ((M : ℝ≥0∞)/I) * ((r : ℝ≥0∞)*I) :=
        mul_le_mul' hP (mul_le_mul_left hsr I)
      _ = (((M : ℝ≥0∞)/I)*I)*(r : ℝ≥0∞) := by ac_rfl
      _ = _ := by rw [ENNReal.div_mul_cancel hI hIt, Nat.cast_mul]
  have hlen : (C.totalLength (prefixList x m) : ℝ≥0∞) ≤
      (C.totalLength (prefixList x n) : ℝ≥0∞) := by
    exact_mod_cast (show C.totalLength (prefixList x m) ≤
      C.totalLength (prefixList x n) from hmono hmle)
  have hcast : (n : ℝ≥0∞) = (m : ℝ≥0∞)+(s : ℝ≥0∞) := by
    exact_mod_cast hsum.symm
  have hmain : P * ((n : ℝ≥0∞)*I) ≤
      (C.totalLength (prefixList x n) : ℝ≥0∞) + ((M*r : ℕ) : ℝ≥0∞) := by
    calc
      _ = P * ((m : ℝ≥0∞)*I) + P * ((s : ℝ≥0∞)*I) := by
        rw [hcast, add_mul, mul_add]
      _ ≤ _ := by rw [hmul]; exact add_le_add hlen hrem
  change P ≤ C.prefixRatio ha hb x n +
    ((M*r : ℕ) : ℝ≥0∞) / ((n : ℝ≥0∞)*I)
  have hnratio : C.prefixRatio ha hb x n =
      (C.totalLength (prefixList x n) : ℝ≥0∞) / ((n : ℝ≥0∞)*I) := by
    rw [SequentialTable.prefixRatio, if_neg (Nat.ne_of_gt hn')]
  rw [hnratio, ← ENNReal.add_div]
  exact (ENNReal.le_div_iff_mul_le
    (Or.inl (denominator_nonzero n I hn' hI))
    (Or.inl (denominator_finite n I hIt))).mpr hmain

private theorem error_tendsto (K : ℕ) (I : ℝ≥0∞) (hI : I ≠ 0) (hIt : I ≠ ∞) :
    Tendsto (fun n : ℕ => (K : ℝ≥0∞)/((n : ℝ≥0∞)*I)) atTop (𝓝 0) := by
  have hK : (K : ℝ≥0∞)/I ≠ ∞ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (by simp) (by simp [hI])
  have ht := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)/I)
    ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hK)
  rw [mul_zero] at ht
  refine ht.congr (fun n => ?_)
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hIt) (Or.inr hI)]
  ring

/-- U2: every positive-stride subsequence of complete blocks has
the same liminf as all physical input cutoffs. -/
theorem multiplesRateStatement_holds : multiplesRateStatement := by
  intro a b d q ha hb hd C x r hr
  obtain ⟨M,_hM,hword,hinc,_hrate⟩ :=
    boundedEmissionStatement_holds a b d q ha hb hd C
  have hm : Monotone (fun n => C.totalLength (prefixList x n)) :=
    monotone_nat_of_le_succ (fun n => (hinc x n).1)
  let F := C.prefixRatio ha hb x
  let G : ℕ → ℝ≥0∞ := fun j => F (r*j)
  let I := ENNReal.ofReal (informationUnit a b)
  let E : ℕ → ℝ≥0∞ := fun n => ((M*r : ℕ) : ℝ≥0∞)/((n : ℝ≥0∞)*I)
  change liminf F atTop = liminf G atTop
  apply le_antisymm
  · exact (stride_tendsto r hr).liminf_le_liminf_comp (u := F)
  · have ht : Tendsto E atTop (𝓝 0) :=
      error_tendsto (M*r) I (ENNReal.ofReal_pos.mpr (informationUnit_pos ha hb)).ne'
        ENNReal.ofReal_ne_top
    have he : ∀ᶠ n in atTop, (G ∘ fun n : ℕ => n/r) n ≤ (F+E) n := by
      filter_upwards [eventually_ge_atTop r] with n hn
      exact stride_error C ha hb x M hword hm r n hr hn
    calc
      _ ≤ liminf (G ∘ fun n : ℕ => n/r) atTop :=
        (quotient_tendsto r hr).liminf_le_liminf_comp (u := G)
      _ ≤ liminf (F+E) atTop := Filter.liminf_le_liminf he
      _ = _ := ENNReal.liminf_add_of_right_tendsto_zero ht F

/-- D5: strict compression is equivalent to strict inequality of the
infimum, with no assumption that a minimizer exists. -/
theorem compressible_iff_infimum_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) :
    Compressible b ha hb x ↔ ilRatio b 1 ha hb Nat.one_pos x < 1 := by
  classical
  constructor
  · rintro ⟨q,C,hC,hlt⟩
    apply lt_of_le_of_lt _ hlt
    unfold ilRatio
    exact iInf_le_of_le q (iInf_le_of_le C (iInf_le _ hC))
  · intro h
    by_contra hn
    have hh : (1 : ℝ≥0∞) ≤ ilRatio b 1 ha hb Nat.one_pos x := by
      unfold ilRatio
      refine le_iInf (fun q => le_iInf (fun C => le_iInf (fun hC => ?_)))
      exact le_of_not_gt (fun hlt => hn ⟨q,C,hC,hlt⟩)
    exact (not_lt_of_ge hh) h

/-- D5: the equality-to-one clause follows once the unit upper bound
has been established for the prescribed output alphabet. -/
theorem incompressible_iff_infimum_eq_of_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) (h : ilRatio b 1 ha hb Nat.one_pos x ≤ 1) :
    Incompressible b ha hb x ↔ ilRatio b 1 ha hb Nat.one_pos x = 1 := by
  unfold Incompressible
  rw [compressible_iff_infimum_lt ha hb x]
  exact ⟨fun hn => le_antisymm h (le_of_not_gt hn),
    fun he => by rw [he]; exact lt_irrefl _⟩

end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.boundedEmissionStatement_holds
#print axioms Agafonov.Becher.A2.multiplesRateStatement_holds
#print axioms Agafonov.Becher.A2.compressible_iff_infimum_lt
#print axioms Agafonov.Becher.A2.incompressible_iff_infimum_eq_of_le
