import Agafonov.Algthermo.NullKernelBlockTests
import Mathlib.Data.Nat.ModEq

/-!
# Ordinary normality with periodic masks

Eventually periodic masks have zero affine past entropy and are
orthogonal to centered affine tests of jointly affine-normal sources.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

private def thresholdForm (s : ℕ) : PastForm :=
  ⟨1, -((s + 1 : ℕ) : ℚ), by decide,
    Or.inr ⟨rfl, neg_lt_zero.mpr (by exact_mod_cast Nat.succ_pos s)⟩⟩

private theorem thresholdRead_short (z : ℕ → Bool) (s n : ℕ) (h : n < s+1) :
    pastRead z (thresholdForm s) n = none := by
  have hl : (n : ℚ) < ((s+1 : ℕ) : ℚ) := by exact_mod_cast h
  have hneg := not_le_of_gt (sub_neg.mpr hl)
  unfold pastRead
  simp only [thresholdForm, one_mul, ← sub_eq_add_neg, hneg, false_and, and_false, if_false]

private theorem thresholdRead_long (z : ℕ → Bool) (s n : ℕ) (h : s+1 ≤ n) :
    pastRead z (thresholdForm s) n = some (z (n-(s+1))) := by
  have heq : (1 : ℚ) * n - ((s+1 : ℕ) : ℚ) = ((n-(s+1) : ℕ) : ℚ) := by
    rw [one_mul, Nat.cast_sub h]
  have hlt : ((n-(s+1) : ℕ) : ℚ) < (n : ℚ) := by
    exact_mod_cast (show n-(s+1) < n by omega)
  unfold pastRead
  simp only [thresholdForm, ← sub_eq_add_neg, heq]
  simp [hlt]

private theorem tail_periodic_reduce (z : ℕ → Bool) {p s : ℕ}
    (hz : ∀ t ≥ s, z (t+p) = z t) (t : ℕ) :
    z (s+t) = z (s+t%p) := by
  have hiter (q r : ℕ) : z (s+r+p*q) = z (s+r) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hz _ (by omega), ih]
  calc
    z (s+t) = z (s+t%p+p*(t/p)) := by rw [Nat.add_assoc, Nat.mod_add_div]
    _ = z (s+t%p) := hiter _ _

private def periodicContext (p s : ℕ) (hp : 0 < p) : PastContext :=
  ⟨[thresholdForm s], p*(s+1), Nat.mul_pos hp (Nat.succ_pos _), ∅, by simp⟩

private theorem periodicContext_determines (z : ℕ → Bool) {p s : ℕ} (hp : 0 < p)
    (hz : ∀ t ≥ s, z (t+p) = z t) {N t u : ℕ}
    (h : (periodicContext p s hp).observe z N t =
      (periodicContext p s hp).observe z N u) : z t = z u := by
  have hm : t ≡ u [MOD p*(s+1)] := congrArg Prod.fst h
  have hr : pastRead z (thresholdForm s) t = pastRead z (thresholdForm s) u := by
    have hh := congrArg (fun q => q.2.2) h
    simpa [periodicContext, PastContext.observe] using hh
  have hmod : s+1 ≤ p*(s+1) := by
    calc
      s+1 = 1*(s+1) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right (s+1) hp
  by_cases ht : t < s+1 <;> by_cases hu : u < s+1
  · have hm' := hm
    change t % (p*(s+1)) = u % (p*(s+1)) at hm'
    rw [Nat.mod_eq_of_lt (ht.trans_le hmod), Nat.mod_eq_of_lt (hu.trans_le hmod)] at hm'
    exact congrArg z hm'
  · rw [thresholdRead_short z s t ht, thresholdRead_long z s u (le_of_not_gt hu)] at hr
    cases hr
  · rw [thresholdRead_long z s t (le_of_not_gt ht), thresholdRead_short z s u hu] at hr
    cases hr
  · have ht' : s ≤ t := by omega
    have hu' : s ≤ u := by omega
    have hs : (t-s) ≡ (u-s) [MOD p] := (hm.of_mul_right (s+1)).sub_right ht' hu'
    change (t-s)%p = (u-s)%p at hs
    calc
      z t = z (s+(t-s)) := by rw [Nat.add_sub_of_le ht']
      _ = z (s+(t-s)%p) := tail_periodic_reduce z hz _
      _ = z (s+(u-s)%p) := by rw [hs]
      _ = z (s+(u-s)) := (tail_periodic_reduce z hz _).symm
      _ = z u := by rw [Nat.add_sub_of_le hu']

/-- When the observation determines the letter, every sample has zero
conditional entropy. -/
theorem conditionalBits_zero_of_determined {α β : Type*} (z : ℕ → α)
    (c : ℕ → β) (h : ∀ t u, c t = c u → z t = z u) (N : ℕ) :
    conditionalBits z c N = 0 := by
  classical
  unfold conditionalBits
  apply (div_eq_zero_iff).mpr
  left
  apply Finset.sum_eq_zero
  intro t ht
  have heq : ((Finset.Icc 1 N).filter (fun u => c u = c t ∧ z u = z t)) =
      (Finset.Icc 1 N).filter (fun u => c u = c t) := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun hu => ⟨hu.1,hu.2.1⟩, fun hu => ⟨hu.1,hu.2,h u t hu.2⟩⟩
  rw [heq, div_self, Real.logb_one]
  have hcard : 0 < ((Finset.Icc 1 N).filter (fun u => c u = c t)).card :=
    Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  exact Nat.cast_ne_zero.mpr hcard.ne' 

/-- An eventually periodic Boolean sequence has zero affine past entropy. -/
theorem pastEntropy_eq_zero_of_eventually_periodic (z : ℕ → Bool)
    {p s : ℕ} (hp : 0 < p) (hz : ∀ t ≥ s, z (t+p) = z t) :
    pastEntropy z = 0 := by
  apply le_antisymm _ (boolPastEntropy_nonnegative z)
  let C := periodicContext p s hp
  have hf : (fun N => conditionalBits z (C.observe z N) N) = fun _ => (0 : ℝ) := by
    funext N
    exact conditionalBits_zero_of_determined z _ (fun _ _ h =>
      periodicContext_determines z hp hz h) N
  unfold pastEntropy
  have hb : BddBelow (Set.range (fun C : PastContext =>
      limsup (fun N => conditionalBits z (C.observe z N) N) atTop)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨D,rfl⟩
    let f := fun N => conditionalBits z (D.observe z N) N
    change 0 ≤ limsup f atTop
    by_cases hbound : Filter.atTop.IsBoundedUnder (· ≤ ·) f
    · exact le_limsup_of_frequently_le
        (Eventually.of_forall (fun N => conditionalBits_nonnegative z (D.observe z N) N)).frequently
        hbound
    · have hempty : {a : ℝ | ∀ᶠ N in atTop, f N ≤ a} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hbound ⟨a, ha⟩
      rw [limsup_eq, hempty, Real.sInf_empty]
  have hc := ciInf_le hb C
  rw [hf, limsup_const] at hc
  exact hc

private theorem progression_indicator_periodic (d c : ℕ) (hd : 0 < d) (t : ℕ)
    (ht : c ≤ t) :
    Kamae1973.rangeIndicator (fun n => d*n+c) (t+d) =
      Kamae1973.rangeIndicator (fun n => d*n+c) t := by
  apply Bool.eq_iff_iff.mpr
  rw [Kamae1973.rangeIndicator_eq_true_iff, Kamae1973.rangeIndicator_eq_true_iff]
  constructor
  · rintro ⟨n,hn⟩
    change d*n+c = t+d at hn
    cases n with
    | zero => simp at hn; omega
    | succ n =>
      exact ⟨n, by change d*n+c = t; simp only [Nat.mul_succ] at hn; omega⟩
  · rintro ⟨n,hn⟩
    change d*n+c = t at hn
    exact ⟨n+1, by change d*(n+1)+c = t+d; simp only [Nat.mul_succ]; omega⟩

private def phaseForm (f : AffineForm) (p a : ℕ) (hp : 0 < p) : AffineForm :=
  ⟨f.slope * p, Nat.mul_pos f.positive hp, (f.slope : ℤ) * (a : ℤ) + f.offset⟩

private theorem phaseForm_cell (f : AffineForm) (p a t : ℕ) (hp : 0 < p) :
    (phaseForm f p a hp).cell t = f.cell (t*p+a) := by
  unfold AffineForm.cell phaseForm
  push_cast
  congr 1
  ring

private theorem phaseForm_injective (p a : ℕ) (hp : 0 < p) :
    Function.Injective (fun f => phaseForm f p a hp) := by
  intro f g hh
  have hmul : f.slope*p = g.slope*p := congrArg AffineForm.slope hh
  have hs := Nat.mul_right_cancel hp hmul
  have ho := congrArg AffineForm.offset hh
  change (f.slope : ℤ) * (a : ℤ) + f.offset = (g.slope : ℤ) * (a : ℤ) + g.offset at ho
  rw [hs] at ho
  exact forms_eq_of_coordinates _ _ hs (add_left_cancel ho)

private theorem phaseMask_eventually_constant {α : Type*} (z : ℕ → α)
    {p s : ℕ} (hp : 0 < p) (hz : ∀ t ≥ s, z (t+p) = z t)
    {k : ℕ} (g : Fin k → AffineForm) (a : ℕ) :
    ∃ y : Fin k → α, ∀ᶠ t : ℕ in atTop, (fun i => z ((g i).cell (t*p+a))) = y := by
  let f (i : Fin k) := phaseForm (g i) p a hp
  have hbase := eventually_nonnegative_slope_bases (fun i => (f i).slope)
    (fun i => (f i).offset - (s : ℤ)) (fun i => (f i).positive)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hbase
  refine ⟨fun i => z ((g i).cell (B*p+a)), ?_⟩
  filter_upwards [eventually_ge_atTop B] with t ht
  funext i
  simp only [← phaseForm_cell _ _ _ _ hp]
  change z ((f i).cell t) = z ((f i).cell B)
  have h0 (v : ℕ) (hv : B ≤ v) :
      (s : ℤ) ≤ ((f i).slope : ℤ) * (v : ℤ) + (f i).offset := by
    have hh := hB v hv i
    omega
  have castCell (v : ℕ) (hv : B ≤ v) :
      ((f i).cell v : ℤ) = ((f i).slope : ℤ) * (v : ℤ) + (f i).offset := by
    unfold AffineForm.cell
    exact Int.toNat_of_nonneg ((Int.natCast_nonneg s).trans (h0 v hv))
  have hsum : (f i).cell t = (f i).cell B + p*((g i).slope*(t-B)) := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht, castCell t ht,
      castCell B le_rfl]
    simp only [f, phaseForm, Nat.cast_mul]
    ring
  have hmin : s ≤ (f i).cell B := by
    exact_mod_cast (show (s : ℤ) ≤ ((f i).cell B : ℤ) by rw [castCell B le_rfl]; exact h0 B le_rfl)
  have iter (n : ℕ) : z ((f i).cell B+p*n) = z ((f i).cell B) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, hz _ (hmin.trans (Nat.le_add_right _ _)), ih]
  rw [hsum, iter]

/-- An eventually periodic mask is orthogonal to centered affine tests. -/
theorem affineOrthogonal_of_eventually_periodic (z : ℕ → Bool)
    {p s : ℕ} (hp : 0 < p) (hz : ∀ t ≥ s, z (t+p) = z t) :
    AffineOrthogonal z := by
  classical
  intro b hb x hx r k f g hf u v hzero
  by_cases hr : 0 < r
  · letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    let A (t : ℕ) := u (fun i => x ((f i).cell t)) * v (fun i => z ((g i).cell t))
    change Tendsto (scalarCesaro A) atTop (𝓝 0)
    let C := ∑ w : Fin r → Fin b, |u w|
    let D := ∑ w : Fin k → Bool, |v w|
    have hc (w : Fin r → Fin b) : |u w| ≤ C :=
      Finset.single_le_sum (fun w _ => abs_nonneg (u w)) (Finset.mem_univ w)
    have hd (w : Fin k → Bool) : |v w| ≤ D :=
      Finset.single_le_sum (fun w _ => abs_nonneg (v w)) (Finset.mem_univ w)
    apply scalarCesaro_of_phases A (C*D) (fun t => by
      unfold A
      rw [abs_mul]
      have hCn : 0 ≤ C := (abs_nonneg _).trans (hc (fun i => x ((f i).cell t)))
      exact mul_le_mul (hc _) (hd _) (abs_nonneg _) hCn) p hp
    intro a _
    let F (i : Fin r) := phaseForm (f i) p a hp
    let Y (t : ℕ) (i : Fin r) := x ((F i).cell t)
    let H : ℕ := ((Finset.univ : Finset (Fin r)).image (fun i => (F i).slope)).card+1
    have hfig : Function.Injective (fun i => ((F i).slope, (F i).offset)) := by
      intro i j hh
      apply hf
      apply phaseForm_injective p a hp
      exact forms_eq_of_coordinates _ _ (congrArg Prod.fst hh) (congrArg Prod.snd hh)
    have hlaw (w : Fin r → Fin b) :
        Tendsto (frequency (fun t => Y t = w)) atTop
          (𝓝 (((b : ℝ)^Fintype.card (Fin r))⁻¹)) :=
      affine_tuple_uniform_of_grouped_words (show 0 < b by omega)
        x (hx H (Nat.succ_pos _)) (fun i => (F i).slope) (fun i => (F i).offset)
        (fun i => (F i).positive) hfig (Nat.le_succ _) w
    obtain ⟨q, hq⟩ := phaseMask_eventually_constant z hp hz g a
    have center : (∑ w : Fin r → Fin b, u w * v q) = 0 := by
      rw [← Finset.sum_mul, hzero, zero_mul]
    have hlim := scalarCesaro_uniform_centered Y (fun w => u w * v q) _ hlaw center
    apply scalarCesaro_eventually_congr hlim
    filter_upwards [hq] with t ht
    simp only [A, Y, F, phaseForm_cell, ht]
  · have hz' : r = 0 := by omega
    subst r
    have hu' (w : Fin 0 → Fin b) : u w = 0 := by
      rw [Finset.univ_unique, Finset.sum_singleton] at hzero
      simpa only [Subsingleton.elim w default] using hzero
    simp [hu']

/-- An infinite increasing enumeration with an eventually periodic
range mask satisfies the required linear-growth bound automatically. -/
theorem linearGrowth_of_eventually_periodic_range {e : ℕ → ℕ} (he : StrictMono e)
    {p s : ℕ} (hp : 0 < p)
    (hm : ∀ t ≥ s, Kamae1973.rangeIndicator e (t+p) = Kamae1973.rangeIndicator e t) :
    Kamae1973.HasLinearGrowth e := by
  have hstart : s ≤ e s := he.id_le s
  have hmem (n : ℕ) : Kamae1973.rangeIndicator e (e s + p*n) = true := by
    induction n with
    | zero =>
        simpa using (Kamae1973.rangeIndicator_eq_true_iff e (e s)).mpr ⟨s,rfl⟩
    | succ n ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hm _ (hstart.trans (Nat.le_add_right _ _)), ih]
  have hbound (n : ℕ) : e n ≤ e s + p*n := by
    induction n with
    | zero => simpa using he.monotone (Nat.zero_le s)
    | succ n ih =>
        obtain ⟨r,hr⟩ := (Kamae1973.rangeIndicator_eq_true_iff e _).mp (hmem (n+1))
        rw [← hr]
        have hlt : e n < e r := by
          rw [hr, Nat.mul_succ, ← Nat.add_assoc]
          exact ih.trans_lt (Nat.lt_add_of_pos_right hp)
        exact he.monotone ((he.lt_iff_lt).mp hlt)
  refine ⟨(e s : ℝ) + p, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  calc
    (e n : ℝ) ≤ (e s : ℝ) + (p : ℝ)*n := by exact_mod_cast hbound n
    _ ≤ ((e s : ℝ)+p)*n := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hn)) _

/-- Eventually periodic range masks satisfy both sides of the
normal-output equivalence, without either general entropy input. -/
theorem normalOutput_eventually_periodic {e : ℕ → ℕ} (he : StrictMono e)
    {p s : ℕ} (hp : 0 < p)
    (hpMask : ∀ t ≥ s, Kamae1973.rangeIndicator e (t+p) = Kamae1973.rangeIndicator e t) :
    (∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x → IsNormal (x ∘ e)) ∧
      pastEntropy (Kamae1973.rangeIndicator e) = 0 := by
  exact ⟨normalOutput_of_affineOrthogonal e he
      (linearGrowth_of_eventually_periodic_range he hp hpMask)
      (affineOrthogonal_of_eventually_periodic _ hp hpMask),
    pastEntropy_eq_zero_of_eventually_periodic _ hp hpMask⟩

/-- Both sides of the normal-output equivalence hold for every positive
arithmetic progression, without any general entropy characterization. -/
theorem normalOutput_arithmetic_progression (d c : ℕ) (hd : 0 < d) :
    (∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x →
      IsNormal (x ∘ fun n => d*n+c)) ∧
      pastEntropy (Kamae1973.rangeIndicator (fun n => d*n+c)) = 0 := by
  exact normalOutput_eventually_periodic
    (fun _ _ hn => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn hd) _)
    hd (fun t ht => progression_indicator_periodic d c hd t ht)

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.pastEntropy_eq_zero_of_eventually_periodic
#print axioms Agafonov.Algthermo.affineOrthogonal_of_eventually_periodic
#print axioms Agafonov.Algthermo.linearGrowth_of_eventually_periodic_range
#print axioms Agafonov.Algthermo.normalOutput_eventually_periodic
#print axioms Agafonov.Algthermo.normalOutput_arithmetic_progression
