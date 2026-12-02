import Agafonov.Becher.A3AlphabetStatements
import Agafonov.Algthermo.AffineProbeScores

/-!
# Recurrence of fair partial serial runs

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Lemma 7. A defined infinite run gives zero mass to
disabled edges. The limiting enabled-edge masses have equal
incoming and outgoing sums at each state.
-/

namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators

private theorem run_edge {a b : ℕ} {Q : Type} (M : SerialDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (u : ℕ → Cursors Q)
    (hu : ∀ i, M.run x y i = some (u i)) (i : ℕ) :
    M.edgeTarget (u i).state (M.readLabel x y (u i)) = some (u (i+1)).state := by
  have hs := hu (i+1)
  rw [SerialDriver.run, hu i, Option.bind_some] at hs
  unfold SerialDriver.next at hs
  cases h : M.table (u i).state with
  | inl f =>
    cases hf : f (x (u i).left) with
    | none => simp [h, hf] at hs
    | some p =>
      have hp : p = (u (i+1)).state :=
        congrArg Cursors.state (Option.some.inj (by simpa only [h, hf, Option.map_some] using hs))
      simp [SerialDriver.edgeTarget, SerialDriver.readLabel, h, hf, hp]
  | inr f =>
    cases hf : f (y (u i).right) with
    | none => simp [h, hf] at hs
    | some p =>
      have hp : p = (u (i+1)).state :=
        congrArg Cursors.state (Option.some.inj (by simpa only [h, hf, Option.map_some] using hs))
      simp [SerialDriver.edgeTarget, SerialDriver.readLabel, h, hf, hp]

private theorem event_shift_limit (P : ℕ → Prop) {l : ℝ}
    (h : Tendsto (Algthermo.frequency P) atTop (𝓝 l)) :
    Tendsto (Algthermo.frequency (fun i => P (i+1))) atTop (𝓝 l) := by
  classical
  let I : ℕ → ℝ := fun i => if P i then 1 else 0
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, I (i+1)) + I 0 =
        (∑ i ∈ Finset.range n, I i) + I n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hI (n : ℕ) : 0 ≤ I n ∧ I n ≤ 1 := by
    by_cases hp : P n <;> simp [I, hp]
  have hz : Tendsto (fun n => (I n - I 0) / (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have hn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_div, hn]
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith [(hI n).1, (hI 0).2],
        by linarith [(hI n).2, (hI 0).1]⟩) (Nat.cast_nonneg n)
  have h' := h.add hz
  rw [add_zero] at h'
  refine h'.congr (fun n => ?_)
  simp only [Algthermo.event_frequency_eq_sum, ← add_div]
  change ((∑ i ∈ Finset.range n, I i) + (I n - I 0)) / (n : ℝ) =
    (∑ i ∈ Finset.range n, I (i+1)) / (n : ℝ)
  congr 1
  linarith [hsum n]

private theorem partial_closedClass {Q : Type} [Fintype Q] (R : Q → Q → Prop) (p : Q) :
    ∃ C : Set Q, ∃ r ∈ C, Relation.ReflTransGen R p r ∧
      (∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen R s t) ∧
      (∀ s ∈ C, ∀ t, R s t → t ∈ C) := by
  classical
  let A : Q → Finset Q := fun s => Finset.univ.filter (Relation.ReflTransGen R s)
  have hm (s t : Q) : t ∈ A s ↔ Relation.ReflTransGen R s t := by simp [A]
  obtain ⟨r, hr, hmin⟩ :=
    Finset.exists_min_image (A p) (fun s => (A s).card) ⟨p, (hm p p).mpr .refl⟩
  have hpr := (hm p r).mp hr
  let C : Set Q := {s | Relation.ReflTransGen R r s}
  refine ⟨C, r, .refl, hpr, ?_, fun s hs t ht => Relation.ReflTransGen.tail hs ht⟩
  intro s hs t ht
  have hsub : A s ⊆ A r :=
    fun v hv => (hm r v).mpr (hs.trans ((hm s v).mp hv))
  have he : A s = A r := Finset.eq_of_subset_of_card_le hsub
    (hmin s ((hm p s).mpr (hpr.trans hs)))
  have hsr : Relation.ReflTransGen R s r :=
    (hm s r).mp (he ▸ (hm r r).mpr .refl)
  exact hsr.trans ht

/-- Every infinite defined run fair for the enabled edges enters a closed
strongly connected component and remains in it. -/
theorem partialEdgeFairRecurrenceStatement_holds : partialEdgeFairRecurrenceStatement := by
  classical
  intro a b q M x y hrun hfair
  choose u hu using hrun
  choose l hl using hfair
  let E := Fin q × (Fin a ⊕ Fin b)
  let obs : ℕ → E := fun i => ((u i).state, M.readLabel x y (u i))
  let target : E → Option (Fin q) := fun e => M.edgeTarget e.1 e.2
  let L : E → ℝ := fun e => if (target e).isSome then l e.1 else 0
  have hstep (i : ℕ) : target (obs i) = some (u (i+1)).state := run_edge M x y u hu i
  have hlim (e : E) : Tendsto (Algthermo.frequency (fun i => obs i = e)) atTop (𝓝 (L e)) := by
    cases h : target e with
    | none =>
      have hne (i : ℕ) : obs i ≠ e := by
        intro he
        have hs := hstep i
        rw [he, h] at hs
        cases hs
      have hz : L e = 0 := by simp [L, h]
      rw [hz]
      apply tendsto_const_nhds.congr
      intro n
      simp [Algthermo.frequency, hne]
    | some r =>
      have he (n : ℕ) : M.partialEdgeFrequency x y e.1 e.2 n =
          Algthermo.frequency (fun i => obs i = e) n := by
        obtain ⟨p,c⟩ := e
        unfold SerialDriver.partialEdgeFrequency Algthermo.frequency
        apply congrArg (fun k : ℕ => (k : ℝ)/(n : ℝ))
        apply congrArg Finset.card
        ext i
        simp [hu, obs]
        intro _
        exact ⟨fun h => Prod.ext h.1 h.2,
          fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
      simpa only [L, h, Option.isSome_some, if_true] using
        (hl e.1 e.2 r h).congr he
  have hnonneg (e : E) : 0 ≤ L e :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim e)
      (fun n => (Algthermo.frequency_mem_unitInterval _ n).1)
  have hmean (f : E → ℝ) :
      Tendsto (fun n => (∑ i ∈ Finset.range n, f (obs i)) / (n : ℝ))
        atTop (𝓝 (∑ e, L e * f e)) := by
    refine (tendsto_finsetSum Finset.univ (fun e _ => (hlim e).mul_const (f e))).congr ?_
    intro n
    exact (Algthermo.affineEmpiricalScore_eq obs f n).symm
  let mass : Fin q → ℝ := fun p => ∑ e : E, L e * (if e.1 = p then 1 else 0)
  have hmass (p : Fin q) :
      Tendsto (Algthermo.frequency (fun i => (u i).state = p)) atTop (𝓝 (mass p)) := by
    refine (hmean (fun e => if e.1 = p then 1 else 0)).congr (fun n => ?_)
    rw [Algthermo.event_frequency_eq_sum]
    apply congrArg (fun r : ℝ => r / (n : ℝ))
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (u i).state = p <;> simp [obs, hi]
  have hin (p : Fin q) :
      (∑ e : E, L e * (if target e = some p then 1 else 0)) = mass p := by
    apply tendsto_nhds_unique _ (event_shift_limit _ (hmass p))
    refine (hmean (fun e => if target e = some p then 1 else 0)).congr (fun n => ?_)
    rw [Algthermo.event_frequency_eq_sum]
    apply congrArg (fun r : ℝ => r / (n : ℝ))
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (u (i+1)).state = p <;> simp [hstep, hi]
  have hsum : (∑ e : E, L e) = 1 := by
    have h := hmean (fun _ => 1)
    simp only [mul_one] at h
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hn']
  obtain ⟨e, _, he⟩ := (Finset.sum_pos_iff_of_nonneg (fun e _ => hnonneg e)).mp
    (show 0 < ∑ e : E, L e by rw [hsum]; norm_num)
  have hpos (f : E → Prop) [DecidablePred f] (z : E) (hz : f z) (hL : 0 < L z) :
      0 < ∑ e : E, L e * (if f e then 1 else 0) := by
    apply lt_of_lt_of_le (show 0 < L z * (if f z then 1 else 0) by simpa [hz] using hL)
    apply Finset.single_le_sum _ (Finset.mem_univ z)
    intro e _
    exact mul_nonneg (hnonneg e) (by split <;> norm_num)
  have hprop (p r : Fin q) (hP : 0 < mass p) (hR : M.edgeRel p r) : 0 < mass r := by
    obtain ⟨c, hc⟩ := hR
    have hrow : 0 < l p := by
      obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z _ =>
        mul_nonneg (hnonneg z) (by split <;> norm_num))).mp hP
      by_cases hp : z.1 = p
      · have hL : 0 < L z := by simpa [hp] using hz
        cases ht : target z with
        | none => simp [L, ht] at hL
        | some v => simpa [L, ht, hp] using hL
      · simp [hp] at hz
    have ht : target (p,c) = some r := hc
    rw [← hin r]
    exact hpos (fun z => target z = some r) (p,c) ht (by simpa [L, ht] using hrow)
  obtain ⟨C, r, hr, hreach, hconn, hclosed⟩ := partial_closedClass M.edgeRel e.1
  have hm' (v : Fin q) (hv : Relation.ReflTransGen M.edgeRel e.1 v) : 0 < mass v := by
    induction hv with
    | refl => exact hpos (fun z => z.1 = e.1) e rfl he
    | tail _ hs ih => exact hprop _ _ ih hs
  have hm := hm' r hreach
  have hv : ∃ T, (u T).state = r := by
    by_contra hn
    have hne (i : ℕ) : (u i).state ≠ r := fun hi => hn ⟨i, hi⟩
    have hzero : Tendsto (Algthermo.frequency (fun i => (u i).state = r)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr
      intro n
      simp [Algthermo.frequency, hne]
    have heq : mass r = 0 := tendsto_nhds_unique (hmass r) hzero
    exact hm.ne' heq
  obtain ⟨T, hT⟩ := hv
  refine ⟨C, T, ⟨r, hr⟩, hconn, hclosed, fun t ht => ⟨u t, hu t, ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero => simpa only [Nat.add_zero, hT] using hr
  | succ n ih =>
    exact hclosed _ ih _ ⟨M.readLabel x y (u (T+n)), hstep (T+n)⟩

#print axioms partialEdgeFairRecurrenceStatement_holds

end Agafonov.Becher.A3
