import Agafonov.Closing.Heads.FairRootPredictable
import Agafonov.Algthermo.QuotaTiming

/-!
# Cylinder law for predictable sampling of fresh roots

In the three-head pairing source (§4), the mask addresses are
predictable and almost surely infinite. An increasing family of finite
past views keeps all earlier sampled letters available while the next
sample address is fresh. Partitioning by the next sample time gives
the independent fair law of every finite word of sampled masks.
-/

namespace Agafonov.Closing.Heads

open Algthermo MeasureTheory Filter Function
open scoped ENNReal Classical

noncomputable section

private theorem retained_prefix_congr (P Q : ℕ → Prop) (n : ℕ)
    (h : ∀ t < n, P t ↔ Q t) : retained P n = retained Q n := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [retained_succ, retained_succ, ih (fun t ht => h t (by omega))]
    rw [if_congr (h n (by omega)) rfl rfl]

private theorem retained_lt_of_selected {P : ℕ → Prop} {t n : ℕ} (ht : t < n) (hp : P t) :
    retained P t < retained P n := by
  have h := (retainedIntervalBound P (t+1) (n-(t+1))).1
  rw [Nat.add_sub_of_le (Nat.succ_le_of_lt ht), retained_succ, if_pos hp] at h
  omega

private theorem nth_eq_of_retained {P : ℕ → Prop} {n m : ℕ} (hP : P n)
    (hm : retained P n = m) : Nat.nth P m = n := by
  rw [retained_eq_natCount] at hm
  rw [← hm]
  exact Nat.nth_count hP

/-- An almost surely infinite predictable sample of fresh binary roots
has independent fair finite prefixes. The past `Q n` includes the roots
that could be sampled at every earlier index. -/
theorem predictableRoot_prefix_mass {I : Type*} [DecidableEq I]
    (Q : ℕ → Finset I) (hmono : Monotone Q) (a : ℕ → I)
    (hnew : ∀ n, a n ∉ Q n) (hold : ∀ t n, t < n → a t ∈ Q n)
    (P : (I → Fin 2) → ℕ → Prop)
    (hP : ∀ n x y, (∀ i ∈ Q n, x i = y i) → (P x n ↔ P y n))
    (hinf : ∀ᵐ x ∂(fairRootLaw I), Set.Infinite {n | P x n})
    (v : ℕ → Fin 2) (m : ℕ) :
    fairRootLaw I {x | ∀ j < m, x (a (Nat.nth (P x) j)) = v j} = ((2 : ℝ≥0∞)⁻¹)^m := by
  let μ := fairRootLaw I
  let F (m : ℕ) : Set (I → Fin 2) := {x | ∀ j < m, x (a (Nat.nth (P x) j)) = v j}
  let E (m n : ℕ) : Set (I → Fin 2) :=
    {x | P x n ∧ retained (P x) n = m ∧
      ∀ t < n, P x t → x (a t) = v (retained (P x) t)}
  let D (m n : ℕ) : Set (I → Fin 2) := {x | x (a n) = v m}
  have hlocal (m n : ℕ) (x y : I → Fin 2) (h : ∀ i ∈ Q n, x i = y i) :
      x ∈ E m n ↔ y ∈ E m n := by
    have hp (t : ℕ) (ht : t ≤ n) : P x t ↔ P y t :=
      hP t x y (fun i hi => h i (hmono ht hi))
    have hr (t : ℕ) (ht : t ≤ n) : retained (P x) t = retained (P y) t :=
      retained_prefix_congr (P x) (P y) t (fun s hs => hp s (hs.le.trans ht))
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [hp n le_rfl, hr n le_rfl]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    apply forall_congr'
    intro t
    by_cases ht : t < n
    · rw [← hp t ht.le, ← hr t ht.le, ← h _ (hold t n ht)]
    · simp [ht]
  have hmeas (m n : ℕ) : MeasurableSet (E m n) :=
    measurableSet_of_finite_root_read (Q n) (E m n) (hlocal m n)
  have hmeasD (m n : ℕ) : MeasurableSet (D m n) := by
    change MeasurableSet ((fun z : I → Fin 2 => z (a n)) ⁻¹' {v m})
    exact (measurable_pi_apply (a n)) (measurableSet_singleton (v m))
  have hdis (m : ℕ) : Pairwise (Disjoint on E m) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hi₀ := nth_eq_of_retained hi.1 hi.2.1
    have hj₀ := nth_eq_of_retained hj.1 hj.2.1
    exact hij (hi₀.symm.trans hj₀)
  have hdisD (m : ℕ) : Pairwise (Disjoint on (fun n => E m n ∩ D m n)) :=
    fun i j hij => Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hdis m hij)
  have hun (m : ℕ) : F m =ᵐ[μ] ⋃ n, E m n := by
    filter_upwards [hinf] with x hx
    apply propext
    change x ∈ F m ↔ x ∈ (⋃ n, E m n)
    constructor
    · intro hf
      let n := Nat.nth (P x) m
      have hp := Nat.nth_mem_of_infinite hx m
      have hr : retained (P x) n = m :=
        (retained_eq_natCount _ _).trans (Nat.count_nth_of_infinite hx m)
      refine Set.mem_iUnion.mpr ⟨n,hp,hr,fun t ht hpt => ?_⟩
      have hlt : retained (P x) t < m := (retained_lt_of_selected ht hpt).trans_eq hr
      have hv := hf (retained (P x) t) hlt
      rwa [nth_eq_of_retained hpt rfl] at hv
    · intro hx'
      obtain ⟨n,hp,hr,hbefore⟩ := Set.mem_iUnion.mp hx'
      intro j hj
      let t := Nat.nth (P x) j
      have hlt : t < n := by rw [← nth_eq_of_retained hp hr]; exact Nat.nth_strictMono hx hj
      have hp' := Nat.nth_mem_of_infinite hx j
      have hr' : retained (P x) t = j :=
        (retained_eq_natCount _ _).trans (Nat.count_nth_of_infinite hx j)
      simpa only [hr'] using hbefore t hlt hp'
  have hunD (m : ℕ) : F (m+1) =ᵐ[μ] (⋃ n, E m n ∩ D m n) := by
    filter_upwards [hun m] with x hx
    have hx' : x ∈ F m ↔ x ∈ (⋃ n, E m n) := Iff.of_eq hx
    apply propext
    change x ∈ F (m+1) ↔ x ∈ (⋃ n, E m n ∩ D m n)
    constructor
    · intro h
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hx'.1 (fun j hj => h j (by omega)))
      have hv := h m (Nat.lt_succ_self _)
      rw [nth_eq_of_retained hn.1 hn.2.1] at hv
      exact Set.mem_iUnion.mpr ⟨n,hn,hv⟩
    · intro h j hj
      obtain ⟨n,hn,ha⟩ := Set.mem_iUnion.mp h
      by_cases hlt : j < m
      · exact (hx'.2 (Set.mem_iUnion.mpr ⟨n,hn⟩)) j hlt
      · have he : j = m := by omega
        rw [he, nth_eq_of_retained hn.1 hn.2.1]
        exact ha
  change μ (F m) = _
  induction m with
  | zero => simp [F]
  | succ m ih =>
    calc
      μ (F (m+1)) = μ (⋃ n, E m n ∩ D m n) := measure_congr (hunD m)
      _ = ∑' n, μ (E m n ∩ D m n) :=
        measure_iUnion (hdisD m) (fun n => (hmeas m n).inter (hmeasD m n))
      _ = ∑' n, μ (E m n) * (2 : ℝ≥0∞)⁻¹ := by
        congr 1
        funext n
        exact fairRoot_finiteEvent_letter (Q n) (E m n) (hlocal m n) (a n) (hnew n) (v m)
      _ = μ (⋃ n, E m n) * (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.tsum_mul_right, measure_iUnion (hdis m) (hmeas m)]
      _ = _ := by rw [← measure_congr (hun m), ih, pow_succ]

end
end Agafonov.Closing.Heads
