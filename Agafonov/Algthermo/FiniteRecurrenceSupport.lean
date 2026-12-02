import Agafonov.Algthermo.AdaptiveStateRecurrence

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

/-- A finite family of eventual assertions has a common physical cutoff. -/
theorem finiteUniformCutoff {Q : Type*} [Fintype Q]
    (P : Q → ℕ → Prop)
    (h : ∀ s, ∃ N, ∀ n ≥ N, P s n) :
    ∃ N, ∀ n ≥ N, ∀ s, P s n := by
  classical
  let cut : Q → ℕ := fun s => Classical.choose (h s)
  refine ⟨∑ s, cut s, ?_⟩
  intro n hn s
  have hc : cut s ≤ ∑ t, cut t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (cut t))
      (Finset.mem_univ s)
  exact Classical.choose_spec (h s) n (hc.trans hn)

/-- A cofinally visited finite fiber contains a cofinally visited value. -/
theorem recurrentValue_of_frequent {Q : Type*} [Fintype Q]
    (f : ℕ → Q) (P : Q → Prop)
    (h : ∀ N, ∃ n ≥ N, P (f n)) :
    ∃ s, P s ∧ (∀ N, ∃ n ≥ N, f n = s) := by
  classical
  by_cases hex : ∃ s, P s ∧ (∀ N, ∃ n ≥ N, f n = s)
  · exact hex
  · exfalso
    have hcut (s : Q) : ∃ N, ∀ n ≥ N, P s → f n ≠ s := by
      by_cases hs : P s
      · have hnot : ¬ (∀ N, ∃ n ≥ N, f n = s) :=
          fun hr => hex ⟨s, hs, hr⟩
        obtain ⟨K, hK⟩ := not_forall.mp hnot
        exact ⟨K, fun n hn _ he => hK ⟨n, hn, he⟩⟩
      · exact ⟨0, fun _ _ hp => (hs hp).elim⟩
    obtain ⟨N, hN⟩ :=
      finiteUniformCutoff (fun s n => P s → f n ≠ s) hcut
    obtain ⟨n, hn, hp⟩ := h N
    exact hN n hn (f n) hp rfl

/-- After a finite cutoff, every actual value is recurrent. -/
theorem eventually_recurrentValue {Q : Type*} [Fintype Q]
    (f : ℕ → Q) :
    ∃ N, ∀ n ≥ N, ∀ K, ∃ m ≥ K, f m = f n := by
  classical
  have hcut (s : Q) :
      ∃ N, ∀ n ≥ N, f n = s → (∀ K, ∃ m ≥ K, f m = s) := by
    by_cases hr : ∀ K, ∃ m ≥ K, f m = s
    · exact ⟨0, fun _ _ _ => hr⟩
    · obtain ⟨N, hN⟩ := not_forall.mp hr
      exact ⟨N, fun n hn he => (hN ⟨n, hn, he⟩).elim⟩
  obtain ⟨N, hN⟩ := finiteUniformCutoff
    (fun s n => f n = s → (∀ K, ∃ m ≥ K, f m = s)) hcut
  exact ⟨N, fun n hn => hN n hn (f n) rfl⟩

/-- Unbounded monotone natural-valued clocks eventually exceed each
fixed threshold. -/
theorem unboundedMonotoneClock {f : ℕ → ℕ}
    (hf : Monotone f) (hun : ¬ ∃ B, ∀ n, f n ≤ B) :
    ∀ K, ∃ N, ∀ n ≥ N, K ≤ f n := by
  intro K
  by_cases h : ∃ n, K ≤ f n
  · obtain ⟨N, hN⟩ := h
    exact ⟨N, fun n hn => hN.trans (hf hn)⟩
  · exfalso
    apply hun
    refine ⟨K, fun n => ?_⟩
    exact le_of_lt (lt_of_not_ge (fun hn => h ⟨n, hn⟩))

/-- Failure of positive lower density gives arbitrarily late small
absolute-time frequencies. -/
theorem notPositiveDensity_small {P : ℕ → Prop}
    (h : ¬ PositiveDensity P) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, frequency P n < ε := by
  classical
  by_cases hex : ∃ n ≥ N, frequency P n < ε
  · exact hex
  · exfalso
    apply h
    refine ⟨ε, hε, Filter.eventually_atTop.2 ⟨N, ?_⟩⟩
    intro n hn
    exact le_of_not_gt (fun ht => hex ⟨n, hn, ht⟩)

/-- A sparse predicate has an explicitly chosen strictly increasing
subsequence of physical horizons with frequency tending to zero. -/
theorem sparseFrequency_subsequence {P : ℕ → Prop}
    (h : ¬ PositiveDensity P) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      (∀ j, frequency P (u j) < ((j : ℝ) + 1)⁻¹) ∧
      Tendsto (fun j => frequency P (u j)) atTop (𝓝 0) := by
  classical
  have hex (j N : ℕ) :
      ∃ n ≥ N, frequency P n < ((j : ℝ) + 1)⁻¹ :=
    notPositiveDensity_small h (inv_pos.mpr (by positivity)) N
  let pick : ℕ → ℕ → ℕ := fun j N => Classical.choose (hex j N)
  have hpick (j N : ℕ) :
      N ≤ pick j N ∧ frequency P (pick j N) < ((j : ℝ) + 1)⁻¹ :=
    Classical.choose_spec (hex j N)
  let u : ℕ → ℕ :=
    Nat.rec (pick 0 1) (fun j t => pick (j + 1) (t + 1))
  have hu (j : ℕ) : u (j + 1) = pick (j + 1) (u j + 1) := rfl
  have hmono : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [hu]
    exact (Nat.lt_succ_self (u j)).trans_le (hpick _ _).1
  have hsmall (j : ℕ) : frequency P (u j) < ((j : ℝ) + 1)⁻¹ := by
    cases j with
    | zero => exact (hpick 0 1).2
    | succ j => exact (hpick (j + 1) (u j + 1)).2
  refine ⟨u, hmono, hsmall, ?_⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro j
    have hn : 0 ≤ frequency P (u j) := by
      unfold frequency
      positivity
    exact ha.trans_le hn
  · intro a ha
    obtain ⟨N, hN⟩ := exists_nat_gt (a⁻¹)
    apply Filter.eventually_atTop.2
    refine ⟨N, ?_⟩
    intro j hj
    have hcast : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hinv : a⁻¹ < (j : ℝ) + 1 :=
      (hN.trans_le hcast).trans (lt_add_of_pos_right _ zero_lt_one)
    have hden : 0 < (j : ℝ) + 1 := by positivity
    have hprod : 1 < a * ((j : ℝ) + 1) := by
      have hm := mul_lt_mul_of_pos_left hinv ha
      rw [mul_inv_cancel₀ ha.ne'] at hm
      exact hm
    have hlt : ((j : ℝ) + 1)⁻¹ < a := by
      rw [inv_eq_one_div]
      exact (div_lt_iff₀ hden).2 hprod
    exact (hsmall j).trans hlt

/-- A sparse recurrent control state has a sparse recurrent vertex
when the current trailer letter is adjoined to it. -/
theorem sparseRecurrentTrailerLetter {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (s : Fin q)
    (hr : ∀ N, ∃ n ≥ N, G.betState x n = s)
    (hs : ¬ PositiveDensity (fun n => G.betState x n = s)) :
    ∃ a : Fin b,
      (∀ N, ∃ n ≥ N,
        G.betState x n = s ∧ x (G.position x n 0) = a) ∧
      ¬ PositiveDensity (fun n =>
        G.betState x n = s ∧ x (G.position x n 0) = a) := by
  let f : ℕ → Fin q × Fin b :=
    fun n => (G.betState x n, x (G.position x n 0))
  have hf : ∀ N, ∃ n ≥ N, (f n).1 = s := hr
  obtain ⟨r, hr₁, hr₂⟩ :=
    recurrentValue_of_frequent f (fun z => z.1 = s) hf
  refine ⟨r.2, ?_, ?_⟩
  · intro N
    obtain ⟨n, hn, he⟩ := hr₂ N
    exact ⟨n, hn, (congrArg Prod.fst he).trans hr₁, congrArg Prod.snd he⟩
  · intro hd
    exact hs (positiveDensity_mono hd (fun _ hn => hn.1))

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.finiteUniformCutoff
#print axioms Agafonov.Algthermo.recurrentValue_of_frequent
#print axioms Agafonov.Algthermo.eventually_recurrentValue
#print axioms Agafonov.Algthermo.unboundedMonotoneClock
#print axioms Agafonov.Algthermo.notPositiveDensity_small
#print axioms Agafonov.Algthermo.sparseFrequency_subsequence
#print axioms Agafonov.Algthermo.sparseRecurrentTrailerLetter
