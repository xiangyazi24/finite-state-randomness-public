module
public import Agafonov.Algthermo.Heads.SelectionMotionReduction
public import Agafonov.Algthermo.Heads.SelectorClassCone
public import Agafonov.Algthermo.SelectorFreeCycles
@[expose] public section

/-!
# Reducing the selection witness to a prepared adaptive corridor

In *Selection-based multi-head Kamae–Weiss* (§§3.14.4–7),
the divergent run reaches a closed class with both kinds of
motion and unequal return ratios. A full-dimension extension
starting in that class inherits its linear cone, once the
prescribed prefix supplies the class's gap threshold.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead

private theorem selectorClass_has_moves_of_divergence {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (C : Finset (Fin q × Fin 2)) (N : ℕ)
    (hC : ∀ n ≥ N, selectorFreeState R x n ∈ C)
    (hp : ∀ K : ℕ, ∃ n, K ≤ (R.run x n).2 0)
    (hg : ¬ ∃ B : ℕ, ∀ n, n-(R.run x n).2 0 ≤ B) :
    (∃ u ∈ C, ∃ a : Fin 2, (R.step u.1 (fun _ => u.2,a)).2 0 = true) ∧
    (∃ u ∈ C, ∃ a : Fin 2, (R.step u.1 (fun _ => u.2,a)).2 0 = false) := by
  let p (n : ℕ) := (R.run x n).2 0
  let move (n : ℕ) := (R.step (selectorFreeState R x n).1
    (fun _ => (selectorFreeState R x n).2,x n)).2 0
  have hs (n : ℕ) : p (n+1) = p n+(move n).toNat := by
    have H : (fun i : Fin 1 => x ((R.run x n).2 i)) =
        fun _ => x (p n) := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
    unfold p move selectorFreeState
    rw [SelectionRule.run]
    change (R.run x n).2 0 + ((R.step (R.run x n).1 ((fun i => x ((R.run x n).2 i)),x n)).2 0).toNat = _
    rw [H]
  constructor
  · by_contra! h
    have hc (n : ℕ) (hn : N ≤ n) : move n = false := by
      have H := h (selectorFreeState R x n) (hC n hn) (x n)
      cases hb : move n
      · rfl
      · exact (H hb).elim
    have he (d : ℕ) : p (N+d) = p N := by
      induction d with
      | zero => rfl
      | succ d ih =>
          simp only [Nat.add_succ,hs,hc _ (Nat.le_add_right _ _),ih,Bool.toNat_false,Nat.add_zero]
    obtain ⟨n,hn⟩ := hp (p N+1)
    have hmono : Monotone p := monotone_nat_of_le_succ (fun i => by rw [hs]; exact Nat.le_add_right _ _)
    have hnN : N ≤ n := by
      by_contra! hh
      exact (Nat.not_succ_le_self _) (hn.trans (hmono hh.le))
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnN
    exact (Nat.not_succ_le_self _) (hn.trans_eq (he d))
  · by_contra! h
    have hc (n : ℕ) (hn : N ≤ n) : move n = true := by
      have H := h (selectorFreeState R x n) (hC n hn) (x n)
      cases hb : move n
      · exact (H hb).elim
      · rfl
    have he (d : ℕ) : p (N+d) = p N+d := by
      induction d with
      | zero => rfl
      | succ d ih => simp only [Nat.add_succ,hs,hc _ (Nat.le_add_right _ _),ih,Bool.toNat_true]
    apply hg
    refine ⟨N,fun n => ?_⟩
    by_cases hn : N ≤ n
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      change N+d-p (N+d) ≤ N
      rw [he]
      omega
    · exact (Nat.sub_le _ _).trans (le_of_not_ge hn)

/-- A source construction for the prepared divergent corridor,
together with the one-head criterion, suffices for the exact
two-head selection witness. -/
theorem selectionWitness_of_prepared_corridor (hcycle : SelectorCycleStatement)
    (hsource : ∀ (q : ℕ) (R : SelectionRule 2 1 (Fin q)) (C : Finset (Fin q × Fin 2)),
      ClosedLetterClass (freeSelectorStep R) C →
      (∃ u ∈ C, ∃ a : Fin 2, (R.step u.1 (fun _ => u.2,a)).2 0 = true) →
      (∃ u ∈ C, ∃ a : Fin 2, (R.step u.1 (fun _ => u.2,a)).2 0 = false) →
      (∃ z ∈ C, R.accepts z.1 = true ∧ ∃ u v : List (Fin 2 × Fin 2),
        u.foldl (freeSelectorStep R) z = z ∧ v.foldl (freeSelectorStep R) z = z ∧
        0 < selectorFreeCount R z u ∧ 0 < selectorFreeCount R z v ∧
        selectorFreeCount R z u % 2 = 0 ∧ selectorFreeCount R z v % 2 = 0 ∧
        selectorFreeCount R z u * v.length ≠ selectorFreeCount R z v * u.length) →
      ∀ (e : ℝ) (T : ℕ), 0 < e → e ≤ 1/2 → 0 < T →
      (∀ x, DimensionNormal 2 x → ∀ K, 0 < K →
        (R.run x K).2 0+T ≤ K → selectorFreeState R x K ∈ C →
        ∀ᶠ n : ℕ in atTop, selectorFreeState R x n ∈ C ∧
          e*(n : ℝ) ≤ (R.run x n).2 0 ∧ e*(n : ℝ) ≤ (n-(R.run x n).2 0 : ℕ)) →
      ∀ x K, 0 < K → (R.run x K).2 0+T ≤ K → selectorFreeState R x K ∈ C →
        ∃ y, prefixList y K = prefixList x K ∧ AllHeadNormal y ∧
          PositiveDensity (adaptiveFlag R y) ∧ adim 2 {output y (adaptiveFlag R y)} < 1) :
    SelectionWitnessStatement := by
  apply selectionWitness_of_diverging hcycle
  intro q R
  obtain ⟨ε,T,hcone⟩ := selectorClass_motionConstants R
  refine ⟨ε,?_⟩
  intro x hx hp hb hun hgap n
  have hpos (K : ℕ) : ∃ t, K ≤ (R.run x t).2 0 := by
    obtain ⟨t,ht⟩ := hun K
    exact ⟨t,ht t le_rfl⟩
  have hup : ¬ ∃ B, ∀ t, t-(R.run x t).2 0 ≤ B := by
    rintro ⟨B,hB⟩
    obtain ⟨t,ht⟩ := hgap (B+1)
    have H := hB t
    have H' := ht t le_rfl
    omega
  obtain ⟨C,hC,_,⟨N,hN⟩,hmarks⟩ := selectorDivergent_evenReturnRatios R x hx hp hb hpos hup
  obtain ⟨hadvance,hhold⟩ := selectorClass_has_moves_of_divergence R x C N hN hpos hup
  obtain ⟨he,hε,hT,hclass⟩ := hcone C hC hadvance hhold
  obtain ⟨M,hM⟩ := hgap (T C)
  let K := max (max 1 n) (max N M)
  have hK : 0 < K := lt_of_lt_of_le (by decide : 0 < 1)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hnK : n ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hstart := hN K ((le_max_left _ _).trans (le_max_right _ _))
  have ht := hM K ((le_max_right _ _).trans (le_max_right _ _))
  have hsep : (R.run x K).2 0 < K := by omega
  have hfit : (R.run x K).2 0+T C ≤ K := by omega
  obtain ⟨y,hyK,hyn,hyp,hyout⟩ := hsource q R C hC hadvance hhold hmarks (ε C) (T C)
    he hε hT hclass x K hK hfit hstart
  have hxy (i : ℕ) (hi : i < K) : y i = x i := by
    have heq := List.ofFn_injective hyK
    exact congrFun heq ⟨i,hi⟩
  have hyN : prefixList y n = prefixList x n := by
    apply congrArg List.ofFn
    funext i
    exact hxy _ (i.isLt.trans_le hnK)
  have hypos : (R.run y K).2 0 = (R.run x K).2 0 :=
    congrArg (fun s : Fin q × (Fin 1 → ℕ) => s.2 0) (selectionRun_congr_prefix R x y K hxy)
  have hyclass := selectorFreeState_congr_prefix R x y K hsep hxy
  have hyfit : (R.run y K).2 0+T C ≤ K := by rwa [hypos]
  have hyC : selectorFreeState R y K ∈ C := by rwa [hyclass]
  refine ⟨y,hyN,hyn,hyp,hyout,Or.inr (Or.inr ⟨C,hC,he,hε,?_⟩)⟩
  filter_upwards [hclass x hx K hK hfit hstart,
    hclass y (hyn 2 (by decide)) K hK hyfit hyC] with t hx' hy'
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact hx'
  · exact hy'

end Agafonov.Algthermo.Heads
