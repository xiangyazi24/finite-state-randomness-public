module
public import Agafonov.Algthermo.Order.SampleEntropy
public import Agafonov.Kamae1973.CompleteDeterminism
public import Agafonov.Kamae1973.SectionFiveEmpiricalMultiples
@[expose] public section

/-!
# Complete determinism under arithmetic sampling

The finite affine traces in item 7, Theorem S use arithmetic samples
of a completely deterministic mask. Sampling an arithmetic progression
preserves complete determinism.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

private theorem empiricalLaw_eq_sampleMass {A : Type*} [DecidableEq A]
    (x : ℕ → A) (N L : ℕ) (w : Fin L → A) :
    empiricalLaw x N L w = frequency (fun n => (fun i : Fin L => x (n + i.val)) = w) N :=
  sliding_empirical_eq_frequency x N L w

private theorem sampleEntropy_blocks {A : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) (N L : ℕ) :
    sampleEntropy (fun n (i : Fin L) => x (n + i.val)) N =
      finiteLawEntropy (empiricalLaw x N L) := by
  unfold sampleEntropy
  congr 1
  funext w
  exact (empiricalLaw_eq_sampleMass x N L w).symm

/-- The empirical entropy of an affine subsequence block is controlled by
the full physical block entropy, using one longer block per sample. -/
theorem empirical_affine_subsequence_entropy_le {A : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) {a : ℕ} (ha : 0 < a) (c : ℕ) {N : ℕ} (hN : 0 < N) (hc : c ≤ N)
    (L : ℕ) :
    finiteLawEntropy (empiricalLaw (fun n => x (a * n + c)) N L) ≤
      ((a + 1 : ℕ) : ℝ) * finiteLawEntropy (empiricalLaw x ((a + 1) * N) (a * L)) := by
  let W (t : ℕ) (j : Fin (a * L)) := x (t + j.val)
  let Z (t : ℕ) := W (a * t + c)
  let read (w : Fin (a * L) → A) (i : Fin L) :=
    w ⟨a * i.val, Nat.mul_lt_mul_of_pos_left i.isLt ha⟩
  have he : (fun t (i : Fin L) => x (a * (t + i.val) + c)) = read ∘ Z := by
    funext t i
    change x (a * (t + i.val) + c) = x ((a * t + c) + a * i.val)
    congr 1
    rw [Nat.mul_add]
    omega
  rw [← sampleEntropy_blocks, ← sampleEntropy_blocks, he]
  apply (sampleEntropy_factor Z read hN).trans
  apply finiteLawEntropy_le_of_domination _ _ (sampleMass_nonneg Z N)
    (sampleMass_nonneg W _) (sampleMass_sum Z hN)
    (sampleMass_sum W (Nat.mul_pos (by omega) hN)) (by positivity)
  intro w
  classical
  let dU : DecidablePred (fun t => Z t = w) := fun t => Classical.propDecidable (Z t = w)
  let dV : DecidablePred (fun t => W t = w) := fun t => Classical.propDecidable (W t = w)
  let U := @Finset.filter _ _ dU (Finset.range N)
  let V := @Finset.filter _ _ dV (Finset.range ((a+1)*N))
  have hinj : Set.InjOn (fun t : ℕ => a * t + c) (U : Set ℕ) := by
    intro t _ t' _ H
    change a*t+c = a*t'+c at H
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel H)
  have hmap : Set.MapsTo (fun t : ℕ => a * t + c) (U : Set ℕ) (V : Set ℕ) := by
    intro t ht
    obtain ⟨hn, hW⟩ := (@Finset.mem_filter _ _ dU _ _).mp ht
    have hh := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hn) ha
    have H : a * t + c < (a + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact (@Finset.mem_filter _ _ dV _ _).mpr ⟨Finset.mem_range.mpr H, hW⟩
  have H : U.card ≤ V.card := Finset.card_le_card_of_injOn _ hmap hinj
  unfold frequency
  change (U.card : ℝ) / (N : ℝ) ≤ ((a + 1 : ℕ) : ℝ) *
    ((V.card : ℝ) / (((a + 1) * N : ℕ) : ℝ))
  have hc : (((a+1 : ℕ) : ℝ) * ((V.card : ℝ) / (((a+1)*N : ℕ) : ℝ))) = (V.card : ℝ) / N := by
    simp only [Nat.cast_mul]
    field_simp
  rw [hc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast H) (Nat.cast_nonneg _)

/-- A binary mask remains completely deterministic after sampling
a fixed positive-slope arithmetic progression. -/
theorem cd_arithmetic_subsequence (x : ℕ → Bool) (h : IsCompletelyDeterministic x)
    {a : ℕ} (ha : 0 < a) (c : ℕ) :
    IsCompletelyDeterministic (fun t => x (a * t + c)) := by
  classical
  apply (completelyDeterministic_iff _).mpr
  intro ε hε
  let K : ℝ := (a : ℝ) * ((a : ℝ) + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := ε / (2 * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L, hL, hsmall⟩ := (completelyDeterministic_iff x).mp h δ hδ
  refine ⟨L, hL, ?_⟩
  have hlong : empiricalEntropyRatioLimsup x (a * L) < δ :=
    (empiricalEntropyRatioLimsup_le_of_dvd x hL (Nat.mul_pos ha hL)
      ⟨a, Nat.mul_comm a L⟩).trans_lt hsmall
  have hbudget (N : ℕ) :
      finiteLawEntropy (empiricalLaw x N (a * L)) / ((a * L : ℕ) : ℝ) ≤
        (Fintype.card (Fin (a * L) → Bool) : ℝ) / ((a * L : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold finiteLawEntropy
    calc
      _ ≤ ∑ _w : Fin (a * L) → Bool, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        exact (Real.negMulLog_le_one_sub_self (empiricalLaw_nonneg _ _ _ _)).trans
          (sub_le_self _ (empiricalLaw_nonneg _ _ _ _))
      _ = _ := by simp
  have Hlong : ∀ᶠ N : ℕ in atTop,
      finiteLawEntropy (empiricalLaw x N (a * L)) / ((a * L : ℕ) : ℝ) < δ :=
    eventually_lt_of_limsup_lt hlong
      (isBoundedUnder_of_eventually_le (Eventually.of_forall hbudget))
  let y (t : ℕ) := x (a * t + c)
  let U (N : ℕ) := finiteLawEntropy (empiricalLaw y N L) / (L : ℝ)
  have hnonneg : ∀ᶠ N : ℕ in atTop, 0 ≤ U N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact div_nonneg (finiteLawEntropy_nonneg _ (empiricalLaw_nonneg _ _ _)
      (empiricalLaw_sum_eq_one y (by omega : 0 < N) L)) (Nat.cast_nonneg _)
  have htop : Tendsto (fun N : ℕ => (a + 1) * N) atTop atTop := by
    apply StrictMono.tendsto_atTop
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left hij (by omega)
  have hbound : ∀ᶠ N : ℕ in atTop, U N ≤ ε / 2 := by
    filter_upwards [htop.eventually Hlong, eventually_ge_atTop (max c 1)] with N H hN
    have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
    have hN' : 0 < N := by omega
    have hcN : c ≤ N := (le_max_left _ _).trans hN
    have H' := (div_lt_iff₀ (by positivity : 0 < ((a * L : ℕ) : ℝ))).mp H
    have HE := empirical_affine_subsequence_entropy_le x ha c hN' hcN L
    apply (div_le_iff₀ hL').mpr
    refine HE.trans (le_of_lt ?_)
    have hh := mul_lt_mul_of_pos_left H' (by positivity : 0 < ((a + 1 : ℕ) : ℝ))
    refine hh.trans_eq ?_
    push_cast
    have hδ' : K * δ = ε / 2 := by dsimp [δ]; field_simp
    have h := congrArg (fun u : ℝ => u * L) hδ'
    dsimp [K] at h
    linear_combination h
  exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hnonneg)
    hbound).trans_lt (by linarith)

end Agafonov.Algthermo.Order
