module
public import Agafonov.FSD.RegularEntropy.BlockCovers
public import Agafonov.FSD.RegularEntropy.FactorWords
@[expose] public section

/-!
# Factor languages and regular entropy

Bourke, Hitchcock and Vinodchandran (2005), Lemma 6.4. A regular star
language built from the factors of one length covers the sequence.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV Filter Topology

noncomputable section

private theorem windows_mem_factor_star (S : Sequence) {k : ℕ} (hk : 0 < k)
    (m i : ℕ) :
    window S i (k * m) ∈
      blockLanguage hk (fun _ : Unit => factorLanguage S) (fun _ _ => ()) false () := by
  induction m generalizing i with
  | zero =>
    rw [Nat.mul_zero, mem_blockLanguage_short _ _ _ _ _ _ (by simpa [window] using hk)]
    exact Or.inr (by simp [window])
  | succ m ih =>
    rw [show k * (m + 1) = k + k * m by rw [Nat.mul_succ, Nat.add_comm], window_add,
      append_mem_blockLanguage _ _ _ _ _ _ _ (by simp [window])]
    refine ⟨⟨i, ?_⟩, ih (i + k)⟩
    simp [window]

/-- A single block length bounds the regular entropy by its factor exponent (BHV Lemma 6.4). -/
theorem regularEntropy_le_factorExponent (S : Sequence) {l : ℕ} (hl : 0 < l) :
    regularEntropy {S} ≤ factorExponent S l := by
  let A := blockLanguage hl (fun _ : Unit => factorLanguage S) (fun _ _ => ()) false ()
  have hr : IsRegular A := isRegular_blockLanguage hl _ _ false ()
  have hw : ({S} : Set Sequence) ⊆ infinitelyOftenClass A := by
    intro T hT N
    have he : T = S := hT
    subst T
    refine ⟨l * N, ?_, ?_⟩
    · calc
        N = 1 * N := (Nat.one_mul N).symm
        _ ≤ l * N := Nat.mul_le_mul_right N hl
    · simpa only [pref, window, zero_add] using windows_mem_factor_star S hl N 0
  apply (regularEntropy_le_of_cover hr hw).trans
  exact entropy_blockLanguage_le hl _ _ false (factorCount S l) (factorCount_pos S l)
    (fun _ => (count_factorLanguage S l).le) ()


end
end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy Filter

/-- The factor exponent limsup bounds regular entropy (BHV Lemma 6.4). -/
theorem regularEntropyFactorBound_holds : regularEntropyFactorBoundStatement := by
  intro S
  have hb : IsBoundedUnder (· ≤ ·) atTop (factorExponent S) := by
    apply isBoundedUnder_of_eventually_le (a := (1 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with l hl
    cases l with
    | zero => omega
    | succ n =>
      simpa only [factorExponent, ← count_factorLanguage, Nat.cast_succ] using
        (logCount_bounds (factorLanguage S) n).2
  apply le_limsup_of_frequently_le _ hb
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with l hl
  exact regularEntropy_le_factorExponent S hl


end Agafonov.FSD.BHV
