import Agafonov.Algthermo.AffineCycleAlphabet
import Agafonov.Algthermo.AffineCapitalDimension

/-!
# Bounded capital from joint affine normality

Encode the total finite cycle table as a one-head nonnegative gambler.
Its capital agrees with the physical capital at cycle boundaries, up
to the finite initial capital factor. Normality of the encoded tape
then gives bounded capital at every physical time.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

noncomputable section

/-- The total fair macro table is a one-head finite-state weight model
over the encoded alphabet. The actual finite initial memory is its
start state. -/
def affineCycleGambler {b t q k m L : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (S : AffineCycleSchedule k m L) (blank : Fin b) (x : ℕ → Fin b) :
    NonnegativeGambler (Fin (affineCycleAlphabetSize b S))
      (AffineCycleBoundary b q S) where
  step state a := affineCycleTableNext G S blank state
    ((affineCycleLetterEquiv b S).symm a)
  start := affineCycleBoundaryAt G S x 0
  factor state a := (affineCycleTableFactor G S blank state
    ((affineCycleLetterEquiv b S).symm a) : ℝ)
  factor_nonneg state a := by
    exact_mod_cast affineCycleTableFactor_nonneg G S blank state
      ((affineCycleLetterEquiv b S).symm a)
  fair state := by
    classical
    let e := affineCycleLetterEquiv b S
    have H :
        (∑ z : AffineCycleLetter b S,
          (affineCycleTableFactor G S blank state z : ℝ)) =
        (Fintype.card (AffineCycleLetter b S) : ℝ) := by
      exact_mod_cast affineCycleTableFactor_sum G S blank state
    calc
      _ = ∑ z : AffineCycleLetter b S,
          (affineCycleTableFactor G S blank state z : ℝ) :=
        e.symm.sum_comp (fun z => (affineCycleTableFactor G S blank state z : ℝ))
      _ = (Fintype.card (AffineCycleLetter b S) : ℝ) := H
      _ = (Fintype.card (Fin (affineCycleAlphabetSize b S)) : ℝ) :=
        congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_congr e)

private theorem affineCycleBounded_of_tail (f : ℕ → ℝ) (N : ℕ) (C : ℝ)
    (H : ∀ n, N ≤ n → f n ≤ C) : BddAbove (Set.range f) := by
  refine ⟨max C (∑ i ∈ Finset.range N, |f i|),?_⟩
  rintro z ⟨n,rfl⟩
  by_cases hn : n < N
  · have hsingle : |f n| ≤ ∑ i ∈ Finset.range N, |f i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (f i))
        (Finset.mem_range.mpr hn)
    exact (le_abs_self _).trans (hsingle.trans (le_max_right _ _))
  · exact (H n (Nat.le_of_not_lt hn)).trans (le_max_left _ _)

/-- The one-head nonnegative dichotomy supplies a global capital bound
on a normal tape, including the absorbing-zero case. -/
private theorem affineMacroCapital_bddAbove {B : ℕ} {Q : Type*} [Fintype Q]
    (F : NonnegativeGambler (Fin B) Q) (hB : 2 ≤ B)
    (y : ℕ → Fin B) (hy : IsNormal y) :
    BddAbove (Set.range (fun n => F.capital F.start (prefixList y n))) := by
  let f : ℕ → ℝ := fun n => F.capital F.start (prefixList y n)
  rcases F.schnorr_stimm_dichotomy hB y hy with
    ⟨N,hconst⟩ | ⟨r,hrpos,hrlt,N,hdecay⟩
  · have hshift : ∀ d : ℕ, f (N+d) = f N := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
          exact (hconst (N+d) (by omega)).symm.trans ih
    apply affineCycleBounded_of_tail f N (f N)
    intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hshift d).le
  · have hp : ∀ n : ℕ, r^n ≤ 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          calc
            r^(n+1) = r^n*r := pow_succ _ _
            _ ≤ 1*r := mul_le_mul_of_nonneg_right ih hrpos.le
            _ ≤ 1 := by simpa only [one_mul] using hrlt.le
    exact affineCycleBounded_of_tail f N 1
      (fun n hn => (hdecay n hn).trans (hp n))

/-- Joint affine normality bounds every gambler with at most the
given number of heads, not just its asymptotic exponential rate. -/
theorem jointNormal_bddAbove_capital {b h t q k : ℕ}
    (hb : 2 ≤ b) (hh : k+1 ≤ h) (x : ℕ → Fin b) (hx : JointNormal h x)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k) :
    BddAbove (Set.range (G.normalizedCapital x)) := by
  classical
  obtain ⟨m,L,hL,S,hpos⟩ := exists_affineCycleSchedule G
  let blank := x 0
  let e := affineCycleLetterEquiv b S
  let F := affineCycleGambler G S blank x
  let y : ℕ → Fin (affineCycleAlphabetSize b S) :=
    fun v => e (affineCycleLetterAt S x v)
  have hy : IsNormal y :=
    affineCycleEncodedNormal (by omega) S hL hh x hx
  have hB : 2 ≤ affineCycleAlphabetSize b S :=
    affineCycleAlphabetSize_ge S hL hb
  have hstate : ∀ v : ℕ, F.run F.start (prefixList y v) =
      affineCycleBoundaryAt G S x v := by
    intro v
    induction v with
    | zero => rfl
    | succ v ih =>
        rw [AdaptiveMultiheadGambler.prefixList_snoc',
          NonnegativeGambler.run,List.foldl_append]
        change F.step (F.run F.start (prefixList y v)) (y v) =
          affineCycleBoundaryAt G S x (v+1)
        rw [ih]
        change affineCycleTableNext G S blank (affineCycleBoundaryAt G S x v)
          (e.symm (e (affineCycleLetterAt S x v))) =
            affineCycleBoundaryAt G S x (v+1)
        rw [Equiv.symm_apply_apply]
        exact (affineCycleTable_realization G S hL blank x hpos v).1
  have hfactor (v : ℕ) :
      F.factor (affineCycleBoundaryAt G S x v) (y v) =
        (affineCycleTableFactor G S blank (affineCycleBoundaryAt G S x v)
          (affineCycleLetterAt S x v) : ℝ) := by
    change (affineCycleTableFactor G S blank (affineCycleBoundaryAt G S x v)
        (e.symm (e (affineCycleLetterAt S x v))) : ℝ) = _
    rw [Equiv.symm_apply_apply]
  have hcapital : ∀ v : ℕ, G.normalizedCapital x (m+v*L) =
      G.normalizedCapital x m * F.capital F.start (prefixList y v) := by
    intro v
    induction v with
    | zero =>
        change G.normalizedCapital x (m+0*L) = G.normalizedCapital x m*1
        simp
    | succ v ih =>
        have H := (affineCycleTable_realization G S hL blank x hpos v).2
        rw [H,ih,F.capital_prefix_succ,hstate v,hfactor v]
        ring
  obtain ⟨C,hC⟩ := affineMacroCapital_bddAbove F hB y hy
  apply capital_bddAbove_of_cycle_bound G x m L hL
  refine ⟨G.normalizedCapital x m * C,?_⟩
  rintro z ⟨v,rfl⟩
  change G.normalizedCapital x (m + v * L) ≤ G.normalizedCapital x m * C
  rw [hcapital v]
  have hv : F.capital F.start (prefixList y v) ≤ C :=
    hC (Set.mem_range_self v)
  exact mul_le_mul_of_nonneg_left hv (G.normalizedCapital_nonneg x m)

/-- Joint affine normality gives full fixed-head singleton predimension. -/
theorem jointNormal_dimH_eq_one {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    (x : ℕ → Fin b) (hx : JointNormal h x) :
    dimH h {x} = 1 := by
  apply dimH_eq_one_of_bounded_capitals hb hh x
  intro t q G
  exact jointNormal_bddAbove_capital hb (by omega) x hx G

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.jointNormal_bddAbove_capital
#print axioms Agafonov.Algthermo.jointNormal_dimH_eq_one
