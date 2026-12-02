import Agafonov.WeightedSchnorrStimm
import Agafonov.WeightedNormality

/-!
# Finite-state martingale characterization of normality

For the uniform law on a finite alphabet, a rational-wager finite-state
gambler is the usual finite-state martingale: its wager on a letter is
the conditional fraction of current capital assigned to that letter,
and its payoff multiplier is the wager divided by the letter probability.
Theorem 1 of Bienvenu, Cifuentes, and Gimbert (2026), following the
Schnorr--Stimm theorem, says that a sequence is normal exactly when no
finite-state martingale has unbounded capital.
-/

namespace Agafonov

open Filter Topology

noncomputable section

namespace WeightedGambler

variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- Success in the classical unbounded-capital sense: capital is unbounded
on every tail of the input. -/
def Succeeds (G : WeightedGambler α Q) (x : ℕ → Fin b) : Prop :=
  ∀ R : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ R ≤ G.capital G.start (prefixList x n)

/-- Infinitely-often exponential gain implies unbounded-capital success. -/
theorem succeeds_of_frequentExponentialGain (G : WeightedGambler α Q)
    (x : ℕ → Fin b) (h : G.FrequentExponentialGain x) :
    G.Succeeds x := by
  obtain ⟨r, hr, hg⟩ := h
  intro R N
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_ge_atTop R))
  obtain ⟨n, hn, hcapital⟩ := hg (max N M)
  exact ⟨n, le_trans (le_max_left N M) hn,
    le_trans (hM n (le_trans (le_max_right N M) hn)) hcapital⟩

/-- The normal-input dichotomy implies that unbounded-capital success is impossible. -/
theorem not_succeeds_of_dichotomy (G : WeightedGambler α Q)
    (x : ℕ → Fin b) (h : G.EventuallyConstant x ∨ G.ExponentialLoss x) :
    ¬ G.Succeeds x := by
  obtain ⟨C, N, hbound⟩ := G.eventually_bounded_of_dichotomy x h
  intro hs
  obtain ⟨n, hn, hlarge⟩ := hs (C + 1) N
  linarith [hbound n hn]

end WeightedGambler

/-- The uniform distribution on a nonempty finite alphabet has full support. -/
theorem uniform_fullSupport (b : ℕ) (hb : 0 < b) :
    (LetterDistribution.uniform b hb).FullSupport := by
  intro a
  change 0 < (b : ℝ)⁻¹
  positivity

/-- On a normal sequence no finite-state gambler for the uniform law
succeeds, whatever its (real) wagers: the Schnorr--Stimm dichotomy keeps
its capital bounded. Bienvenu--Cifuentes--Gimbert (2026), Theorem 1,
normal direction. -/
theorem not_succeeds_of_isNormal {b : ℕ} (hb : 0 < b) (x : ℕ → Fin b)
    (hx : IsNormal x) {Q : Type*} [Fintype Q]
    (G : WeightedGambler (LetterDistribution.uniform b hb) Q) :
    ¬ G.Succeeds x :=
  G.not_succeeds_of_dichotomy x
    (G.schnorr_stimm_dichotomy (uniform_fullSupport b hb)
      ((isWeightedNormal_uniform_iff hb x).2 hx))

/-- A sequence over a finite alphabet is normal iff no rational-wager
finite-state martingale succeeds with unbounded capital. The rational
wager condition is the finite-state martingale encoding used here.
Bienvenu--Cifuentes--Gimbert (2026), Theorem 1; Schnorr--Stimm. -/
theorem finiteStateMartingale_normality_iff {b : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) :
    IsNormal x ↔
      ∀ (Q : Type) (_ : Fintype Q)
        (G : WeightedGambler (LetterDistribution.uniform b (by omega)) Q),
        G.RationalWagers → ¬ G.Succeeds x := by
  let α : LetterDistribution b := LetterDistribution.uniform b (by omega)
  have hα : α.FullSupport := uniform_fullSupport b (by omega)
  constructor
  · intro hnormal Q hQ G _hrat hs
    have hweighted : IsWeightedNormal α x :=
      (isWeightedNormal_uniform_iff (by omega) x).2 hnormal
    exact G.not_succeeds_of_dichotomy x (G.schnorr_stimm_dichotomy hα hweighted) hs
  · intro hmart
    have hweighted : IsWeightedNormal α x := by
      by_contra hnot
      obtain ⟨Q, hQ, H, _hpositive, hrational, hexponential⟩ :=
        exists_rational_weighted_exponential_gain α hα x hnot
      exact hmart Q hQ H hrational
        (H.succeeds_of_frequentExponentialGain x hexponential)
    exact (isWeightedNormal_uniform_iff (by omega) x).mp hweighted

#print axioms Agafonov.WeightedGambler.Succeeds
#print axioms Agafonov.WeightedGambler.succeeds_of_frequentExponentialGain
#print axioms Agafonov.WeightedGambler.not_succeeds_of_dichotomy
#print axioms Agafonov.uniform_fullSupport
#print axioms Agafonov.not_succeeds_of_isNormal
#print axioms Agafonov.finiteStateMartingale_normality_iff

end
end Agafonov
