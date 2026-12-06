module
public import Agafonov.Closing.Holzer2.BussCanonicalSuffix
public import Agafonov.Closing.Holzer2.BussDyadicSuffix
@[expose] public section

/-!
# Canonical-address logarithmic-time reductions

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The capped oracle machine realizes the dyadic indexed literal and
supplies the canonical-address reductions for both degree flags.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The fixed-width layered graph is computed by a deterministic
logarithmic-time symbol predicate on canonical binary addresses. -/
theorem dyadicReductionWord_canonical {k q : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (hk : 0 < k) :
    HolzerCanonicalDLogtimeReduction (dyadicReductionWord M det) := by
  obtain ⟨C, hC, hpoly⟩ := dyadicReductionWord_polynomial M det
  let p := k * 3
  let G := BussRoutine.ofMachine (bussDyadicSuffix M det C p)
  let start := bussDyadicSuffixStart M det C p
  obtain ⟨K, hK⟩ := bussDyadicSuffix_run M det C p hk
  exact bussCanonicalReduction_of_boundedSuffix (dyadicReductionWord M det) C p hC hpoly
    (T := 11 + 2 * k) (by omega) G start K hK

/-- The canonical symbol machine evaluates the length-indexed literal
at the requested address, including blank beyond the output (Holzer,
Lemma 7, and Buss, Sections 2–3). -/
theorem bussDyadicLiteral_canonical {k q : ℕ}
    (M : HolzerMachine Bool k q) (det : Bool) (hk : 0 < k) :
    ∃ (R : HolzerLogtimeMachine) (K : ℕ), 0 < K ∧
      ∀ w address candidate, HolzerCanonicalLogtimeAddress address → ∃ t c,
        t ≤ K * (Nat.log 2 (w.length + address.length + 2) + 1) ∧
        holzerLogtimeRun R w address candidate t = some c ∧
        holzerLogtimeAction R w t c = none ∧
        (R.accept c.state = true ↔
          (bussDyadicLiteral M det w.length (bussBinaryValue address)).map
            (fun a => a.eval (HolzerBPInput w)) = candidate) := by
  obtain ⟨R, _, _, K, _, hK, _, hrun⟩ := dyadicReductionWord_canonical M det hk
  refine ⟨R, K, hK, ?_⟩
  intro w address candidate haddress
  obtain ⟨t, c, ht, hr, hs, ha⟩ := hrun w address candidate haddress
  change (R.accept c.state = true ↔
    (dyadicReductionWord M det w)[bussBinaryValue address]? = candidate) at ha
  rw [bussDyadicLiteral_eval] at ha
  exact ⟨t, c, ht, hr, hs, ha⟩


end

end Agafonov.Closing.Holzer2

namespace Agafonov.Holzer

/-- Lemma 7 with deterministic logtime reductions on canonical
binary addresses (Holzer, Lemma 7, and Buss, Sections 2–3). -/
theorem HolzerCanonicalLogtimeLemmaSeven_holds : HolzerCanonicalLogtimeLemmaSevenStatement :=
  Agafonov.Closing.Holzer2.canonicalLemmaSeven_of_dyadicSymbols
    (fun _ _ M det hk _ => Agafonov.Closing.Holzer2.dyadicReductionWord_canonical M det hk)


end Agafonov.Holzer
