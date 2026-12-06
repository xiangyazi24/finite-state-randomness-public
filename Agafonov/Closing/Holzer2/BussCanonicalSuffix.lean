module
public import Agafonov.Closing.Holzer2.BussCappedReduction
@[expose] public section

/-!
# Canonical reduction from a bounded suffix

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The capped address sweep bounds the quotient width and determines
whether the requested symbol lies beyond the output.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- A bounded physical suffix realizes the canonical reduction after the capped address sweep. -/
theorem bussCanonicalReduction_of_boundedSuffix (f : List Bool → List Bool) (C p : ℕ)
    (hC : 0 < C) (hpoly : ∀ w, (f w).length ≤ C * (w.length + 1) ^ p)
    {T d : ℕ} (hT : 5 ≤ T + 2) (G : BussRoutine 1 T d)
    (start : Option Bool → Fin 3 → Bool → Fin d) (K : ℕ)
    (hK : ∀ (w address quotient : List Bool) (candidate : Option Bool)
        (time mirror : ℕ) (rem : Fin 3) (overflow : Bool),
      let e := bussRulerExponent w.length
      quotient.length ≤ (p + 1) * e + (C + p) →
      ∃ steps z, steps ≤ K * (Nat.log 2 (w.length + 2) + 1) ∧
        bussContinue G.toMachine w time
          (some (bussCappedSymbolEntry p (C + p) hT G start
            candidate address quotient e mirror rem overflow)) steps = some z ∧
        holzerLogtimeAction G.toMachine w (time + steps) z = none ∧
        (G.accept z.state = true ↔
          (if overflow then none else (f w)[3 * bussBinaryValue quotient + rem.val]?) =
            candidate)) : HolzerCanonicalDLogtimeReduction f := by
  refine bussCanonicalReduction_of_suffix f C p hC hpoly hT G start K ?_
  intro w address used rest candidate mirror sweep e budget clock out _ hlen
  have hb : out.1.length ≤ budget := by
    change (bussDivideThreeDigits used).1.length ≤ _
    rw [(bussDivideThreeDigits_spec used).1, hlen]
    exact min_le_right ..
  obtain ⟨steps, z, ht, hr, hs, ha⟩ :=
    hK w address out.1 candidate (clock + 1) mirror out.2 (decide (rest ≠ [])) hb
  refine ⟨steps, z, ht, hr, hs, ?_⟩
  by_cases he : rest = []
  · have ho : decide (rest ≠ []) = false := by simp [he]
    simpa only [ho, Bool.false_eq_true, ite_false, ite_eq_left he] using ha
  · have ho : decide (rest ≠ []) = true := by simp [he]
    have hh : (if decide (rest ≠ []) then none else (f w)[3 * bussBinaryValue out.1 + out.2.val]?) = none :=
      ite_eq_left ho
    rw [hh] at ha
    rwa [ite_eq_right he]


end Agafonov.Closing.Holzer2
