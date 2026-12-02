-- Agafonov/YaoRivest/Theorem1Splice.lean
import Agafonov.MultiheadLanguage.Splice
import Agafonov.YaoRivest.Theorem1Languages

/-!
# The uncovered-pair splice contradiction

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 1, lower bound (P8). At each entry of the common untimed
pattern, the mixed tape agrees throughout the occupied field
intervals with at least one of the two accepting tapes.
-/

namespace Agafonov.YaoRivest

open Agafonov.MultiheadLanguage

/-- All equal-field-length words have the same physical length. -/
private theorem splice_fields_length_eq (b n : ℕ) (hb : 1 ≤ b)
    (v v' : Fin (2 * b) → Fin n → Bool) :
    (fieldsWord b n v).length = (fieldsWord b n v').length := by
  have h := fieldsWord_length b n hb v
  have h' := fieldsWord_length b n hb v'
  omega

/-- An uncovered reflected pair permits agreement on entire occupied
intervals with one of the original tapes, including separator and
endmarker cells. -/
private theorem mixed_agreement_of_uncovered {k q b n : ℕ}
    (f g : Fin b → Fin n → Bool) (a : Fin b)
    (hrest : ∀ j, j ≠ a → f j = g j) (c : Config k q)
    (hmiss : ¬ ∃ s t : Fin k, s ≠ t ∧
      typeVec (fun p => p / (n + 1)) c s = a.val ∧
      typeVec (fun p => p / (n + 1)) c t = 2 * b - 1 - a.val) :
    (∀ p, (∃ i : Fin k, p / (n + 1) = c.pos i / (n + 1)) →
      (fieldsWord b n (mixTuple b n f g a))[p]? =
        (fieldsWord b n (sliceTuple b n f))[p]?) ∨
    (∀ p, (∃ i : Fin k, p / (n + 1) = c.pos i / (n + 1)) →
      (fieldsWord b n (mixTuple b n f g a))[p]? =
        (fieldsWord b n (sliceTuple b n g))[p]?) := by
  classical
  have ha := a.isLt
  have htypes : a.val ≠ 2 * b - 1 - a.val := by omega
  by_cases hr : ∃ t : Fin k, c.pos t / (n + 1) = 2 * b - 1 - a.val
  · obtain ⟨t, ht⟩ := hr
    have hleft (s : Fin k) : c.pos s / (n + 1) ≠ a.val := by
      intro hs
      have hst : s ≠ t := by
        intro he
        subst t
        exact htypes (hs.symm.trans ht)
      exact hmiss ⟨s, t, hst, hs, ht⟩
    right
    rintro p ⟨s, hp⟩
    apply fieldsWord_get_congr
    intro i hi
    apply mixTuple_eq_right b n f g a hrest i
    intro he
    exact hleft s (hp.symm.trans (hi.trans he))
  · left
    rintro p ⟨s, hp⟩
    apply fieldsWord_get_congr
    intro i hi
    apply mixTuple_eq_left b n f g a i
    intro he
    exact hr ⟨s, hp.symm.trans (hi.trans he)⟩

/-- Splice contradiction. -/
theorem uncovered_splice_false {k q b n : ℕ} (A : Machine Sigma3 k q)
    (hA : language true A = langPal b) (hb : 1 ≤ b)
    (f g : Fin b → Fin n → Bool) (a : Fin b)
    (hne : f a ≠ g a) (hrest : ∀ j, j ≠ a → f j = g j)
    (ρ1 ρ2 : List (Config k q)) (c1 c2 : Config k q)
    (h1 : ρ1.head? = some (initial A)) (e1 : ρ1.getLast? = some c1)
    (r1 : IsRun true A (fieldsWord b n (sliceTuple b n f)) ρ1)
    (a1 : A.halt c1.state = some true)
    (h2 : ρ2.head? = some (initial A)) (e2 : ρ2.getLast? = some c2)
    (r2 : IsRun true A (fieldsWord b n (sliceTuple b n g)) ρ2)
    (a2 : A.halt c2.state = some true)
    (hpat : pattern (fun p => p / (n + 1)) ρ1 = pattern (fun p => p / (n + 1)) ρ2)
    (hunc : ∀ c ∈ pattern (fun p => p / (n + 1)) ρ1,
      ¬ ∃ s t : Fin k, s ≠ t ∧ typeVec (fun p => p / (n + 1)) c s = a.val ∧
        typeVec (fun p => p / (n + 1)) c t = 2 * b - 1 - a.val) :
    False := by
  have hacc : Accepts true A (fieldsWord b n (mixTuple b n f g a)) :=
    splice_accepts true A (fun p => p / (n + 1))
      (fieldsWord b n (sliceTuple b n f))
      (fieldsWord b n (sliceTuple b n g))
      (fieldsWord b n (mixTuple b n f g a))
      (splice_fields_length_eq b n hb (sliceTuple b n f) (mixTuple b n f g a))
      (splice_fields_length_eq b n hb (sliceTuple b n g) (mixTuple b n f g a))
      ρ1 ρ2 c1 c2 h1 e1 r1 a1 h2 e2 r2 a2 hpat
      (fun c hc => mixed_agreement_of_uncovered f g a hrest c (hunc c hc))
  have hmem : fieldsWord b n (mixTuple b n f g a) ∈ language true A := hacc
  rw [hA] at hmem
  exact mixWord_not_mem_langPal b n hb f g a hne hmem

end Agafonov.YaoRivest

#print axioms Agafonov.YaoRivest.uncovered_splice_false
