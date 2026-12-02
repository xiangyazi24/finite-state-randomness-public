-- Agafonov/YaoRivest/NestedPairs.lean
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card

/-!
# Monotone nested pairs

Yao and Rivest (1978), Theorem 1, proof of the lower bound.
An unordered pair of heads on a coordinatewise nondecreasing
trajectory can witness at most one matched field pair. Choosing
one witnessing pair for each covered index therefore gives the
sharp binomial cardinality bound. Coverage refers to simultaneous
configuration types.
-/

namespace Agafonov.YaoRivest

/-- The index a < b is covered by the trajectory t if at some time two different heads have
types a and 2b-1-a. -/
def Covered {ι : Type*} (k b : ℕ) (t : ι → Fin k → ℕ) (a : ℕ) : Prop :=
  ∃ (r : ι) (p q : Fin k), p ≠ q ∧ t r p = a ∧ t r q = 2 * b - 1 - a

/-- An unordered pair of heads can witness only one nested field
pair. The left and right roles cannot exchange in time, and the
two monotone coordinates force equality of the field indices. -/
private theorem nested_pair_unique {ι : Type*} [LinearOrder ι]
    {k b : ℕ} (t : ι → Fin k → ℕ)
    (hmono : ∀ r s : ι, r ≤ s → ∀ i, t r i ≤ t s i)
    {a a' : ℕ} (ha : a < b) (ha' : a' < b)
    {r u : ι} {p q p' q' : Fin k}
    (hp : t r p = a) (hq : t r q = 2 * b - 1 - a)
    (hp' : t u p' = a') (hq' : t u q' = 2 * b - 1 - a')
    (he : Sym2.mk p q = Sym2.mk p' q') :
    a = a' := by
  rcases Sym2.eq_iff.mp he with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · subst p'
    subst q'
    rcases le_total r u with hru | hur
    · have hl := hmono r u hru p
      have hr := hmono r u hru q
      omega
    · have hl := hmono u r hur p
      have hr := hmono u r hur q
      omega
  · subst q'
    subst p'
    rcases le_total r u with hru | hur
    · have H := hmono r u hru q
      omega
    · have H := hmono u r hur p
      omega

/-- Monotone nested-pair lemma (Yao and Rivest, proof of Theorem 1). -/
theorem covered_card_le {ι : Type*} [LinearOrder ι] (k b : ℕ) (t : ι → Fin k → ℕ)
    (hmono : ∀ r s : ι, r ≤ s → ∀ i, t r i ≤ t s i) :
    Set.ncard {a : ℕ | a < b ∧ Covered k b t a} ≤ k.choose 2 := by
  classical
  let S : Set ℕ := {a | a < b ∧ Covered k b t a}
  have hw (a : S) :
      ∃ e : {e : Sym2 (Fin k) // ¬ e.IsDiag},
        ∃ (r : ι) (p q : Fin k),
          e.val = Sym2.mk p q ∧ t r p = a.val ∧ t r q = 2 * b - 1 - a.val := by
    obtain ⟨r, p, q, hpq, hp, hq⟩ := a.property.2
    refine ⟨⟨Sym2.mk p q, ?_⟩, r, p, q, rfl, hp, hq⟩
    exact fun h => hpq (Sym2.mk_isDiag_iff.mp h)
  let f : S → {e : Sym2 (Fin k) // ¬ e.IsDiag} :=
    fun a => Classical.choose (hw a)
  have hf : Function.Injective f := by
    intro a a' he
    obtain ⟨r, p, q, hpair, hp, hq⟩ := Classical.choose_spec (hw a)
    obtain ⟨u, p', q', hpair', hp', hq'⟩ := Classical.choose_spec (hw a')
    change (f a).val = Sym2.mk p q at hpair
    change (f a').val = Sym2.mk p' q' at hpair'
    have hsame : (f a).val = (f a').val := congrArg Subtype.val he
    have hheads : Sym2.mk p q = Sym2.mk p' q' :=
      hpair.symm.trans (hsame.trans hpair')
    apply Subtype.ext
    exact nested_pair_unique t hmono a.property.1 a'.property.1 hp hq hp' hq' hheads
  change S.ncard ≤ k.choose 2
  calc
    S.ncard = Nat.card S := (Nat.card_coe_set_eq S).symm
    _ ≤ Nat.card {e : Sym2 (Fin k) // ¬ e.IsDiag} :=
      Nat.card_le_card_of_injective f hf
    _ = Fintype.card {e : Sym2 (Fin k) // ¬ e.IsDiag} :=
      Nat.card_eq_fintype_card
    _ = (Fintype.card (Fin k)).choose 2 := Sym2.card_subtype_not_diag
    _ = k.choose 2 := by rw [Fintype.card_fin]

/-- If b exceeds k choose 2, some index below b is never covered. -/
theorem exists_uncovered {ι : Type*} [LinearOrder ι] (k b : ℕ) (t : ι → Fin k → ℕ)
    (hmono : ∀ r s : ι, r ≤ s → ∀ i, t r i ≤ t s i) (hb : k.choose 2 < b) :
    ∃ a : ℕ, a < b ∧ ¬ Covered k b t a := by
  classical
  by_cases h : ∃ a : ℕ, a < b ∧ ¬ Covered k b t a
  · exact h
  · have hall (a : ℕ) (ha : a < b) : Covered k b t a := by
      by_cases hc : Covered k b t a
      · exact hc
      · exact (h ⟨a, ha, hc⟩).elim
    have he : {a : ℕ | a < b ∧ Covered k b t a} =
        (↑(Finset.range b) : Set ℕ) := by
      ext a
      change (a < b ∧ Covered k b t a) ↔ a ∈ Finset.range b
      rw [Finset.mem_range]
      exact ⟨fun H => H.1, fun ha => ⟨ha, hall a ha⟩⟩
    have hc := covered_card_le k b t hmono
    rw [he, Set.ncard_coe_finset, Finset.card_range] at hc
    exact (Nat.not_le_of_lt hb hc).elim

end Agafonov.YaoRivest

#print axioms Agafonov.YaoRivest.covered_card_le
#print axioms Agafonov.YaoRivest.exists_uncovered
