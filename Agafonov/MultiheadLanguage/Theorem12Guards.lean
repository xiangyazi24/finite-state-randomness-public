import Agafonov.MultiheadLanguage.Theorem12Plan
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.DivMod
import Mathlib.Algebra.Order.Ring.Int

/-!
# Unary recognition of affine certificate guards

Ďuriš, Královič and Pardubská, Tight hierarchy of data-independent
multi-head automata, JCSS 114 (2020), Theorem 12, corrected Lemma 15.
The nonnegativity atoms use saturated length, the divisibility
atoms use a finite modular residue, and Boolean combinations use
finite products. All state spaces are independent of the input length.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

/-- Encode a finite state system with its specified unary transition
and Boolean output into the frozen finite-control interface. -/
def twelveUnaryEncode {S : Type} [Fintype S] (s : S)
    (tick : S → S) (test : S → Bool) : TwelveUnaryControl where
  size := Fintype.card S
  start := Fintype.equivFin S s
  tick := fun i => Fintype.equivFin S (tick ((Fintype.equivFin S).symm i))
  test := fun i => test ((Fintype.equivFin S).symm i)

/-- A recurrence invariant on abstract finite states is preserved by
the state coding, including at length zero. -/
theorem twelveUnaryEncode_state {S : Type} [Fintype S] (s : S)
    (tick : S → S) (test : S → Bool) (f : ℕ → S)
    (hz : f 0 = s) (hs : ∀ n, f (n + 1) = tick (f n)) (n : ℕ) :
    (twelveUnaryEncode s tick test).state n = Fintype.equivFin S (f n) := by
  induction n with
  | zero =>
      change Fintype.equivFin S s = Fintype.equivFin S (f 0)
      rw [hz]
  | succ n ih =>
      change Fintype.equivFin S
        (tick ((Fintype.equivFin S).symm ((twelveUnaryEncode s tick test).state n))) =
          Fintype.equivFin S (f (n + 1))
      rw [ih, Equiv.symm_apply_apply, hs n]

/-- Transfer the Boolean observation through the finite state code. -/
theorem twelveUnaryEncode_test {S : Type} [Fintype S] (s : S)
    (tick : S → S) (test : S → Bool) (f : ℕ → S)
    (hz : f 0 = s) (hs : ∀ n, f (n + 1) = tick (f n)) (n : ℕ) :
    (twelveUnaryEncode s tick test).test ((twelveUnaryEncode s tick test).state n) =
      test (f n) := by
  change test ((Fintype.equivFin S).symm
    ((twelveUnaryEncode s tick test).state n)) = test (f n)
  rw [twelveUnaryEncode_state s tick test f hz hs n, Equiv.symm_apply_apply]

/-- The clipped unary length is updated without storing an
unbounded integer. -/
private def unarySaturated (L n : ℕ) : Fin (L + 1) :=
  ⟨min n L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def unarySaturatedTick (L : ℕ) (i : Fin (L + 1)) : Fin (L + 1) :=
  unarySaturated L (i.val + 1)

private theorem unarySaturated_succ (L n : ℕ) :
    unarySaturated L (n + 1) = unarySaturatedTick L (unarySaturated L n) := by
  apply Fin.ext
  change min (n + 1) L = min (min n L + 1) L
  omega

/-- Beyond the intercept's absolute magnitude, the sign of a
nonconstant integer affine expression is determined by its slope.
In particular negative slopes, zero slopes and negative intercepts
need no exceptional unbounded states. -/
private theorem unary_affine_clip (a b : ℤ) (n : ℕ) :
    0 ≤ a * ((min n (b.natAbs + 1) : ℕ) : ℤ) + b ↔ 0 ≤ a * (n : ℤ) + b := by
  let L := b.natAbs + 1
  change 0 ≤ a * ((min n L : ℕ) : ℤ) + b ↔ 0 ≤ a * (n : ℤ) + b
  by_cases hn : n ≤ L
  · rw [Nat.min_eq_left hn]
  · have hLn : L ≤ n := by omega
    rw [Nat.min_eq_right hLn]
    have hbhi : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    have hblo : -(b.natAbs : ℤ) ≤ b := by
      have H : -b ≤ ((-b).natAbs : ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at H
      omega
    have hLcast : (L : ℤ) = (b.natAbs : ℤ) + 1 := by
      change ((b.natAbs + 1 : ℕ) : ℤ) = _
      exact Int.natCast_succ _
    have hNcast : (L : ℤ) ≤ (n : ℤ) := by omega
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hap : 0 < a
      · have haone : (1 : ℤ) ≤ a := by omega
        have hLmul : (L : ℤ) ≤ a * (L : ℤ) := by
          calc
            _ = 1 * (L : ℤ) := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right haone (Int.natCast_nonneg _)
        have hNmul : (n : ℤ) ≤ a * (n : ℤ) := by
          calc
            _ = 1 * (n : ℤ) := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right haone (Int.natCast_nonneg _)
        exact iff_of_true (by omega) (by omega)
      · have han : a ≤ -1 := by omega
        have hLmul : a * (L : ℤ) ≤ -(L : ℤ) := by
          calc
            _ ≤ (-1 : ℤ) * (L : ℤ) :=
              mul_le_mul_of_nonneg_right han (Int.natCast_nonneg _)
            _ = _ := neg_one_mul _
        have hNmul : a * (n : ℤ) ≤ -(n : ℤ) := by
          calc
            _ ≤ (-1 : ℤ) * (n : ℤ) :=
              mul_le_mul_of_nonneg_right han (Int.natCast_nonneg _)
            _ = _ := neg_one_mul _
        exact iff_of_false (by omega) (by omega)

/-- A saturated counter recognizes a single affine comparison. -/
theorem twelveUnary_nonneg (a b : ℤ) :
    ∃ U : TwelveUnaryControl, ∀ n,
      U.test (U.state n) = true ↔ (TwelveGuard.nonneg a b).holds n := by
  classical
  let L := b.natAbs + 1
  let test : Fin (L + 1) → Bool :=
    fun i => decide (0 ≤ a * (i.val : ℤ) + b)
  let U := twelveUnaryEncode (unarySaturated L 0) (unarySaturatedTick L) test
  refine ⟨U, fun n => ?_⟩
  change (twelveUnaryEncode (unarySaturated L 0) (unarySaturatedTick L) test).test
    ((twelveUnaryEncode (unarySaturated L 0) (unarySaturatedTick L) test).state n) = true ↔ _
  rw [twelveUnaryEncode_test _ _ _ (unarySaturated L) rfl (unarySaturated_succ L) n]
  change decide (0 ≤ a * ((min n L : ℕ) : ℤ) + b) = true ↔ 0 ≤ a * (n : ℤ) + b
  rw [decide_eq_true_eq]
  exact unary_affine_clip a b n

/-- Encode the nonnegative Euclidean residue of an arbitrary signed
integer by one of the d finite residue states. -/
private def unaryResidue (d : ℕ) (hd : 0 < d) (z : ℤ) : Fin d := by
  have hdp : (0 : ℤ) < (d : ℤ) := by omega
  have hnon := Int.emod_nonneg z (ne_of_gt hdp)
  have hlt := Int.emod_lt_of_pos z hdp
  exact ⟨(z % (d : ℤ)).toNat, by omega⟩

private theorem unaryResidue_cast (d : ℕ) (hd : 0 < d) (z : ℤ) :
    ((unaryResidue d hd z).val : ℤ) = z % (d : ℤ) := by
  change ((z % (d : ℤ)).toNat : ℤ) = z % (d : ℤ)
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg z (by omega)

private def unaryResidueTick (a : ℤ) (d : ℕ) (hd : 0 < d) (i : Fin d) : Fin d :=
  unaryResidue d hd ((i.val : ℤ) + a)

private theorem unaryResidue_succ (a b : ℤ) (d : ℕ) (hd : 0 < d) (n : ℕ) :
    unaryResidue d hd (a * ((n + 1 : ℕ) : ℤ) + b) =
      unaryResidueTick a d hd (unaryResidue d hd (a * (n : ℤ) + b)) := by
  apply Fin.ext
  have he : ((unaryResidue d hd (a * ((n + 1 : ℕ) : ℤ) + b)).val : ℤ) =
      ((unaryResidueTick a d hd (unaryResidue d hd (a * (n : ℤ) + b))).val : ℤ) := by
    unfold unaryResidueTick
    rw [unaryResidue_cast, unaryResidue_cast, unaryResidue_cast, Int.emod_add_emod]
    have harg : a * ((n + 1 : ℕ) : ℤ) + b = a * (n : ℤ) + b + a := by
      rw [Int.natCast_succ, mul_add, mul_one]
      ac_rfl
    rw [harg]
  omega

/-- The modular atom uses only a residue modulo its positive
denominator, with a signed slope and intercept. -/
theorem twelveUnary_congruence (a b : ℤ) (d : ℕ) (hd : 0 < d) :
    ∃ U : TwelveUnaryControl, ∀ n,
      U.test (U.state n) = true ↔ (TwelveGuard.congruence a b d hd).holds n := by
  classical
  let f : ℕ → Fin d := fun n => unaryResidue d hd (a * (n : ℤ) + b)
  let test : Fin d → Bool := fun i => decide (i.val = 0)
  let U := twelveUnaryEncode (unaryResidue d hd b) (unaryResidueTick a d hd) test
  have hz : f 0 = unaryResidue d hd b := by simp [f]
  have hs (n : ℕ) : f (n + 1) = unaryResidueTick a d hd (f n) :=
    unaryResidue_succ a b d hd n
  refine ⟨U, fun n => ?_⟩
  change (twelveUnaryEncode (unaryResidue d hd b) (unaryResidueTick a d hd) test).test
    ((twelveUnaryEncode (unaryResidue d hd b) (unaryResidueTick a d hd) test).state n) = true ↔ _
  rw [twelveUnaryEncode_test _ _ _ f hz hs n]
  change decide ((f n).val = 0) = true ↔ (a * (n : ℤ) + b) % (d : ℤ) = 0
  rw [decide_eq_true_eq]
  have he : ((f n).val : ℤ) = (a * (n : ℤ) + b) % (d : ℤ) :=
    unaryResidue_cast d hd _
  omega

/-- A product of two unary controls, with any binary Boolean output
operation. The control size is independent of the number of ticks. -/
def twelveUnaryProduct (U V : TwelveUnaryControl) (op : Bool → Bool → Bool) :
    TwelveUnaryControl :=
  twelveUnaryEncode (U.start, V.start)
    (fun i => (U.tick i.1, V.tick i.2))
    (fun i => op (U.test i.1) (V.test i.2))

theorem twelveUnaryProduct_test (U V : TwelveUnaryControl) (op : Bool → Bool → Bool)
    (n : ℕ) :
    (twelveUnaryProduct U V op).test ((twelveUnaryProduct U V op).state n) =
      op (U.test (U.state n)) (V.test (V.state n)) := by
  unfold twelveUnaryProduct
  exact twelveUnaryEncode_test (U.start, V.start)
    (fun i => (U.tick i.1, V.tick i.2))
    (fun i => op (U.test i.1) (V.test i.2))
    (fun n => (U.state n, V.state n)) rfl (fun _ => rfl) n

/-- Complement changes only the test on the finite unary state. -/
def twelveUnaryComplement (U : TwelveUnaryControl) : TwelveUnaryControl :=
  twelveUnaryEncode U.start U.tick (fun i => !(U.test i))

theorem twelveUnaryComplement_test (U : TwelveUnaryControl) (n : ℕ) :
    (twelveUnaryComplement U).test ((twelveUnaryComplement U).state n) =
      !(U.test (U.state n)) := by
  unfold twelveUnaryComplement
  exact twelveUnaryEncode_test U.start U.tick (fun i => !(U.test i))
    U.state rfl (fun _ => rfl) n

/-- All finite affine guards of the corrected Theorem 12 certificate
are unary regular, with explicit finite state witnesses. -/
theorem twelveUnaryGuardStatement_holds : twelveUnaryGuardStatement := by
  intro g
  induction g with
  | nonneg a b => exact twelveUnary_nonneg a b
  | congruence a b d hd => exact twelveUnary_congruence a b d hd
  | both g h ihg ihh =>
      obtain ⟨U, hU⟩ := ihg
      obtain ⟨V, hV⟩ := ihh
      refine ⟨twelveUnaryProduct U V (fun x y => x && y), fun n => ?_⟩
      rw [twelveUnaryProduct_test]
      change (U.test (U.state n) && V.test (V.state n)) = true ↔ g.holds n ∧ h.holds n
      rw [Bool.and_eq_true, hU n, hV n]
  | either g h ihg ihh =>
      obtain ⟨U, hU⟩ := ihg
      obtain ⟨V, hV⟩ := ihh
      refine ⟨twelveUnaryProduct U V (fun x y => x || y), fun n => ?_⟩
      rw [twelveUnaryProduct_test]
      change (U.test (U.state n) || V.test (V.state n)) = true ↔ g.holds n ∨ h.holds n
      rw [Bool.or_eq_true, hU n, hV n]
  | neg g ih =>
      obtain ⟨U, hU⟩ := ih
      refine ⟨twelveUnaryComplement U, fun n => ?_⟩
      rw [twelveUnaryComplement_test]
      change (!(U.test (U.state n))) = true ↔ ¬ g.holds n
      rw [← hU n]
      cases U.test (U.state n) <;> simp

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveUnaryEncode_state
#print axioms Agafonov.MultiheadLanguage.twelveUnaryEncode_test
#print axioms Agafonov.MultiheadLanguage.twelveUnary_nonneg
#print axioms Agafonov.MultiheadLanguage.twelveUnary_congruence
#print axioms Agafonov.MultiheadLanguage.twelveUnaryProduct_test
#print axioms Agafonov.MultiheadLanguage.twelveUnaryComplement_test
#print axioms Agafonov.MultiheadLanguage.twelveUnaryGuardStatement_holds
