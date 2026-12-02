import Agafonov.Algthermo.PushdownEntropy

/-!
# Reduced macro stacks

The stack action is defined for an arbitrary alphabet with an
involution, including reversal of binary macros. The paired
execution counts actual pops, not just the net change in height.
-/

namespace Agafonov.Algthermo.Storage

variable {A : Type} [DecidableEq A]

/-- A reduced stack has no adjacent pair related by reversal. -/
def reducedMirrorStack (rev : A → A) : List A → Prop
  | [] => True
  | a::s => s.head? ≠ some (rev a) ∧ reducedMirrorStack rev s

/-- The Boolean result is true precisely for a pop. -/
def mirrorMacroStep (rev : A → A) (a : A) (s : List A) : List A × Bool :=
  if s.head? = some (rev a) then (s.tail,true) else (a::s,false)

/-- Every macro action preserves the reduced-stack invariant. -/
theorem mirrorMacroStep_reduced (rev : A → A) (a : A) (s : List A)
    (hs : reducedMirrorStack rev s) :
    reducedMirrorStack rev (mirrorMacroStep rev a s).1 := by
  by_cases h : s.head? = some (rev a)
  · rw [mirrorMacroStep, if_pos h]
    cases s with
    | nil => simp at h
    | cons b t => exact hs.2
  · rw [mirrorMacroStep, if_neg h]
    exact ⟨h,hs⟩

/-- On a reduced stack the reversed macro undoes the action, and
changes a push into a pop or a pop into a push. -/
theorem mirrorMacroStep_inverse (rev : A → A) (hr : Function.Involutive rev)
    (a : A) (s : List A) (hs : reducedMirrorStack rev s) :
    mirrorMacroStep rev (rev a) (mirrorMacroStep rev a s).1 =
      (s, !(mirrorMacroStep rev a s).2) := by
  cases s with
  | nil => simp [mirrorMacroStep, hr a]
  | cons b t =>
      by_cases h : b = rev a
      · subst b
        have ht : t.head? ≠ some a := by
          have H : t.head? ≠ some (rev (rev a)) := hs.1
          rw [hr a] at H
          exact H
        simp [mirrorMacroStep, hr a, ht]
      · simp [mirrorMacroStep, h, hr a]

/-- Reverse the order of the macros and reverse each individual
macro. -/
def reflectedMacros (rev : A → A) (l : List A) : List A :=
  l.reverse.map rev

omit [DecidableEq A] in
theorem reflectedMacros_cons (rev : A → A) (a : A) (l : List A) :
    reflectedMacros rev (a::l) = reflectedMacros rev l ++ [rev a] := by
  simp [reflectedMacros]

omit [DecidableEq A] in
theorem reflectedMacros_length (rev : A → A) (l : List A) :
    (reflectedMacros rev l).length = l.length := by
  simp [reflectedMacros]

/-- Macro execution with the number of pops accumulated explicitly. -/
def mirrorMacroRead (rev : A → A) (st : List A × ℕ) (a : A) :
    List A × ℕ :=
  let z := mirrorMacroStep rev a st.1
  (z.1, st.2+z.2.toNat)

/-- Processing an arbitrary macro word preserves reducedness. -/
theorem mirrorMacroFold_reduced (rev : A → A) (l s : List A) (p : ℕ)
    (hs : reducedMirrorStack rev s) :
    reducedMirrorStack rev (l.foldl (mirrorMacroRead rev) (s,p)).1 := by
  induction l generalizing s p with
  | nil => exact hs
  | cons a l ih =>
      exact ih (mirrorMacroStep rev a s).1
        (p+(mirrorMacroStep rev a s).2.toNat)
        (mirrorMacroStep_reduced rev a s hs)

/-- A word followed by its reflected macro word restores the
starting reduced stack and performs exactly as many pops as there
are macros in the forward half. This includes a forward half whose
first move pops a cell already present at the start. -/
theorem mirrorMacroFold_reflection (rev : A → A) (hr : Function.Involutive rev)
    (l s : List A) (p : ℕ) (hs : reducedMirrorStack rev s) :
    (l++reflectedMacros rev l).foldl (mirrorMacroRead rev) (s,p) =
      (s,p+l.length) := by
  induction l generalizing s p with
  | nil => simp [reflectedMacros]
  | cons a l ih =>
      let z := mirrorMacroStep rev a s
      have hw : (a::l)++reflectedMacros rev (a::l) =
          a::((l++reflectedMacros rev l)++[rev a]) := by
        rw [reflectedMacros_cons]
        simp only [List.cons_append, List.append_assoc]
      rw [hw, List.foldl_cons, List.foldl_append]
      change [rev a].foldl (mirrorMacroRead rev)
        ((l++reflectedMacros rev l).foldl (mirrorMacroRead rev)
          (z.1,p+z.2.toNat)) = _
      rw [ih z.1 (p+z.2.toNat) (mirrorMacroStep_reduced rev a s hs)]
      change ((mirrorMacroStep rev (rev a) z.1).1,
        p+z.2.toNat+l.length+(mirrorMacroStep rev (rev a) z.1).2.toNat) =
        (s,p+(a::l).length)
      have hi : mirrorMacroStep rev (rev a) z.1 = (s,!z.2) :=
        mirrorMacroStep_inverse rev hr a s hs
      rw [hi]
      have hbits (b : Bool) : b.toNat + (!b).toNat = 1 := by
        cases b <;> rfl
      have H := hbits z.2
      apply Prod.ext
      · rfl
      · change p+z.2.toNat+l.length+(!z.2).toNat = p+(l.length+1)
        omega

omit [DecidableEq A] in
/-- A reflected macro pair has twice the forward macro count. -/
theorem reflectedPair_length (rev : A → A) (l : List A) :
    (l++reflectedMacros rev l).length = 2*l.length := by
  rw [List.length_append, reflectedMacros_length, two_mul]

/-- In the concrete word alphabet, ordinary word reversal is the
involution used in the preceding reduction. -/
theorem binaryMacroFold_reflection (l s : List Word) (p : ℕ)
    (hs : reducedMirrorStack List.reverse s) :
    (l++reflectedMacros List.reverse l).foldl (mirrorMacroRead List.reverse) (s,p) =
      (s,p+l.length) :=
  mirrorMacroFold_reflection List.reverse List.reverse_reverse l s p hs

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.mirrorMacroStep_reduced
#print axioms Agafonov.Algthermo.Storage.mirrorMacroStep_inverse
#print axioms Agafonov.Algthermo.Storage.reflectedMacros_cons
#print axioms Agafonov.Algthermo.Storage.reflectedMacros_length
#print axioms Agafonov.Algthermo.Storage.mirrorMacroFold_reduced
#print axioms Agafonov.Algthermo.Storage.mirrorMacroFold_reflection
#print axioms Agafonov.Algthermo.Storage.reflectedPair_length
#print axioms Agafonov.Algthermo.Storage.binaryMacroFold_reflection
