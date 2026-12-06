module
public import Agafonov.Closing.Holzer.LogtimeLayout
public import Agafonov.Closing.Holzer2.BussDecrement
@[expose] public section

/-!
# Marked input access by two binary predecessors

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
A zero marked position is detected by underflow. An ordinary probe
at its predecessor reads a letter. A second predecessor test
distinguishes the right marker from addresses beyond the tape.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- The finite classification from the two predecessor states and
the values of the corresponding ordinary random-access queries. -/
def bussMarkFromProbes (zero : Bool) (first : Option Bool)
    (one : Bool) (second : Option Bool) : Option (HolzerTapeSym Bool) :=
  if zero then some .left
  else match first with
    | some bit => some (.letter bit)
    | none => if one || second.isSome then some .right else none

/-- With enough evaluator steps to expose the written cells, the
predecessor passes and their probes agree with the marked tape. -/
theorem bussMarkFromProbes_correct (w bits : List Bool) (t₁ t₂ : ℕ)
    (ht₁ : bits.length ≤ t₁ + 1) (ht₂ : bits.length ≤ t₂ + 1) :
    let first := bussBorrow bits [] true
    let second := bussBorrow first.1 [] true
    let x₁ := holzerLogtimeAddress t₁ (fun j => first.1[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))
    let x₂ := holzerLogtimeAddress t₂ (fun j => second.1[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))
    bussMarkFromProbes first.2 w[x₁]? second.2 w[x₂]? =
      Agafonov.Closing.Holzer.markedQuery w (bussBinaryValue bits) := by
  let first := bussBorrow bits [] true
  let second := bussBorrow first.1 [] true
  have hfwidth : first.1.length = bits.length := (bussBorrow_spec bits true).1
  have hswidth : second.1.length = bits.length := (bussBorrow_spec first.1 true).1.trans hfwidth
  dsimp only
  change bussMarkFromProbes first.2
    w[holzerLogtimeAddress t₁ (fun j => first.1[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))]?
    second.2 w[holzerLogtimeAddress t₂ (fun j => second.1[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))]? = _
  rw [bussAddressTape_value _ (hfwidth.trans_le ht₁), bussAddressTape_value _ (hswidth.trans_le ht₂)]
  have hfirst : (first.2 = true ↔ bussBinaryValue bits = 0) ∧
      (first.2 = false → bussBinaryValue first.1 + 1 = bussBinaryValue bits) :=
    bussBorrow_predecessor bits
  have hsecond : (second.2 = true ↔ bussBinaryValue first.1 = 0) ∧
      (second.2 = false → bussBinaryValue second.1 + 1 = bussBinaryValue first.1) :=
    bussBorrow_predecessor first.1
  cases h₁ : first.2 with
  | true =>
      simp [bussMarkFromProbes, Agafonov.Closing.Holzer.markedQuery, hfirst.1.mp h₁]
  | false =>
      have hv := hfirst.2 h₁
      have hf : bussBinaryValue first.1 = bussBinaryValue bits - 1 := by omega
      have hnz : bussBinaryValue bits ≠ 0 := by omega
      change (match w[bussBinaryValue first.1]? with
        | some b => some (HolzerTapeSym.letter b)
        | none =>
            if second.2 || w[bussBinaryValue second.1]?.isSome then some HolzerTapeSym.right
            else none) = _
      rw [Agafonov.Closing.Holzer.markedQuery, ite_eq_right hnz, ← hf]
      cases hq : w[bussBinaryValue first.1]? with
      | some b => rfl
      | none =>
          cases h₂ : second.2 with
          | true =>
              have hone : bussBinaryValue bits = 1 := by
                have := hsecond.1.mp h₂
                omega
              simp [hone]
          | false =>
              have hv₂ := hsecond.2 h₂
              have hne : bussBinaryValue bits ≠ 1 := by omega
              have hs : bussBinaryValue second.1 = bussBinaryValue bits - 2 := by omega
              rw [hs]
              simp [hne]


end Agafonov.Closing.Holzer2
