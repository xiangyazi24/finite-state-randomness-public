module
public import Init.Data.List.OfFn
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.Lemmas
@[expose] public section

/-! A nested sequence of finite words of unbounded length determines a
letter stream and all of its realized prefixes.

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

private theorem nestedPrefix_getElem?_eq {A : Type} {u v : List A}
    (h : u <+: v) {i : Nat} (hi : i < u.length) : u[i]? = v[i]? := by
  rw [← List.prefix_iff_eq_append.mp h, List.getElem?_append_left hi]

/-- Every word in a nested, unbounded family is an exact prefix of one stream. -/
theorem exists_stream_of_nested_words {A : Type} [Inhabited A]
    (w : Nat → List A) (h : ∀ i j, i ≤ j → w i <+: w j)
    (hu : ∀ k, ∃ n, k < (w n).length) :
    ∃ z : Nat → A, ∀ n, w n = List.ofFn (fun i : Fin (w n).length => z i.val) := by
  classical
  let N (i : Nat) := Classical.choose (hu i)
  let z (i : Nat) := ((w (N i))[i]?).getD default
  have hN (i : Nat) : i < (w (N i)).length := Classical.choose_spec (hu i)
  refine ⟨z, fun n => List.ext_getElem? ?_⟩
  intro i
  rw [List.getElem?_ofFn]
  by_cases hi : i < (w n).length
  · rw [dite_eq_left hi]
    have hs : (w n)[i]? = (w (N i))[i]? := by
      rcases Nat.le_total n (N i) with hn | hn
      · exact nestedPrefix_getElem?_eq (h _ _ hn) hi
      · exact (nestedPrefix_getElem?_eq (h _ _ hn) (hN i)).symm
    rw [hs, List.getElem?_eq_getElem (hN i)]
    change some ((w (N i))[i]'(hN i)) = some (((w (N i))[i]?).getD default)
    rw [List.getElem?_eq_getElem (hN i)]
    rfl
  · rw [dite_eq_right hi, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

end Agafonov.Algthermo.Pushdown
