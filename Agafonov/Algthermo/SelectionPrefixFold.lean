module
public import Init.Data.List.OfFn
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.Lemmas
@[expose] public section

/-! Prefix-defined selection is a left-to-right fold. A prefix after which
every decision restarts can be split off without changing later selections. -/

namespace Agafonov.Algthermo.Storage.ContextFreeSelection

private def selectFrom {A : Type} (keep : List A → Bool) (p : List A) :
    List A → List A
  | [] => []
  | a :: w =>
      (if keep p then [a] else []) ++ selectFrom keep (p ++ [a]) w

private theorem selectFrom_indexed {A : Type} (keep : List A → Bool)
    (p w : List A) :
    selectFrom keep p w =
      (List.ofFn fun i : Fin w.length =>
        if keep (p ++ w.take i.val) then some (w.get i) else none).filterMap id := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [selectFrom, ih, List.ofFn_succ]
    simp only [Fin.val_zero, List.take_zero, List.append_nil, List.get_cons_zero,
      Fin.val_succ, List.take_succ_cons]
    simp only [List.append_assoc, List.singleton_append]
    split <;> rfl

private theorem selectFrom_append {A : Type} (keep : List A → Bool)
    (p u v : List A) :
    selectFrom keep p (u ++ v) =
      selectFrom keep p u ++ selectFrom keep (p ++ u) v := by
  induction u generalizing p with
  | nil => simp [selectFrom]
  | cons a u ih =>
    simp only [List.cons_append, selectFrom, ih, List.append_assoc, List.nil_append]

private theorem selectFrom_restart {A : Type} (keep : List A → Bool)
    (p : List A) (h : ∀ w, keep (p ++ w) = keep w) (w : List A) :
    selectFrom keep p w = selectFrom keep [] w := by
  rw [selectFrom_indexed, selectFrom_indexed]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [h, List.nil_append]

private theorem selectFrom_eq {A : Type} (keep : List A → Bool) (w : List A) :
    selectFrom keep [] w =
      (List.ofFn fun i : Fin w.length =>
        if keep (w.take i.val) then some (w.get i) else none).filterMap id := by
  rw [selectFrom_indexed]
  congr 1

/-- Extending an input never changes its previously selected letters. -/
theorem indexedSelection_prefix {A : Type} (keep : List A → Bool)
    (u v : List A) (h : u <+: v) :
    let sel := fun w : List A =>
      (List.ofFn fun i : Fin w.length =>
        if keep (w.take i.val) then some (w.get i) else none).filterMap id
    sel u <+: sel v := by
  obtain ⟨t, rfl⟩ := h
  dsimp only
  rw [← selectFrom_eq, ← selectFrom_eq, selectFrom_append]
  exact List.prefix_append _ _

/-- Splitting an input at a restart point commutes with prefix selection. -/
theorem indexedSelection_append_restart {A : Type} (keep : List A → Bool)
    (u v : List A) (h : ∀ w, keep (u ++ w) = keep w) :
    let sel := fun w : List A =>
      (List.ofFn fun i : Fin w.length =>
        if keep (w.take i.val) then some (w.get i) else none).filterMap id
    sel (u ++ v) = sel u ++ sel v := by
  dsimp only
  rw [← selectFrom_eq, ← selectFrom_eq, ← selectFrom_eq, selectFrom_append, List.nil_append,
    selectFrom_restart keep u h v]

end Agafonov.Algthermo.Storage.ContextFreeSelection
