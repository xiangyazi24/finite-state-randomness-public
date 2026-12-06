module
public import Agafonov.FSD.RegularEntropy.FactorWords
public import Agafonov.FSD.RegularEntropy.Saturation
@[expose] public section

/-!
# Factor complexity of generated morphic words

The expanding, prolongable case of Bourke, Hitchcock and Vinodchandran
(2005), Theorem 6.8. Locate the first bit of a factor in the iterated
letter images. A factor that crosses a boundary is specified by the
boundary and its distance from the first bit. A contained factor
descends to the next level.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV

private theorem morphicPrefix_add (f : Bool → Word) (a : Bool) (n k : ℕ) :
    morphicPrefix f a (n + k) =
      (morphicPrefix f a n).flatMap (fun b => morphicPrefix f b k) := by
  induction k with
  | zero => simp [morphicPrefix]
  | succ k ih =>
    rw [Nat.add_succ, morphicPrefix, ih, List.flatMap_assoc]
    rfl

private theorem morphicPrefix_children (f : Bool → Word) (a : Bool) (k : ℕ) :
    morphicPrefix f a (k + 1) = (f a).flatMap (fun b => morphicPrefix f b k) := by
  rw [Nat.add_comm, morphicPrefix_add]
  simp [morphicPrefix]

private theorem flatMap_length_ge {α β : Type} (f : α → List β) (d : ℕ)
    (hf : ∀ a, d ≤ (f a).length) (w : List α) :
    w.length * d ≤ (w.flatMap f).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, Nat.succ_mul, List.flatMap_cons, List.length_append]
    have ha := hf a
    omega

private theorem morphicPrefix_length (f : Bool → Word) (hf : ∀ b, 2 ≤ (f b).length)
    (k : ℕ) (a : Bool) : k + 1 ≤ (morphicPrefix f a k).length := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [morphicPrefix_children]
    have he := flatMap_length_ge (fun b => morphicPrefix f b k) (k + 1) ih (f a)
    have hb := Nat.mul_le_mul_right (k + 1) (hf a)
    omega

private theorem locate_flatMap {α β : Type} (f : α → List β) (w : List α) (i : ℕ)
    (hi : i < (w.flatMap f).length) :
    ∃ (left : List α) (a : α) (right : List α) (o : ℕ),
      w = left ++ a :: right ∧ i = (left.flatMap f).length + o ∧ o < (f a).length := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    by_cases h : i < (f b).length
    · exact ⟨[], b, w, i, rfl, by simp, h⟩
    · have hi' : i - (f b).length < (w.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append] at hi
        omega
      obtain ⟨left, a, right, o, hw, hio, ho⟩ := ih _ hi'
      refine ⟨b :: left, a, right, o, congrArg (b :: ·) hw, ?_, ho⟩
      simp only [List.flatMap_cons, List.length_append]
      omega

private theorem drop_at_tile {α β : Type} (f : α → List β) (left : List α) (a : α)
    (right : List α) (o : ℕ) (ho : o ≤ (f a).length) :
    ((left ++ a :: right).flatMap f).drop ((left.flatMap f).length + o) =
      (f a).drop o ++ right.flatMap f := by
  rw [List.flatMap_append, ← List.drop_drop, List.drop_left, List.flatMap_cons,
    List.drop_append_of_le_length ho]

private def tileFactor (f : Bool → Word) (j : ℕ) (a : Bool) (d dist l : ℕ) : Word :=
  let border := (((f a).take d).flatMap fun b => morphicPrefix f b (j - 1)).length
  ((morphicPrefix f a j).drop (border - dist)).take l

private theorem within_tile (f : Bool → Word) (l : ℕ) (hl : 2 ≤ l)
    (j : ℕ) (a : Bool) (i : ℕ) (hi : i + l ≤ (morphicPrefix f a j).length) :
    ∃ (k : ℕ) (b : Bool) (d dist : ℕ),
      k ≤ j ∧ d ≤ (f b).length ∧ dist < l ∧
      ((morphicPrefix f a j).drop i).take l = tileFactor f k b d dist l := by
  induction j generalizing a i with
  | zero => simp [morphicPrefix] at hi; omega
  | succ j ih =>
    let tile := fun b => morphicPrefix f b j
    have he : morphicPrefix f a (j + 1) = (f a).flatMap tile :=
      morphicPrefix_children f a j
    rw [he] at hi
    obtain ⟨left, b, right, o, hf, hio, ho⟩ := locate_flatMap tile (f a) i (by omega)
    have hd : ((morphicPrefix f a (j + 1)).drop i).take l =
        ((tile b).drop o ++ right.flatMap tile).take l := by
      rw [he, hio]
      conv_lhs => rw [hf]
      rw [drop_at_tile _ _ _ _ _ ho.le]
    by_cases hshort : o + l ≤ (tile b).length
    · obtain ⟨k, c, d, dist, hk, hdl, hdsl, hx⟩ := ih b o hshort
      refine ⟨k, c, d, dist, by omega, hdl, hdsl, ?_⟩
      rw [hd, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact hx
    · let d := left.length + 1
      let dist := (tile b).length - o
      have htake : (f a).take d = left ++ [b] := by
        rw [hf, show d = (left ++ [b]).length by simp [d],
          show left ++ b :: right = (left ++ [b]) ++ right by simp]
        exact List.take_left
      have hstart : (((f a).take d).flatMap tile).length - dist = i := by
        rw [htake, List.flatMap_append, List.length_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        omega
      refine ⟨j + 1, a, d, dist, le_rfl, ?_, by omega, ?_⟩
      · rw [hf]; simp [d]
      · simp only [tileFactor, Nat.add_sub_cancel]
        change ((morphicPrefix f a (j + 1)).drop i).take l =
          ((morphicPrefix f a (j + 1)).drop ((((f a).take d).flatMap tile).length - dist)).take l
        rw [hstart]

private def adjacentFactor (f : Bool → Word) (j : ℕ) (a b : Bool) (dist l : ℕ) : Word :=
  (((morphicPrefix f a j).drop ((morphicPrefix f a j).length - dist)) ++
    morphicPrefix f b j).take l

private theorem across_tiles (f : Bool → Word) (hf : ∀ b, 2 ≤ (f b).length)
    (l : ℕ) (hl : 2 ≤ l) (u : Word) (i : ℕ)
    (hi : i + l ≤ (u.flatMap (fun b => morphicPrefix f b l)).length) :
    (∃ (k : ℕ) (b : Bool) (d dist : ℕ),
      k ≤ l ∧ d ≤ (f b).length ∧ dist < l ∧
      ((u.flatMap (fun b => morphicPrefix f b l)).drop i).take l = tileFactor f k b d dist l) ∨
    (∃ (a b : Bool) (dist : ℕ), dist < l ∧
      ((u.flatMap (fun b => morphicPrefix f b l)).drop i).take l =
        adjacentFactor f l a b dist l) := by
  let tile := fun b => morphicPrefix f b l
  change i + l ≤ (u.flatMap tile).length at hi
  obtain ⟨left, a, right, o, hu, hio, ho⟩ := locate_flatMap tile u i (by omega)
  have hd : ((u.flatMap tile).drop i).take l =
      ((tile a).drop o ++ right.flatMap tile).take l := by
    rw [hu, hio, drop_at_tile _ _ _ _ _ ho.le]
  by_cases hshort : o + l ≤ (tile a).length
  · left
    obtain ⟨k, b, d, dist, hkl, hdl, hdist, he⟩ := within_tile f l hl l a o hshort
    refine ⟨k, b, d, dist, hkl, hdl, hdist, ?_⟩
    rw [hd, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact he
  · right
    cases right with
    | nil =>
      have hlen : (u.flatMap tile).length = (left.flatMap tile).length + (tile a).length := by
        rw [hu, List.flatMap_append]; simp
      omega
    | cons b right =>
      let dist := (tile a).length - o
      refine ⟨a, b, dist, by omega, ?_⟩
      have hs : (tile a).length - dist = o := by omega
      have hlong : l ≤ ((tile a).drop o ++ tile b).length := by
        have hlen := morphicPrefix_length f hf l b
        simp only [List.length_append, List.length_drop, tile] at *
        omega
      rw [hd, List.flatMap_cons, ← List.append_assoc, List.take_append_of_le_length hlong]
      change (((tile a).drop o ++ tile b).take l) = _
      unfold adjacentFactor
      rw [show (morphicPrefix f a l).length - dist = o from hs]

private theorem window_eq_slice_pref (S : Sequence) {i l n : ℕ} (h : i + l ≤ n) :
    window S i l = ((pref S n).drop i).take l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pref_add_window S (i + l) d, pref_add_window S i l, List.append_assoc]
  have hi : (pref S i).length = i := by simp [pref]
  have hl : (window S i l).length = l := by simp [window]
  rw [List.drop_left' hi, List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le]

private theorem generated_window (S : Sequence) (f : Bool → Word) (a : Bool)
    (hf : ∀ b, 2 ≤ (f b).length)
    (hS : ∀ n, pref S (morphicPrefix f a n).length = morphicPrefix f a n)
    (l i : ℕ) :
    window S i l = (((morphicPrefix f a (i + l)).flatMap (fun b => morphicPrefix f b l)).drop i).take l ∧
      i + l ≤ ((morphicPrefix f a (i + l)).flatMap (fun b => morphicPrefix f b l)).length := by
  rw [← morphicPrefix_add]
  have hlen := morphicPrefix_length f hf (i + l + l) a
  have hle : i + l ≤ (morphicPrefix f a (i + l + l)).length := by omega
  refine ⟨?_, hle⟩
  rw [window_eq_slice_pref S hle, hS]

/-- The generated fixed point of an expanding binary morphism has at most quadratic
factor complexity (BHV Theorem 6.8 with the generation hypothesis). -/
theorem factorPolynomial_of_pureMorphic {S : Sequence} (hS : IsPureMorphic S) :
    FactorPolynomialBound S 2 := by
  obtain ⟨f, a, _, hf, _, _, hgen⟩ := hS
  let L := max (f false).length (f true).length + 1
  have hL (b : Bool) : (f b).length < L := by
    cases b <;> simp only [L] <;> omega
  refine ⟨4 * L + 4, fun l hl => ?_⟩
  by_cases h1 : l = 1
  · have hb := languageCount_le_full (factorLanguage S) l
    rw [count_factorLanguage, h1] at hb
    simp only [h1, one_pow, mul_one]
    omega
  have hl2 : 2 ≤ l := by omega
  let I := (Fin (l + 1) × Bool × Fin L × Fin l) ⊕ (Bool × Bool × Fin l)
  let words (v : I) : Word := v.elim
    (fun x => tileFactor f x.1.val x.2.1 x.2.2.1.val x.2.2.2.val l)
    (fun x => adjacentFactor f l x.1 x.2.1 x.2.2.val l)
  have hcount := factorCount_le_of_family S l words (by
    intro i
    obtain ⟨hi, hlen⟩ := generated_window S f a hf hgen l i
    rcases across_tiles f hf l hl2 (morphicPrefix f a (i + l)) i hlen with h | h
    · obtain ⟨k, b, d, dist, hk, hd, hdist, he⟩ := h
      exact ⟨Sum.inl (⟨k, by omega⟩, b, ⟨d, hd.trans_lt (hL b)⟩, ⟨dist, hdist⟩), hi.trans he⟩
    · obtain ⟨b, c, dist, hdist, he⟩ := h
      exact ⟨Sum.inr (b, c, ⟨dist, hdist⟩), hi.trans he⟩)
  have hcard : Fintype.card I ≤ (4 * L + 4) * l ^ 2 := by
    simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hl1 : 1 ≤ l := hl
    have he := Nat.mul_le_mul_right (2 * (L * l)) (show l + 1 ≤ 2 * l by omega)
    have he' := Nat.mul_le_mul_right (2 * (2 * l)) hl1
    nlinarith only [he, he']
  exact hcount.trans hcard


end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- Generated expanding fixed points have quadratic factor complexity (BHV Theorem 6.8). -/
theorem pureMorphicFactorBound_holds : pureMorphicFactorBoundStatement :=
  fun _ h => factorPolynomial_of_pureMorphic h


end Agafonov.FSD.BHV
