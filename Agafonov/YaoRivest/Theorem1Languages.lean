-- Agafonov/YaoRivest/Theorem1Languages.lean
import Agafonov.MultiheadLanguage.Model
import Mathlib.Data.List.OfFn
import Init.Data.List.SplitOn

/-!
# The equal-length separation languages

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 1, items D4 and D5. Each field has exactly n binary letters.
The delimiter belongs to the preceding field interval; the endmarker
has no letter. The word of mirrored fields is a palindrome at the
level of fields, not necessarily at the level of individual letters.
-/

namespace Agafonov.YaoRivest

open Agafonov.MultiheadLanguage

/-- The binary letter of a Boolean. -/
def bitLetter (x : Bool) : Sigma3 := if x then 1 else 0

private theorem bitLetter_inj : Function.Injective bitLetter := by
  intro a b
  cases a <;> cases b <;> decide

private theorem bitLetter_ne_sep (x : Bool) : bitLetter x ≠ sep := by
  cases x <;> decide

private def fieldLetters {n : ℕ} (f : Fin n → Bool) : List Sigma3 :=
  List.ofFn (fun j => bitLetter (f j))

private theorem fieldLetters_length {n : ℕ} (f : Fin n → Bool) :
    (fieldLetters f).length = n :=
  List.length_ofFn

private theorem fieldLetters_get {n : ℕ} (f : Fin n → Bool) (j : Fin n) :
    (fieldLetters f)[j.val]? = some (bitLetter (f j)) := by
  unfold fieldLetters
  rw [List.getElem?_ofFn, dif_pos j.isLt]

private theorem fieldLetters_no_sep {n : ℕ} (f : Fin n → Bool) :
    sep ∉ fieldLetters f := by
  intro h
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
  exact bitLetter_ne_sep (f j) hj

private theorem fieldLetters_inj {n : ℕ} :
    Function.Injective (fieldLetters (n := n)) := by
  intro f g h
  funext j
  have H : (fieldLetters f)[j.val]? = (fieldLetters g)[j.val]? :=
    congrArg (fun l : List Sigma3 => l[j.val]?) h
  rw [fieldLetters_get f j, fieldLetters_get g j] at H
  exact bitLetter_inj (Option.some.inj H)

/-- Intercalation at an arbitrary finite number of fields. -/
private def joinFields (m n : ℕ) (v : Fin m → Fin n → Bool) :
    List Sigma3 :=
  [sep].intercalate (List.ofFn (fun i => fieldLetters (v i)))

private theorem joinFields_one {n : ℕ} (v : Fin 1 → Fin n → Bool) :
    joinFields 1 n v = fieldLetters (v 0) := by
  unfold joinFields
  rw [List.ofFn_succ, List.ofFn_zero, List.intercalate_singleton]

private theorem joinFields_cons {m n : ℕ} (hm : 0 < m)
    (v : Fin (m + 1) → Fin n → Bool) :
    joinFields (m + 1) n v =
      fieldLetters (v 0) ++ sep :: joinFields m n (fun i => v i.succ) := by
  have hne : List.ofFn (fun i : Fin m => fieldLetters (v i.succ)) ≠ [] :=
    fun H => (Nat.ne_of_gt hm) (List.ofFn_eq_nil_iff.mp H)
  unfold joinFields
  rw [List.ofFn_succ, List.intercalate_cons_of_ne_nil hne, List.append_assoc]
  rfl

private theorem joinFields_length (m n : ℕ) :
    ∀ (v : Fin m → Fin n → Bool), 0 < m →
      (joinFields m n v).length + 1 = m * (n + 1) := by
  induction m with
  | zero =>
      intro _v hm
      omega
  | succ m ih =>
      intro v _hm
      by_cases h : m = 0
      · subst m
        show (joinFields 1 n v).length + 1 = 1 * (n + 1)
        rw [joinFields_one, fieldLetters_length, Nat.one_mul]
      · have hp : 0 < m := Nat.pos_of_ne_zero h
        have H := ih (fun i => v i.succ) hp
        rw [joinFields_cons hp v, List.length_append, List.length_cons,
          fieldLetters_length, Nat.succ_mul]
        omega

private theorem joinFields_head_get {m n : ℕ} (v : Fin (m+1) → Fin n → Bool)
    (j : Fin n) :
    (joinFields (m+1) n v)[j.val]? = some (bitLetter (v 0 j)) := by
  by_cases hm : m = 0
  · subst m
    rw [joinFields_one]
    exact fieldLetters_get (v 0) j
  · rw [joinFields_cons (Nat.pos_of_ne_zero hm) v,
      List.getElem?_append_left (by rw [fieldLetters_length]; exact j.isLt)]
    exact fieldLetters_get (v 0) j

private theorem joinFields_tail_get {m n : ℕ} (hm : 0 < m)
    (v : Fin (m+1) → Fin n → Bool) (p : ℕ) :
    (joinFields (m+1) n v)[n+1+p]? =
      (joinFields m n (fun i => v i.succ))[p]? := by
  rw [joinFields_cons hm v, List.getElem?_append_right
    (by rw [fieldLetters_length]; omega), fieldLetters_length,
    show n+1+p-n=p+1 by omega]
  exact List.getElem?_cons_succ

private theorem joinFields_head_sep {m n : ℕ} (hm : 0 < m)
    (v : Fin (m+1) → Fin n → Bool) :
    (joinFields (m+1) n v)[n]? = some sep := by
  rw [joinFields_cons hm v, List.getElem?_append_right
    (by rw [fieldLetters_length]), fieldLetters_length, Nat.sub_self]
  exact List.getElem?_cons_zero

private theorem fieldSucc_address {m : ℕ} (i : Fin m) (n j : ℕ) :
    i.succ.val*(n+1)+j = n+1+(i.val*(n+1)+j) := by
  rw [Fin.val_succ, Nat.succ_mul]
  omega

private theorem joinFields_get_bit (m n : ℕ) :
    ∀ (v : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n),
      (joinFields m n v)[i.val*(n+1)+j.val]? = some (bitLetter (v i j)) := by
  induction m with
  | zero =>
      intro _v i _j
      exact Fin.elim0 i
  | succ m ih =>
      intro v i j
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        exact joinFields_head_get v j
      · have hp : 0 < m := Nat.zero_lt_of_lt k.isLt
        rw [fieldSucc_address k n j.val, joinFields_tail_get hp v]
        exact ih (fun l => v l.succ) k j

private theorem joinFields_get_sep (m n : ℕ) :
    ∀ (v : Fin m → Fin n → Bool) (i : Fin m), i.val+1<m →
      (joinFields m n v)[i.val*(n+1)+n]? = some sep := by
  induction m with
  | zero =>
      intro _v i
      exact Fin.elim0 i
  | succ m ih =>
      intro v i
      refine Fin.cases ?_ (fun k => ?_) i
      · intro h
        have H : (0 : ℕ)+1<m+1 := h
        have hp : 0<m := by omega
        simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        exact joinFields_head_sep hp v
      · intro h
        have hk : k.val+1<m := by
          have H : k.val+1+1<m+1 := h
          omega
        have hp : 0<m := Nat.zero_lt_of_lt k.isLt
        rw [fieldSucc_address k n n, joinFields_tail_get hp v]
        exact ih (fun l => v l.succ) k hk

/-- The word with fields v 0, ..., v (2b-1), each of length n,
separated by the letter sep. -/
def fieldsWord (b n : ℕ) (v : Fin (2 * b) → Fin n → Bool) : List Sigma3 :=
  joinFields (2*b) n v

/-- The number of cells including the endmarker (D5). -/
theorem fieldsWord_length (b n : ℕ) (hb : 1 ≤ b) (v : Fin (2 * b) → Fin n → Bool) :
    (fieldsWord b n v).length + 1 = 2 * b * (n + 1) :=
  joinFields_length (2*b) n v (by omega)

/-- Letter at a cell inside field i. -/
theorem fieldsWord_get_bit (b n : ℕ) (v : Fin (2 * b) → Fin n → Bool) (i : Fin (2 * b))
    (j : Fin n) : (fieldsWord b n v)[i.val * (n + 1) + j.val]? = some (bitLetter (v i j)) :=
  joinFields_get_bit (2*b) n v i j

/-- The separator after a field other than the last field. -/
theorem fieldsWord_get_sep (b n : ℕ) (v : Fin (2 * b) → Fin n → Bool) (i : Fin (2 * b))
    (hi : i.val + 1 < 2 * b) : (fieldsWord b n v)[i.val * (n + 1) + n]? = some sep :=
  joinFields_get_sep (2*b) n v i hi

/-- The endmarker cell and everything beyond it hold no letter. -/
theorem fieldsWord_get_none (b n : ℕ) (hb : 1 ≤ b) (v : Fin (2 * b) → Fin n → Bool)
    (p : ℕ) (hp : 2 * b * (n + 1) ≤ p + 1) : (fieldsWord b n v)[p]? = none := by
  have H := fieldsWord_length b n hb v
  exact List.getElem?_eq_none (by omega)

/-- Two words agree at every cell lying in a field on which the tuples agree. -/
theorem fieldsWord_get_congr (b n : ℕ) (v v' : Fin (2 * b) → Fin n → Bool) (p : ℕ)
    (h : ∀ i : Fin (2 * b), p / (n + 1) = i.val → v i = v' i) :
    (fieldsWord b n v)[p]? = (fieldsWord b n v')[p]? := by
  by_cases hb : 1≤b
  · by_cases hp : 2*b*(n+1)≤p+1
    · rw [fieldsWord_get_none b n hb v p hp, fieldsWord_get_none b n hb v' p hp]
    · have hi : p/(n+1)<2*b :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 1)).mpr (by omega)
      let i : Fin (2*b) := ⟨p/(n+1),hi⟩
      have hdecomp : i.val*(n+1)+p%(n+1)=p := Nat.div_add_mod' p (n+1)
      have hr : p%(n+1)<n+1 := Nat.mod_lt _ (Nat.succ_pos n)
      by_cases hbit : p%(n+1)<n
      · let j : Fin n := ⟨p%(n+1),hbit⟩
        have he : p=i.val*(n+1)+j.val := hdecomp.symm
        rw [he, fieldsWord_get_bit b n v i j, fieldsWord_get_bit b n v' i j, h i rfl]
      · have hrem : p%(n+1)=n := by omega
        rw [hrem] at hdecomp
        have hcell : (i.val+1)*(n+1)=p+1 := by
          rw [Nat.succ_mul]
          omega
        have hnext : i.val+1<2*b := by
          apply lt_of_not_ge
          intro H
          have H' := Nat.mul_le_mul_right (n+1) H
          rw [hcell] at H'
          omega
        rw [← hdecomp, fieldsWord_get_sep b n v i hnext,
          fieldsWord_get_sep b n v' i hnext]
  · have hz : b=0 := by omega
    subst b
    rfl

/-- Reading the binary cells recovers the tuple uniquely (D4). -/
theorem fieldsWord_injective (b n : ℕ) : Function.Injective (fieldsWord b n) := by
  intro v v' h
  funext i j
  have H : (fieldsWord b n v)[i.val*(n+1)+j.val]? =
      (fieldsWord b n v')[i.val*(n+1)+j.val]? :=
    congrArg (fun w : List Sigma3 => w[i.val*(n+1)+j.val]?) h
  rw [fieldsWord_get_bit b n v i j, fieldsWord_get_bit b n v' i j] at H
  exact bitLetter_inj (Option.some.inj H)

/-- Exact separator parsing, including empty fields (D4). -/
theorem fieldsWord_splitOn (b n : ℕ) (hb : 1≤b)
    (v : Fin (2*b) → Fin n → Bool) :
    (fieldsWord b n v).splitOn sep =
      List.ofFn (fun i : Fin (2*b) => List.ofFn (fun j : Fin n => bitLetter (v i j))) := by
  have H : (List.ofFn (fun i : Fin (2*b) => fieldLetters (v i))) ≠ [] := by
    intro E
    have H' := List.ofFn_eq_nil_iff.mp E
    omega
  exact List.splitOn_intercalate sep (fun l hl => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact fieldLetters_no_sep (v i)) H

private theorem tuple_reverse {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f (Fin.rev i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  simp only [List.length_ofFn, Fin.val_rev]
  omega

/-- Membership in L_b: the list of fields is a palindrome. -/
theorem fieldsWord_mem_langPal (b n : ℕ) (hb : 1 ≤ b) (v : Fin (2 * b) → Fin n → Bool) :
    fieldsWord b n v ∈ langPal b ↔ ∀ i, v i = v (Fin.rev i) := by
  change ((fieldsWord b n v).splitOn sep).length = 2*b ∧
    ((fieldsWord b n v).splitOn sep).reverse = (fieldsWord b n v).splitOn sep ↔ _
  have Hparse : (fieldsWord b n v).splitOn sep =
      List.ofFn (fun i : Fin (2*b) => fieldLetters (v i)) :=
    fieldsWord_splitOn b n hb v
  rw [Hparse]
  rw [List.length_ofFn, tuple_reverse]
  constructor
  · rintro ⟨_, H⟩ i
    have E := List.ofFn_injective H
    exact fieldLetters_inj (congrFun E i).symm
  · intro H
    refine ⟨rfl, ?_⟩
    apply congrArg List.ofFn
    funext i
    exact congrArg fieldLetters (H i).symm

/-- The slice words: b free fields, mirrored. -/
def sliceTuple (b n : ℕ) (f : Fin b → Fin n → Bool) : Fin (2 * b) → Fin n → Bool :=
  fun i => if h : i.val < b then f ⟨i.val, h⟩ else
    f ⟨2 * b - 1 - i.val, by have H := i.isLt; omega⟩

private theorem rev_field_val {b : ℕ} (i : Fin (2*b)) :
    (Fin.rev i).val = 2*b-1-i.val := by
  rw [Fin.val_rev]
  omega

/-- Reversal of the field index preserves the free field. -/
theorem sliceTuple_mirror (b n : ℕ) (f : Fin b → Fin n → Bool) (i : Fin (2 * b)) :
    sliceTuple b n f (Fin.rev i) = sliceTuple b n f i := by
  have hi := i.isLt
  have hr := rev_field_val i
  unfold sliceTuple
  by_cases h : i.val<b
  · have h' : ¬(Fin.rev i).val<b := by omega
    rw [dif_neg h', dif_pos h]
    exact congrArg f (Fin.ext (show 2*b-1-(Fin.rev i).val = i.val by omega))
  · have h' : (Fin.rev i).val<b := by omega
    rw [dif_pos h', dif_neg h]
    exact congrArg f (Fin.ext hr)

/-- Every equal-length mirrored slice belongs to the separation language. -/
theorem sliceWord_mem_langPal (b n : ℕ) (hb : 1 ≤ b) (f : Fin b → Fin n → Bool) :
    fieldsWord b n (sliceTuple b n f) ∈ langPal b :=
  (fieldsWord_mem_langPal b n hb (sliceTuple b n f)).mpr
    (fun i => (sliceTuple_mirror b n f i).symm)

/-- The b free fields determine distinct slice words injectively. -/
theorem sliceWord_injective (b n : ℕ) (hb : 1 ≤ b) :
    Function.Injective (fun f : Fin b → Fin n → Bool => fieldsWord b n (sliceTuple b n f)) := by
  intro f g h
  have H := fieldsWord_injective b n h
  funext a
  have hlt : b<2*b := by omega
  let i : Fin (2*b) := ⟨a.val,a.isLt.trans hlt⟩
  have hi : i.val<b := a.isLt
  have E := congrFun H i
  unfold sliceTuple at E
  rw [dif_pos hi, dif_pos hi] at E
  exact E

/-- The mixed tuple: slice tuple of f with the right copy
(field 2b-1-a) replaced by g a. -/
def mixTuple (b n : ℕ) (f g : Fin b → Fin n → Bool) (a : Fin b) :
    Fin (2 * b) → Fin n → Bool :=
  fun i => if i.val = 2 * b - 1 - a.val then g a else sliceTuple b n f i

/-- The mixed word is outside L_b as soon as f and g differ at a. -/
theorem mixWord_not_mem_langPal (b n : ℕ) (hb : 1 ≤ b) (f g : Fin b → Fin n → Bool)
    (a : Fin b) (h : f a ≠ g a) : fieldsWord b n (mixTuple b n f g a) ∉ langPal b := by
  intro hm
  have hlt : b<2*b := by omega
  let i : Fin (2*b) := ⟨a.val,a.isLt.trans hlt⟩
  have hi : i.val<b := a.isLt
  have hva : i.val=a.val := rfl
  have hr : (Fin.rev i).val=2*b-1-a.val := (rev_field_val i).trans
    (congrArg (fun k : ℕ => 2*b-1-k) hva)
  have hneq : i.val≠2*b-1-a.val := by omega
  have hleft : mixTuple b n f g a i=f a := by
    simp only [mixTuple, if_neg hneq, sliceTuple, dif_pos hi]
    exact congrArg f (Fin.ext rfl)
  have hright : mixTuple b n f g a (Fin.rev i)=g a := by
    unfold mixTuple
    rw [if_pos hr]
  have H := (fieldsWord_mem_langPal b n hb (mixTuple b n f g a)).mp hm i
  exact h (hleft.symm.trans (H.trans hright))

/-- Away from the field 2b-1-a the mixed tuple is the slice tuple of f. -/
theorem mixTuple_eq_left (b n : ℕ) (f g : Fin b → Fin n → Bool) (a : Fin b)
    (i : Fin (2 * b)) (hi : i.val ≠ 2 * b - 1 - a.val) :
    mixTuple b n f g a i = sliceTuple b n f i := by
  unfold mixTuple
  rw [if_neg hi]

/-- Away from field a the mixed tuple agrees with the slice tuple of g
when the free tuples agree off a. -/
theorem mixTuple_eq_right (b n : ℕ) (f g : Fin b → Fin n → Bool) (a : Fin b)
    (hfg : ∀ j, j ≠ a → f j = g j) (i : Fin (2 * b)) (hi : i.val ≠ a.val) :
    mixTuple b n f g a i = sliceTuple b n g i := by
  have hib := i.isLt
  have hab := a.isLt
  by_cases hm : i.val=2*b-1-a.val
  · have hnot : ¬ i.val<b := by omega
    unfold mixTuple sliceTuple
    rw [if_pos hm, dif_neg hnot]
    exact congrArg g (Fin.ext (show a.val = 2*b-1-i.val by omega))
  · rw [mixTuple_eq_left b n f g a i hm]
    unfold sliceTuple
    by_cases hl : i.val<b
    · simp only [dif_pos hl]
      exact hfg _ (fun E => hi (congrArg Fin.val E))
    · simp only [dif_neg hl]
      apply hfg
      intro E
      have H := congrArg Fin.val E
      change 2*b-1-i.val=a.val at H
      exact hm (by omega)

end Agafonov.YaoRivest

#print axioms Agafonov.YaoRivest.fieldsWord_length
#print axioms Agafonov.YaoRivest.fieldsWord_get_bit
#print axioms Agafonov.YaoRivest.fieldsWord_get_sep
#print axioms Agafonov.YaoRivest.fieldsWord_get_none
#print axioms Agafonov.YaoRivest.fieldsWord_get_congr
#print axioms Agafonov.YaoRivest.fieldsWord_injective
#print axioms Agafonov.YaoRivest.fieldsWord_splitOn
#print axioms Agafonov.YaoRivest.fieldsWord_mem_langPal
#print axioms Agafonov.YaoRivest.sliceTuple_mirror
#print axioms Agafonov.YaoRivest.sliceWord_mem_langPal
#print axioms Agafonov.YaoRivest.sliceWord_injective
#print axioms Agafonov.YaoRivest.mixWord_not_mem_langPal
#print axioms Agafonov.YaoRivest.mixTuple_eq_left
#print axioms Agafonov.YaoRivest.mixTuple_eq_right
