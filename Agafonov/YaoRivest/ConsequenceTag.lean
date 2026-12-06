module
public import Agafonov.YaoRivest.ConsequenceLower
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Tagged-language lower bound

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 4 (necessity). Use a subfamily of legal tagged tapes with
distinct equal-length tags for the reflected pairs. The values alone
vary. The common physical field width makes the uncovered-pair
splice applicable without any claim about arbitrary tag lengths.
-/

namespace Agafonov.MultiheadLanguage

open Agafonov.YaoRivest

private def tagJoin (m : ℕ) (v : Fin m → List yrSigmaFour) : List yrSigmaFour :=
  [yrFieldSep].intercalate (List.ofFn v)

private theorem tag_join_one (v : Fin 1 → List yrSigmaFour) :
    tagJoin 1 v = v 0 := by
  unfold tagJoin
  rw [List.ofFn_succ,List.ofFn_zero,List.intercalate_singleton]

private theorem tag_join_cons {m : ℕ} (hm : 0 < m)
    (v : Fin (m+1) → List yrSigmaFour) :
    tagJoin (m+1) v = v 0 ++ yrFieldSep :: tagJoin m (fun i => v i.succ) := by
  have hne : List.ofFn (fun i : Fin m => v i.succ) ≠ [] :=
    fun H => (Nat.ne_of_gt hm) (List.ofFn_eq_nil_iff.mp H)
  unfold tagJoin
  rw [List.ofFn_succ,List.intercalate_cons_of_ne_nil hne,List.append_assoc]
  rfl

private theorem tag_join_length (m L : ℕ) :
    ∀ (v : Fin m → List yrSigmaFour), (∀ i,(v i).length = L) →
      0 < m → (tagJoin m v).length+1 = m*(L+1) := by
  induction m with
  | zero => intro _v _hv hm; omega
  | succ m ih =>
      intro v hv _hm
      by_cases h : m = 0
      · subst m
        show (tagJoin 1 v).length+1 = 1*(L+1)
        rw [tag_join_one,hv 0,Nat.one_mul]
      · have hp : 0 < m := Nat.pos_of_ne_zero h
        have H := ih (fun i => v i.succ) (fun i => hv i.succ) hp
        rw [tag_join_cons hp v,List.length_append,List.length_cons,
          hv 0,Nat.succ_mul]
        omega

private theorem tag_join_head_get {m L : ℕ} (v : Fin (m+1) → List yrSigmaFour)
    (hv : ∀ i,(v i).length = L) (j : Fin L) :
    (tagJoin (m+1) v)[j.val]? = (v 0)[j.val]? := by
  by_cases hm : m = 0
  · subst m
    rw [tag_join_one]
  · rw [tag_join_cons (Nat.pos_of_ne_zero hm) v,
      List.getElem?_append_left (by rw [hv 0]; exact j.isLt)]

private theorem tag_join_tail_get {m L : ℕ} (hm : 0 < m)
    (v : Fin (m+1) → List yrSigmaFour) (hv : ∀ i,(v i).length = L) (p : ℕ) :
    (tagJoin (m+1) v)[L+1+p]? = (tagJoin m (fun i => v i.succ))[p]? := by
  rw [tag_join_cons hm v,List.getElem?_append_right
    (by rw [hv 0]; omega),hv 0,show L+1+p-L=p+1 by omega]
  exact List.getElem?_cons_succ

private theorem tag_join_head_sep {m L : ℕ} (hm : 0 < m)
    (v : Fin (m+1) → List yrSigmaFour) (hv : ∀ i,(v i).length = L) :
    (tagJoin (m+1) v)[L]? = some yrFieldSep := by
  rw [tag_join_cons hm v,List.getElem?_append_right (by rw [hv 0]),hv 0,Nat.sub_self]
  exact List.getElem?_cons_zero

private theorem tag_succ_address {m : ℕ} (i : Fin m) (L j : ℕ) :
    i.succ.val*(L+1)+j = L+1+(i.val*(L+1)+j) := by
  rw [Fin.val_succ,Nat.succ_mul]
  omega

private theorem tag_join_get (m L : ℕ) :
    ∀ (v : Fin m → List yrSigmaFour), (∀ i,(v i).length = L) →
      ∀ (i : Fin m) (j : Fin L),
      (tagJoin m v)[i.val*(L+1)+j.val]? = (v i)[j.val]? := by
  induction m with
  | zero => intro _v _hv i _j; exact Fin.elim0 i
  | succ m ih =>
      intro v hv i j
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
        exact tag_join_head_get v hv j
      · have hp : 0 < m := Nat.zero_lt_of_lt k.isLt
        rw [tag_succ_address k L j.val,tag_join_tail_get hp v hv]
        exact ih (fun l => v l.succ) (fun l => hv l.succ) k j

private theorem tag_join_sep (m L : ℕ) :
    ∀ (v : Fin m → List yrSigmaFour), (∀ i,(v i).length = L) →
      ∀ i : Fin m, i.val+1 < m →
        (tagJoin m v)[i.val*(L+1)+L]? = some yrFieldSep := by
  induction m with
  | zero => intro _v _hv i; exact Fin.elim0 i
  | succ m ih =>
      intro v hv i
      refine Fin.cases ?_ (fun k => ?_) i
      · intro h
        have H : (0 : ℕ)+1 < m+1 := h
        have hp : 0 < m := by omega
        simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
        exact tag_join_head_sep hp v hv
      · intro h
        have hk : k.val+1 < m := by
          have H : k.val+1+1 < m+1 := h
          omega
        have hp : 0 < m := Nat.zero_lt_of_lt k.isLt
        rw [tag_succ_address k L L,tag_join_tail_get hp v hv]
        exact ih (fun l => v l.succ) (fun l => hv l.succ) k hk

/-- Theorem 4: with equal-length decorated fields, an entire interval
depends only on its own field, including its separator or endmarker. -/
private theorem tag_join_congr (m L : ℕ) (hm : 0 < m)
    (v v' : Fin m → List yrSigmaFour)
    (hv : ∀ i,(v i).length = L) (hv' : ∀ i,(v' i).length = L) (p : ℕ)
    (h : ∀ i : Fin m, p/(L+1) = i.val → v i = v' i) :
    (tagJoin m v)[p]? = (tagJoin m v')[p]? := by
  by_cases hp : m*(L+1) ≤ p+1
  · have ha := tag_join_length m L v hv hm
    have ha' := tag_join_length m L v' hv' hm
    have he : (tagJoin m v)[p]? = none := List.getElem?_eq_none (by omega)
    have he' : (tagJoin m v')[p]? = none := List.getElem?_eq_none (by omega)
    exact he.trans he'.symm
  · have hi : p/(L+1) < m :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < L+1)).mpr (by omega)
    let i : Fin m := ⟨p/(L+1),hi⟩
    have hdecomp : i.val*(L+1)+p%(L+1) = p := Nat.div_add_mod' p (L+1)
    have hr : p%(L+1) < L+1 := Nat.mod_lt _ (Nat.succ_pos L)
    by_cases hbit : p%(L+1) < L
    · let j : Fin L := ⟨p%(L+1),hbit⟩
      have he : p = i.val*(L+1)+j.val := hdecomp.symm
      have hvv : v i = v' i := h i rfl
      rw [he,tag_join_get m L v hv i j,tag_join_get m L v' hv' i j,hvv]
    · have hrem : p%(L+1) = L := by omega
      rw [hrem] at hdecomp
      have hcell : (i.val+1)*(L+1) = p+1 := by
        rw [Nat.succ_mul]
        omega
      have hnext : i.val+1 < m := by
        apply lt_of_not_ge
        intro H
        have H' := Nat.mul_le_mul_right (L+1) H
        rw [hcell] at H'
        omega
      rw [← hdecomp,tag_join_sep m L v hv i hnext,tag_join_sep m L v' hv' i hnext]

private def tagPair (b : ℕ) (i : Fin (2*b)) : Fin b :=
  if h : i.val < b then ⟨i.val,h⟩
  else ⟨2*b-1-i.val,by have H := i.isLt; omega⟩

private def tagCode {b : ℕ} (a : Fin b) : List (Fin 2) :=
  List.ofFn (fun j : Fin b => if j = a then 1 else 0)

private theorem tag_code_injective {b : ℕ} : Function.Injective (tagCode (b := b)) := by
  intro a a' h
  unfold tagCode at h
  have he := congrFun (List.ofFn_injective h) a
  by_contra hn
  rw [ite_eq_left (rfl : a = a),ite_eq_right hn] at he
  exact (by decide : (1 : Fin 2) ≠ 0) he

private def tagBits {n : ℕ} (f : Fin n → Bool) : List (Fin 2) :=
  List.ofFn (fun j => if f j then 1 else 0)

private theorem tag_bits_injective {n : ℕ} : Function.Injective (tagBits (n := n)) := by
  intro f g h
  unfold tagBits at h
  have hb : Function.Injective (fun v : Bool => if v then (1 : Fin 2) else 0) := by
    intro a b
    cases a <;> cases b <;> decide
  funext j
  exact hb (congrFun (List.ofFn_injective h) j)

private def tagFieldTuple (b n : ℕ) (v : Fin (2*b) → Fin n → Bool)
    (i : Fin (2*b)) : List yrSigmaFour :=
  yrTaggedField (tagCode (tagPair b i)) (tagBits (v i))

private theorem tag_field_length (b n : ℕ) (v : Fin (2*b) → Fin n → Bool)
    (i : Fin (2*b)) : (tagFieldTuple b n v i).length = b+n+1 := by
  have ht : (tagCode (tagPair b i)).length = b := List.length_ofFn
  have hu : (tagBits (v i)).length = n := List.length_ofFn
  unfold tagFieldTuple yrTaggedField
  rw [List.intercalate_cons_cons,List.intercalate_singleton]
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,ht,hu]
  omega

private def taggedTape (b n : ℕ) (v : Fin (2*b) → Fin n → Bool) : List yrSigmaFour :=
  yrTaggedWord b (fun i => tagCode (tagPair b i)) (fun i => tagBits (v i))

private theorem tagged_tape_length (b n : ℕ) (hb : 1 ≤ b)
    (v : Fin (2*b) → Fin n → Bool) :
    (taggedTape b n v).length+1 = 2*b*(b+n+2) := by
  change (tagJoin (2*b) (tagFieldTuple b n v)).length+1 = _
  exact tag_join_length (2*b) (b+n+1) (tagFieldTuple b n v)
    (tag_field_length b n v) (by omega)

private theorem tagged_tape_get_congr (b n : ℕ) (hb : 1 ≤ b)
    (v v' : Fin (2*b) → Fin n → Bool) (p : ℕ)
    (hv : ∀ i : Fin (2*b), p/(b+n+2) = i.val → v i = v' i) :
    (taggedTape b n v)[p]? = (taggedTape b n v')[p]? := by
  change (tagJoin (2*b) (tagFieldTuple b n v))[p]? =
    (tagJoin (2*b) (tagFieldTuple b n v'))[p]?
  apply tag_join_congr (2*b) (b+n+1) (by omega) _ _
    (tag_field_length b n v) (tag_field_length b n v') p
  intro i hi
  unfold tagFieldTuple
  rw [hv i hi]

private theorem tag_slice_value (b n : ℕ) (f : Fin b → Fin n → Bool)
    (i : Fin (2*b)) : sliceTuple b n f i = f (tagPair b i) := by
  by_cases hi : i.val < b
  · simp only [sliceTuple,tagPair,dite_eq_left hi]
  · simp only [sliceTuple,tagPair,dite_eq_right hi]

/-- Theorem 4: the reflected tagged slice is in the full complement,
because equal tags force equal values. The grammar determines b. -/
private theorem tagged_slice_not_mem (b n : ℕ) (hb : 1 ≤ b)
    (f : Fin b → Fin n → Bool) :
    taggedTape b n (sliceTuple b n f) ∉ yrLangTag := by
  rintro ⟨c,hc,t,u,he,i,j,ht,hu⟩
  have hcount := yr_tagged_word_field_count c hc t u
  have hcount' := yr_tagged_word_field_count b hb
    (fun i => tagCode (tagPair b i)) (fun i => tagBits (sliceTuple b n f i))
  change yrTaggedWord b (fun i => tagCode (tagPair b i))
    (fun i => tagBits (sliceTuple b n f i)) = yrTaggedWord c t u at he
  rw [← he] at hcount
  have hcb : c = b := by omega
  subst c
  obtain ⟨htag,hval⟩ := yr_tagged_word_unique b hb
    (fun i => tagCode (tagPair b i)) (fun i => tagBits (sliceTuple b n f i)) t u he
  have hti : tagCode (tagPair b i) = t i := congrFun htag i
  have htj : tagCode (tagPair b j) = t j := congrFun htag j
  have hp : tagPair b i = tagPair b j :=
    tag_code_injective (hti.trans (ht.trans htj.symm))
  apply hu
  calc
    u i = tagBits (sliceTuple b n f i) := (congrFun hval i).symm
    _ = tagBits (sliceTuple b n f j) := by
      rw [tag_slice_value b n f i,tag_slice_value b n f j,hp]
    _ = u j := congrFun hval j

/-- Theorem 4: replacing only the reflected partner of a free field
creates a pair of equal tags with different values. -/
private theorem tagged_mix_mem (b n : ℕ) (hb : 1 ≤ b)
    (f g : Fin b → Fin n → Bool) (a : Fin b) (hne : f a ≠ g a) :
    taggedTape b n (mixTuple b n f g a) ∈ yrLangTag := by
  have ha := a.isLt
  let i : Fin (2*b) := ⟨a.val,by omega⟩
  let j : Fin (2*b) := ⟨2*b-1-a.val,by omega⟩
  have hi : i.val < b := ha
  have hj : ¬ j.val < b := by change ¬ 2*b-1-a.val < b; omega
  have hip : tagPair b i = a := by
    unfold tagPair
    rw [dite_eq_left hi]
  have hjp : tagPair b j = a := by
    unfold tagPair
    rw [dite_eq_right hj]
    apply Fin.ext
    change 2*b-1-(2*b-1-a.val) = a.val
    omega
  have hnepos : i.val ≠ 2*b-1-a.val := by
    change a.val ≠ 2*b-1-a.val
    omega
  have hl : mixTuple b n f g a i = f a := by
    rw [mixTuple_eq_left b n f g a i hnepos,tag_slice_value b n f i,hip]
  have hr : mixTuple b n f g a j = g a := by
    unfold mixTuple
    rw [ite_eq_left (show j.val = 2*b-1-a.val from rfl)]
  refine ⟨b,hb,(fun r => tagCode (tagPair b r)),
    (fun r => tagBits (mixTuple b n f g a r)),rfl,i,j,
    congrArg tagCode (hip.trans hjp.symm),?_⟩
  intro H
  exact hne (hl.symm.trans ((tag_bits_injective H).trans hr))

private theorem tag_cells_le (b n : ℕ) :
    2*b*(b+n+2) ≤ 2*(b*(b+2))*(n+1) := by
  have hmul := Nat.mul_le_mul_right n (show 1 ≤ b+2 by omega)
  rw [Nat.one_mul] at hmul
  have hbase : b+n+2 ≤ (b+2)*(n+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  calc
    _ ≤ 2*b*((b+2)*(n+1)) := Nat.mul_le_mul_left _ hbase
    _ = _ := by ring

private theorem tag_splice_length_eq (b n : ℕ) (hb : 1 ≤ b)
    (v v' : Fin (2 * b) → Fin n → Bool) :
    (taggedTape b n v).length = (taggedTape b n v').length := by
  have h := tagged_tape_length b n hb v
  have h' := tagged_tape_length b n hb v'
  omega

/-- An uncovered reflected pair permits agreement on entire occupied
intervals with one of the original tapes, including separator and
endmarker cells. -/
private theorem tag_agreement_of_uncovered {k q b n : ℕ}
    (f g : Fin b → Fin n → Bool) (a : Fin b)
    (hrest : ∀ j, j ≠ a → f j = g j) (c : Config k q)
    (hmiss : ¬ ∃ s t : Fin k, s ≠ t ∧
      typeVec (fun p => p / (b + n + 2)) c s = a.val ∧
      typeVec (fun p => p / (b + n + 2)) c t = 2 * b - 1 - a.val) :
    (∀ p, (∃ i : Fin k, p / (b + n + 2) = c.pos i / (b + n + 2)) →
      (taggedTape b n (mixTuple b n f g a))[p]? =
        (taggedTape b n (sliceTuple b n f))[p]?) ∨
    (∀ p, (∃ i : Fin k, p / (b + n + 2) = c.pos i / (b + n + 2)) →
      (taggedTape b n (mixTuple b n f g a))[p]? =
        (taggedTape b n (sliceTuple b n g))[p]?) := by
  classical
  have ha := a.isLt
  have htypes : a.val ≠ 2 * b - 1 - a.val := by omega
  by_cases hr : ∃ t : Fin k, c.pos t / (b + n + 2) = 2 * b - 1 - a.val
  · obtain ⟨t, ht⟩ := hr
    have hleft (s : Fin k) : c.pos s / (b + n + 2) ≠ a.val := by
      intro hs
      have hst : s ≠ t := by
        intro he
        subst t
        exact htypes (hs.symm.trans ht)
      exact hmiss ⟨s, t, hst, hs, ht⟩
    right
    rintro p ⟨s, hp⟩
    apply tagged_tape_get_congr b n (by have H := a.isLt; omega)
    intro i hi
    apply mixTuple_eq_right b n f g a hrest i
    intro he
    exact hleft s (hp.symm.trans (hi.trans he))
  · left
    rintro p ⟨s, hp⟩
    apply tagged_tape_get_congr b n (by have H := a.isLt; omega)
    intro i hi
    apply mixTuple_eq_left b n f g a i
    intro he
    exact hr ⟨s, hp.symm.trans (hi.trans he)⟩

/-- Splice contradiction. -/
private theorem tag_splice_false {k q b n : ℕ} (A : Machine yrSigmaFour k q)
    (hA : language true A = yrLangTagᶜ) (hb : 1 ≤ b)
    (f g : Fin b → Fin n → Bool) (a : Fin b)
    (hne : f a ≠ g a) (hrest : ∀ j, j ≠ a → f j = g j)
    (ρ1 ρ2 : List (Config k q)) (c1 c2 : Config k q)
    (h1 : ρ1.head? = some (initial A)) (e1 : ρ1.getLast? = some c1)
    (r1 : IsRun true A (taggedTape b n (sliceTuple b n f)) ρ1)
    (a1 : A.halt c1.state = some true)
    (h2 : ρ2.head? = some (initial A)) (e2 : ρ2.getLast? = some c2)
    (r2 : IsRun true A (taggedTape b n (sliceTuple b n g)) ρ2)
    (a2 : A.halt c2.state = some true)
    (hpat : pattern (fun p => p / (b + n + 2)) ρ1 = pattern (fun p => p / (b + n + 2)) ρ2)
    (hunc : ∀ c ∈ pattern (fun p => p / (b + n + 2)) ρ1,
      ¬ ∃ s t : Fin k, s ≠ t ∧ typeVec (fun p => p / (b + n + 2)) c s = a.val ∧
        typeVec (fun p => p / (b + n + 2)) c t = 2 * b - 1 - a.val) :
    False := by
  have hacc : Accepts true A (taggedTape b n (mixTuple b n f g a)) :=
    splice_accepts true A (fun p => p / (b + n + 2))
      (taggedTape b n (sliceTuple b n f))
      (taggedTape b n (sliceTuple b n g))
      (taggedTape b n (mixTuple b n f g a))
      (tag_splice_length_eq b n hb (sliceTuple b n f) (mixTuple b n f g a))
      (tag_splice_length_eq b n hb (sliceTuple b n g) (mixTuple b n f g a))
      ρ1 ρ2 c1 c2 h1 e1 r1 a1 h2 e2 r2 a2 hpat
      (fun c hc => tag_agreement_of_uncovered f g a hrest c (hunc c hc))
  have hmem : taggedTape b n (mixTuple b n f g a) ∈ language true A := hacc
  rw [hA] at hmem
  exact hmem (tagged_mix_mem b n hb f g a hne)


private abbrev TagPayload (b n : ℕ) := Fin b → Fin n → Bool

private def tagLowerWord (b n : ℕ) (f : TagPayload b n) : List yrSigmaFour :=
  taggedTape b n (sliceTuple b n f)

private def tagLowerTy (b n p : ℕ) : ℕ := p / (b + n + 2)

private theorem tag_lower_ty_mono (b n : ℕ) : Monotone (tagLowerTy b n) := by
  intro p p' h
  exact Nat.div_le_div_right h

private theorem tag_lower_ty_zero (b n : ℕ) : tagLowerTy b n 0 = 0 := by
  simp [tagLowerTy]

/-- The fixed-layout tape includes its endmarker in the last interval. -/
private theorem tag_lower_word_length (b n : ℕ) (hb : 1 ≤ b) (f : TagPayload b n) :
    (tagLowerWord b n f).length + 1 = 2 * b * (b + n + 2) :=
  tagged_tape_length b n hb (sliceTuple b n f)

/-- Every configuration of a run starting at the initial configuration
is inside the tape including its endmarker. This uses the destination
bound of Step for each configuration other than the initial one. -/
private theorem tag_lower_run_bound {k q : ℕ} (A : Machine yrSigmaFour k q)
    (w : List yrSigmaFour) (ρ : List (Config k q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A w ρ) : ∀ c ∈ ρ, ∀ h, c.pos h ≤ w.length := by
  intro c hc h
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
  subst c
  cases j with
  | zero =>
    have hh : ρ[0]? = some (initial A) :=
      List.head?_eq_getElem?.symm.trans h0
    have hi : ρ[0] = initial A :=
      Option.some.inj ((getElem?_pos ρ 0 hj).symm.trans hh)
    rw [hi]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨_, _, _, _, _, hb⟩ := hr j hj
    exact hb h

private theorem tag_lower_type_bound {k q b n : ℕ} (A : Machine yrSigmaFour k q)
    (hb : 1 ≤ b) (f : TagPayload b n)
    (ρ : List (Config k q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A (tagLowerWord b n f) ρ) :
    ∀ c ∈ ρ, ∀ h, tagLowerTy b n (c.pos h) < 2 * b := by
  intro c hc h
  have hp := tag_lower_run_bound A (tagLowerWord b n f) ρ h0 hr c hc h
  have hl := tag_lower_word_length b n hb f
  change c.pos h / (b + n + 2) < 2 * b
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b + n + 2)).mpr
  omega

private theorem tag_lower_pattern_length {k q b n : ℕ} (A : Machine yrSigmaFour k q)
    (hb : 1 ≤ b) (f : TagPayload b n)
    (ρ : List (Config k q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A (tagLowerWord b n f) ρ) :
    (pattern (tagLowerTy b n) ρ).length ≤ 1 + k * (2 * b - 1) :=
  pattern_length_le true A (tagLowerWord b n f) (tagLowerTy b n) (tag_lower_ty_mono b n)
    (2 * b) (tag_lower_ty_zero b n) ρ hr h0 (tag_lower_type_bound A hb f ρ h0 hr)

/-- A chosen accepting computation, including the endpoints needed by
the splice theorem. -/
private structure TagRun {k q : ℕ} (A : Machine yrSigmaFour k q) (w : List yrSigmaFour) where
  trace : List (Config k q)
  terminal : Config k q
  first : trace.head? = some (initial A)
  last : trace.getLast? = some terminal
  valid : IsRun true A w trace
  accepting : A.halt terminal.state = some true

private theorem tag_lower_run_exists {k q b n : ℕ} (A : Machine yrSigmaFour k q)
    (hA : language true A = yrLangTagᶜ) (hb : 1 ≤ b) (f : TagPayload b n) :
    Nonempty (TagRun A (tagLowerWord b n f)) := by
  have hmem : tagLowerWord b n f ∈ language true A := by
    rw [hA]
    exact tagged_slice_not_mem b n hb f
  have ha : Accepts true A (tagLowerWord b n f) := hmem
  obtain ⟨ρ, c, h0, he, hr, hc⟩ :=
    (accepts_iff_exists_run true A (tagLowerWord b n f)).mp ha
  exact ⟨⟨ρ, c, h0, he, hr, hc⟩⟩

/-- A finite alphabet for configuration codes. The state coordinate is
padded by one; the positional coordinate includes 0 through N. -/
private abbrev TagRunCode (k q N : ℕ) := Fin (q + 1) × (Fin k → Fin (N + 1))

private def tagLowerEncode {k q : ℕ} (N : ℕ) (c : Config k q) : TagRunCode k q N :=
  (⟨c.state.val, Nat.lt_succ_of_lt c.state.isLt⟩,
    fun i => ⟨min (c.pos i) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

/-- Decode a code by using the start state as a default for the unused
state code. Real encoded configurations never use the default branch. -/
private def tagLowerDecode {k q : ℕ} (A : Machine yrSigmaFour k q) (N : ℕ)
    (c : TagRunCode k q N) : Config k q :=
  ⟨if h : c.1.val < q then ⟨c.1.val, h⟩ else A.start,
    fun i => (c.2 i).val⟩

private theorem tag_lower_decode_encode {k q : ℕ} (A : Machine yrSigmaFour k q)
    (N : ℕ) (c : Config k q) (hc : ∀ i, c.pos i ≤ N) :
    tagLowerDecode A N (tagLowerEncode N c) = c := by
  cases c with
  | mk state pos =>
    change (∀ i, pos i ≤ N) at hc
    change Config.mk (if h : state.val < q then ⟨state.val, h⟩ else A.start)
      (fun i => min (pos i) N) = ⟨state, pos⟩
    rw [dite_eq_left state.isLt]
    have hp : (fun i => min (pos i) N) = pos :=
      funext (fun i => Nat.min_eq_left (hc i))
    rw [hp]

private theorem tag_lower_decode_list {k q : ℕ} (A : Machine yrSigmaFour k q) (N : ℕ)
    (l : List (Config k q)) (hb : ∀ c ∈ l, ∀ i, c.pos i ≤ N) :
    (l.map (tagLowerEncode N)).map (tagLowerDecode A N) = l := by
  rw [List.map_map]
  calc
    _ = l.map id := List.map_congr_left (fun c hc => tag_lower_decode_encode A N c (hb c hc))
    _ = l := by simp

/-- Equal encoded lists of bounded configurations are equal as lists
of actual configurations, not just as lists of head types. -/
private theorem tag_lower_code_list_inj {k q : ℕ} (A : Machine yrSigmaFour k q) (N : ℕ)
    (l l' : List (Config k q))
    (hl : ∀ c ∈ l, ∀ i, c.pos i ≤ N) (hl' : ∀ c ∈ l', ∀ i, c.pos i ≤ N)
    (he : l.map (tagLowerEncode N) = l'.map (tagLowerEncode N)) : l = l' :=
  (tag_lower_decode_list A N l hl).symm.trans
    ((congrArg (List.map (tagLowerDecode A N)) he).trans (tag_lower_decode_list A N l' hl'))

private theorem tag_lower_code_card (k q N : ℕ) :
    Fintype.card (TagRunCode k q N) = (q + 1) * (N + 1) ^ k := by
  change Fintype.card (Fin (q + 1) × (Fin k → Fin (N + 1))) = _
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_fin]

/-- The padded coding alphabet has two or more elements even in the
zero-head case, because the actual start state witnesses q > 0. -/
private theorem tag_lower_code_card_two {k q : ℕ} (A : Machine yrSigmaFour k q) (N : ℕ) :
    2 ≤ Fintype.card (TagRunCode k q N) := by
  rw [tag_lower_code_card]
  have hq := A.start.isLt
  have hq' : 2 ≤ q + 1 := by omega
  have hp : 0 < (N + 1) ^ k := pow_pos (by omega) _
  calc
    2 ≤ q + 1 := hq'
    _ = (q + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (q + 1) * (N + 1) ^ k := Nat.mul_le_mul_left _ (by omega)

/-- The uncovered-pair condition needed at all retained configurations. -/
private def tagLowerMisses {k q : ℕ} (b : ℕ) (ty : ℕ → ℕ)
    (l : List (Config k q)) (a : Fin b) : Prop :=
  ∀ c ∈ l, ¬ ∃ s t : Fin k, s ≠ t ∧ typeVec ty c s = a.val ∧
    typeVec ty c t = 2 * b - 1 - a.val

/-- The combinatorial missed-pair theorem applied to the finite
trajectory of actual pattern entries. -/
private theorem tag_lower_pattern_miss {k q b n : ℕ} (A : Machine yrSigmaFour k q)
    (hbad : k.choose 2 < b) (w : List yrSigmaFour)
    (ρ : List (Config k q)) (hr : IsRun true A w ρ) :
    ∃ a : Fin b, tagLowerMisses b (tagLowerTy b n) (pattern (tagLowerTy b n) ρ) a := by
  let t : Fin (pattern (tagLowerTy b n) ρ).length → Fin k → ℕ :=
    fun r => typeVec (tagLowerTy b n) ((pattern (tagLowerTy b n) ρ)[r.val]'r.isLt)
  have hm : ∀ r s, r ≤ s → ∀ i, t r i ≤ t s i := by
    intro r s hrs i
    change typeVec (tagLowerTy b n) ((pattern (tagLowerTy b n) ρ)[r.val]'r.isLt) i ≤
      typeVec (tagLowerTy b n) ((pattern (tagLowerTy b n) ρ)[s.val]'s.isLt) i
    exact pattern_typeVec_mono true A w (tagLowerTy b n) (tag_lower_ty_mono b n) ρ hr
      r.val s.val hrs s.isLt i
  obtain ⟨a, ha, hunc⟩ := exists_uncovered k b t hm hbad
  refine ⟨⟨a, ha⟩, ?_⟩
  intro c hc hcov
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
  subst c
  obtain ⟨s, u, hsu, hs, hu⟩ := hcov
  exact hunc ⟨⟨j, hj⟩, s, u, hsu, hs, hu⟩

/-- Choosing an uncovered coordinate on the image of a pattern map
extends to the whole finite pattern space. Equal codes have equal
raw patterns, so the choice is independent of the representative.
Unrealized codes may use any coordinate. -/
private theorem tag_lower_miss_choice {k q b n : ℕ} {P : Type}
    (hb : 1 ≤ b) (pat : TagPayload b n → P)
    (raw : TagPayload b n → List (Config k q))
    (hinj : ∀ f g, pat f = pat g → raw f = raw g)
    (hmiss : ∀ f, ∃ a : Fin b, tagLowerMisses b (tagLowerTy b n) (raw f) a) :
    ∃ miss : P → Fin b, ∀ f, tagLowerMisses b (tagLowerTy b n) (raw f) (miss (pat f)) := by
  classical
  have hex (p : P) : ∃ a : Fin b, ∀ f, pat f = p →
      tagLowerMisses b (tagLowerTy b n) (raw f) a := by
    by_cases hp : ∃ f, pat f = p
    · obtain ⟨f, hf⟩ := hp
      obtain ⟨a, ha⟩ := hmiss f
      refine ⟨a, fun g hg => ?_⟩
      rw [hinj g f (hg.trans hf.symm)]
      exact ha
    · exact ⟨⟨0, by omega⟩, fun f hf => (hp ⟨f, hf⟩).elim⟩
  exact ⟨fun p => Classical.choose (hex p),
    fun f => Classical.choose_spec (hex (pat f)) f rfl⟩

/-- Theorem 4, necessity: a recognizer of the tagged complement must
cover all b reflected pairs on the fixed-layout witness family. -/
private theorem tag_lower_bound_heads (k b : ℕ) (hb : 1 ≤ b) (h : yrLangTagᶜ ∈ R yrSigmaFour k true) :
    b ≤ k.choose 2 := by
  classical
  by_contra hn
  have hbad : k.choose 2 < b := by omega
  obtain ⟨q, A, hA⟩ := h
  let T := 1 + k * (2 * b - 1)
  obtain ⟨n, hncut⟩ := exists_cutoff (q + 1) k (b*(b+2)) T
  let N := 2 * (b*(b+2)) * (n + 1)
  let C := TagRunCode k q N
  have hT : 1 ≤ T := by
    change 1 ≤ 1 + k * (2 * b - 1)
    omega
  let startCode : C := tagLowerEncode N (initial A)
  let S : Set (List C) := {l | l.length ≤ T ∧ l.head? = some startCode}
  have hC : 2 ≤ Fintype.card C := tag_lower_code_card_two A N
  obtain ⟨hfinite, hcard⟩ := card_patterns_lt startCode hC T hT
  have hfin : S.Finite := hfinite
  let : Fintype S := hfin.fintype
  have hcount : Fintype.card S < Fintype.card (Fin n → Bool) := by
    calc
      Fintype.card S = Nat.card S := Nat.card_eq_fintype_card.symm
      _ = S.ncard := Nat.card_coe_set_eq S
      _ < Fintype.card C ^ T := hcard
      _ < 2 ^ n := by
        change Fintype.card (TagRunCode k q N) ^ T < 2 ^ n
        rw [tag_lower_code_card]
        exact hncut
      _ = Fintype.card (Fin n → Bool) := by
        rw [Fintype.card_pi_const, Fintype.card_bool]
  let run : ∀ f : TagPayload b n, TagRun A (tagLowerWord b n f) :=
    fun f => Classical.choice (tag_lower_run_exists A hA hb f)
  let raw : TagPayload b n → List (Config k q) :=
    fun f => pattern (tagLowerTy b n) (run f).trace
  have hrawLen (f : TagPayload b n) : (raw f).length ≤ T :=
    tag_lower_pattern_length A hb f (run f).trace (run f).first (run f).valid
  have hrawHead (f : TagPayload b n) : (raw f).head? = some (initial A) := by
    change (pattern (tagLowerTy b n) (run f).trace).head? = some (initial A)
    rw [pattern_head]
    exact (run f).first
  have hrawBound (f : TagPayload b n) : ∀ c ∈ raw f, ∀ i, c.pos i ≤ N := by
    intro c hc i
    have hm : c ∈ (run f).trace :=
      (pattern_sublist (tagLowerTy b n) (run f).trace).subset hc
    have hp := tag_lower_run_bound A (tagLowerWord b n f) (run f).trace
      (run f).first (run f).valid c hm i
    have hw := tag_lower_word_length b n hb f
    have hcell := tag_cells_le b n
    change c.pos i ≤ 2 * (b*(b+2)) * (n + 1)
    omega
  let pat : TagPayload b n → S := fun f =>
    ⟨(raw f).map (tagLowerEncode N), by
      change ((raw f).map (tagLowerEncode N)).length ≤ T ∧
        ((raw f).map (tagLowerEncode N)).head? = some startCode
      constructor
      · rw [List.length_map]
        exact hrawLen f
      · rw [List.head?_map, hrawHead f]
        rfl⟩
  have hrawEq (f g : TagPayload b n) (he : pat f = pat g) : raw f = raw g := by
    apply tag_lower_code_list_inj A N (raw f) (raw g) (hrawBound f) (hrawBound g)
    exact congrArg Subtype.val he
  have hrawMiss (f : TagPayload b n) :
      ∃ a : Fin b, tagLowerMisses b (tagLowerTy b n) (raw f) a :=
    tag_lower_pattern_miss (n := n) A hbad (tagLowerWord b n f) (run f).trace (run f).valid
  obtain ⟨miss, hmiss⟩ := tag_lower_miss_choice hb pat raw hrawEq hrawMiss
  obtain ⟨f, g, he, hne, hrest⟩ :=
    exists_same_pattern_differ_at_miss b pat miss hcount
  let a := miss (pat f)
  have hpat : raw f = raw g := hrawEq f g he
  have hunc : tagLowerMisses b (tagLowerTy b n) (raw f) a := hmiss f
  exact tag_splice_false A hA hb f g a hne hrest
    (run f).trace (run g).trace (run f).terminal (run g).terminal
    (run f).first (run f).last (run f).valid (run f).accepting
    (run g).first (run g).last (run g).valid (run g).accepting hpat hunc


/-- Yao and Rivest, Theorem 4, lower half: a deterministic recognizer
of the tagged mismatch language would, by C1 complement closure,
recognize the complement containing every consistent tagged slice. -/
theorem yrTheorem4_lower (hc : c1ComplementStatement) :
    ∀ k, 1 ≤ k → yrLangTag ∉ RD yrSigmaFour k true := by
  intro k hk h
  have hcomp := hc yrSigmaFour inferInstance k hk true yrLangTag h
  have hbound := tag_lower_bound_heads k (yrThreshold k)
    (yr_threshold_pos k) (yr_rd_subset_r yrSigmaFour k true hcomp)
  change k.choose 2 + 1 ≤ k.choose 2 at hbound
  omega

end Agafonov.MultiheadLanguage
