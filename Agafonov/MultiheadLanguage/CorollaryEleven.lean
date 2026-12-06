module
public import Agafonov.MultiheadLanguage.SparsePolynomialLower
public import Agafonov.MultiheadLanguage.Corollary11Statement
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
@[expose] public section

/-!
# Corollary 11: polynomially padded nested equality

Duris, Kralovic and Pardubska, JCSS 114 (2020), Corollary 11,
pp. 131–133. Each variable interval includes the padding immediately
preceding its binary block. This does not affect local injectivity:
the padding is constant for the chosen length. The only cells outside
these intervals are the trailing padding and the endmarker.
-/

namespace Agafonov.MultiheadLanguage

private def corChunk (d : ℕ → ℕ → ℕ) (n j : ℕ) (w : Fin n → Bool) :
    List Sigma3 :=
  List.replicate (d n j) sep ++ List.ofFn (fun p => bitLetter (w p))

private theorem cor_chunk_length (d : ℕ → ℕ → ℕ) (n j : ℕ) (w : Fin n → Bool) :
    (corChunk d n j w).length = d n j+n := by
  simp [corChunk]

private def corBlocks (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) : List (List Sigma3) :=
  List.ofFn (fun i => corChunk d n i.val (ws i))

private def corWidths (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (2*m) => d n i.val+n)

private def corStart (m : ℕ) (d : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  ((corWidths m d n).take j).sum

private def corLen (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  corStart m d n (2*m)+d n (2*m)

private theorem cor_word_eq (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) :
    paddedWord m d n ws = (corBlocks m d n ws).flatten ++ List.replicate (d n (2*m)) sep := by
  change ((List.finRange (2*m)).map (fun i => corChunk d n i.val (ws i))).flatten ++
      List.replicate (d n (2*m)) sep = _
  rw [corBlocks,List.ofFn_eq_map]

private theorem cor_widths_eq (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) :
    (corBlocks m d n ws).map List.length = corWidths m d n := by
  unfold corBlocks corWidths
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact cor_chunk_length d n i.val (ws i)

private theorem cor_start_succ (m : ℕ) (d : ℕ → ℕ → ℕ) (n j : ℕ)
    (hj : j < 2*m) :
    corStart m d n (j+1) = corStart m d n j+(d n j+n) := by
  have hi : j < (corWidths m d n).length := by
    simpa only [corWidths,List.length_ofFn] using hj
  unfold corStart
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton]
  have he : (corWidths m d n)[j] = d n j+n := by
    simp only [corWidths,List.getElem_ofFn]
  rw [he]

private theorem cor_start_mono (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ) :
    Monotone (corStart m d n) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold corStart
  rw [List.take_add_one,List.sum_append]
  exact Nat.le_add_right _ _

private theorem cor_prefix_length (m : ℕ) (d : ℕ → ℕ → ℕ) (n j : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) :
    ((corBlocks m d n ws).take j).flatten.length = corStart m d n j := by
  unfold corStart
  rw [List.length_flatten,List.map_take,cor_widths_eq]

private theorem cor_blocks_length (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) :
    (corBlocks m d n ws).flatten.length = corStart m d n (2*m) := by
  have h := cor_prefix_length m d n (2*m) ws
  have hlen : (corBlocks m d n ws).length ≤ 2*m := by
    simp [corBlocks]
  rw [List.take_of_length_le hlen] at h
  exact h

private theorem cor_word_length (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) :
    (paddedWord m d n ws).length = corLen m d n := by
  unfold corLen
  rw [cor_word_eq,List.length_append,cor_blocks_length,List.length_replicate]

/-- The cell at any address within a particular chunk depends only
on that chunk's binary payload, at the common local offset. -/
private theorem cor_word_cell (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) (i : Fin (2*m)) (p : ℕ)
    (hp : corStart m d n i.val ≤ p)
    (hq : p < corStart m d n (i.val+1)) :
    (paddedWord m d n ws)[p]? =
      (corChunk d n i.val (ws i))[p-corStart m d n i.val]? := by
  let B := corBlocks m d n ws
  let pre := (B.take i.val).flatten
  let post := (B.drop (i.val+1)).flatten
  have hi : i.val < B.length := by
    change i.val < (List.ofFn (fun j : Fin (2*m) => corChunk d n j.val (ws j))).length
    rw [List.length_ofFn]
    exact i.isLt
  have hget : B[i.val] = corChunk d n i.val (ws i) := by
    change (List.ofFn (fun j : Fin (2*m) => corChunk d n j.val (ws j)))[i.val]'(by
      rw [List.length_ofFn]; exact i.isLt) = _
    rw [List.getElem_ofFn]
  have hsplit : B = B.take i.val ++ corChunk d n i.val (ws i)::B.drop (i.val+1) := by
    calc
      B = B.take i.val ++ B.drop i.val := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hi,hget]
  have hflatten : B.flatten = pre ++ (corChunk d n i.val (ws i) ++ post) := by
    calc
      B.flatten = (B.take i.val ++ corChunk d n i.val (ws i)::B.drop (i.val+1)).flatten :=
        congrArg List.flatten hsplit
      _ = _ := by
        change (B.take i.val ++ corChunk d n i.val (ws i)::B.drop (i.val+1)).flatten =
          (B.take i.val).flatten ++ (corChunk d n i.val (ws i) ++ (B.drop (i.val+1)).flatten)
        rw [List.flatten_append,List.flatten_cons]
  have he : paddedWord m d n ws =
      pre ++ (corChunk d n i.val (ws i) ++ (post ++ List.replicate (d n (2*m)) sep)) := by
    rw [cor_word_eq]
    change B.flatten ++ List.replicate (d n (2*m)) sep = _
    rw [hflatten]
    simp only [List.append_assoc]
  have hpre : pre.length = corStart m d n i.val := cor_prefix_length m d n i.val ws
  have hp' : pre.length ≤ p := by
    rw [hpre]
    exact hp
  have hq' : p-pre.length < (corChunk d n i.val (ws i)).length := by
    rw [hpre,cor_chunk_length]
    have hs := cor_start_succ m d n i.val i.isLt
    omega
  rw [he,List.getElem?_append_right hp',List.getElem?_append_left hq',hpre]

private theorem cor_trailer_cell (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) (p : ℕ)
    (hp : corStart m d n (2*m) ≤ p) :
    (paddedWord m d n ws)[p]? =
      (List.replicate (d n (2*m)) sep)[p-corStart m d n (2*m)]? := by
  have hlen := cor_blocks_length m d n ws
  have hp' : (corBlocks m d n ws).flatten.length ≤ p := by
    rw [hlen]
    exact hp
  rw [cor_word_eq,List.getElem?_append_right hp',hlen]

private theorem cor_cover_aux (m : ℕ) (d : ℕ → ℕ → ℕ) (n p k : ℕ)
    (hk : k ≤ 2*m) (hp : p < corStart m d n k) :
    ∃ i : Fin (2*m), corStart m d n i.val ≤ p ∧
      p < corStart m d n (i.val+1) := by
  induction k with
  | zero => simp [corStart] at hp
  | succ k ih =>
      by_cases h : p < corStart m d n k
      · exact ih (by omega) h
      · exact ⟨⟨k,by omega⟩,Nat.le_of_not_gt h,hp⟩

private theorem cor_bit_inj : Function.Injective bitLetter := by
  intro a b he
  have hne : bitLetter false ≠ bitLetter true := by decide
  cases a with
  | false =>
      cases b with
      | false => rfl
      | true => exact (hne he).elim
  | true =>
      cases b with
      | false => exact (hne he.symm).elim
      | true => rfl

private theorem cor_word_bit (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws : Fin (2*m) → Fin n → Bool) (i : Fin (2*m)) (j : Fin n) :
    (paddedWord m d n ws)[corStart m d n i.val+d n i.val+j.val]? =
      some (bitLetter (ws i j)) := by
  let p := corStart m d n i.val+d n i.val+j.val
  have hp : corStart m d n i.val ≤ p := by
    change corStart m d n i.val ≤ corStart m d n i.val+d n i.val+j.val
    omega
  have hq : p < corStart m d n (i.val+1) := by
    rw [cor_start_succ m d n i.val i.isLt]
    change corStart m d n i.val+d n i.val+j.val < _
    have hj := j.isLt
    omega
  change (paddedWord m d n ws)[p]? = _
  rw [cor_word_cell m d n ws i p hp hq]
  have hoff : p-corStart m d n i.val = d n i.val+j.val := by
    change corStart m d n i.val+d n i.val+j.val-corStart m d n i.val = _
    omega
  have hrep : (List.replicate (d n i.val) sep).length ≤ d n i.val+j.val := by
    rw [List.length_replicate]
    exact Nat.le_add_right _ _
  rw [hoff,corChunk,List.getElem?_append_right hrep,List.length_replicate,
    Nat.add_sub_cancel_left,List.getElem?_ofFn,dite_eq_left j.isLt]

private def corLeft {m : ℕ} (i : Fin m) : Fin (2*m) :=
  ⟨i.val,by have hi := i.isLt; omega⟩

private def corRight {m : ℕ} (i : Fin m) : Fin (2*m) :=
  (corLeft i).rev

private theorem cor_left_val {m : ℕ} (i : Fin m) : (corLeft i).val = i.val := rfl

private theorem cor_right_val {m : ℕ} (i : Fin m) :
    (corRight i).val = 2*m-(i.val+1) := rfl

private theorem cor_right_ge {m : ℕ} (i : Fin m) : m ≤ (corRight i).val := by
  rw [cor_right_val]
  have hi := i.isLt
  omega

private theorem cor_index_cases {m : ℕ} (j : Fin (2*m)) :
    ∃ i : Fin m, j = corLeft i ∨ j = corRight i := by
  by_cases h : j.val < m
  · exact ⟨⟨j.val,h⟩,Or.inl (Fin.ext rfl)⟩
  · have hr : j.rev.val < m := by
      rw [Fin.val_rev]
      have hj := j.isLt
      omega
    let i : Fin m := ⟨j.rev.val,hr⟩
    have hi : corLeft i = j.rev := Fin.ext rfl
    refine ⟨i,Or.inr ?_⟩
    rw [corRight,hi,Fin.rev_rev]

private def corPayload {m n : ℕ} (zx zy : Fin m → Fin n → Bool)
    (j : Fin (2*m)) : Fin n → Bool :=
  if hj : j.val < m then zx ⟨j.val,hj⟩
  else zy ⟨j.rev.val,by
    rw [Fin.val_rev]
    have h := j.isLt
    omega⟩

private theorem cor_payload_left {m n : ℕ} (zx zy : Fin m → Fin n → Bool)
    (i : Fin m) : corPayload zx zy (corLeft i) = zx i := by
  unfold corPayload
  rw [dite_eq_left (show (corLeft i).val < m from i.isLt)]
  rfl

private theorem cor_payload_right {m n : ℕ} (zx zy : Fin m → Fin n → Bool)
    (i : Fin m) : corPayload zx zy (corRight i) = zy i := by
  unfold corPayload
  rw [dite_eq_right (Nat.not_lt_of_ge (cor_right_ge i))]
  apply congrArg zy
  apply Fin.ext
  change (corLeft i).rev.rev.val = i.val
  rw [Fin.rev_rev]
  rfl

private theorem cor_matched {m n : ℕ} (z : Fin m → Fin n → Bool) :
    PaddedMatched m (corPayload z z) := by
  intro j
  obtain ⟨i,he | he⟩ := cor_index_cases j
  · subst j
    change corPayload z z (corLeft i) = corPayload z z (corRight i)
    rw [cor_payload_left,cor_payload_right]
  · subst j
    rw [show (corRight i).rev = corLeft i from Fin.rev_rev _,cor_payload_right,cor_payload_left]

private theorem cor_unmatched {m n : ℕ} (zx zy : Fin m → Fin n → Bool)
    (i : Fin m) (h : zx i ≠ zy i) : ¬ PaddedMatched m (corPayload zx zy) := by
  intro hm
  have he := hm (corLeft i)
  change corPayload zx zy (corLeft i) = corPayload zx zy (corRight i) at he
  rw [cor_payload_left,cor_payload_right] at he
  exact h he

private theorem cor_order {m : ℕ} (d : ℕ → ℕ → ℕ) (n : ℕ)
    (i j : Fin (2*m)) (h : i.val < j.val) :
    corStart m d n (i.val+1) ≤ corStart m d n j.val := by
  have he : i.val+1 ≤ j.val := by omega
  exact cor_start_mono m d n he

private theorem cor_positive {m : ℕ} (d : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : 0 < n) (i : Fin (2*m)) :
    corStart m d n i.val < corStart m d n (i.val+1) := by
  rw [cor_start_succ m d n i.val i.isLt]
  omega

private theorem cor_differ_bit {n : ℕ} {u v : Fin n → Bool} (h : u ≠ v) :
    ∃ j, u j ≠ v j := by
  classical
  by_contra hn
  apply h
  funext j
  by_contra he
  exact hn ⟨j,he⟩

private theorem cor_interval_inj (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ)
    (ws vs : Fin (2*m) → Fin n → Bool) (i : Fin (2*m)) (h : ws i ≠ vs i) :
    ∃ p, corStart m d n i.val ≤ p ∧ p < corStart m d n (i.val+1) ∧
      (paddedWord m d n ws)[p]? ≠ (paddedWord m d n vs)[p]? := by
  obtain ⟨j,hj⟩ := cor_differ_bit h
  let p := corStart m d n i.val+d n i.val+j.val
  have hp : corStart m d n i.val ≤ p := by
    change corStart m d n i.val ≤ corStart m d n i.val+d n i.val+j.val
    omega
  have hq : p < corStart m d n (i.val+1) := by
    rw [cor_start_succ m d n i.val i.isLt]
    change corStart m d n i.val+d n i.val+j.val < _
    have hlt := j.isLt
    omega
  refine ⟨p,hp,hq,?_⟩
  intro he
  change (paddedWord m d n ws)[corStart m d n i.val+d n i.val+j.val]? =
    (paddedWord m d n vs)[corStart m d n i.val+d n i.val+j.val]? at he
  rw [cor_word_bit,cor_word_bit] at he
  exact hj (cor_bit_inj (Option.some.inj he))

private theorem cor_bound (m : ℕ) (d : ℕ → ℕ → ℕ) (c e : ℕ)
    (hb : ∀ n j, d n j ≤ c*(n+1)^e) (n : ℕ) (hn : 0 < n) :
    corLen m d n ≤ (2*m*(c+1)+c)*(n+1)^(max e 1) := by
  let E := max e 1
  let P := (n+1)^E
  have hbase : 1 < n+1 := by omega
  have hpad (j : ℕ) : d n j ≤ c*P :=
    (hb n j).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_of_le hbase (le_max_left e 1)))
  have hbits : n ≤ P := by
    have hpow : (n+1)^1 ≤ P := Nat.pow_le_pow_of_le hbase (le_max_right e 1)
    rw [pow_one] at hpow
    exact (Nat.le_succ n).trans hpow
  have hchunk (j : ℕ) : d n j+n ≤ (c+1)*P := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (hpad j) hbits
  have hsum (k : ℕ) (hk : k ≤ 2*m) :
      corStart m d n k ≤ k*((c+1)*P) := by
    induction k with
    | zero => simp [corStart]
    | succ k ih =>
        rw [cor_start_succ m d n k (by omega),Nat.succ_mul]
        exact Nat.add_le_add (ih (by omega)) (hchunk k)
  change corStart m d n (2*m)+d n (2*m) ≤ (2*m*(c+1)+c)*P
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (hsum (2*m) le_rfl) (hpad (2*m))

/-- The padded promise of Corollary 11 gives a polynomial sparse
family, with an independent binary payload for each of the m nested
pairs. No recognition assumption outside the promise is used. -/
private def corFamily (m : ℕ) (d : ℕ → ℕ → ℕ) (c e : ℕ)
    (hb : ∀ n j, d n j ≤ c*(n+1)^e) (L : Set (List Sigma3))
    (hy : ∀ n, 1 ≤ n → ∀ ws : Fin (2*m) → Fin n → Bool,
      PaddedMatched m ws → paddedWord m d n ws ∈ L)
    (hn : ∀ n, 1 ≤ n → ∀ ws : Fin (2*m) → Fin n → Bool,
      ¬ PaddedMatched m ws → paddedWord m d n ws ∉ L) :
    PolynomialSparseFamily Sigma3 m L where
  grain := 1
  grain_pos := Nat.one_pos
  coefficient := 2*m*(c+1)+c
  degree := max e 1
  len := corLen m d
  xl n i := corStart m d n (corLeft i).val
  xr n i := corStart m d n ((corLeft i).val+1)
  yl n i := corStart m d n (corRight i).val
  yr n i := corStart m d n ((corRight i).val+1)
  word n zx zy := paddedWord m d n (corPayload zx zy)
  len_le n ha := cor_bound m d c e hb n ha.1
  length_eq n _ zx zy := cor_word_length m d n (corPayload zx zy)
  x_nonempty n ha i := cor_positive d n ha.1 (corLeft i)
  y_nonempty n ha i := cor_positive d n ha.1 (corRight i)
  x_le_y n _ i := by
    apply cor_order d n (corLeft i) (corRight i)
    have hr := cor_right_ge i
    have hi := i.isLt
    rw [cor_left_val]
    omega
  y_le_len n _ i := by
    have ht : (corRight i).val+1 ≤ 2*m := by
      have hi := (corRight i).isLt
      omega
    exact (cor_start_mono m d n ht).trans (Nat.le_add_right _ _)
  x_order n _ i j hij := by
    apply cor_order d n (corLeft i) (corLeft j)
    exact hij
  y_order n _ i j hij := by
    apply cor_order d n (corRight j) (corRight i)
    exact Fin.rev_lt_rev.mpr (show corLeft i < corLeft j from hij)
  xy_order n _ _ j _ := by
    apply cor_order d n (corLeft j) (corRight j)
    have hr := cor_right_ge j
    have hj := j.isLt
    rw [cor_left_val]
    omega
  outside_agree n _ zx zy zx' zy' p hp := by
    have htail : corStart m d n (2*m) ≤ p := by
      by_contra h
      obtain ⟨j,hlo,hhi⟩ := cor_cover_aux m d n p (2*m) le_rfl (Nat.lt_of_not_ge h)
      obtain ⟨i,he | he⟩ := cor_index_cases j
      · subst j
        exact (hp i).1 ⟨hlo,hhi⟩
      · subst j
        exact (hp i).2 ⟨hlo,hhi⟩
    rw [cor_trailer_cell m d n (corPayload zx zy) p htail,
      cor_trailer_cell m d n (corPayload zx' zy') p htail]
  x_local n _ zx zy zx' zy' i p hlo hhi he := by
    rw [cor_word_cell m d n (corPayload zx zy) (corLeft i) p hlo hhi,
      cor_word_cell m d n (corPayload zx' zy') (corLeft i) p hlo hhi,
      cor_payload_left,cor_payload_left,he]
  y_local n _ zx zy zx' zy' i p hlo hhi he := by
    rw [cor_word_cell m d n (corPayload zx zy) (corRight i) p hlo hhi,
      cor_word_cell m d n (corPayload zx' zy') (corRight i) p hlo hhi,
      cor_payload_right,cor_payload_right,he]
  x_injective n _ zx zx' zy i he := by
    apply cor_interval_inj m d n (corPayload zx zy) (corPayload zx' zy) (corLeft i)
    rw [cor_payload_left,cor_payload_left]
    exact he
  y_injective n _ zx zy zy' i he := by
    apply cor_interval_inj m d n (corPayload zx zy) (corPayload zx zy') (corRight i)
    rw [cor_payload_right,cor_payload_right]
    exact he
  yes_mem n ha z := hy n ha.1 (corPayload z z) (cor_matched z)
  hybrid_not_mem n ha zx zy i _ he :=
    hn n ha.1 (corPayload zx zy) (cor_unmatched zx zy i he)

/-- Corollary 11: polynomial padding cannot reduce the required
number of simultaneously comparable nested block pairs. -/
theorem corollaryElevenStatement_holds : corollaryElevenStatement := by
  intro m h d _hm hh hpoly L hL hy hn
  obtain ⟨c,e,hb⟩ := hpoly
  by_contra hbad
  exact polynomial_sparse_lower_bound Sigma3 m L (corFamily m d c e hb L hy hn)
    h hh (Nat.lt_of_not_ge hbad) hL

end Agafonov.MultiheadLanguage
