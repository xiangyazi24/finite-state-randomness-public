module
public import Agafonov.Holzer.LayerGapConfigWord
@[expose] public section

/-!
# Dyadic serialization of layered accessibility

Holzer (2002), Lemma 7. A layer with B rows has B equal-size blocks of
2B tokens. Its header consumes the first token of the first block.
Every block ends with a row delimiter. Unused indicator columns are zero,
and all B graph columns fit even in the first block when B ≥ 2.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- The physical token stride of one row block. -/
def dyadicRowStride (B : ℕ) : ℕ := 2 * B

/-- A nonterminal layer consists of B consecutive row blocks. -/
def dyadicLayerStride (B : ℕ) : ℕ := B * dyadicRowStride B

/-- A layer contains B blocks of stride 2B. -/
theorem dyadicLayerStride_eq (B : ℕ) : dyadicLayerStride B = 2 * B ^ 2 := by
  rw [dyadicLayerStride, dyadicRowStride, pow_two, Nat.mul_left_comm]

/-- The row stride cuts after exactly one more bit than the row index. -/
theorem dyadicRowStride_pow (m : ℕ) : dyadicRowStride (2 ^ m) = 2 ^ (m + 1) := by
  rw [dyadicRowStride, pow_succ']

/-- The layer stride cuts after the row index and its block offset. -/
theorem dyadicLayerStride_pow (m : ℕ) :
    dyadicLayerStride (2 ^ m) = 2 ^ (m + (m + 1)) := by
  simp only [dyadicLayerStride, dyadicRowStride_pow, pow_add]

/-- The first row gives one slot to the layer header. Every row
gives its last slot to the closing row delimiter. -/
def dyadicRowCells (B i : ℕ) : ℕ :=
  if i = 0 then dyadicRowStride B - 2 else dyadicRowStride B - 1

/-- Every row has at least one indicator slot for each vertex. -/
theorem dyadicRowCells_ge {B : ℕ} (hB : 2 ≤ B) (i : ℕ) :
    B ≤ dyadicRowCells B i := by
  unfold dyadicRowCells dyadicRowStride
  split <;> omega

/-- Extend an edge row to numerical addresses by zero. -/
def dyadicEdgeAt {B : ℕ} (edge : Fin B → Bool) (j : ℕ) : Bool :=
  if hj : j < B then edge ⟨j, hj⟩ else false

/-- Every original indicator is retained and all added indicators are zero. -/
def dyadicLayerRow {B : ℕ} (edge : Fin B → Bool) (i : ℕ) : LayerGapRow :=
  List.ofFn edge ++ List.replicate (dyadicRowCells B i - B) false

/-- The padded graph's rows in order. -/
def dyadicLayerRows {B : ℕ} (edge : Fin B → Fin B → Bool) : LayerGapLayer :=
  List.ofFn (fun i => dyadicLayerRow (edge i) i.val)

/-- Serialize a padded finite layered graph with the existing LayerGap grammar. -/
def dyadicLayerInstance {d B : ℕ} (edge : Fin d → Fin B → Fin B → Bool)
    (tag : Fin B → Bool) : LayerGapInstance :=
  ⟨List.ofFn (fun l => dyadicLayerRows (edge l)), List.ofFn tag⟩

private theorem dyadicOfFn_lookup {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (List.ofFn f)[i.val]? = some (f i) := by
  rw [List.getElem?_ofFn, dite_eq_left i.isLt]

/-- Zeros occupy exactly the leftover indicator positions. -/
theorem dyadicLayerRow_length {B : ℕ} (hB : 2 ≤ B) (edge : Fin B → Bool) (i : ℕ) :
    (dyadicLayerRow edge i).length = dyadicRowCells B i := by
  have h := dyadicRowCells_ge hB i
  simp only [dyadicLayerRow, List.length_append, List.length_ofFn, List.length_replicate]
  omega

/-- Reading a column within the padded row returns its genuine edge
flag for a graph column and false for a padding column. -/
theorem dyadicLayerRow_lookup {B : ℕ} (hB : 2 ≤ B) (edge : Fin B → Bool)
    (i j : ℕ) (hj : j < dyadicRowCells B i) :
    (dyadicLayerRow edge i)[j]? = some (dyadicEdgeAt edge j) := by
  by_cases h : j < B
  · have hlen : j < (List.ofFn edge).length := by simpa only [List.length_ofFn] using h
    rw [dyadicLayerRow, List.getElem?_append_left hlen, dyadicEdgeAt, dite_eq_left h]
    exact dyadicOfFn_lookup edge ⟨j, h⟩
  · have hlen : (List.ofFn edge).length ≤ j := by
      simpa only [List.length_ofFn, not_lt] using h
    rw [dyadicLayerRow, List.getElem?_append_right hlen, List.length_ofFn,
      dyadicEdgeAt, dite_eq_right h]
    exact List.getElem?_replicate_of_lt (by have := dyadicRowCells_ge hB i; omega)

private theorem dyadicFalse_filter (n : ℕ) : (List.replicate n false).filter id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Padding changes neither the number of true edge indicators nor
the nonempty row and terminal requirements. -/
theorem dyadicLayerInstance_valid {d B : ℕ} (hd : 0 < d) (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) (det : Bool)
    (hdegree : ∀ l i, ((List.ofFn (edge l i)).filter id).length ≤ layerGapDegreeCap det) :
    (dyadicLayerInstance edge tag).Valid det := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h := congrArg List.length he
    simp only [dyadicLayerInstance, List.length_ofFn, List.length_nil] at h
    omega
  · intro he
    have h := congrArg List.length he
    simp only [dyadicLayerInstance, List.length_ofFn, List.length_nil] at h
    omega
  · intro rs hr
    change rs ∈ List.ofFn (fun l => dyadicLayerRows (edge l)) at hr
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨?_, ?_⟩
    · intro he
      have h := congrArg List.length he
      simp only [dyadicLayerRows, List.length_ofFn, List.length_nil] at h
      omega
    · intro row hm
      change row ∈ List.ofFn (fun i => dyadicLayerRow (edge l i) i.val) at hm
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      simpa only [dyadicLayerRow, List.filter_append, dyadicFalse_filter, List.append_nil]
        using hdegree l i

/-- Reachability in the finite graph through the supplied layer sequence. -/
def DyadicLayerReach {d B : ℕ} (edge : Fin d → Fin B → Fin B → Bool)
    (tag : Fin B → Bool) : List (Fin d) → Fin B → Prop
  | [], i => tag i = true
  | l :: ls, i => ∃ j, edge l i j = true ∧ DyadicLayerReach edge tag ls j

/-- The actual edge and target checks agree with the graph relation. -/
theorem dyadicLayerReach_iff {d B : ℕ} (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool)
    (ls : List (Fin d)) (i : Fin B) :
    LayerGapReach (ls.map (fun l => dyadicLayerRows (edge l))) (List.ofFn tag) i.val ↔
      DyadicLayerReach edge tag ls i := by
  induction ls generalizing i with
  | nil =>
      change (List.ofFn tag)[i.val]? = some true ↔ tag i = true
      rw [dyadicOfFn_lookup, Option.some.injEq]
  | cons l ls ih =>
      constructor
      · rintro ⟨r, j, hr, hj, htrail⟩
        have hrow : (dyadicLayerRows (edge l))[i.val]? =
            some (dyadicLayerRow (edge l i) i.val) := dyadicOfFn_lookup _ i
        change (dyadicLayerRows (edge l))[i.val]? = some r at hr
        have he := Option.some.inj (hr.symm.trans hrow)
        subst r
        obtain ⟨hjr, _⟩ := List.getElem?_eq_some_iff.mp hj
        rw [dyadicLayerRow_length hB] at hjr
        rw [dyadicLayerRow_lookup hB _ _ _ hjr, Option.some.injEq, dyadicEdgeAt] at hj
        split at hj
        · rename_i hjB
          exact ⟨⟨j, hjB⟩, hj, (ih ⟨j, hjB⟩).mp htrail⟩
        · cases hj
      · rintro ⟨j, hj, htrail⟩
        refine ⟨dyadicLayerRow (edge l i) i.val, j.val, dyadicOfFn_lookup _ i, ?_,
          (ih j).mpr htrail⟩
        have hlt := j.isLt.trans_le (dyadicRowCells_ge hB i.val)
        rw [dyadicLayerRow_lookup hB _ _ _ hlt, dyadicEdgeAt, dite_eq_left j.isLt, hj]

/-- Injectivity of the frozen grammar turns graph accessibility into
both directions of the binary language membership statement. -/
theorem dyadicLayerWord_mem_iff {d B : ℕ} (hd : 0 < d) (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) (det : Bool)
    (hdegree : ∀ l i, ((List.ofFn (edge l i)).filter id).length ≤ layerGapDegreeCap det) :
    (dyadicLayerInstance edge tag).word ∈ HolzerLayerGap det ↔
      DyadicLayerReach edge tag (List.ofFn id) ⟨0, by omega⟩ := by
  have hreach := dyadicLayerReach_iff hB edge tag (List.ofFn id) ⟨0, by omega⟩
  simp only [List.map_ofFn, Function.comp_def, id_eq] at hreach
  constructor
  · rintro ⟨I, _, hword, hpath⟩
    have he := layerGapInstance_word_injective hword
    subst I
    exact hreach.mp hpath
  · intro hp
    exact layerGap_encode_mem det _ (dyadicLayerInstance_valid hd hB edge tag det hdegree)
      (hreach.mpr hp)

private def dyadicRowBlock {B : ℕ} (edge : Fin B → Bool) (i : ℕ) : List LayerGapToken :=
  if i = 0 then .layer :: layerGapRowTokens (dyadicLayerRow edge i)
  else layerGapRowTokens (dyadicLayerRow edge i)

private theorem dyadicRowBlock_length {B : ℕ} (hB : 2 ≤ B)
    (edge : Fin B → Bool) (i : ℕ) :
    (dyadicRowBlock edge i).length = dyadicRowStride B := by
  by_cases hi : i = 0
  · simp only [dyadicRowBlock, ite_eq_left hi, List.length_cons, layerGapRowTokens,
      List.length_append, List.length_map, List.length_nil, dyadicLayerRow_length hB,
      dyadicRowCells, dyadicRowStride]
    omega
  · simp only [dyadicRowBlock, ite_eq_right hi, layerGapRowTokens, List.length_append,
      List.length_map, List.length_singleton, dyadicLayerRow_length hB, dyadicRowCells,
      dyadicRowStride]
    omega

private theorem dyadicLayer_eq_blocks {B : ℕ} (hB : 2 ≤ B)
    (edge : Fin B → Fin B → Bool) :
    layerGapLayerTokens (dyadicLayerRows edge) =
      (List.ofFn (fun i => dyadicRowBlock (edge i) i.val)).flatMap id := by
  cases B with
  | zero => omega
  | succ B =>
      simp [dyadicLayerRows, layerGapLayerTokens, layerGapRowsTokens, dyadicRowBlock,
        List.ofFn_succ, List.flatMap_def, List.map_ofFn, Function.comp_def]

private theorem dyadicFlat_length {α β : Type} (f : α → List β)
    (xs : List α) (stride : ℕ) (h : ∀ a ∈ xs, (f a).length = stride) :
    (xs.flatMap f).length = xs.length * stride := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      change (f a ++ xs.flatMap f).length = (xs.length + 1) * stride
      rw [List.length_append, h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb))), Nat.succ_mul]
      omega

private theorem dyadicFlat_lookup {α β : Type} (f : α → List β)
    (xs : List α) (stride : ℕ) :
    ∀ (i j : ℕ) (a : α), (∀ v ∈ xs, (f v).length = stride) →
      xs[i]? = some a → j < stride →
      (xs.flatMap f)[i * stride + j]? = (f a)[j]? := by
  induction xs with
  | nil =>
      intro _ _ _ _ h _
      simp at h
  | cons x xs ih =>
      intro i j a h ha hj
      have hx := h x List.mem_cons_self
      cases i with
      | zero =>
          change some x = some a at ha
          have he := Option.some.inj ha
          subst a
          have hb : j < (f x).length := by omega
          change (f x ++ xs.flatMap f)[0 * stride + j]? = (f x)[j]?
          rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left hb]
      | succ i =>
          have hb : (f x).length ≤ (i + 1) * stride + j := by rw [hx, Nat.succ_mul]; omega
          have hc : (i + 1) * stride + j - (f x).length = i * stride + j := by
            rw [hx, Nat.succ_mul]
            omega
          change (f x ++ xs.flatMap f)[(i + 1) * stride + j]? = (f a)[j]?
          rw [List.getElem?_append_right hb, hc]
          exact ih i j a (fun v hv => h v (List.mem_cons.mpr (Or.inr hv))) ha hj

/-- Every layer uses exactly B row strides. -/
theorem dyadicLayer_length {B : ℕ} (hB : 2 ≤ B) (edge : Fin B → Fin B → Bool) :
    (layerGapLayerTokens (dyadicLayerRows edge)).length = dyadicLayerStride B := by
  rw [dyadicLayer_eq_blocks hB]
  have h := dyadicFlat_length id (List.ofFn (fun i => dyadicRowBlock (edge i) i.val))
    (dyadicRowStride B) (by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact dyadicRowBlock_length hB _ _)
  simpa only [List.length_ofFn, dyadicLayerStride] using h

private theorem dyadicLayerPrefix_length {d B : ℕ} (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) :
    ((dyadicLayerInstance edge tag).layers.flatMap layerGapLayerTokens).length =
      d * dyadicLayerStride B := by
  have h := dyadicFlat_length layerGapLayerTokens
    (List.ofFn (fun l => dyadicLayerRows (edge l))) (dyadicLayerStride B) (by
      intro a ha
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      exact dyadicLayer_length hB _)
  simpa only [dyadicLayerInstance, List.length_ofFn] using h

/-- The token count includes B terminal tags and two terminal delimiters. -/
theorem dyadicLayerTokens_length {d B : ℕ} (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) :
    (dyadicLayerInstance edge tag).tokens.length = d * dyadicLayerStride B + (B + 2) := by
  rw [LayerGapInstance.tokens, List.length_append, dyadicLayerPrefix_length hB]
  simp only [dyadicLayerInstance, layerGapTerminalTokens, List.length_cons,
    List.length_append, List.length_map, List.length_ofFn, List.length_nil]

/-- Each token in the padded instance still uses the frozen three-bit code. -/
theorem dyadicLayerWord_length {d B : ℕ} (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) :
    (dyadicLayerInstance edge tag).word.length = 3 * (d * dyadicLayerStride B + (B + 2)) := by
  change ((dyadicLayerInstance edge tag).tokens.flatMap layerGapCode).length = _
  rw [dyadicFlat_length _ _ 3 (fun a _ => layerGap_code_length a),
    dyadicLayerTokens_length hB, Nat.mul_comm]

/-- Local token within a row block. Only the first block's indicator
indices are displaced by one, due to its layer header. -/
def dyadicRowTokenAt {B : ℕ} (edge : Fin B → Bool) (i c : ℕ) : LayerGapToken :=
  if i = 0 ∧ c = 0 then .layer
  else if c = dyadicRowStride B - 1 then .row
  else layerGapIndicator (dyadicEdgeAt edge (if i = 0 then c - 1 else c))

private theorem dyadicRowTokens_lookup {B : ℕ} (hB : 2 ≤ B) (edge : Fin B → Bool)
    (i c : ℕ) (hc : c ≤ dyadicRowCells B i) :
    (layerGapRowTokens (dyadicLayerRow edge i))[c]? =
      some (if c = dyadicRowCells B i then .row else layerGapIndicator (dyadicEdgeAt edge c)) := by
  have hlen : ((dyadicLayerRow edge i).map layerGapIndicator).length = dyadicRowCells B i := by
    rw [List.length_map, dyadicLayerRow_length hB]
  by_cases he : c = dyadicRowCells B i
  · rw [layerGapRowTokens, List.getElem?_append_right (by omega), ite_eq_left he]
    rewrite [hlen, he, Nat.sub_self]
    rfl
  · rewrite [layerGapRowTokens, List.getElem?_append_left (by omega), ite_eq_right he,
      List.getElem?_map, dyadicLayerRow_lookup hB _ _ _ (by omega)]
    rfl

private theorem dyadicRowBlock_lookup {B : ℕ} (hB : 2 ≤ B) (edge : Fin B → Bool)
    (i c : ℕ) (hc : c < dyadicRowStride B) :
    (dyadicRowBlock edge i)[c]? = some (dyadicRowTokenAt edge i c) := by
  by_cases hi : i = 0
  · rw [dyadicRowBlock, ite_eq_left hi]
    cases c with
    | zero => simp [dyadicRowTokenAt, hi]
    | succ c =>
        have hlen : dyadicRowCells B i = dyadicRowStride B - 2 := ite_eq_left hi
        have hle : c ≤ dyadicRowCells B i := by omega
        have hclose : c = dyadicRowCells B i ↔ c + 1 = dyadicRowStride B - 1 := by omega
        rw [List.getElem?_cons_succ, dyadicRowTokens_lookup hB _ _ _ hle, dyadicRowTokenAt]
        simp only [Nat.succ_ne_zero, and_false, ite_false, ite_eq_left hi, Nat.succ_sub_one, hclose]
  · rw [dyadicRowBlock, ite_eq_right hi]
    have hlen : dyadicRowCells B i = dyadicRowStride B - 1 := ite_eq_right hi
    rw [dyadicRowTokens_lookup hB _ _ _ (by omega), dyadicRowTokenAt, hlen]
    simp only [hi, false_and, ite_false]

/-- The index of a block and its slot are independent of the edge flags. -/
theorem dyadicLayer_lookup {B : ℕ} (hB : 2 ≤ B) (edge : Fin B → Fin B → Bool)
    (r : Fin B) (c : ℕ) (hc : c < dyadicRowStride B) :
    (layerGapLayerTokens (dyadicLayerRows edge))[r.val * dyadicRowStride B + c]? =
      some (dyadicRowTokenAt (edge r) r.val c) := by
  rw [dyadicLayer_eq_blocks hB]
  let block (i : Fin B) := dyadicRowBlock (edge i) i.val
  have h := dyadicFlat_lookup id (List.ofFn block) (dyadicRowStride B)
    r.val c (block r) (by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact dyadicRowBlock_length hB _ _) (dyadicOfFn_lookup block r) hc
  exact h.trans (dyadicRowBlock_lookup hB _ _ _ hc)

/-- Decode the terminal body relative to its first token. -/
def dyadicTerminalTokenAt {B : ℕ} (tag : Fin B → Bool) (a : ℕ) :
    Option LayerGapToken :=
  if a = 0 then some .last
  else if hi : a - 1 < B then some (layerGapTag (tag ⟨a - 1, hi⟩))
  else if a = B + 1 then some .endMark else none

private theorem dyadicTerminal_lookup {B : ℕ} (tag : Fin B → Bool) (a : ℕ) :
    (layerGapTerminalTokens (List.ofFn tag))[a]? = dyadicTerminalTokenAt tag a := by
  cases a with
  | zero => rfl
  | succ a =>
      have hlen : ((List.ofFn tag).map layerGapTag).length = B := by
        rw [List.length_map, List.length_ofFn]
      rw [layerGapTerminalTokens, List.getElem?_cons_succ, dyadicTerminalTokenAt]
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      by_cases h : a < B
      · rw [List.getElem?_append_left (by omega), List.getElem?_map, dite_eq_left h]
        rewrite [dyadicOfFn_lookup tag ⟨a, h⟩]
        rfl
      · rw [List.getElem?_append_right (by omega), hlen, dite_eq_right h]
        by_cases ha : a + 1 = B + 1
        · rewrite [ite_eq_left ha, show a - B = 0 by omega]
          rfl
        · rw [ite_eq_right ha]
          apply List.getElem?_eq_none_iff.mpr
          simp only [List.length_singleton]
          omega

/-- Split a numerical token address into the layer, row, and offset
fields, or into the terminal suffix. At a power-of-two width these
fields are contiguous bit intervals. -/
def dyadicLayerTokenAt {d B : ℕ} (edge : Fin d → Fin B → Fin B → Bool)
    (tag : Fin B → Bool) (z : ℕ) : Option LayerGapToken :=
  let l := z / dyadicLayerStride B
  let t := z % dyadicLayerStride B
  let r := t / dyadicRowStride B
  let c := t % dyadicRowStride B
  if hl : l < d then
    if hr : r < B then some (dyadicRowTokenAt (edge ⟨l, hl⟩ ⟨r, hr⟩) r c)
    else none
  else
    dyadicTerminalTokenAt tag (z - d * dyadicLayerStride B)

/-- The computed token is exactly the indexed token of the grammar word,
including the terminal suffix and all out-of-range addresses. -/
theorem dyadicLayerTokenAt_correct {d B : ℕ} (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) (z : ℕ) :
    (dyadicLayerInstance edge tag).tokens[z]? = dyadicLayerTokenAt edge tag z := by
  have hR : 0 < dyadicRowStride B := by unfold dyadicRowStride; omega
  have hS : 0 < dyadicLayerStride B := Nat.mul_pos (by omega) hR
  let ls := (dyadicLayerInstance edge tag).layers
  have hprefix : (ls.flatMap layerGapLayerTokens).length = d * dyadicLayerStride B :=
    dyadicLayerPrefix_length hB edge tag
  have hblock (l : Fin d) :
      ls[l.val]? = some (dyadicLayerRows (edge l)) := dyadicOfFn_lookup _ l
  have hlen (L : LayerGapLayer) (hL : L ∈ ls) :
      (layerGapLayerTokens L).length = dyadicLayerStride B := by
    change L ∈ List.ofFn (fun l => dyadicLayerRows (edge l)) at hL
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
    exact dyadicLayer_length hB _
  change (ls.flatMap layerGapLayerTokens ++ layerGapTerminalTokens (List.ofFn tag))[z]? = _
  by_cases hl : z / dyadicLayerStride B < d
  · have hz := (Nat.div_lt_iff_lt_mul hS).mp hl
    have ht := Nat.mod_lt z hS
    have hr : z % dyadicLayerStride B / dyadicRowStride B < B :=
      (Nat.div_lt_iff_lt_mul hR).mpr ht
    let l : Fin d := ⟨z / dyadicLayerStride B, hl⟩
    let r : Fin B := ⟨z % dyadicLayerStride B / dyadicRowStride B, hr⟩
    let c := z % dyadicLayerStride B % dyadicRowStride B
    have hsplit : l.val * dyadicLayerStride B + z % dyadicLayerStride B = z :=
      Nat.div_add_mod' z _
    have hrow : r.val * dyadicRowStride B + c = z % dyadicLayerStride B :=
      Nat.div_add_mod' (z % dyadicLayerStride B) _
    have hlookup := dyadicFlat_lookup layerGapLayerTokens ls (dyadicLayerStride B)
      l.val (z % dyadicLayerStride B) (dyadicLayerRows (edge l)) hlen (hblock l) ht
    rw [hsplit, ← hrow, dyadicLayer_lookup hB _ r c (Nat.mod_lt _ hR)] at hlookup
    rw [List.getElem?_append_left (by rw [hprefix]; exact hz), hlookup]
    simp only [dyadicLayerTokenAt, dite_eq_left hl, dite_eq_left hr]
    rfl
  · have hz : d * dyadicLayerStride B ≤ z :=
      Nat.le_of_not_gt (fun h => hl ((Nat.div_lt_iff_lt_mul hS).mpr h))
    rw [List.getElem?_append_right (by rw [hprefix]; exact hz), hprefix, dyadicTerminal_lookup]
    simp only [dyadicLayerTokenAt, dite_eq_right hl]

/-- Divide a bit address by three to select the token, leaving a
remainder that selects the bit in its existing code. -/
theorem dyadicLayerWord_lookup {d B : ℕ} (hB : 2 ≤ B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) (z : ℕ) :
    (dyadicLayerInstance edge tag).word[z]? =
      (dyadicLayerTokenAt edge tag (z / 3)).bind (fun token => (layerGapCode token)[z % 3]?) := by
  let I := dyadicLayerInstance edge tag
  have hsplit := Nat.div_add_mod' z 3
  have hrem := Nat.mod_lt z (by decide : 0 < 3)
  have he := dyadicLayerTokenAt_correct hB edge tag (z / 3)
  cases ht : dyadicLayerTokenAt edge tag (z / 3) with
  | none =>
      rw [ht] at he
      have hge := List.getElem?_eq_none_iff.mp he
      change I.tokens.length ≤ z / 3 at hge
      have hword : I.word.length = I.tokens.length * 3 :=
        dyadicFlat_length _ _ 3 (fun a _ => layerGap_code_length a)
      change I.word[z]? = none
      apply List.getElem?_eq_none_iff.mpr
      omega
  | some t =>
      rw [ht] at he
      have hw := dyadicFlat_lookup layerGapCode I.tokens 3 (z / 3) (z % 3) t
        (fun a _ => layerGap_code_length a) he hrem
      rw [hsplit] at hw
      exact hw


end Agafonov.Closing.Holzer2
