module
public import Agafonov.MultiheadLanguage.SparseWordK
@[expose] public section

/-!
# Row readback for the sparse words

Duris, Kralovic and Pardubska (2020), Definition 5 and the proof of
Theorem 9. The track rows of the sparse words, their painted cells and the
proof that the cell equations of the language hold on the explicit words.
-/

namespace Agafonov.MultiheadLanguage
namespace SparseK

noncomputable section

theorem paint_shift {d : ℕ} (base l c : ℕ) (z : Fin d → Bool) (p : ℕ) :
    paint (base + l) c z (base + p) = paint l c z p := by
  have he : (base + l ≤ base + p ∧ base + p < base + l + c * d) ↔
      (l ≤ p ∧ p < l + c * d) := by omega
  have hs : base + p - (base + l) = p - l := by omega
  simp only [paint, he, hs]

theorem paint_scale {d : ℕ} (l c : ℕ) (hc : 0 < c)
    (z : Fin d → Bool) (p : ℕ) :
    paint (c * l) c z p = paint l 1 z (p / c) := by
  have ha : c * l ≤ p ↔ l ≤ p / c := by
    rw [Nat.le_div_iff_mul_le hc, Nat.mul_comm c l]
  have hb : p < c * l + c * d ↔ p / c < l + 1 * d := by
    rw [Nat.one_mul, Nat.div_lt_iff_lt_mul hc]
    have he : (l + d) * c = c * l + c * d := by ring
    rw [he]
  by_cases hp : c * l ≤ p ∧ p < c * l + c * d
  · have hp' : l ≤ p / c ∧ p / c < l + 1 * d := ⟨ha.mp hp.1, hb.mp hp.2⟩
    have hdiv : p / c = (p - c * l) / c + l := by
      calc
        _ = ((p - c * l) + c * l) / c := by rw [Nat.sub_add_cancel hp.1]
        _ = _ := Nat.add_mul_div_left _ _ hc
    have he : (p - c * l) / c = (p / c - l) / 1 := by
      rw [Nat.div_one]
      omega
    simp only [paint, ite_eq_left hp, ite_eq_left hp', he]
  · have hp' : ¬ (l ≤ p / c ∧ p / c < l + 1 * d) :=
      fun hh => hp ⟨ha.mpr hh.1, hb.mpr hh.2⟩
    simp only [paint, ite_eq_right hp, ite_eq_right hp']

def paintedRow {d : ℕ} (n l c : ℕ) (z : Fin d → Bool) : List (Fin 3) :=
  List.ofFn (fun p : Fin n => paint l c z p.val)

theorem paintedRow_getD {d : ℕ} (n l c : ℕ) (z : Fin d → Bool)
    (p : ℕ) (hp : p < n) :
    (paintedRow n l c z).getD p 2 = paint l c z p := by
  simp only [paintedRow, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hp,
    Option.getD_some]

theorem scale_paintedRow {d : ℕ} (n l c : ℕ) (hn : 0 < n) (hc : 0 < c)
    (z : Fin d → Bool) :
    scaleWord (paintedRow n l 1 z) (n * c) =
      paintedRow (n * c) (c * l) c z := by
  unfold paintedRow
  rw [scaleWord_ofFn_mul n c hn hc]
  apply congrArg List.ofFn
  funext p
  exact (paint_scale l c hc z p.val).symm

theorem paintedRow_injective {d : ℕ} (n l c : ℕ) (hc : 0 < c)
    (hfit : l + c * d ≤ n) :
    Function.Injective (paintedRow (d := d) n l c) := by
  intro z z' he
  funext j
  let p := l + c * j.val
  have hmul := Nat.mul_lt_mul_of_pos_left j.isLt hc
  have hp : p < n := by dsimp [p]; omega
  have hinside : l ≤ p ∧ p < l + c * d := by dsimp [p]; omega
  have hidx : (p - l) / c = j.val := by
    change (l + c * j.val - l) / c = j.val
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hc]
  have hget := congrArg (fun w : List (Fin 3) => w.getD p 2) he
  rw [paintedRow_getD n l c z p hp, paintedRow_getD n l c z' p hp] at hget
  simp only [paint, ite_eq_left hinside, hidx, payload, dite_eq_left j.isLt] at hget
  exact bitLetter_injective hget

/-! The base, length, and local paint offset of every designated row. -/

def base (K d : ℕ) (s : Tag K) : ℕ :=
  if s.1 then
    if s.2.val = 0 then 0 else Y K * d
  else
    if s.2.val ≤ m K then B K * s.2.val * d else origin K (s.2.val - m K) * d

def span (K d : ℕ) (s : Tag K) : ℕ :=
  if s.1 then
    if s.2.val = 0 then len K d else B K * d
  else
    if s.2.val ≤ m K then B K * d else B K * d * coeff K (s.2.val - m K)

def offset (K d : ℕ) (s : Tag K) : ℕ :=
  if s.1 then
    if s.2.val = 0 then (total K - outer K) * d else rel K s.2.val * d
  else
    if s.2.val = 0 then (B K - 1) * d
    else if s.2.val ≤ m K then rel K s.2.val * d
    else coeff K (s.2.val - m K) * (rel K s.2.val * d)

def row (K d : ℕ) (zx zy : Bits K d) (s : Tag K) : List (Fin 3) :=
  paintedRow (span K d s) (offset K d s) (width K s) (slotBits zx zy s)

def rows (K d : ℕ) (zx zy : Bits K d) (side : Bool) (j : ℕ) : List (Fin 3) :=
  if hj : j < r K then row K d zx zy (side, ⟨j, hj⟩) else []

theorem rows_at (K d : ℕ) (zx zy : Bits K d) (side : Bool)
    (j : ℕ) (hj : j < r K) :
    rows K d zx zy side j = row K d zx zy (side, ⟨j, hj⟩) := by
  simp only [rows, dite_eq_left hj]

theorem row_length (K d : ℕ) (zx zy : Bits K d) (s : Tag K) :
    (row K d zx zy s).length = span K d s := by
  simp only [row, paintedRow, List.length_ofFn]

theorem left_eq_base (K d : ℕ) (hK : 3 ≤ K) (s : Tag K) :
    left K d s = base K d s + offset K d s := by
  rcases s with ⟨side, i⟩
  cases side
  · by_cases hz : i.val = 0
    · simp [left, start, base, offset, xStart, hz]
    · by_cases hm : i.val ≤ m K
      · simp only [left, start, Bool.false_eq_true, ite_false, base, offset, ite_eq_right hz,
          ite_eq_left hm, xStart]
        ring
      · have hs := x_scaled_formula K i.val hK i.isLt (Nat.lt_of_not_ge hm)
        simp only [left, start, Bool.false_eq_true, ite_false, base, offset, ite_eq_right hz,
          ite_eq_right hm, hs]
        ring
  · by_cases hz : i.val = 0
    · simp [left, start, base, offset, yStart, hz]
    · simp only [left, start, ite_true, base, offset, yStart, ite_eq_right hz]
      ring

theorem x_base_span (K d : ℕ) (hK : 3 ≤ K) (i : Fin (r K)) :
    base K d (false, i) + span K d (false, i) ≤ Y K * d := by
  by_cases hm : i.val ≤ m K
  · have hle := Nat.mul_le_mul_left (B K) (show i.val + 1 ≤ m K + 1 by omega)
    have hc : B K * (m K + 1) ≤ Y K := by
      change central K ≤ Y K
      rw [Y_eq]
      omega
    have hmul := Nat.mul_le_mul_right d (hle.trans hc)
    simp only [base, span, Bool.false_eq_true, ite_false, ite_eq_left hm]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at hmul
    exact hmul
  · have hr := r_eq K hK
    have hs := scaled_end K (i.val - m K) hK (by have hi := i.isLt; omega)
    simp [base, span, hm]
    calc
      origin K (i.val - m K) * d + B K * d * coeff K (i.val - m K) =
          (origin K (i.val - m K) + B K * coeff K (i.val - m K)) * d := by ring
      _ = Y K * d := congrArg (fun z : ℕ => z * d) hs
      _ ≤ Y K * d := le_rfl

theorem y_base_span (K d : ℕ) (i : Fin (r K)) :
    base K d (true, i) + span K d (true, i) = len K d := by
  by_cases hz : i.val = 0
  · simp [base, span, hz]
  · simp only [base, span, ite_true, ite_eq_right hz, len, total_eq, Nat.add_mul]

theorem row_end_le (K d : ℕ) (hK : 3 ≤ K) (s : Tag K) :
    base K d s + span K d s ≤ len K d := by
  rcases s with ⟨side, i⟩
  cases side
  · apply (x_base_span K d hK i).trans
    change Y K * d ≤ total K * d
    exact Nat.mul_le_mul_right d (by rw [total_eq]; omega)
  · exact (y_base_span K d i).le

theorem tr_rank_cases (K : ℕ) (s : Tag K) :
    tr K s = s.2.val + 1 ∨ (s.2.val = 0 ∧ tr K s = 0) := by
  rcases s with ⟨side, i⟩
  cases side
  · exact Or.inl rfl
  · by_cases hz : i.val = 0
    · exact Or.inr ⟨hz, by simp [tr, hz]⟩
    · exact Or.inl (by simp [tr, hz])

theorem rank_eq_of_track (K : ℕ) (s t : Tag K) (he : tr K s = tr K t) :
    s.2 = t.2 := by
  apply Fin.ext
  rcases tr_rank_cases K s with hs | hs <;>
    rcases tr_rank_cases K t with ht | ht <;> omega

theorem no_other_track (K d : ℕ) (hK : 3 ≤ K) (s t : Tag K) (p : ℕ)
    (hl : base K d s ≤ p) (hu : p < base K d s + span K d s)
    (ht : active K d t p) (he : tr K t = tr K s) : t = s := by
  have hi := rank_eq_of_track K t s he
  rcases s with ⟨side, i⟩
  rcases t with ⟨side', j⟩
  change j = i at hi
  subst j
  cases side <;> cases side'
  · rfl
  · have hleft := x_base_span K d hK i
    have hry := Nat.mul_le_mul_right d (y_start_ge_Y K i.val hK)
    change yStart K i.val * d ≤ p ∧ p < (yStart K i.val + yWidth K i.val) * d at ht
    omega
  · by_cases hz : i.val = 0
    · simp [tr, hz] at he
    · have hx := Nat.mul_le_mul_right d (x_end_le_Y K i.val hK i.isLt)
      change xStart K i.val * d ≤ p ∧ p < (xStart K i.val + xWidth K i.val) * d at ht
      simp only [base, ite_true, ite_eq_right hz] at hl
      omega
  · rfl

theorem row_read (K d : ℕ) (hK : 3 ≤ K) (zx zy : Bits K d)
    (s : Tag K) (p : ℕ) (hp : p < (word K d zx zy).length)
    (hl : base K d s ≤ p) (hu : p < base K d s + span K d s) :
    track (word K d zx zy)[p] (tr K s) =
      (row K d zx zy s).getD (p - base K d s) 2 := by
  have hcell : (word K d zx zy)[p] = cell K d zx zy p := by
    unfold word
    exact List.getElem_ofFn hp
  rw [hcell, cell_track_paint K d hK zx zy s p
    (fun t ht he => no_other_track K d hK s t p hl hu ht he), left_eq_base K d hK s]
  unfold row
  rw [paintedRow_getD _ _ _ _ _ (by omega)]
  calc
    _ = paint (base K d s + offset K d s) (width K s) (slotBits zx zy s)
        (base K d s + (p - base K d s)) := by
      rw [Nat.add_sub_of_le hl]
    _ = _ := paint_shift _ _ _ _ _

/-- Recover a designated row from its length and the corresponding Definition 5 track
equation (Duris, Kralovic and Pardubska, 2020, Definition 5). -/
theorem row_unique (K d : ℕ) (hK : 3 ≤ K) (zx zy : Bits K d)
    (s : Tag K) (u : List (Fin 3)) (hlen : u.length = span K d s)
    (hread : ∀ (p : ℕ) (hp : p < (word K d zx zy).length),
      base K d s ≤ p → p < base K d s + span K d s →
      track (word K d zx zy)[p] (tr K s) = u.getD (p - base K d s) 2) :
    u = row K d zx zy s := by
  apply List.ext_getElem (hlen.trans (row_length K d zx zy s).symm)
  intro i hi hi'
  let p := base K d s + i
  have hu : p < base K d s + span K d s := by dsimp [p]; omega
  have hl : base K d s ≤ p := by dsimp [p]; omega
  have hp : p < (word K d zx zy).length := by
    rw [word_length]
    exact hu.trans_le (row_end_le K d hK s)
  have he := (hread p hp hl hu).symm.trans (row_read K d hK zx zy s p hp hl hu)
  have hsub : p - base K d s = i := by dsimp [p]; omega
  rw [hsub] at he
  calc
    u[i] = u.getD i 2 := List.getElem_eq_getD _
    _ = (row K d zx zy s).getD i 2 := he
    _ = (row K d zx zy s)[i] := (List.getElem_eq_getD _).symm

/-! Exact conversion to the coordinates of Definition 5. -/

theorem actualBlock (K d : ℕ) : B K * d = 2 * (a K * d) := by
  unfold B
  ring

theorem actualY (K d : ℕ) :
    Y K * d = 2 * (a K * d) * (2 * m K + 1) := by
  unfold Y B
  ring

theorem actualTotal (K d : ℕ) :
    len K d = 4 * (a K * d) * (m K + 1) := by
  unfold len total B
  ring

theorem actualOrigin (K d i : ℕ) :
    origin K i * d = 2 * (a K * d) * (1 + i * (i - 1) / 2) := by
  unfold origin B tri
  rw [Nat.choose_two_right]
  ring

theorem two_tri (i : ℕ) : 2 * tri i = i * (i - 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : tri (i + 1) = tri i + i := by
      unfold tri
      rw [Nat.choose_succ_succ' i 1, Nat.choose_one_right, Nat.add_comm]
    rw [he, Nat.mul_add, ih, show i + 1 - 1 = i by omega]
    have hmul : i * (i - 1) + i = i * i := by
      by_cases hz : i = 0
      · simp [hz]
      · have hle : 1 ≤ i := by omega
        have hs : i - 1 + 1 = i := Nat.sub_add_cancel hle
        calc
          i * (i - 1) + i = i * (i - 1) + i * 1 := by simp
          _ = i * ((i - 1) + 1) := by rw [Nat.mul_add]
          _ = i * i := by rw [hs]
    calc
      i * (i - 1) + 2 * i = i * (i - 1) + i + i := by omega
      _ = i * i + i := by rw [hmul]
      _ = (i + 1) * i := by ring

theorem actualScale (K d i : ℕ) (hK : 3 ≤ K) (hi : i ≤ h K) :
    B K * d * coeff K i =
      4 * (a K * d) * m K - (a K * d) * (i * (i - 1)) := by
  have hc := coeff_add_tri K i hK hi
  have he : B K * d * coeff K i + (a K * d) * (i * (i - 1)) =
      4 * (a K * d) * m K := by
    rw [← two_tri i]
    calc
      _ = (2 * (a K * d)) * (coeff K i + tri i) := by
        unfold B
        ring
      _ = _ := by rw [hc]; ring
  omega

theorem outer_offset (K d : ℕ) :
    (total K - outer K) * d = outer K * ((B K - 1) * d) := by
  have hb := B_pos K
  have he : total K = outer K * B K := by rw [total_scale, Nat.mul_comm]
  have hs : B K - 1 + 1 = B K := by omega
  have hm := congrArg (fun t : ℕ => outer K * t) hs
  rw [Nat.mul_add, Nat.mul_one] at hm
  have ht : total K - outer K = outer K * (B K - 1) := by omega
  rw [ht]
  ring

theorem pair_outer_iff (K d : ℕ) (hd : 0 < d) (zx zy : Bits K d)
    (i : Fin (r K)) (hi : i.val = 0) :
    row K d zx zy (true, i) =
      scaleWord (row K d zx zy (false, i)) (len K d) ↔ zx i = zy i := by
  have hn : 0 < B K * d := Nat.mul_pos (B_pos K) hd
  have hc := outer_pos K
  have ht : len K d = B K * d * outer K := by
    unfold len
    rw [total_scale]
    ring
  have hx : row K d zx zy (false, i) =
      paintedRow (B K * d) ((B K - 1) * d) 1 (zx i) := by
    simp [row, span, offset, width, xWidth, slotBits, hi]
  have hy : row K d zx zy (true, i) =
      paintedRow (B K * d * outer K) (outer K * ((B K - 1) * d)) (outer K) (zy i) := by
    simp [row, span, offset, width, yWidth, slotBits, hi, ht]
    rw [outer_offset]
  rw [hx, hy, ht, scale_paintedRow _ _ _ hn hc]
  have hs : B K - 1 + 1 = B K := by have hb := B_pos K; omega
  have hsum : (B K - 1) * d + d = B K * d := by
    calc
      _ = (B K - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [hs]
  have hfit : outer K * ((B K - 1) * d) + outer K * d ≤ B K * d * outer K := by
    calc
      _ = outer K * ((B K - 1) * d + d) := by rw [← Nat.mul_add]
      _ = outer K * (B K * d) := by rw [hsum]
      _ = B K * d * outer K := by ring
      _ ≤ _ := le_rfl
  constructor
  · intro he
    exact (paintedRow_injective _ _ _ hc hfit he).symm
  · intro he
    rw [he]

theorem pair_plain_iff (K d : ℕ) (hK : 3 ≤ K) (zx zy : Bits K d)
    (i : Fin (r K)) (hi : 0 < i.val) (hm : i.val ≤ m K) :
    row K d zx zy (false, i) = row K d zx zy (true, i) ↔ zx i = zy i := by
  have hz := Nat.ne_of_gt hi
  have hx : row K d zx zy (false, i) =
      paintedRow (B K * d) (rel K i.val * d) 1 (zx i) := by
    simp [row, span, offset, width, xWidth, slotBits, hz, hm]
  have hy : row K d zx zy (true, i) =
      paintedRow (B K * d) (rel K i.val * d) 1 (zy i) := by
    simp [row, span, offset, width, yWidth, slotBits, hz]
  rw [hx, hy]
  have hf := rel_room K i.val hK hi
  have hle := Nat.mul_le_mul_right d (show rel K i.val + 1 ≤ B K by omega)
  rw [Nat.add_mul, Nat.one_mul] at hle
  constructor
  · intro he
    exact paintedRow_injective (B K * d) (rel K i.val * d) 1 (by decide)
      (by simpa only [Nat.one_mul] using hle) he
  · intro he
    rw [he]

theorem pair_scaled_iff (K d : ℕ) (hK : 3 ≤ K) (hd : 0 < d)
    (zx zy : Bits K d) (i : Fin (r K)) (hm : m K < i.val) :
    row K d zx zy (false, i) =
      scaleWord (row K d zx zy (true, i)) (B K * d * coeff K (i.val - m K)) ↔
      zx i = zy i := by
  have hz : i.val ≠ 0 := by omega
  have hr := r_eq K hK
  have hj := i.isLt
  have hc := coeff_pos K (i.val - m K) hK (by omega)
  have hn := Nat.mul_pos (B_pos K) hd
  have hx : row K d zx zy (false, i) =
      paintedRow (B K * d * coeff K (i.val - m K))
        (coeff K (i.val - m K) * (rel K i.val * d)) (coeff K (i.val - m K)) (zx i) := by
    simp [row, span, offset, width, xWidth, slotBits, hz, Nat.not_le.mpr hm]
  have hy : row K d zx zy (true, i) =
      paintedRow (B K * d) (rel K i.val * d) 1 (zy i) := by
    simp [row, span, offset, width, yWidth, slotBits, hz]
  rw [hx, hy, scale_paintedRow _ _ _ hn hc]
  have hf := rel_room K i.val hK (Nat.pos_of_ne_zero hz)
  have hle := Nat.mul_le_mul_right d (show rel K i.val + 1 ≤ B K by omega)
  have hfit : coeff K (i.val - m K) * (rel K i.val * d) +
      coeff K (i.val - m K) * d ≤ B K * d * coeff K (i.val - m K) := by
    calc
      _ = ((rel K i.val + 1) * d) * coeff K (i.val - m K) := by ring
      _ ≤ (B K * d) * coeff K (i.val - m K) :=
        Nat.mul_le_mul_right (coeff K (i.val - m K)) hle
      _ = B K * d * coeff K (i.val - m K) := by ring
  constructor
  · intro he
    exact paintedRow_injective _ _ _ hc hfit he
  · intro he
    rw [he]

/-! The following lemmas use exactly the track equations of Definition 5. -/

/-- The explicit slot word satisfies all equations of Definition 5
(Duris, Kralovic and Pardubska, 2020, Definition 5). -/
theorem word_mem_of_pairs (K d : ℕ) (hK : 3 ≤ K) (hd : 0 < d)
    (zx zy : Bits K d) (he : ∀ i : Fin (r K), zx i = zy i) :
    word K d zx zy ∈ langK K := by
  classical
  have hr := r_eq K hK
  let x := rows K d zx zy false
  let y := rows K d zx zy true
  have hn := Nat.mul_pos (a_pos K) hd
  refine ⟨a K * d, hn, (word_length K d zx zy).trans (actualTotal K d),
    x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjr : j < r K := by
      rw [hr]
      change j < midCount K + (K - 3) + 1
      omega
    change (rows K d zx zy false j).length = 2 * (a K * d)
    rw [rows_at K d zx zy false j hjr, row_length]
    simp [span, hj, actualBlock]
  · intro j hj hjr
    have hjr' : j < r K := by
      change j < pairCount K
      omega
    change (rows K d zx zy true j).length = 2 * (a K * d)
    rw [rows_at K d zx zy true j hjr', row_length]
    simp [span, show j ≠ 0 by omega, actualBlock]
  · have h0 : 0 < r K := by
      rw [hr]
      change 0 < midCount K + (K - 3) + 1
      omega
    change (rows K d zx zy true 0).length =
      4 * (a K * d) * (midCount K + 1)
    rw [rows_at K d zx zy true 0 h0, row_length]
    simp [span, actualTotal]
  · have h0 : 0 < r K := by
      rw [hr]
      change 0 < midCount K + (K - 3) + 1
      omega
    change rows K d zx zy true 0 =
      scaleWord (rows K d zx zy false 0)
        (4 * (a K * d) * (midCount K + 1))
    rw [rows_at K d zx zy true 0 h0, rows_at K d zx zy false 0 h0,
      ← actualTotal]
    exact (pair_outer_iff K d hd zx zy ⟨0, h0⟩ rfl).2 (he _)
  · intro j hj hm
    have hjr : j < r K := by
      rw [hr]
      change j < midCount K + (K - 3) + 1
      omega
    change rows K d zx zy false j = rows K d zx zy true j
    rw [rows_at K d zx zy false j hjr, rows_at K d zx zy true j hjr]
    exact (pair_plain_iff K d hK zx zy ⟨j, hjr⟩ hj hm).2 (he _)
  · intro j hj hjK
    have hjh : j ≤ h K := by
      change j ≤ K - 3
      omega
    have hjr : m K + j < r K := by
      rw [hr]
      change midCount K + j < midCount K + (K - 3) + 1
      omega
    have hscaledIndex :
        m K < (⟨m K + j, hjr⟩ : Fin (r K)).val := by
      change midCount K < midCount K + j
      omega
    have hh := (pair_scaled_iff K d hK hd zx zy ⟨m K + j, hjr⟩
      hscaledIndex).2 (he ⟨m K + j, hjr⟩)
    change rows K d zx zy false (m K + j) =
      scaleWord (rows K d zx zy true (m K + j))
        (4 * (a K * d) * midCount K - a K * d * (j * (j - 1)))
    rw [rows_at K d zx zy false (m K + j) hjr,
      rows_at K d zx zy true (m K + j) hjr]
    simpa only [Nat.add_sub_cancel_left, actualScale K d j hK hjh] using hh
  · have h0 : 0 < r K := by
      rw [hr]
      change 0 < midCount K + (K - 3) + 1
      omega
    intro p hp
    let s : Tag K := (true, ⟨0, h0⟩)
    have hb : base K d s = 0 := by simp [s, base]
    have htop : base K d s + span K d s = len K d :=
      y_base_span K d s.2
    have hh := row_read K d hK zx zy s p hp
      (by rw [hb]; exact Nat.zero_le p)
      (by rw [htop, ← word_length K d zx zy]; exact hp)
    change track (word K d zx zy)[p] 0 =
      (rows K d zx zy true 0).getD p 2
    rw [rows_at K d zx zy true 0 h0]
    have htr : tr K s = 0 := by simp [s, tr]
    rw [htr, hb, Nat.sub_zero] at hh
    exact hh
  · have h0 : 0 < r K := by
      rw [hr]
      change 0 < midCount K + (K - 3) + 1
      omega
    intro p hp _hpB
    let s : Tag K := (false, ⟨0, h0⟩)
    have hb : base K d s = 0 := by simp [s, base]
    have hs : span K d s = 2 * (a K * d) := by
      simp [s, span, actualBlock]
    have hh := row_read K d hK zx zy s p hp
      (by rw [hb]; exact Nat.zero_le p)
      (by
        rw [hb, hs]
        omega)
    change track (word K d zx zy)[p] 1 =
      (rows K d zx zy false 0).getD p 2
    rw [rows_at K d zx zy false 0 h0]
    have htr : tr K s = 1 := by simp [s, tr]
    rw [htr, hb, Nat.sub_zero] at hh
    exact hh
  · intro j hj hjm p hp hl hu
    have hjr : j < r K := by
      rw [hr]
      change j < midCount K + (K - 3) + 1
      omega
    let s : Tag K := (false, ⟨j, hjr⟩)
    have hb : base K d s = 2 * (a K * d) * j := by
      calc
        base K d s = B K * j * d := by simp [s, base, hjm]
        _ = (B K * d) * j := by ring
        _ = 2 * (a K * d) * j := by rw [actualBlock]
    have hs : span K d s = 2 * (a K * d) := by
      simp [s, span, hjm, actualBlock]
    have htop : p < base K d s + span K d s := by
      rw [hb, hs, ← Nat.mul_succ]
      exact hu
    have hl' : base K d s ≤ p := by rw [hb]; exact hl
    have hh := row_read K d hK zx zy s p hp hl' htop
    change track (word K d zx zy)[p] (j + 1) =
      (rows K d zx zy false j).getD (p - 2 * (a K * d) * j) 2
    rw [rows_at K d zx zy false j hjr]
    have htr : tr K s = j + 1 := by simp [s, tr]
    rw [htr, hb] at hh
    change track (word K d zx zy)[p] (j + 1) =
      (row K d zx zy (false, ⟨j, hjr⟩)).getD
        (p - 2 * (a K * d) * j) 2 at hh
    exact hh
  · intro j hj hjr p hp hl
    have hjr' : j < r K := by
      change j < pairCount K
      omega
    have hz : j ≠ 0 := by omega
    let s : Tag K := (true, ⟨j, hjr'⟩)
    have hb : base K d s = 2 * (a K * d) * (2 * m K + 1) := by
      simp [s, base, hz, actualY]
    have htop : base K d s + span K d s = len K d :=
      y_base_span K d s.2
    have hu : p < base K d s + span K d s := by
      rw [htop, ← word_length K d zx zy]
      exact hp
    have hl' : base K d s ≤ p := by rw [hb]; exact hl
    have hh := row_read K d hK zx zy s p hp hl' hu
    change track (word K d zx zy)[p] (j + 1) =
      (rows K d zx zy true j).getD (p - 2 * (a K * d) * (2 * m K + 1)) 2
    rw [rows_at K d zx zy true j hjr']
    have htr : tr K s = j + 1 := by simp [s, tr, hz]
    rw [htr, hb] at hh
    change track (word K d zx zy)[p] (j + 1) =
      (row K d zx zy (true, ⟨j, hjr'⟩)).getD
        (p - 2 * (a K * d) * (2 * m K + 1)) 2 at hh
    exact hh
  · intro j hj hjK p hp hl hu
    have hjh : j ≤ h K := by
      change j ≤ K - 3
      omega
    have hjr : m K + j < r K := by
      rw [hr]
      change midCount K + j < midCount K + (K - 3) + 1
      omega
    have hm : ¬ m K + j ≤ m K := by omega
    let s : Tag K := (false, ⟨m K + j, hjr⟩)
    have hb : base K d s =
        2 * (a K * d) * (1 + j * (j - 1) / 2) := by
      simp only [s, base, Bool.false_eq_true, ite_false, ite_eq_right hm,
        Nat.add_sub_cancel_left]
      rw [actualOrigin]
    have htop : base K d s + span K d s = Y K * d := by
      simp only [s, base, span, Bool.false_eq_true, ite_false, ite_eq_right hm,
        Nat.add_sub_cancel_left]
      calc
        origin K j * d + B K * d * coeff K j =
            (origin K j + B K * coeff K j) * d := by ring
        _ = Y K * d :=
          congrArg (fun z : ℕ => z * d) (scaled_end K j hK hjh)
    have hl' : base K d s ≤ p := by rw [hb]; exact hl
    have hu' : p < base K d s + span K d s := by
      rw [htop, actualY]
      exact hu
    have hh := row_read K d hK zx zy s p hp hl' hu'
    change track (word K d zx zy)[p] (m K + j + 1) =
      (rows K d zx zy false (m K + j)).getD
        (p - 2 * (a K * d) * (1 + j * (j - 1) / 2)) 2
    rw [rows_at K d zx zy false (m K + j) hjr]
    have htr : tr K s = m K + j + 1 := by simp [s, tr]
    rw [htr, hb] at hh
    change track (word K d zx zy)[p] (m K + j + 1) =
      (row K d zx zy (false, ⟨m K + j, hjr⟩)).getD
        (p - 2 * (a K * d) * (1 + j * (j - 1) / 2)) 2 at hh
    exact hh
end
end SparseK
end Agafonov.MultiheadLanguage
