import Agafonov.MultiheadLanguage.DefinitionFive
import Agafonov.MultiheadLanguage.SparseFamily
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sparse words for the head hierarchy

Ďuriš, Královič and Pardubská (2020), Definition 5 and the proof of
Theorem 9. The endpoints are measured in units of the free word
length. Consecutive slots in the right-hand loci replace the finer
subdivisions; this makes the grain equal to one.
-/

namespace Agafonov.MultiheadLanguage

private theorem flatMap_zipIdx_replicate {α : Type} (u : List α) (k c : ℕ) :
    (u.zipIdx k).flatMap (fun p => List.replicate c p.1) =
      u.flatMap (List.replicate c) := by
  induction u generalizing k with
  | nil => rfl
  | cons a u ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, ih]

/-- At an integral scale factor each letter has the same multiplicity. -/
theorem scaleWord_mul_length {α : Type} (u : List α) (c : ℕ)
    (hu : 0 < u.length) :
    scaleWord u (u.length * c) = u.flatMap (List.replicate c) := by
  have hd (j : ℕ) : j * (u.length * c) / u.length = j * c := by
    rw [show j * (u.length * c) = (j * c) * u.length by ring,
      Nat.mul_div_cancel _ hu]
  have hr (j : ℕ) :
      (j + 1) * (u.length * c) / u.length -
        j * (u.length * c) / u.length = c := by
    rw [hd, hd, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  unfold scaleWord
  simp_rw [hr]
  exact flatMap_zipIdx_replicate u 0 c

/-- Integral repetition of a finite vector is indexed by quotient. -/
theorem scaleWord_ofFn_mul {α : Type} (n c : ℕ) (hn : 0 < n)
    (hc : 0 < c) (f : ℕ → α) :
    scaleWord (List.ofFn (fun i : Fin n => f i.val)) (n * c) =
      List.ofFn (fun i : Fin (n * c) => f (i.val / c)) := by
  have he := scaleWord_mul_length (List.ofFn (fun i : Fin n => f i.val)) c
    (by simpa only [List.length_ofFn] using hn)
  rw [List.length_ofFn] at he
  rw [he, List.ofFn_mul]
  simp only [List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  calc
    List.replicate c (f i.val) =
        List.ofFn (fun _ : Fin c => f i.val) := (List.ofFn_const c _).symm
    _ = _ := by
      apply congrArg List.ofFn
      funext j
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc,
        Nat.div_eq_of_lt j.isLt, Nat.zero_add]

namespace SparseK

abbrev m (K : ℕ) := midCount K
abbrev h (K : ℕ) := K - 3
abbrev r (K : ℕ) := pairCount K

def a (K : ℕ) : ℕ := 2 * (m K + 1) * (m K + 2)
def B (K : ℕ) : ℕ := 2 * a K
def Y (K : ℕ) : ℕ := B K * (2 * m K + 1)
def total (K : ℕ) : ℕ := 2 * B K * (m K + 1)
def outer (K : ℕ) : ℕ := 2 * (m K + 1)
def central (K : ℕ) : ℕ := B K * (m K + 1)
def tri (i : ℕ) : ℕ := i.choose 2
def coeff (K i : ℕ) : ℕ := 2 * m K - tri i
def origin (K i : ℕ) : ℕ := B K * (1 + tri i)
def rel (K j : ℕ) : ℕ := a K + (m K + h K - j)

/-- Pascal's identity gives the number of ordinary and scaled pairs. -/
theorem r_eq (K : ℕ) (hK : 3 ≤ K) : r K = m K + h K + 1 := by
  have he : K - 1 = K - 2 + 1 := by omega
  have h2 := Nat.choose_succ_succ' (K - 2) 1
  simp only [Nat.reduceAdd, Nat.choose_one_right] at h2
  change 1 + (K - 1).choose 2 = (1 + (K - 2).choose 2) + (K - 3) + 1
  rw [he, h2]
  omega

theorem h_le_m (K : ℕ) (hK : 3 ≤ K) : h K ≤ m K := by
  have he : K - 2 = K - 3 + 1 := by omega
  change K - 3 ≤ 1 + (K - 2).choose 2
  rw [he, Nat.choose_succ_succ' (K - 3) 1, Nat.choose_one_right]
  omega

theorem m_pos (K : ℕ) : 0 < m K := by
  change 0 < 1 + (K - 2).choose 2
  omega

theorem a_pos (K : ℕ) : 0 < a K := by
  unfold a
  positivity

theorem B_pos (K : ℕ) : 0 < B K := by
  unfold B
  exact Nat.mul_pos (by decide) (a_pos K)

theorem outer_pos (K : ℕ) : 0 < outer K := by
  unfold outer
  positivity

theorem total_eq (K : ℕ) : total K = Y K + B K := by
  unfold total Y
  ring

theorem Y_eq (K : ℕ) : Y K = central K + B K * m K := by
  unfold Y central
  ring

theorem total_scale (K : ℕ) : total K = B K * outer K := by
  unfold total outer
  ring

/-- There is room for all the consecutive right-hand slots and the outer word. -/
theorem right_room (K : ℕ) (hK : 3 ≤ K) :
    h K + m K + outer K ≤ a K := by
  have hh := h_le_m K hK
  unfold a outer
  nlinarith [Nat.zero_le (m K * m K)]

/-- Each whole scaled locus has width at most one half-block. -/
theorem scaled_room (K : ℕ) (hK : 3 ≤ K) : 2 * m K * h K ≤ a K := by
  calc
    _ ≤ 2 * m K * m K := Nat.mul_le_mul_left _ (h_le_m K hK)
    _ ≤ _ := by
      unfold a
      nlinarith [Nat.zero_le (m K)]

theorem tri_bound (K i : ℕ) (hK : 3 ≤ K) (hi : i ≤ h K) :
    tri i + 1 ≤ m K := by
  have hle : i ≤ K - 2 := by unfold h at hi; omega
  have hc := Nat.choose_le_choose 2 hle
  change i.choose 2 + 1 ≤ 1 + (K - 2).choose 2
  omega

theorem tri_increases {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    tri i + 1 ≤ tri j := by
  have he : (i + 1).choose 2 = i.choose 2 + i := by
    rw [Nat.choose_succ_succ' i 1, Nat.choose_one_right, Nat.add_comm]
  have hm := Nat.choose_le_choose 2 (show i + 1 ≤ j by omega)
  unfold tri
  omega

theorem coeff_add_tri (K i : ℕ) (hK : 3 ≤ K) (hi : i ≤ h K) :
    coeff K i + tri i = 2 * m K := by
  have ht := tri_bound K i hK hi
  unfold coeff
  omega

theorem coeff_pos (K i : ℕ) (hK : 3 ≤ K) (hi : i ≤ h K) :
    0 < coeff K i := by
  have ht := tri_bound K i hK hi
  unfold coeff
  omega

theorem coeff_le (K i : ℕ) : coeff K i ≤ 2 * m K := Nat.sub_le _ _

/-- All nonzero ranks have their right word in the final B-block. -/
theorem rel_room (K j : ℕ) (hK : 3 ≤ K) (hj : 0 < j) :
    rel K j + 1 + outer K ≤ B K := by
  have hh := right_room K hK
  have hm := m_pos K
  unfold rel B
  omega

def xStart (K j : ℕ) : ℕ :=
  if j = 0 then B K - 1 else if j ≤ m K then B K * j + rel K j
  else central K + a K * tri (j - m K) +
    coeff K (j - m K) * (h K - (j - m K))

def xWidth (K j : ℕ) : ℕ :=
  if j ≤ m K then 1 else coeff K (j - m K)

def yStart (K j : ℕ) : ℕ :=
  if j = 0 then total K - outer K else Y K + rel K j

def yWidth (K j : ℕ) : ℕ := if j = 0 then outer K else 1

theorem xWidth_pos (K j : ℕ) (hK : 3 ≤ K) (hj : j < r K) :
    0 < xWidth K j := by
  by_cases hm : j ≤ m K
  · simp [xWidth, hm]
  · have hr := r_eq K hK
    rw [xWidth, if_neg hm]
    exact coeff_pos K _ hK (by omega)

theorem yWidth_pos (K j : ℕ) : 0 < yWidth K j := by
  by_cases hj : j = 0
  · rw [yWidth, if_pos hj]
    exact outer_pos K
  · simp [yWidth, hj]

/-- The ordinary left slots fit in their own B-blocks. -/
theorem ordinary_fit (K j : ℕ) (hK : 3 ≤ K) (hj : j ≤ m K) :
    B K * j ≤ xStart K j ∧ xStart K j + xWidth K j ≤ B K * (j + 1) := by
  by_cases hz : j = 0
  · subst j
    have hp := B_pos K
    simp [xStart, xWidth]
    omega
  · have hr := rel_room K j hK (Nat.pos_of_ne_zero hz)
    simp only [xStart, if_neg hz, if_pos hj, xWidth, Nat.mul_add, Nat.mul_one]
    omega

/-- The scaled left slot is contained in the corresponding half-block locus. -/
theorem scaled_locus (K j : ℕ) (hK : 3 ≤ K) (hj : j < r K)
    (hm : m K < j) :
    central K + a K * tri (j - m K) ≤ xStart K j ∧
      xStart K j + xWidth K j ≤ central K + a K * tri (j - m K) + a K := by
  have hr := r_eq K hK
  have hi : 0 < j - m K := by omega
  have hih : j - m K ≤ h K := by omega
  have hsmall : coeff K (j - m K) * (h K - (j - m K) + 1) ≤ a K :=
    (Nat.mul_le_mul (coeff_le K _) (show h K - (j - m K) + 1 ≤ h K by omega)).trans
      (scaled_room K hK)
  simp only [xStart, if_neg (show j ≠ 0 by omega), if_neg (Nat.not_le.mpr hm), xWidth]
  have he : coeff K (j - m K) * (h K - (j - m K)) + coeff K (j - m K) =
      coeff K (j - m K) * (h K - (j - m K) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

theorem x_end_le_Y (K j : ℕ) (hK : 3 ≤ K) (hj : j < r K) :
    xStart K j + xWidth K j ≤ Y K := by
  have hy := Y_eq K
  by_cases hm : j ≤ m K
  · have hfit := (ordinary_fit K j hK hm).2
    have hmul := Nat.mul_le_mul_left (B K) (show j + 1 ≤ m K + 1 by omega)
    change B K * (j + 1) ≤ central K at hmul
    omega
  · have hloc := (scaled_locus K j hK hj (Nat.lt_of_not_ge hm)).2
    have ht := tri_bound K (j - m K) hK (by have hr := r_eq K hK; omega)
    have hmul := Nat.mul_le_mul_left (a K) ht
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hb : a K ≤ B K := by unfold B; omega
    have hmul' := Nat.mul_le_mul_right (m K) hb
    omega

/-- All left slots precede later left slots. -/
theorem x_order_units (K i j : ℕ) (hK : 3 ≤ K) (hj : j < r K) (hij : i < j) :
    xStart K i + xWidth K i ≤ xStart K j := by
  by_cases hm : j ≤ m K
  · have hi := ordinary_fit K i hK (by omega)
    have hj' := ordinary_fit K j hK hm
    exact hi.2.trans ((Nat.mul_le_mul_left (B K) (show i + 1 ≤ j by omega)).trans hj'.1)
  · have hj' := scaled_locus K j hK hj (Nat.lt_of_not_ge hm)
    by_cases hi : i ≤ m K
    · have hf := (ordinary_fit K i hK hi).2
      have hmul := Nat.mul_le_mul_left (B K) (show i + 1 ≤ m K + 1 by omega)
      change B K * (i + 1) ≤ central K at hmul
      omega
    · have hf := (scaled_locus K i hK (by omega) (Nat.lt_of_not_ge hi)).2
      have ht := tri_increases (show 0 < i - m K by omega)
        (show i - m K < j - m K by omega)
      have hmul := Nat.mul_le_mul_left (a K) ht
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

theorem y_start_ge_Y (K j : ℕ) (hK : 3 ≤ K) : Y K ≤ yStart K j := by
  by_cases hj : j = 0
  · have hr := right_room K hK
    have ht := total_eq K
    have hb : a K ≤ B K := by unfold B; omega
    simp only [yStart, if_pos hj]
    omega
  · simp [yStart, hj]

theorem y_end_le_total (K j : ℕ) (hK : 3 ≤ K) :
    yStart K j + yWidth K j ≤ total K := by
  by_cases hj : j = 0
  · have hs := y_start_ge_Y K j hK
    have hr := right_room K hK
    have ht := total_eq K
    have hb : a K ≤ B K := by unfold B; omega
    simp only [yStart, yWidth, if_pos hj] at hs ⊢
    omega
  · have hr := rel_room K j hK (Nat.pos_of_ne_zero hj)
    have ht := total_eq K
    simp only [yStart, yWidth, if_neg hj]
    omega

/-- All right slots appear in reverse rank order. -/
theorem y_order_units (K i j : ℕ) (hK : 3 ≤ K) (hj : j < r K) (hij : i < j) :
    yStart K j + yWidth K j ≤ yStart K i := by
  have hz : j ≠ 0 := by omega
  by_cases hi : i = 0
  · have hr := rel_room K j hK (Nat.pos_of_ne_zero hz)
    have ht := total_eq K
    simp only [yStart, yWidth, if_neg hz, if_pos hi]
    omega
  · have hr := r_eq K hK
    simp only [yStart, yWidth, if_neg hi, if_neg hz, rel]
    omega

/-- The chosen scaled slot is exactly the image of its right slot. -/
theorem x_scaled_formula (K j : ℕ) (hK : 3 ≤ K)
    (hj : j < r K) (hm : m K < j) :
    xStart K j = origin K (j - m K) + coeff K (j - m K) * rel K j := by
  have hr := r_eq K hK
  have he : m K + h K - j = h K - (j - m K) := by omega
  have ht := coeff_add_tri K (j - m K) hK (by omega)
  simp only [xStart, if_neg (show j ≠ 0 by omega), if_neg (Nat.not_le.mpr hm),
    origin, central, B, rel, he]
  have ht' := congrArg (fun t : ℕ => a K * t) ht
  nlinarith

/-- The full scaled subword ends at the common right-hand boundary. -/
theorem scaled_end (K i : ℕ) (hK : 3 ≤ K) (hi : i ≤ h K) :
    origin K i + B K * coeff K i = Y K := by
  have he := coeff_add_tri K i hK hi
  unfold origin Y
  calc
    _ = B K * (1 + (coeff K i + tri i)) := by ring
    _ = _ := by rw [he, Nat.add_comm 1]

def len (K d : ℕ) : ℕ := total K * d
def xl (K d : ℕ) (i : Fin (r K)) : ℕ := xStart K i.val * d
def xr (K d : ℕ) (i : Fin (r K)) : ℕ := (xStart K i.val + xWidth K i.val) * d
def yl (K d : ℕ) (i : Fin (r K)) : ℕ := yStart K i.val * d
def yr (K d : ℕ) (i : Fin (r K)) : ℕ := (yStart K i.val + yWidth K i.val) * d

/-- False denotes a left slot and true denotes a right slot. -/
abbrev Tag (K : ℕ) := Bool × Fin (r K)
abbrev Bits (K d : ℕ) := Fin (r K) → Fin d → Bool

def start (K : ℕ) (s : Tag K) : ℕ :=
  if s.1 then yStart K s.2.val else xStart K s.2.val

def width (K : ℕ) (s : Tag K) : ℕ :=
  if s.1 then yWidth K s.2.val else xWidth K s.2.val

def left (K d : ℕ) (s : Tag K) : ℕ := start K s * d
def right (K d : ℕ) (s : Tag K) : ℕ := (start K s + width K s) * d
def active (K d : ℕ) (s : Tag K) (p : ℕ) : Prop :=
  left K d s ≤ p ∧ p < right K d s

def tr (K : ℕ) (s : Tag K) : ℕ :=
  if s.1 && (s.2.val == 0) then 0 else s.2.val + 1

theorem tr_lt (K : ℕ) (s : Tag K) : tr K s < r K + 1 := by
  unfold tr
  split
  · omega
  · have hi := s.2.isLt
    omega

theorem width_pos (K : ℕ) (hK : 3 ≤ K) (s : Tag K) : 0 < width K s := by
  rcases s with ⟨side, i⟩
  cases side
  · exact xWidth_pos K i.val hK i.isLt
  · exact yWidth_pos K i.val

theorem right_eq (K d : ℕ) (s : Tag K) :
    right K d s = left K d s + width K s * d := by
  unfold right left
  rw [Nat.add_mul]

theorem right_le_len (K d : ℕ) (hK : 3 ≤ K) (s : Tag K) :
    right K d s ≤ len K d := by
  rcases s with ⟨side, i⟩
  cases side
  · change (xStart K i.val + xWidth K i.val) * d ≤ total K * d
    apply Nat.mul_le_mul_right
    exact (x_end_le_Y K i.val hK i.isLt).trans (by rw [total_eq]; omega)
  · exact Nat.mul_le_mul_right d (y_end_le_total K i.val hK)

private theorem active_left_right_false (K d : ℕ) (hK : 3 ≤ K)
    (i j : Fin (r K)) (p : ℕ)
    (hx : active K d (false, i) p) (hy : active K d (true, j) p) : False := by
  have hle := Nat.mul_le_mul_right d
    ((x_end_le_Y K i.val hK i.isLt).trans (y_start_ge_Y K j.val hK))
  change xStart K i.val * d ≤ p ∧ p < (xStart K i.val + xWidth K i.val) * d at hx
  change yStart K j.val * d ≤ p ∧ p < (yStart K j.val + yWidth K j.val) * d at hy
  omega

/-- No physical position belongs to two different slots. -/
theorem active_unique (K d : ℕ) (hK : 3 ≤ K) (s t : Tag K) (p : ℕ)
    (hs : active K d s p) (ht : active K d t p) : s = t := by
  rcases s with ⟨side, i⟩
  rcases t with ⟨side', j⟩
  cases side <;> cases side'
  · change xStart K i.val * d ≤ p ∧ p < (xStart K i.val + xWidth K i.val) * d at hs
    change xStart K j.val * d ≤ p ∧ p < (xStart K j.val + xWidth K j.val) * d at ht
    rcases lt_trichotomy i.val j.val with hij | he | hji
    · have hle := Nat.mul_le_mul_right d (x_order_units K i.val j.val hK j.isLt hij)
      omega
    · exact congrArg (fun u => (false, u)) (Fin.ext he)
    · have hle := Nat.mul_le_mul_right d (x_order_units K j.val i.val hK i.isLt hji)
      omega
  · exact False.elim (active_left_right_false K d hK i j p hs ht)
  · exact False.elim (active_left_right_false K d hK j i p ht hs)
  · change yStart K i.val * d ≤ p ∧ p < (yStart K i.val + yWidth K i.val) * d at hs
    change yStart K j.val * d ≤ p ∧ p < (yStart K j.val + yWidth K j.val) * d at ht
    rcases lt_trichotomy i.val j.val with hij | he | hji
    · have hle := Nat.mul_le_mul_right d (y_order_units K i.val j.val hK j.isLt hij)
      omega
    · exact congrArg (fun u => (true, u)) (Fin.ext he)
    · have hle := Nat.mul_le_mul_right d (y_order_units K j.val i.val hK i.isLt hji)
      omega

def bitLetter (v : Bool) : Fin 3 := if v then 1 else 0

theorem bitLetter_injective : Function.Injective bitLetter := by
  intro u v he
  cases u <;> cases v <;> simp_all [bitLetter]

def payload {d : ℕ} (z : Fin d → Bool) (i : ℕ) : Fin 3 :=
  if hi : i < d then bitLetter (z ⟨i, hi⟩) else 2

def paint {d : ℕ} (l c : ℕ) (z : Fin d → Bool) (p : ℕ) : Fin 3 :=
  if l ≤ p ∧ p < l + c * d then payload z ((p - l) / c) else 2

def slotBits {K d : ℕ} (zx zy : Bits K d) (s : Tag K) : Fin d → Bool :=
  if s.1 then zy s.2 else zx s.2

def oneTrack (K t : ℕ) (v : Fin 3) : SigmaK K :=
  fun j => if j.val = t then v else 2

noncomputable def cell (K d : ℕ) (zx zy : Bits K d) (p : ℕ) : SigmaK K := by
  classical
  exact if hs : ∃ s : Tag K, active K d s p then
    let s := Classical.choose hs
    oneTrack K (tr K s) (paint (left K d s) (width K s) (slotBits zx zy s) p)
  else fun _ => 2

noncomputable def word (K d : ℕ) (zx zy : Bits K d) : List (SigmaK K) :=
  List.ofFn (fun p : Fin (len K d) => cell K d zx zy p.val)

theorem word_length (K d : ℕ) (zx zy : Bits K d) :
    (word K d zx zy).length = len K d := by
  simp [word]

theorem word_get (K d : ℕ) (zx zy : Bits K d) (p : ℕ) (hp : p < len K d) :
    (word K d zx zy)[p]? = some (cell K d zx zy p) := by
  simp only [word, List.getElem?_ofFn, dif_pos hp]

/-- An active slot supplies the entire letter at that position. -/
theorem cell_active (K d : ℕ) (hK : 3 ≤ K) (zx zy : Bits K d)
    (p : ℕ) (s : Tag K) (hs : active K d s p) :
    cell K d zx zy p =
      oneTrack K (tr K s) (paint (left K d s) (width K s) (slotBits zx zy s) p) := by
  classical
  have hex : ∃ t : Tag K, active K d t p := ⟨s, hs⟩
  unfold cell
  rw [dif_pos hex]
  have he := active_unique K d hK (Classical.choose hex) s p
    (Classical.choose_spec hex) hs
  rw [he]

theorem cell_blank (K d : ℕ) (zx zy : Bits K d) (p : ℕ)
    (hno : ∀ s : Tag K, ¬ active K d s p) :
    cell K d zx zy p = fun _ => 2 := by
  classical
  unfold cell
  rw [dif_neg (fun ⟨s, hs⟩ => hno s hs)]

/-- Changing any bits outside the active slot cannot change its letters. -/
theorem slot_local (K d : ℕ) (hK : 3 ≤ K) (zx zy zx' zy' : Bits K d)
    (s : Tag K) (p : ℕ) (hs : active K d s p)
    (he : slotBits zx zy s = slotBits zx' zy' s) :
    (word K d zx zy)[p]? = (word K d zx' zy')[p]? := by
  have hp := hs.2.trans_le (right_le_len K d hK s)
  rw [word_get K d zx zy p hp, word_get K d zx' zy' p hp,
    cell_active K d hK zx zy p s hs, cell_active K d hK zx' zy' p s hs, he]

/-- The nonblank bit at the first cell of each repetition recovers that bit. -/
theorem slot_injective (K d : ℕ) (hK : 3 ≤ K) (zx zy zx' zy' : Bits K d)
    (s : Tag K) (hne : slotBits zx zy s ≠ slotBits zx' zy' s) :
    ∃ p, active K d s p ∧ (word K d zx zy)[p]? ≠ (word K d zx' zy')[p]? := by
  classical
  have hex : ∃ j : Fin d, slotBits zx zy s j ≠ slotBits zx' zy' s j := by
    by_contra hh
    apply hne
    funext j
    by_contra hj
    exact hh ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  have hc := width_pos K hK s
  let p := left K d s + width K s * j.val
  have hlt := Nat.mul_lt_mul_of_pos_left j.isLt hc
  have hs : active K d s p := by
    unfold active
    rw [right_eq]
    change left K d s ≤ left K d s + width K s * j.val ∧
      left K d s + width K s * j.val < left K d s + width K s * d
    omega
  refine ⟨p, hs, ?_⟩
  intro he
  have hp := hs.2.trans_le (right_le_len K d hK s)
  rw [word_get K d zx zy p hp, word_get K d zx' zy' p hp,
    cell_active K d hK zx zy p s hs, cell_active K d hK zx' zy' p s hs] at he
  have hh := congrFun (Option.some.inj he) ⟨tr K s, tr_lt K s⟩
  have hidx : (p - left K d s) / width K s = j.val := by
    change (left K d s + width K s * j.val - left K d s) / width K s = j.val
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hc]
  have hinside : left K d s ≤ p ∧ p < left K d s + width K s * d := by
    have hb := hs.2
    rw [right_eq] at hb
    exact ⟨hs.1, hb⟩
  simp only [oneTrack, paint, if_pos hinside, hidx, payload, dif_pos j.isLt] at hh
  exact hj (bitLetter_injective hh)

/-- The letter on a slot's own track is its paint value, provided no
other active slot on that track can occur at the same position. -/
theorem cell_track_paint (K d : ℕ) (hK : 3 ≤ K) (zx zy : Bits K d)
    (s : Tag K) (p : ℕ)
    (hsep : ∀ t : Tag K, active K d t p → tr K t = tr K s → t = s) :
    track (cell K d zx zy p) (tr K s) =
      paint (left K d s) (width K s) (slotBits zx zy s) p := by
  classical
  have hsbound := tr_lt K s
  by_cases hs : active K d s p
  · rw [cell_active K d hK zx zy p s hs]
    simp [track, hsbound, oneTrack]
  · have hno : ¬ (left K d s ≤ p ∧ p < left K d s + width K s * d) := by
      rw [← right_eq]
      exact hs
    by_cases hex : ∃ t : Tag K, active K d t p
    · obtain ⟨t, ht⟩ := hex
      have hne : tr K t ≠ tr K s := by
        intro he
        exact hs (hsep t ht he ▸ ht)
      rw [cell_active K d hK zx zy p t ht]
      simp [track, hsbound, oneTrack, Ne.symm hne, paint, hno]
    · rw [cell_blank K d zx zy p (fun t ht => hex ⟨t, ht⟩)]
      simp [track, hsbound, paint, hno]

/-- Outside all intervals the word does not depend on the free bits. -/
theorem outside_agree (K d : ℕ) (zx zy zx' zy' : Bits K d) (p : ℕ)
    (hno : ∀ i : Fin (r K),
      ¬ (xl K d i ≤ p ∧ p < xr K d i) ∧ ¬ (yl K d i ≤ p ∧ p < yr K d i)) :
    (word K d zx zy)[p]? = (word K d zx' zy')[p]? := by
  have hn (s : Tag K) : ¬ active K d s p := by
    rcases s with ⟨side, i⟩
    cases side
    · exact (hno i).1
    · exact (hno i).2
  by_cases hp : p < len K d
  · rw [word_get K d zx zy p hp, word_get K d zx' zy' p hp,
      cell_blank K d zx zy p hn, cell_blank K d zx' zy' p hn]
  · simp only [word, List.getElem?_ofFn, dif_neg hp]

end SparseK
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.scaleWord_mul_length
#print axioms Agafonov.MultiheadLanguage.scaleWord_ofFn_mul
#print axioms Agafonov.MultiheadLanguage.SparseK.r_eq
#print axioms Agafonov.MultiheadLanguage.SparseK.h_le_m
#print axioms Agafonov.MultiheadLanguage.SparseK.m_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.a_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.B_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.outer_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.total_eq
#print axioms Agafonov.MultiheadLanguage.SparseK.Y_eq
#print axioms Agafonov.MultiheadLanguage.SparseK.total_scale
#print axioms Agafonov.MultiheadLanguage.SparseK.right_room
#print axioms Agafonov.MultiheadLanguage.SparseK.scaled_room
#print axioms Agafonov.MultiheadLanguage.SparseK.tri_bound
#print axioms Agafonov.MultiheadLanguage.SparseK.tri_increases
#print axioms Agafonov.MultiheadLanguage.SparseK.coeff_add_tri
#print axioms Agafonov.MultiheadLanguage.SparseK.coeff_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.coeff_le
#print axioms Agafonov.MultiheadLanguage.SparseK.rel_room
#print axioms Agafonov.MultiheadLanguage.SparseK.xWidth_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.yWidth_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.ordinary_fit
#print axioms Agafonov.MultiheadLanguage.SparseK.scaled_locus
#print axioms Agafonov.MultiheadLanguage.SparseK.x_end_le_Y
#print axioms Agafonov.MultiheadLanguage.SparseK.x_order_units
#print axioms Agafonov.MultiheadLanguage.SparseK.y_start_ge_Y
#print axioms Agafonov.MultiheadLanguage.SparseK.y_end_le_total
#print axioms Agafonov.MultiheadLanguage.SparseK.y_order_units
#print axioms Agafonov.MultiheadLanguage.SparseK.x_scaled_formula
#print axioms Agafonov.MultiheadLanguage.SparseK.scaled_end
#print axioms Agafonov.MultiheadLanguage.SparseK.tr_lt
#print axioms Agafonov.MultiheadLanguage.SparseK.width_pos
#print axioms Agafonov.MultiheadLanguage.SparseK.right_eq
#print axioms Agafonov.MultiheadLanguage.SparseK.right_le_len
#print axioms Agafonov.MultiheadLanguage.SparseK.active_unique
#print axioms Agafonov.MultiheadLanguage.SparseK.bitLetter_injective
#print axioms Agafonov.MultiheadLanguage.SparseK.word_length
#print axioms Agafonov.MultiheadLanguage.SparseK.word_get
#print axioms Agafonov.MultiheadLanguage.SparseK.cell_active
#print axioms Agafonov.MultiheadLanguage.SparseK.cell_blank
#print axioms Agafonov.MultiheadLanguage.SparseK.slot_local
#print axioms Agafonov.MultiheadLanguage.SparseK.slot_injective
#print axioms Agafonov.MultiheadLanguage.SparseK.cell_track_paint
#print axioms Agafonov.MultiheadLanguage.SparseK.outside_agree
