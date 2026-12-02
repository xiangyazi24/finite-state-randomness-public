import Agafonov.MultiheadLanguage.Program
import Mathlib.Data.List.FinRange
/-!
# The straight-line upper bound for the head hierarchy
Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 1, sufficiency (P9); including the zero-pair and empty-field
conventions of the cold audit E15.
Field indices are zero-based. A cursor distinguishes a field beginning
from its end even when both designate the same tape cell.
-/
namespace Agafonov.MultiheadLanguage
/-- The contents of a field (the default is immaterial at valid indices). -/
def yrField (fs : List (List Sigma3)) (i : ℕ) : List Sigma3 := fs[i]?.getD []
/-- The cell at the beginning of a zero-based field. -/
def yrFieldStart : List (List Sigma3) → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | u :: us, i + 1 => u.length + 1 + yrFieldStart us i
/-- The cell immediately following the bits of a field. -/
def yrFieldEnd (fs : List (List Sigma3)) (i : ℕ) : ℕ :=
  yrFieldStart fs i + (yrField fs i).length
/-- Reassemble fields with a separator between consecutive fields. -/
def yrTape (fs : List (List Sigma3)) : List Sigma3 := [sep].intercalate fs
/-- A field list contains no separator inside any field. -/
def yrClean (fs : List (List Sigma3)) : Prop := ∀ u ∈ fs, sep ∉ u
/-- Splitting a word at the separator produces separator-free fields. -/
theorem yr_split_clean (w : List Sigma3) : yrClean (w.splitOn sep) := by
  unfold yrClean
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.splitOn_cons_eq_if_modifyHead]
    by_cases hx : x = sep
    · subst x
      simp only [beq_iff_eq]
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact ih u hu
    · simp only [beq_iff_eq, if_neg hx]
      obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil sep w)
      rw [hv] at ih ⊢
      intro u hu
      change u ∈ (x :: v) :: vs at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · intro h
        rcases List.mem_cons.mp h with h | h
        · exact hx h.symm
        · exact ih v (by simp) h
      · exact ih u (List.mem_cons_of_mem _ hu)
private theorem yr_field_eq (fs : List (List Sigma3)) (i : ℕ)
    (hi : i < fs.length) : yrField fs i = fs[i] := by simp [yrField, hi]
private theorem yr_field_opt (fs : List (List Sigma3)) (i : ℕ)
    (hi : i < fs.length) : fs[i]? = some (yrField fs i) := by
  rw [yr_field_eq fs i hi, getElem?_pos fs i hi]
/-- A separator separates the end of a field from the next field beginning. -/
theorem yr_start_next (fs : List (List Sigma3)) (i : ℕ) (hi : i < fs.length) :
    yrFieldStart fs (i + 1) = yrFieldEnd fs i + 1 := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons u us ih =>
    cases i with
    | zero =>
      have h0 : yrField (u :: us) 0 = u := by simp [yrField]
      unfold yrFieldEnd
      rw [h0]
      show u.length + 1 + yrFieldStart us 0 = yrFieldStart (u :: us) 0 + u.length + 1
      have h1 : yrFieldStart us 0 = 0 := by cases us <;> rfl
      have h2 : yrFieldStart (u :: us) 0 = 0 := rfl
      omega
    | succ i =>
      have ht : i < us.length := by simpa using hi
      change u.length + 1 + yrFieldStart us (i + 1) =
        u.length + 1 + yrFieldStart us i + (yrField us i).length + 1
      rw [ih i ht]
      unfold yrFieldEnd
      omega
private theorem yr_suffix (fs : List (List Sigma3)) (i : ℕ)
    (hi : i < fs.length) (d : ℕ) :
    (yrTape fs)[yrFieldStart fs i + d]? = (yrTape (fs.drop i))[d]? := by
  unfold yrTape
  induction fs generalizing i with
  | nil => simp at hi
  | cons u us ih =>
    cases i with
    | zero => simp [yrFieldStart]
    | succ i =>
      have ht : i < us.length := by simpa using hi
      have hne : us ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.intercalate_cons_of_ne_nil hne]
      change ((u ++ [sep]) ++ [sep].intercalate us)[u.length + 1 + yrFieldStart us i + d]? =
        ([sep].intercalate (us.drop i))[d]?
      have hp : (u ++ [sep]).length ≤ u.length + 1 + yrFieldStart us i + d := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [List.getElem?_append_right hp]
      have he : u.length + 1 + yrFieldStart us i + d - (u ++ [sep]).length =
          yrFieldStart us i + d := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [he]
      exact ih i ht
/-- A field is read verbatim, and its end is a separator exactly when
another field follows. -/
theorem yr_field_cells (fs : List (List Sigma3)) (i : ℕ) (hi : i < fs.length) :
    (∀ d < (yrField fs i).length,
      (yrTape fs)[yrFieldStart fs i + d]? = (yrField fs i)[d]?) ∧
    (yrTape fs)[yrFieldEnd fs i]? = (if i + 1 < fs.length then some sep else none) := by
  have hdrop : fs.drop i = yrField fs i :: fs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, yr_field_eq fs i hi]
  constructor
  · intro d hd
    rw [yr_suffix fs i hi d, hdrop]
    unfold yrTape
    cases fs.drop (i + 1) with
    | nil => simp
    | cons v vs =>
      rw [List.intercalate_cons_cons, List.append_assoc, List.getElem?_append_left hd]
  · change (yrTape fs)[yrFieldStart fs i + (yrField fs i).length]? = _
    rw [yr_suffix fs i hi (yrField fs i).length, hdrop]
    unfold yrTape
    by_cases hn : i + 1 < fs.length
    · have hne : fs.drop (i + 1) ≠ [] := by
        intro he
        have hh := congrArg List.length he
        simp only [List.length_drop, List.length_nil] at hh
        omega
      rw [if_pos hn, List.intercalate_cons_of_ne_nil hne, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _)]
      simp
    · have hnil : fs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [if_neg hn, hnil, List.intercalate_singleton]
      exact getElem?_neg _ _ (by omega)
private def yrBitCell (c : Option Sigma3) : Prop := ∃ x, c = some x ∧ IsBit x
private theorem yr_bits (fs : List (List Sigma3)) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (d : ℕ) (hd : d < (yrField fs i).length) :
    yrBitCell (yrTape fs)[yrFieldStart fs i + d]? := by
  have hx := getElem?_pos (yrField fs i) d hd
  refine ⟨(yrField fs i)[d], ((yr_field_cells fs i hi).1 d hd).trans hx, ?_⟩
  intro he
  apply hc (yrField fs i) (List.mem_iff_getElem?.2 ⟨i, yr_field_opt fs i hi⟩)
  exact List.mem_iff_getElem?.2 ⟨d, hx.trans (congrArg some he)⟩
private theorem yr_end_is (fs : List (List Sigma3)) (i : ℕ) (hi : i < fs.length) :
    IsFieldEnd (yrTape fs)[yrFieldEnd fs i]? := by
  rw [(yr_field_cells fs i hi).2]
  split <;> simp [IsFieldEnd]
private theorem yr_end_sep (fs : List (List Sigma3)) (i : ℕ) (hi : i < fs.length) :
    (yrTape fs)[yrFieldEnd fs i]? = some sep ↔ i + 1 < fs.length := by
  rw [(yr_field_cells fs i hi).2]
  by_cases h : i + 1 < fs.length <;> simp [h]
private theorem yr_end_none (fs : List (List Sigma3)) (i : ℕ) (hi : i < fs.length) :
    (yrTape fs)[yrFieldEnd fs i]? = none ↔ fs.length = i + 1 := by
  rw [(yr_field_cells fs i hi).2]
  by_cases h : i + 1 < fs.length <;> simp [h] <;> omega
private theorem yr_bit_not_end {c : Option Sigma3} (hb : yrBitCell c)
    (he : IsFieldEnd c) : False := by
  obtain ⟨x, rfl, hx⟩ := hb
  rcases he with he | he
  · cases he
  · exact hx (Option.some.inj he)
private theorem yr_run_length (c : ℕ → Option Sigma3) (l n : ℕ)
    (hl : ∀ d < l, yrBitCell (c d)) (hel : IsFieldEnd (c l))
    (hn : ∀ d < n, yrBitCell (c d)) (hen : IsFieldEnd (c n)) : n = l := by
  by_contra h
  by_cases hlt : n < l
  · exact yr_bit_not_end (hl n hlt) hen
  · exact yr_bit_not_end (hn l (by omega)) hel
/-- A skip from a field beginning succeeds exactly if a next field exists,
and lands at that next field's beginning. -/
theorem yr_skip_start_iff (fs : List (List Sigma3)) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (q : ℕ) :
    SkipRel (yrTape fs) (yrFieldStart fs i) q ↔
      i + 1 < fs.length ∧ q = yrFieldStart fs (i + 1) := by
  rw [yr_start_next fs i hi]
  constructor
  · rintro ⟨n, hb, he, hq⟩
    have hn := yr_run_length (fun d => (yrTape fs)[yrFieldStart fs i + d]?)
      (yrField fs i).length n (yr_bits fs hc i hi) (yr_end_is fs i hi) hb (Or.inr he)
    subst n
    exact ⟨(yr_end_sep fs i hi).mp he, hq⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨(yrField fs i).length, yr_bits fs hc i hi, (yr_end_sep fs i hi).mpr hn, rfl⟩
/-- A skip from a field end crosses just the separator; it cannot cross
the endmarker. -/
theorem yr_skip_end_iff (fs : List (List Sigma3)) (i : ℕ)
    (hi : i < fs.length) (q : ℕ) :
    SkipRel (yrTape fs) (yrFieldEnd fs i) q ↔
      i + 1 < fs.length ∧ q = yrFieldStart fs (i + 1) := by
  rw [yr_start_next fs i hi]
  constructor
  · rintro ⟨n, hb, he, hq⟩
    have hn : n = 0 := by
      by_contra h
      have hh := hb 0 (by omega)
      rw [Nat.add_zero] at hh
      exact yr_bit_not_end hh (yr_end_is fs i hi)
    subst n
    simp only [Nat.add_zero] at he hq
    exact ⟨(yr_end_sep fs i hi).mp he, hq⟩
  · rintro ⟨hn, rfl⟩
    refine ⟨0, ?_, ?_, by simp⟩
    · intro d hd; omega
    · simpa only [Nat.add_zero] using (yr_end_sep fs i hi).mpr hn
/-- Comparing two fields succeeds precisely for equal fields and stops
both heads at their respective ends; the end symbols need not agree. -/
theorem yr_compare_start_iff (fs : List (List Sigma3)) (hc : yrClean fs)
    (i j : ℕ) (hi : i < fs.length) (hj : j < fs.length) (q q' : ℕ) :
    CompareRel (yrTape fs) (yrFieldStart fs i) (yrFieldStart fs j) q q' ↔
      yrField fs i = yrField fs j ∧ q = yrFieldEnd fs i ∧ q' = yrFieldEnd fs j := by
  constructor
  · rintro ⟨n, hb, hei, hej, hq, hq'⟩
    have hni := yr_run_length (fun d => (yrTape fs)[yrFieldStart fs i + d]?)
      (yrField fs i).length n (yr_bits fs hc i hi) (yr_end_is fs i hi)
      (fun d hd => by
        obtain ⟨x, hx, hxbit, _⟩ := hb d hd
        exact ⟨x, hx, hxbit⟩) hei
    have hnj := yr_run_length (fun d => (yrTape fs)[yrFieldStart fs j + d]?)
      (yrField fs j).length n (yr_bits fs hc j hj) (yr_end_is fs j hj)
      (fun d hd => by
        obtain ⟨x, _, hxbit, hx⟩ := hb d hd
        exact ⟨x, hx, hxbit⟩) hej
    refine ⟨?_, ?_, ?_⟩
    · apply List.ext_getElem?
      intro d
      by_cases hd : d < n
      · obtain ⟨x, hx, _, hy⟩ := hb d hd
        have ei := (yr_field_cells fs i hi).1 d (by omega)
        have ej := (yr_field_cells fs j hj).1 d (by omega)
        exact ei.symm.trans (hx.trans (hy.symm.trans ej))
      · exact (getElem?_neg (yrField fs i) d (by omega)).trans
          (getElem?_neg (yrField fs j) d (by omega)).symm
    · change q = yrFieldStart fs i + (yrField fs i).length
      omega
    · change q' = yrFieldStart fs j + (yrField fs j).length
      omega
  · rintro ⟨he, rfl, rfl⟩
    refine ⟨(yrField fs i).length, ?_, yr_end_is fs i hi, ?_, rfl, ?_⟩
    · intro d hd
      obtain ⟨x, hx, hxbit⟩ := yr_bits fs hc i hi d hd
      have hdj : d < (yrField fs j).length := by rw [← he]; exact hd
      refine ⟨x, hx, hxbit, ?_⟩
      rw [(yr_field_cells fs j hj).1 d hdj, ← he, ← (yr_field_cells fs i hi).1 d hd]
      exact hx
    · have h := yr_end_is fs j hj
      change IsFieldEnd (yrTape fs)[yrFieldStart fs j + (yrField fs j).length]? at h
      rw [← he] at h
      exact h
    · unfold yrFieldEnd
      rw [he]
private abbrev YRCursor := ℕ × Bool
private abbrev YRState (k : ℕ) := Fin k → YRCursor
private def yrPos {k : ℕ} (fs : List (List Sigma3)) (s : YRState k) : Fin k → ℕ :=
  fun i => if (s i).2 then yrFieldEnd fs (s i).1 else yrFieldStart fs (s i).1
private def yrValid {k : ℕ} (fs : List (List Sigma3)) (s : YRState k) : Prop :=
  ∀ i, (s i).1 < fs.length
private def yrPut {k : ℕ} (s : YRState k) (i : Fin k) (c : YRCursor) : YRState k :=
  fun j => if j = i then c else s j
private theorem yr_put_same {k : ℕ} (s : YRState k) (i : Fin k) (c : YRCursor) :
    yrPut s i c i = c := by simp [yrPut]
private theorem yr_put_put {k : ℕ} (s : YRState k) (i : Fin k) (c d : YRCursor) :
    yrPut (yrPut s i c) i d = yrPut s i d := by
  funext j
  by_cases h : j = i <;> simp [yrPut, h]
/-- A certificate for a finite program, including its exact acceptance
condition and unique final cursor vector for every valid input. -/
private def yrPlan {k : ℕ} (s t : YRState k) (g : List (List Sigma3) → Prop) : Prop :=
  ∃ P : List (Instr k), ∀ fs, yrClean fs → yrValid fs s →
    (g fs → yrValid fs t) ∧
    ∀ z, ExecProg (yrTape fs) P (yrPos fs s) z ↔ g fs ∧ z = yrPos fs t
private theorem yr_exec_single {k : ℕ} (w : List Sigma3) (c : Instr k)
    (s t : Fin k → ℕ) : ExecProg w [c] s t ↔ ExecInstr w c s t := by
  change (∃ u, ExecInstr w c s u ∧ t = u) ↔ _
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro h; exact ⟨t, h, rfl⟩
private theorem yr_exec_append {k : ℕ} (w : List Sigma3) (P Q : List (Instr k))
    (s t : Fin k → ℕ) :
    ExecProg w (P ++ Q) s t ↔ ∃ u, ExecProg w P s u ∧ ExecProg w Q u t := by
  induction P generalizing s with
  | nil => simp [ExecProg]
  | cons c P ih =>
    change (∃ u, ExecInstr w c s u ∧ ExecProg w (P ++ Q) u t) ↔
      ∃ v, (∃ u, ExecInstr w c s u ∧ ExecProg w P u v) ∧ ExecProg w Q v t
    constructor
    · rintro ⟨u, hu, hp⟩
      obtain ⟨v, hv, hq⟩ := (ih u).mp hp
      exact ⟨v, ⟨u, hu, hv⟩, hq⟩
    · rintro ⟨v, ⟨u, hu, hp⟩, hq⟩
      exact ⟨u, hu, (ih u).mpr ⟨v, hp, hq⟩⟩
private theorem yr_plan_nil {k : ℕ} (s : YRState k) : yrPlan s s (fun _ => True) := by
  refine ⟨[], fun _ _ hs => ⟨fun _ => hs, ?_⟩⟩
  intro z
  simp [ExecProg]
private theorem yr_plan_guard {k : ℕ} {s t : YRState k}
    {g g' : List (List Sigma3) → Prop} (H : yrPlan s t g)
    (he : ∀ fs, yrValid fs s → (g fs ↔ g' fs)) : yrPlan s t g' := by
  obtain ⟨P, hP⟩ := H
  refine ⟨P, ?_⟩
  intro fs hc hs
  obtain ⟨hv, hx⟩ := hP fs hc hs
  exact ⟨fun hg => hv ((he fs hs).mpr hg), fun z => (hx z).trans (and_congr (he fs hs) Iff.rfl)⟩
private theorem yr_plan_trans {k : ℕ} {s t u : YRState k}
    {g f : List (List Sigma3) → Prop} (H : yrPlan s t g) (J : yrPlan t u f) :
    yrPlan s u (fun fs => g fs ∧ f fs) := by
  obtain ⟨P, hP⟩ := H
  obtain ⟨Q, hQ⟩ := J
  refine ⟨P ++ Q, ?_⟩
  intro fs hc hs
  obtain ⟨hv, hx⟩ := hP fs hc hs
  refine ⟨fun hg => (hQ fs hc (hv hg.1)).1 hg.2, ?_⟩
  intro z
  rw [yr_exec_append]
  constructor
  · rintro ⟨v, hp, hq⟩
    obtain ⟨hg, rfl⟩ := (hx v).mp hp
    obtain ⟨hf, hz⟩ := ((hQ fs hc (hv hg)).2 z).mp hq
    exact ⟨⟨hg, hf⟩, hz⟩
  · rintro ⟨⟨hg, hf⟩, hz⟩
    exact ⟨yrPos fs t, (hx _).mpr ⟨hg, rfl⟩, ((hQ fs hc (hv hg)).2 z).mpr ⟨hf, hz⟩⟩
private theorem yr_plan_skip {k : ℕ} (s : YRState k) (i : Fin k)
    (a : ℕ) (e : Bool) (ha : s i = (a, e)) :
    yrPlan s (yrPut s i (a + 1, false)) (fun fs => a + 1 < fs.length) := by
  refine ⟨[.skipField i], ?_⟩
  intro fs hc hs
  have hi : a < fs.length := by have h := hs i; rw [ha] at h; exact h
  refine ⟨?_, ?_⟩
  · intro hg j
    by_cases h : j = i
    · subst j; simpa [yrPut] using hg
    · simpa [yrPut, h] using hs j
  · intro z
    rw [yr_exec_single]
    change (SkipRel (yrTape fs) (yrPos fs s i) (z i) ∧
      ∀ j, j ≠ i → z j = yrPos fs s j) ↔ _
    have hrel : SkipRel (yrTape fs) (yrPos fs s i) (z i) ↔
        a + 1 < fs.length ∧ z i = yrFieldStart fs (a + 1) := by
      cases e with
      | false => simpa [yrPos, ha] using yr_skip_start_iff fs hc a hi (z i)
      | true => simpa [yrPos, ha] using yr_skip_end_iff fs a hi (z i)
    rw [hrel]
    constructor
    · rintro ⟨⟨hg, hz⟩, hrest⟩
      refine ⟨hg, funext ?_⟩
      intro j
      by_cases h : j = i
      · subst j; simpa [yrPos, yrPut] using hz
      · simpa [yrPos, yrPut, h] using hrest j h
    · rintro ⟨hg, rfl⟩
      refine ⟨⟨hg, ?_⟩, ?_⟩
      · simp [yrPos, yrPut]
      · intro j h; simp [yrPos, yrPut, h]
private theorem yr_plan_compare {k : ℕ} (s : YRState k) (i j : Fin k)
    (a R : ℕ) (hij : i ≠ j) (ha : s i = (a, false)) (hR : s j = (R, false)) :
    yrPlan s (yrPut (yrPut s i (a, true)) j (R, true))
      (fun fs => yrField fs a = yrField fs R) := by
  refine ⟨[.compare i j], ?_⟩
  intro fs hc hs
  have hi : a < fs.length := by have h := hs i; rw [ha] at h; exact h
  have hj : R < fs.length := by have h := hs j; rw [hR] at h; exact h
  refine ⟨?_, ?_⟩
  · intro _ l
    by_cases hlj : l = j
    · subst l; simpa [yrPut] using hj
    · by_cases hli : l = i
      · subst l; simpa [yrPut, hij] using hi
      · simpa [yrPut, hlj, hli] using hs l
  · intro z
    rw [yr_exec_single]
    change (i ≠ j ∧ CompareRel (yrTape fs) (yrPos fs s i) (yrPos fs s j)
      (z i) (z j) ∧ ∀ l, l ≠ i → l ≠ j → z l = yrPos fs s l) ↔ _
    have epi : yrPos fs s i = yrFieldStart fs a := by simp [yrPos, ha]
    have epj : yrPos fs s j = yrFieldStart fs R := by simp [yrPos, hR]
    rw [epi, epj, yr_compare_start_iff fs hc a R hi hj]
    constructor
    · rintro ⟨_, ⟨hg, hzi, hzj⟩, hrest⟩
      refine ⟨hg, funext ?_⟩
      intro l
      by_cases hlj : l = j
      · subst l; simpa [yrPos, yrPut] using hzj
      · by_cases hli : l = i
        · subst l; simpa [yrPos, yrPut, hij] using hzi
        · simpa [yrPos, yrPut, hli, hlj] using hrest l hli hlj
    · rintro ⟨hg, rfl⟩
      refine ⟨hij, ⟨hg, ?_, ?_⟩, ?_⟩
      · simp [yrPos, yrPut, hij]
      · simp [yrPos, yrPut]
      · intro l hli hlj; simp [yrPos, yrPut, hli, hlj]
private theorem yr_plan_end {k : ℕ} (s : YRState k) (i : Fin k) (R : ℕ)
    (ha : s i = (R, true)) : yrPlan s s (fun fs => fs.length = R + 1) := by
  refine ⟨[.atEnd i], fun fs _ hs => ⟨fun _ => hs, ?_⟩⟩
  have hi : R < fs.length := by have h := hs i; rw [ha] at h; exact h
  intro z
  rw [yr_exec_single]
  change ((yrTape fs)[yrPos fs s i]? = none ∧ z = yrPos fs s) ↔ _
  have ep : yrPos fs s i = yrFieldEnd fs R := by simp [yrPos, ha]
  rw [ep, yr_end_none fs R hi]
private theorem yr_move_start {k : ℕ} (s : YRState k) (i : Fin k)
    (a d : ℕ) (ha : s i = (a, false)) :
    yrPlan s (yrPut s i (a + d, false)) (fun fs => a + d < fs.length) := by
  induction d generalizing s a with
  | zero =>
    have he : yrPut s i (a + 0, false) = s := by
      funext j
      by_cases h : j = i
      · subst j; simp [yrPut, ha]
      · simp [yrPut, h]
    rw [he]
    apply yr_plan_guard (yr_plan_nil s)
    intro fs hs
    have hi : a < fs.length := by have h := hs i; rw [ha] at h; exact h
    simp [hi]
  | succ d ih =>
    have H := yr_plan_trans (yr_plan_skip s i a false ha)
      (ih (yrPut s i (a + 1, false)) (a + 1) (yr_put_same s i (a + 1, false)))
    rw [yr_put_put, show a + 1 + d = a + (d + 1) by omega] at H
    apply yr_plan_guard H
    intro fs _
    omega
private theorem yr_move_end {k : ℕ} (s : YRState k) (i : Fin k) (a target : ℕ)
    (ha : s i = (a, true)) (h : a < target) :
    yrPlan s (yrPut s i (target, false)) (fun fs => target < fs.length) := by
  have H := yr_plan_trans (yr_plan_skip s i a true ha)
    (yr_move_start (yrPut s i (a + 1, false)) i (a + 1) (target - (a + 1))
      (yr_put_same s i (a + 1, false)))
  rw [yr_put_put, show a + 1 + (target - (a + 1)) = target by omega] at H
  apply yr_plan_guard H
  intro fs _
  omega
private def yrAssigned {k : ℕ} (s : YRState k) : List (Fin k) → ℕ → Prop
  | [], _ => True
  | i :: ls, a => s i = (a, true) ∧ yrAssigned s ls (a + 1)
private theorem yr_assigned_congr {k : ℕ} {s t : YRState k}
    {ls : List (Fin k)} {a : ℕ} (H : yrAssigned s ls a)
    (he : ∀ i ∈ ls, t i = s i) : yrAssigned t ls a := by
  induction ls generalizing a with
  | nil => trivial
  | cons i ls ih =>
    change s i = (a, true) ∧ yrAssigned s ls (a + 1) at H
    change t i = (a, true) ∧ yrAssigned t ls (a + 1)
    exact ⟨(he i (by simp)).trans H.1,
      ih (a := a + 1) H.2 (fun j hj => he j (List.mem_cons_of_mem _ hj))⟩
private def yrMatches (fs : List (List Sigma3)) (a R m : ℕ) : Prop :=
  ∀ j < m, yrField fs (a + j) = yrField fs (R - j)
private theorem yr_matches_split (fs : List (List Sigma3)) (a R m t : ℕ) (ht : t ≤ m) :
    yrMatches fs a R m ↔ yrMatches fs a R t ∧ yrMatches fs (a + t) (R - t) (m - t) := by
  constructor
  · intro H
    refine ⟨fun j hj => H j (by omega), ?_⟩
    intro j hj
    have e := H (t + j) (by omega)
    rw [show a + (t + j) = a + t + j by omega, show R - (t + j) = R - t - j by omega] at e
    exact e
  · rintro ⟨H, J⟩ j hj
    by_cases h : j < t
    · exact H j h
    · have e := J (j - t) (by omega)
      change yrField fs (a + t + (j - t)) = yrField fs (R - t - (j - t)) at e
      rw [show a + t + (j - t) = a + j by omega, show R - t - (j - t) = R - j by omega] at e
      exact e
private theorem yr_matches_succ (fs : List (List Sigma3)) (a R m : ℕ) :
    yrMatches fs a R (m + 1) ↔
      yrField fs a = yrField fs R ∧ yrMatches fs (a + 1) (R - 1) m := by
  have h := yr_matches_split fs a R (m + 1) 1 (by omega)
  have hsingle : yrMatches fs a R 1 ↔ yrField fs a = yrField fs R := by
    constructor
    · intro H
      have e := H 0 (by omega)
      simpa only [Nat.add_zero, Nat.sub_zero] using e
    · intro H j hj
      have hjz : j = 0 := by omega
      subst j
      simpa only [Nat.add_zero, Nat.sub_zero] using H
  rw [hsingle, show m + 1 - 1 = m by omega] at h
  exact h
/-- Position left heads in ascending field order, then move the right scanner
to the innermost selected right field and compare outwards. -/
private theorem yr_batch {k : ℕ} (r : Fin k) (ls : List (Fin k))
    (hn : ls.Nodup) (hr : r ∉ ls) (hne : ls ≠ [])
    (s : YRState k) (base a R : ℕ) (hbase : base ≤ a)
    (hwidth : a + 2 * ls.length ≤ R + 1)
    (hsr : s r = (base, false)) (hsl : ∀ i ∈ ls, s i = (base, false)) :
    ∃ v, yrPlan s v (fun fs => R < fs.length ∧ yrMatches fs a R ls.length) ∧
      yrAssigned v ls a ∧ v r = (R, true) ∧ ∀ j, j ≠ r → j ∉ ls → v j = s j := by
  induction ls generalizing s a R with
  | nil => exact (hne rfl).elim
  | cons i ls ih =>
    have hnod := List.nodup_cons.mp hn
    have hir : i ≠ r := by intro he; exact hr (by simp [he])
    have hrt : r ∉ ls := fun h => hr (List.mem_cons_of_mem _ h)
    simp only [List.length_cons] at hwidth
    let s₁ := yrPut s i (a, false)
    have hp : yrPlan s s₁ (fun fs => a < fs.length) := by
      have H := yr_move_start s i base (a - base) (hsl i (by simp))
      rw [Nat.add_sub_of_le hbase] at H
      exact H
    have hs₁r : s₁ r = (base, false) := by simp [s₁, yrPut, Ne.symm hir, hsr]
    have hready : ∃ u,
        yrPlan s₁ u (fun fs => R < fs.length ∧ yrMatches fs (a + 1) (R - 1) ls.length) ∧
        yrAssigned u ls (a + 1) ∧ u r = (R, false) ∧
        ∀ j, j ≠ r → j ∉ ls → u j = s₁ j := by
      by_cases hempty : ls = []
      · subst ls
        have hbr : base ≤ R := by simp only [List.length_nil] at hwidth; omega
        have H := yr_move_start s₁ r base (R - base) hs₁r
        rw [Nat.add_sub_of_le hbr] at H
        refine ⟨yrPut s₁ r (R, false), yr_plan_guard H ?_, trivial, ?_, ?_⟩
        · intro fs _; simp [yrMatches]
        · simp [yrPut]
        · intro j hj _; simp [yrPut, hj]
      · have hsl₁ : ∀ j ∈ ls, s₁ j = (base, false) := by
          intro j hj
          have hji : j ≠ i := fun he => hnod.1 (he ▸ hj)
          simpa [s₁, yrPut, hji] using hsl j (List.mem_cons_of_mem _ hj)
        have hw : a + 1 + 2 * ls.length ≤ (R - 1) + 1 := by omega
        obtain ⟨v, Hv, hA, hvR, hF⟩ := ih (hn := hnod.2) (hr := hrt)
          (hne := hempty) (s := s₁) (a := a + 1) (R := R - 1)
          (hbase := by omega) (hwidth := hw) (hsr := hs₁r) (hsl := hsl₁)
        have Hskip := yr_plan_skip v r (R - 1) true hvR
        rw [show R - 1 + 1 = R by omega] at Hskip
        let u := yrPut v r (R, false)
        refine ⟨u, yr_plan_guard (yr_plan_trans Hv Hskip) ?_, ?_, ?_, ?_⟩
        · intro fs _
          constructor
          · rintro ⟨⟨_, hm⟩, hR⟩; exact ⟨hR, hm⟩
          · rintro ⟨hR, hm⟩; exact ⟨⟨by omega, hm⟩, hR⟩
        · apply yr_assigned_congr hA
          intro j hj
          have hjr : j ≠ r := fun he => hrt (he ▸ hj)
          simp [u, yrPut, hjr]
        · simp [u, yrPut]
        · intro j hj hjl
          calc
            u j = v j := by simp [u, yrPut, hj]
            _ = s₁ j := hF j hj hjl
    obtain ⟨u, Hu, hAu, huR, hFu⟩ := hready
    have hui : u i = (a, false) := by
      rw [hFu i hir hnod.1]
      simp [s₁, yrPut]
    let v := yrPut (yrPut u i (a, true)) r (R, true)
    have Hc := yr_plan_compare u i r a R hir hui huR
    refine ⟨v, yr_plan_guard (yr_plan_trans (yr_plan_trans hp Hu) Hc) ?_, ?_, ?_, ?_⟩
    · intro fs _
      change ((a < fs.length ∧ (R < fs.length ∧ yrMatches fs (a + 1) (R - 1) ls.length)) ∧
        yrField fs a = yrField fs R) ↔ R < fs.length ∧ yrMatches fs a R (ls.length + 1)
      rw [yr_matches_succ]
      constructor
      · rintro ⟨⟨_, hR, hm⟩, he⟩; exact ⟨hR, he, hm⟩
      · rintro ⟨hR, he, hm⟩; exact ⟨⟨by omega, hR, hm⟩, he⟩
    · change v i = (a, true) ∧ yrAssigned v ls (a + 1)
      refine ⟨by simp [v, yrPut, hir], yr_assigned_congr hAu ?_⟩
      intro j hj
      have hji : j ≠ i := fun he => hnod.1 (he ▸ hj)
      have hjr : j ≠ r := fun he => hrt (he ▸ hj)
      simp [v, yrPut, hji, hjr]
    · simp [v, yrPut]
    · intro j hjr hjl
      have hji : j ≠ i := fun he => hjl (by simp [he])
      have hjt : j ∉ ls := fun h => hjl (List.mem_cons_of_mem _ h)
      calc
        v j = u j := by simp [v, yrPut, hji, hjr]
        _ = s₁ j := hFu j hjr hjt
        _ = s j := by simp [s₁, yrPut, hji]
/-- Advance each left head from its field end to the next active interval. -/
private theorem yr_align {k : ℕ} (ls : List (Fin k)) (hn : ls.Nodup)
    (s : YRState k) (a target : ℕ) (hw : a + ls.length ≤ target)
    (hA : yrAssigned s ls a) :
    ∃ v, yrPlan s v (fun fs => ∀ i ∈ ls, target < fs.length) ∧
      (∀ i ∈ ls, v i = (target, false)) ∧ (∀ j, j ∉ ls → v j = s j) := by
  induction ls generalizing s a with
  | nil =>
    exact ⟨s, yr_plan_guard (yr_plan_nil s) (by intro fs _; simp), by simp, fun _ _ => rfl⟩
  | cons i ls ih =>
    have hnod := List.nodup_cons.mp hn
    change s i = (a, true) ∧ yrAssigned s ls (a + 1) at hA
    simp only [List.length_cons] at hw
    let u := yrPut s i (target, false)
    have hp := yr_move_end s i a target hA.1 (by omega)
    have huA : yrAssigned u ls (a + 1) := by
      apply yr_assigned_congr hA.2
      intro j hj
      have hji : j ≠ i := fun he => hnod.1 (he ▸ hj)
      simp [u, yrPut, hji]
    obtain ⟨v, Hv, hv, hF⟩ := ih (hn := hnod.2) (s := u) (a := a + 1)
      (hw := by omega) (hA := huA)
    refine ⟨v, yr_plan_guard (yr_plan_trans hp Hv) ?_, ?_, ?_⟩
    · intro fs _
      constructor
      · rintro ⟨hg, _⟩ j _; exact hg
      · intro hg
        exact ⟨hg i (by simp), fun j hj => hg j (List.mem_cons_of_mem _ hj)⟩
    · intro j hj
      rcases List.mem_cons.mp hj with hji | hj
      · rw [hji, hF i hnod.1]; simp [u, yrPut]
      · exact hv j hj
    · intro j hj
      have hji : j ≠ i := fun he => hj (by simp [he])
      have hjt : j ∉ ls := fun h => hj (List.mem_cons_of_mem _ h)
      calc
        v j = u j := hF j hjt
        _ = s j := by simp [u, yrPut, hji]
private def yrBoundary (top : Bool) (R : ℕ) (fs : List (List Sigma3)) : Prop :=
  if top then fs.length = R + 1 else R < fs.length
private theorem yr_boundary_lt (top : Bool) (R : ℕ) (fs : List (List Sigma3))
    (h : yrBoundary top R fs) : R < fs.length := by
  cases top <;> simp [yrBoundary] at h <;> omega
private def yrStageGuard (top : Bool) (a R m : ℕ) (fs : List (List Sigma3)) : Prop :=
  if m = 0 then True else yrBoundary top R fs ∧ yrMatches fs a R m
/-- Recursion on the available head list in decreasing head order.
The first batch has min(m, h-1) pairs. Only the top stage checks the
endmarker, immediately after the last comparison. Zero pairs need no commands. -/
private theorem yr_stage {k : ℕ} (heads : List (Fin k)) (hn : heads.Nodup)
    (s : YRState k) (a R m : ℕ) (hbound : m ≤ heads.length.choose 2)
    (hwidth : a + 2 * m = R + 1) (hs : ∀ i ∈ heads, s i = (a, false))
    (top : Bool) : ∃ v, yrPlan s v (yrStageGuard top a R m) := by
  induction heads generalizing s a R m top with
  | nil =>
    have hm : m = 0 := by
      change m ≤ (0 : ℕ).choose 2 at hbound
      have hz : (0 : ℕ).choose 2 = 0 := by decide
      omega
    exact ⟨s, yr_plan_guard (yr_plan_nil s) (by intro fs _; simp [yrStageGuard, hm])⟩
  | cons r ls ih =>
    by_cases hm : m = 0
    · exact ⟨s, yr_plan_guard (yr_plan_nil s) (by intro fs _; simp [yrStageGuard, hm])⟩
    have hnod := List.nodup_cons.mp hn
    have hcap : (r :: ls).length.choose 2 = ls.length + ls.length.choose 2 := by
      rw [List.length_cons, Nat.choose_succ_succ' ls.length 1, Nat.choose_one_right]
    rw [hcap] at hbound
    have hls : 0 < ls.length := by
      by_contra h
      have he : ls.length = 0 := by omega
      rw [he] at hbound
      have hz : (0 : ℕ).choose 2 = 0 := by decide
      omega
    let t := min m ls.length
    have htpos : 0 < t := Nat.lt_min.mpr ⟨by omega, hls⟩
    have htm : t ≤ m := Nat.min_le_left _ _
    have htl : t ≤ ls.length := Nat.min_le_right _ _
    let lefts := ls.reverse.take t
    have hlen : lefts.length = t := by simp [lefts, Nat.min_eq_left htl]
    have hne : lefts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsub : List.Sublist lefts ls.reverse := List.take_sublist _ _
    have hmem : ∀ j ∈ lefts, j ∈ ls := fun j hj => List.mem_reverse.mp (hsub.subset hj)
    have hnl : lefts.Nodup := List.Nodup.sublist hsub (List.nodup_reverse.mpr hnod.2)
    have hrl : r ∉ lefts := fun h => hnod.1 (hmem r h)
    obtain ⟨v, Hv, hAv, hvR, _⟩ :=
      yr_batch r lefts hnl hrl hne s a a R (by omega) (by omega) (hs r (by simp))
        (fun j hj => hs j (List.mem_cons_of_mem _ (hmem j hj)))
    rw [hlen] at Hv
    have hstage : ∃ u, yrPlan s u (fun fs =>
        yrBoundary top R fs ∧ yrMatches fs a R t) ∧ yrAssigned u lefts a := by
      cases top with
      | false => exact ⟨v, Hv, hAv⟩
      | true =>
        refine ⟨v, yr_plan_guard (yr_plan_trans Hv (yr_plan_end v r R hvR)) ?_, hAv⟩
        intro fs _
        change ((R < fs.length ∧ yrMatches fs a R t) ∧ fs.length = R + 1) ↔
          fs.length = R + 1 ∧ yrMatches fs a R t
        constructor
        · rintro ⟨⟨_, hM⟩, hN⟩; exact ⟨hN, hM⟩
        · rintro ⟨hN, hM⟩; exact ⟨⟨by omega, hM⟩, hN⟩
    obtain ⟨u, Hu, hAu⟩ := hstage
    by_cases htmEq : t = m
    · refine ⟨u, yr_plan_guard Hu ?_⟩
      intro fs _
      simp only [yrStageGuard, if_neg hm, htmEq]
    have hgt : ls.length < m := by
      by_contra hnot
      exact htmEq (Nat.min_eq_left (by omega))
    have htfull : t = ls.length := Nat.min_eq_right (by omega)
    have hleft : lefts = ls.reverse := by
      unfold lefts
      apply List.take_of_length_le
      simp [htfull]
    obtain ⟨v', Ha, hAll, _⟩ := yr_align lefts hnl u a (a + t) (by omega) hAu
    have hnext : ∀ j ∈ ls, v' j = (a + t, false) := by
      intro j hj
      apply hAll j
      rw [hleft]
      exact List.mem_reverse.mpr hj
    have hbc : m - t ≤ ls.length.choose 2 := by omega
    have hwc : a + t + 2 * (m - t) = (R - t) + 1 := by omega
    obtain ⟨z, Hz⟩ := ih (hn := hnod.2) (s := v') (a := a + t)
      (R := R - t) (m := m - t) (hbound := hbc) (hwidth := hwc) (hs := hnext) (top := false)
    refine ⟨z, yr_plan_guard (yr_plan_trans (yr_plan_trans Hu Ha) Hz) ?_⟩
    intro fs _
    simp only [yrStageGuard, if_neg hm, if_neg (show m - t ≠ 0 by omega)]
    rw [yr_matches_split fs a R m t htm]
    change (((yrBoundary top R fs ∧ yrMatches fs a R t) ∧
        (∀ j ∈ lefts, a + t < fs.length)) ∧
        (R - t < fs.length ∧ yrMatches fs (a + t) (R - t) (m - t))) ↔
      yrBoundary top R fs ∧ yrMatches fs a R t ∧ yrMatches fs (a + t) (R - t) (m - t)
    constructor
    · rintro ⟨⟨⟨hB, hM⟩, _⟩, _, hI⟩; exact ⟨hB, hM, hI⟩
    · rintro ⟨hB, hM, hI⟩
      have hR := yr_boundary_lt top R fs hB
      refine ⟨⟨⟨hB, hM⟩, ?_⟩, by omega, hI⟩
      intro j _; omega
private theorem yr_pal_iff (fs : List (List Sigma3)) (b : ℕ) (hn : fs.length = 2 * b) :
    fs.reverse = fs ↔ yrMatches fs 0 (2 * b - 1) b := by
  constructor
  · intro H j hj
    have e := List.getElem?_reverse (l := fs) (i := j) (by omega)
    rw [H, hn] at e
    change yrField fs (0 + j) = yrField fs (2 * b - 1 - j)
    unfold yrField
    rw [Nat.zero_add, e]
  · intro H
    apply List.ext_getElem?
    intro j
    by_cases hj : j < fs.length
    · rw [List.getElem?_reverse hj, hn]
      have hj' : 2 * b - 1 - j < fs.length := by omega
      have he : yrField fs (2 * b - 1 - j) = yrField fs j := by
        by_cases h : j < b
        · have e := (H j h).symm
          simpa only [Nat.zero_add] using e
        · have e := H (2 * b - 1 - j) (by omega)
          change yrField fs (0 + (2 * b - 1 - j)) =
            yrField fs (2 * b - 1 - (2 * b - 1 - j)) at e
          rw [Nat.zero_add, show 2 * b - 1 - (2 * b - 1 - j) = j by omega] at e
          exact e
      rw [yr_field_opt fs _ hj', yr_field_opt fs _ hj, he]
    · exact (getElem?_neg fs.reverse j (by simpa using hj)).trans (getElem?_neg fs j hj).symm
/-- Yao--Rivest (1978), Theorem 1, P9, at the program specification level.
The first stage checks the exact field count, and subsequent stages
compare only the remaining nested pairs. -/
theorem exists_program_langPal (k b : ℕ) (_hk : 1 ≤ k) (hb : 1 ≤ b)
    (h : b ≤ k.choose 2) :
    ∃ P : List (Instr k), ∀ w : List Sigma3, ProgAccepts P w ↔ w ∈ langPal b := by
  let heads := (List.finRange k).reverse
  let s : YRState k := fun _ => (0, false)
  have hnod : heads.Nodup := List.nodup_reverse.mpr (List.nodup_finRange k)
  have hc : b ≤ heads.length.choose 2 := by simpa [heads] using h
  obtain ⟨v, P, hP⟩ := yr_stage heads hnod s 0 (2 * b - 1) b hc
    (by omega) (fun _ _ => rfl) true
  refine ⟨P, fun w => ?_⟩
  let fs := w.splitOn sep
  have hs : yrValid fs s := by
    intro i
    change 0 < fs.length
    exact List.length_pos_iff.mpr (List.splitOn_ne_nil sep w)
  obtain ⟨_, hx⟩ := hP fs (yr_split_clean w) hs
  have hw : yrTape fs = w := List.intercalate_splitOn sep
  have hz : yrPos fs s = (fun _ => 0) := by funext i; simp [yrPos, s, yrFieldStart]
  rw [hw, hz] at hx
  change (∃ z, ExecProg w P (fun _ => 0) z) ↔ fs.length = 2 * b ∧ fs.reverse = fs
  have hg : yrStageGuard true 0 (2 * b - 1) b fs ↔
      fs.length = 2 * b ∧ yrMatches fs 0 (2 * b - 1) b := by
    simp only [yrStageGuard, if_neg (show b ≠ 0 by omega), yrBoundary, if_true,
      show 2 * b - 1 + 1 = 2 * b by omega]
  constructor
  · rintro ⟨z, he⟩
    obtain ⟨hG, _⟩ := (hx z).mp he
    obtain ⟨hN, hM⟩ := hg.mp hG
    exact ⟨hN, (yr_pal_iff fs b hN).mpr hM⟩
  · rintro ⟨hN, hpal⟩
    exact ⟨yrPos fs v, (hx _).mpr ⟨hg.mpr ⟨hN, (yr_pal_iff fs b hN).mp hpal⟩, rfl⟩⟩
end Agafonov.MultiheadLanguage
#print axioms Agafonov.MultiheadLanguage.yr_split_clean
#print axioms Agafonov.MultiheadLanguage.yr_start_next
#print axioms Agafonov.MultiheadLanguage.yr_field_cells
#print axioms Agafonov.MultiheadLanguage.yr_skip_start_iff
#print axioms Agafonov.MultiheadLanguage.yr_skip_end_iff
#print axioms Agafonov.MultiheadLanguage.yr_compare_start_iff
#print axioms Agafonov.MultiheadLanguage.exists_program_langPal
