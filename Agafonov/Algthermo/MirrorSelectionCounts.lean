module
public import Agafonov.Algthermo.MirrorMacroGambler
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! The reflected macro stage has a biased selected output. The estimates
charge reverse-half ones only to forward pops, before any averaging. -/

namespace Agafonov.Algthermo.Storage.ContextFreeSelection

abbrev Macro := MirrorMacroBlock 3

def macroWord (l : List Macro) : Word := l.flatMap List.ofFn

def stageWord (l : List Macro) : Word := macroWord l ++ (macroWord l).reverse

def macroStack (s l : List Macro) : List Macro :=
  (l.foldl (mirrorMacroRead macroWordReverse) (s, 0)).1

def macroPops (s l : List Macro) : ℕ :=
  (l.foldl (mirrorMacroRead macroWordReverse) (s, 0)).2

def endsZero (l : List Macro) : ℕ :=
  l.countP (fun a => decide (a (2 : Fin 3) = 0))

def keepStack : List Macro → Bool
  | [] => false
  | a :: _ => decide (a (2 : Fin 3) = 0)

def emitted (s : List Macro) (a : Macro) : Word :=
  if keepStack s then [a (0 : Fin 3)] else []

def macroSelected (s : List Macro) : List Macro → Word
  | [] => []
  | a :: l => emitted s a ++ macroSelected (mirrorMacroStep macroWordReverse a s).1 l

def excess (w : Word) : ℤ := 2 * (w.count 0 : ℤ) - (w.length : ℤ)

noncomputable def firstExcess (l : List Macro) : ℝ := (excess (macroSelected [] l) : ℝ)

def stageOutput (l : List Macro) : Word :=
  macroSelected [] (l ++ reflectedMacros macroWordReverse l)

private theorem foldWithPops (s l : List Macro) (p : ℕ) :
    l.foldl (mirrorMacroRead macroWordReverse) (s, p) =
      (macroStack s l, p + macroPops s l) := by
  induction l generalizing s p with
  | nil => simp [macroStack, macroPops]
  | cons a l ih =>
    let z := mirrorMacroStep macroWordReverse a s
    have hp := ih z.1 (p + z.2.toNat)
    have h0 := ih z.1 (0 + z.2.toNat)
    change l.foldl (mirrorMacroRead macroWordReverse) (z.1, p + z.2.toNat) = _
    rw [hp]
    change (macroStack z.1 l, p + z.2.toNat + macroPops z.1 l) =
      ((l.foldl (mirrorMacroRead macroWordReverse) (z.1, 0 + z.2.toNat)).1,
        p + (l.foldl (mirrorMacroRead macroWordReverse) (z.1, 0 + z.2.toNat)).2)
    rw [h0]
    simp [Nat.add_assoc]

private theorem macroStack_cons (s : List Macro) (a : Macro) (l : List Macro) :
    macroStack s (a :: l) = macroStack (mirrorMacroStep macroWordReverse a s).1 l := by
  change (l.foldl (mirrorMacroRead macroWordReverse)
    ((mirrorMacroStep macroWordReverse a s).1, 0 + (mirrorMacroStep macroWordReverse a s).2.toNat)).1 = _
  rw [foldWithPops]

theorem macroPops_cons (s : List Macro) (a : Macro) (l : List Macro) :
    macroPops s (a :: l) =
      (mirrorMacroStep macroWordReverse a s).2.toNat +
        macroPops (mirrorMacroStep macroWordReverse a s).1 l := by
  change (l.foldl (mirrorMacroRead macroWordReverse)
    ((mirrorMacroStep macroWordReverse a s).1, 0 + (mirrorMacroStep macroWordReverse a s).2.toNat)).2 = _
  rw [foldWithPops]
  simp

private theorem macroStack_append (s u v : List Macro) :
    macroStack s (u ++ v) = macroStack (macroStack s u) v := by
  unfold macroStack
  rw [List.foldl_append]
  rcases h : u.foldl (mirrorMacroRead macroWordReverse) (s, 0) with ⟨z,p⟩
  simp [foldWithPops]

private theorem macroStack_reflection (s l : List Macro)
    (hs : reducedMirrorStack macroWordReverse s) :
    macroStack (macroStack s l) (reflectedMacros macroWordReverse l) = s := by
  rw [← macroStack_append]
  unfold macroStack
  rw [mirrorMacroFold_reflection macroWordReverse (macroWordReverse_involutive 3) _ _ _ hs]

theorem macroWord_length (l : List Macro) : (macroWord l).length = 3 * l.length := by
  induction l with
  | nil => simp [macroWord]
  | cons a l ih =>
    change (List.ofFn a ++ macroWord l).length = _
    simp only [List.length_append, List.length_ofFn, List.length_cons, ih]
    omega

private theorem ofFn_macroWordReverse (a : Macro) :
    List.ofFn (macroWordReverse a) = (List.ofFn a).reverse := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
  unfold macroWordReverse
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]

theorem macroWord_reflected (l : List Macro) :
    macroWord (reflectedMacros macroWordReverse l) = (macroWord l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reflectedMacros_cons]
    change macroWord (reflectedMacros macroWordReverse l ++ [macroWordReverse a]) =
      (List.ofFn a ++ macroWord l).reverse
    rw [List.reverse_append, ← ih]
    unfold macroWord
    rw [List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ofFn_macroWordReverse]

theorem macroSelected_append (s u v : List Macro) :
    macroSelected s (u ++ v) =
      macroSelected s u ++ macroSelected (macroStack s u) v := by
  induction u generalizing s with
  | nil => simp [macroSelected, macroStack]
  | cons a u ih => simp [macroSelected, macroStack_cons, ih, List.append_assoc]

theorem macroSelected_length_le (s l : List Macro) : (macroSelected s l).length ≤ l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have H := ih (mirrorMacroStep macroWordReverse a s).1
    simp only [macroSelected, List.length_append, List.length_cons]
    unfold emitted
    split <;> simp only [List.length_nil, List.length_cons] <;> omega

theorem macroPops_le_length (s l : List Macro) : macroPops s l ≤ l.length := by
  induction l generalizing s with
  | nil => simp [macroPops]
  | cons a l ih =>
    rw [macroPops_cons]
    have H := ih (mirrorMacroStep macroWordReverse a s).1
    cases (mirrorMacroStep macroWordReverse a s).2 <;> simp <;> omega

theorem excess_abs_le_length (w : Word) : |(excess w : ℝ)| ≤ (w.length : ℝ) := by
  have h : ((w.count 0 : ℕ) : ℝ) ≤ (w.length : ℝ) := by
    exact_mod_cast (List.count_le_length (a := (0 : Bit)) (l := w))
  rw [abs_le]
  push_cast [excess]
  constructor <;> linarith

private theorem emitted_count_zero_of_push (a : Macro) (s : List Macro)
    (h : ¬ s.head? = some (macroWordReverse a)) :
    (emitted (mirrorMacroStep macroWordReverse a s).1 (macroWordReverse a)).count 0 =
      if a (2 : Fin 3) = 0 then 1 else 0 := by
  have hrev : macroWordReverse a 0 = a (2 : Fin 3) := rfl
  rw [mirrorMacroStep, ite_eq_right h]
  by_cases E : a (2 : Fin 3) = 0 <;> simp [emitted, keepStack, hrev, E]

private theorem emitted_count_one_of_push (a : Macro) (s : List Macro)
    (h : ¬ s.head? = some (macroWordReverse a)) :
    (emitted (mirrorMacroStep macroWordReverse a s).1 (macroWordReverse a)).count 1 = 0 := by
  have hrev : macroWordReverse a 0 = a (2 : Fin 3) := rfl
  rw [mirrorMacroStep, ite_eq_right h]
  by_cases E : a (2 : Fin 3) = 0 <;> simp [emitted, keepStack, hrev, E]

private theorem emitted_count_le_one (s : List Macro) (a : Macro) (b : Bit) :
    (emitted s a).count b ≤ 1 := by
  apply List.count_le_length.trans
  unfold emitted
  split <;> simp

theorem reflected_selection_counts (s l : List Macro)
    (hs : reducedMirrorStack macroWordReverse s) :
    let r := macroSelected (macroStack s l) (reflectedMacros macroWordReverse l)
    endsZero l ≤ r.count 0 + macroPops s l ∧ r.count 1 ≤ macroPops s l := by
  induction l generalizing s with
  | nil => simp [endsZero, reflectedMacros, macroSelected, macroPops]
  | cons a l ih =>
    let z := (mirrorMacroStep macroWordReverse a s).1
    have hz : reducedMirrorStack macroWordReverse z :=
      mirrorMacroStep_reduced macroWordReverse a s hs
    obtain ⟨h0,h1⟩ := ih z hz
    change endsZero (a :: l) ≤
        (macroSelected (macroStack s (a :: l)) (reflectedMacros macroWordReverse (a :: l))).count 0
          + macroPops s (a :: l) ∧
      (macroSelected (macroStack s (a :: l)) (reflectedMacros macroWordReverse (a :: l))).count 1
        ≤ macroPops s (a :: l)
    rw [macroStack_cons, reflectedMacros_cons, macroSelected_append, macroStack_reflection _ _ hz,
      macroPops_cons]
    simp only [macroSelected, List.append_nil, List.count_append, endsZero,
      List.countP_cons, decide_eq_true_eq]
    dsimp only [z] at h0 h1
    unfold endsZero at h0
    dsimp only [z]
    by_cases E : s.head? = some (macroWordReverse a)
    · have H : (mirrorMacroStep macroWordReverse a s).2.toNat = 1 := by
        simp [mirrorMacroStep, E]
      have B := emitted_count_le_one z (macroWordReverse a) 1
      dsimp only [z] at B
      rw [H]
      constructor
      · split <;> omega
      · omega
    · rw [emitted_count_zero_of_push a s E, emitted_count_one_of_push a s E]
      have H : (mirrorMacroStep macroWordReverse a s).2.toNat = 0 := by
        simp [mirrorMacroStep, E]
      rw [H]
      constructor <;> omega

private theorem binary_count_length (w : Word) : w.count 0 + w.count 1 = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : a = 0 ∨ a = 1 := by
      have hlt := a.isLt
      have E : a.val = 0 ∨ a.val = 1 := by omega
      exact E.imp Fin.ext Fin.ext
    rcases h with rfl | rfl <;> simp <;> omega

theorem excess_append (u v : Word) : excess (u ++ v) = excess u + excess v := by
  simp only [excess, List.count_append, List.length_append, Nat.cast_add]
  omega

theorem stage_selection_counts (l : List Macro) :
    endsZero l ≤ (stageOutput l).length + macroPops [] l ∧
    (stageOutput l).length ≤ 2 * l.length ∧
    (endsZero l : ℤ) + excess (macroSelected [] l) - 2 * (macroPops [] l : ℤ)
      ≤ excess (stageOutput l) := by
  have hz : reducedMirrorStack macroWordReverse ([] : List Macro) := trivial
  obtain ⟨h0,h1⟩ := reflected_selection_counts [] l hz
  let r := macroSelected (macroStack [] l) (reflectedMacros macroWordReverse l)
  change endsZero l ≤ r.count 0 + macroPops [] l at h0
  change r.count 1 ≤ macroPops [] l at h1
  have H : stageOutput l = macroSelected [] l ++ r := macroSelected_append [] l _
  refine ⟨?_, ?_, ?_⟩
  · rw [H, List.length_append]
    have he : r.count 0 ≤ r.length := List.count_le_length
    omega
  · unfold stageOutput
    rw [← reflectedPair_length macroWordReverse l]
    exact macroSelected_length_le [] _
  · rw [H, excess_append]
    have he := binary_count_length r
    unfold excess
    omega

theorem stage_selection_rates (l : List Macro) (η : ℝ)
    (hp : (macroPops [] l : ℝ) ≤ (l.length : ℝ) / 8 + η)
    (hD : |firstExcess l| ≤ η)
    (hE : (l.length : ℝ) / 2 - η ≤ (endsZero l : ℝ)) :
    (3/8 : ℝ) * (l.length : ℝ) - 2 * η ≤ ((stageOutput l).length : ℝ) ∧
    (stageOutput l).length ≤ 2 * l.length ∧
    9 * ((stageOutput l).length : ℝ) ≤
      16 * ((stageOutput l).count 0 : ℝ) + 32 * η := by
  obtain ⟨h0,h1,h2⟩ := stage_selection_counts l
  have hz : (endsZero l : ℝ) ≤ ((stageOutput l).length : ℝ) + (macroPops [] l : ℝ) := by
    exact_mod_cast h0
  have hl : ((stageOutput l).length : ℝ) ≤ 2 * (l.length : ℝ) := by exact_mod_cast h1
  have hx : (endsZero l : ℝ) + firstExcess l - 2 * (macroPops [] l : ℝ)
      ≤ 2 * ((stageOutput l).count 0 : ℝ) - ((stageOutput l).length : ℝ) := by
    have E : ((endsZero l : ℤ) : ℝ) + (excess (macroSelected [] l) : ℝ)
        - 2 * ((macroPops [] l : ℤ) : ℝ) ≤ (excess (stageOutput l) : ℝ) := by
      exact_mod_cast h2
    unfold firstExcess
    push_cast [excess] at E
    simpa only [excess, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using E
  have he := (abs_le.mp hD).1
  exact ⟨by linarith, h1, by linarith⟩

end Agafonov.Algthermo.Storage.ContextFreeSelection
