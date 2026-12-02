-- Agafonov/MultiheadLanguage/SepLowerPairs.lean
import Agafonov.MultiheadLanguage.DefinitionFive
import Agafonov.MultiheadLanguage.DataIndependent
import Agafonov.MultiheadLanguage.Splice
import Agafonov.MultiheadLanguage.PatternBound
import Agafonov.YaoRivest.NestedPairs
import Agafonov.YaoRivest.PatternCounting
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic

/-!
# Uniform uncovered pairs for the separated-run language

Duris, Kralovic and Pardubska (2020), Theorem 17, proof of the lower
bound. We use p = C(h,2)+2 blocks on each side of the centre, each
of width 2d. The active binary run occupies the first d cells of
each selected block. Thus the central adjacent blocks still have d
blank cells between their active runs.
-/

namespace Agafonov.MultiheadLanguage

open Agafonov.YaoRivest

/-- The number of mirrored block pairs used against h heads. -/
def sepPairCount (h : ℕ) : ℕ := h.choose 2 + 2

/-- The total length of the separated-run witness. -/
def sepTotalLength (h d : ℕ) : ℕ := 4 * sepPairCount h * d

/-- The first active binary interval starts at the beginning of block a. -/
def sepLeftStart (d a : ℕ) : ℕ := 2 * a * d

/-- The second active binary interval is in the mirrored block. -/
def sepRightStart (h d a : ℕ) : ℕ :=
  2 * d * (2 * sepPairCount h - 1 - a)

/-- The blank gap between the two active binary intervals. -/
def sepGapLength (h d a : ℕ) : ℕ :=
  sepRightStart h d a - (sepLeftStart d a + d)

/-- The trailing blank padding after the second active binary interval. -/
def sepTailLength (h d a : ℕ) : ℕ :=
  sepTotalLength h d - (sepRightStart h d a + d)

/-- The number of pairs is strictly larger than the number of head pairs. -/
theorem sepPairCount_gt_choose (h : ℕ) :
    h.choose 2 < sepPairCount h := by
  simp [sepPairCount]

/-- The first active interval ends no later than the beginning of the mirrored block. -/
theorem sepLeftEnd_le_right (h d a : ℕ) (ha : a < sepPairCount h) :
    sepLeftStart d a + d ≤ sepRightStart h d a := by
  have hblock : a + 1 ≤ 2 * sepPairCount h - 1 - a := by
    dsimp [sepPairCount] at ha ⊢
    omega
  calc
    sepLeftStart d a + d = (2 * a + 1) * d := by
      simp only [sepLeftStart]
      ring
    _ ≤ 2 * (a + 1) * d := by
      exact Nat.mul_le_mul_right d (by omega)
    _ ≤ 2 * (2 * sepPairCount h - 1 - a) * d :=
      Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hblock)
    _ = sepRightStart h d a := by
      simp only [sepRightStart]
      ring

/-- The second active interval ends before the end of the whole input. -/
theorem sepRightEnd_le_total (h d a : ℕ) (ha : a < sepPairCount h) :
    sepRightStart h d a + d ≤ sepTotalLength h d := by
  have hblock : 2 * sepPairCount h - 1 - a ≤ 2 * sepPairCount h - 1 := by
    omega
  have hmul := Nat.mul_le_mul_left (2 * d) hblock
  have hcalc : 2 * d * (2 * sepPairCount h - 1) + d ≤
      4 * sepPairCount h * d := by
    have hq : 2 * sepPairCount h - 1 + 1 = 2 * sepPairCount h := by omega
    have hdle : d ≤ 2 * d := by omega
    calc
      2 * d * (2 * sepPairCount h - 1) + d ≤
          2 * d * (2 * sepPairCount h - 1) + 2 * d :=
        add_le_add le_rfl hdle
      _ = 2 * d * ((2 * sepPairCount h - 1) + 1) := by ring
      _ = 2 * d * (2 * sepPairCount h) := by rw [hq]
      _ = 4 * sepPairCount h * d := by ring
  change 2 * d * (2 * sepPairCount h - 1 - a) + d ≤
    4 * sepPairCount h * d
  exact (add_le_add hmul le_rfl).trans hcalc

/-- The blank gap is nonempty, including for the central pair. -/
theorem sepGapLength_pos (h d a : ℕ) (hd : 0 < d)
    (ha : a < sepPairCount h) : 0 < sepGapLength h d a := by
  have hblock : a + 1 ≤ 2 * sepPairCount h - 1 - a := by
    dsimp [sepPairCount] at ha ⊢
    omega
  have hlt : 2 * a * d + d <
      2 * d * (2 * sepPairCount h - 1 - a) := by
    calc
      2 * a * d + d = (2 * a + 1) * d := by ring
      _ < 2 * (a + 1) * d :=
        Nat.mul_lt_mul_of_pos_right (by omega) hd
      _ ≤ 2 * (2 * sepPairCount h - 1 - a) * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hblock)
      _ = 2 * d * (2 * sepPairCount h - 1 - a) := by ring
  exact Nat.sub_pos_of_lt (by simpa [sepLeftStart, sepRightStart] using hlt)

/-- There is positive trailing blank padding after the second run. -/
theorem sepTailLength_pos (h d a : ℕ) (hd : 0 < d)
    (ha : a < sepPairCount h) : 0 < sepTailLength h d a := by
  have hblock : sepPairCount h ≤ 2 * sepPairCount h - 1 - a := by
    omega
  have hmul := Nat.mul_le_mul_left (2 * d) hblock
  have hp : 1 ≤ sepPairCount h := by
    dsimp [sepPairCount]
    omega
  have hdp : d ≤ d * sepPairCount h := by
    calc
      d = d * 1 := by simp
      _ ≤ d * sepPairCount h := Nat.mul_le_mul_left d hp
  have hdpPos : 0 < d * sepPairCount h :=
    Nat.mul_pos hd (by omega)
  have hsmall : d < 2 * d * sepPairCount h := by
    have hlt : d < d * sepPairCount h + d * sepPairCount h := by omega
    calc
      d < d * sepPairCount h + d * sepPairCount h := hlt
      _ = 2 * d * sepPairCount h := by ring
  have htotal :
      2 * d * (2 * sepPairCount h - 1 - a) + d <
        4 * sepPairCount h * d := by
    have hb : (2 * sepPairCount h - 1 - a) + 1 ≤ 2 * sepPairCount h := by omega
    have hm := Nat.mul_le_mul_left (2 * d) hb
    nlinarith [hm, hd]
  exact Nat.sub_pos_of_lt (by simpa [sepRightStart, sepTotalLength] using htotal)

/-- The gap length restores the right endpoint from the left endpoint. -/
theorem sepGap_add (h d a : ℕ) (ha : a < sepPairCount h) :
    sepLeftStart d a + d + sepGapLength h d a = sepRightStart h d a := by
  change sepLeftStart d a + d +
    (sepRightStart h d a - (sepLeftStart d a + d)) = sepRightStart h d a
  calc
    sepLeftStart d a + d +
        (sepRightStart h d a - (sepLeftStart d a + d)) =
      (sepRightStart h d a - (sepLeftStart d a + d)) +
        (sepLeftStart d a + d) := Nat.add_comm _ _
    _ = sepRightStart h d a :=
      Nat.sub_add_cancel (sepLeftEnd_le_right h d a ha)

/-- The tail length restores the total input length. -/
theorem sepTail_add (h d a : ℕ) (ha : a < sepPairCount h) :
    sepRightStart h d a + d + sepTailLength h d a = sepTotalLength h d := by
  change sepRightStart h d a + d +
    (sepTotalLength h d - (sepRightStart h d a + d)) = sepTotalLength h d
  calc
    sepRightStart h d a + d +
        (sepTotalLength h d - (sepRightStart h d a + d)) =
      (sepTotalLength h d - (sepRightStart h d a + d)) +
        (sepRightStart h d a + d) := Nat.add_comm _ _
    _ = sepTotalLength h d :=
      Nat.sub_add_cancel (sepRightEnd_le_total h d a ha)

/-- A Boolean bit represented by one of the two nonblank letters. -/
def sepLetter (b : Bool) : Fin 3 := if b then 1 else 0

/-- The binary word carried by one active interval. -/
def sepBits {d : ℕ} (u : Fin d → Bool) : List (Fin 3) :=
  List.ofFn (fun i : Fin d => sepLetter (u i))

@[simp] theorem sepBits_length {d : ℕ} (u : Fin d → Bool) :
    (sepBits u).length = d := by
  simp [sepBits]

/-- Every bit cell is one of the two nonblank letters. -/
theorem sepLetter_ne_blank (b : Bool) : sepLetter b ≠ (2 : Fin 3) := by
  cases b <;> decide

/-- Every letter of a binary payload is nonblank. -/
theorem sepBits_no_blank {d : ℕ} (u : Fin d → Bool) :
    ∀ x, x ∈ sepBits u → x ≠ (2 : Fin 3) := by
  intro x hx
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hx
  subst x
  have hi' : i < d := by simpa using hi
  have hget : (sepBits u)[i] = sepLetter (u ⟨i, hi'⟩) := by
    simp [sepBits]
  rw [hget]
  exact sepLetter_ne_blank (u ⟨i, hi'⟩)

/-- The left prefix contains the first binary run and the intervening blanks. -/
def sepPrefix (h d a : ℕ) (u : Fin d → Bool) : List (Fin 3) :=
  List.replicate (sepLeftStart d a) 2 ++
    (sepBits u ++ List.replicate (sepGapLength h d a) 2)

/-- The right suffix contains the second binary run and trailing blanks. -/
def sepSuffix (h d a : ℕ) (v : Fin d → Bool) : List (Fin 3) :=
  sepBits v ++ List.replicate (sepTailLength h d a) 2

/-- The two active binary runs in their mirrored blocks. -/
def sepWord (h d a : ℕ) (u v : Fin d → Bool) : List (Fin 3) :=
  sepPrefix h d a u ++ sepSuffix h d a v

/-- The prefix ends exactly at the start of the second active interval. -/
theorem sepPrefix_length (h d a : ℕ) (u : Fin d → Bool)
    (ha : a < sepPairCount h) :
    (sepPrefix h d a u).length = sepRightStart h d a := by
  simp [sepPrefix, sepBits_length]
  have hgap := sepGap_add h d a ha
  omega

/-- The constructed word has the intended total length. -/
theorem sepWord_length (h d a : ℕ) (u v : Fin d → Bool)
    (ha : a < sepPairCount h) :
    (sepWord h d a u v).length = sepTotalLength h d := by
  simp [sepWord, sepPrefix, sepSuffix, sepBits_length]
  have hgap := sepGap_add h d a ha
  have htail := sepTail_add h d a ha
  omega

/-- Every equal-pair word is in langSep. -/
theorem sepWord_yes_mem (h d a : ℕ) (hd : 0 < d)
    (ha : a < sepPairCount h) (u : Fin d → Bool) :
    sepWord h d a u u ∈ langSep := by
  have hne : sepBits u ≠ [] := by
    intro he
    have hlen := congrArg List.length he
    simp [sepBits_length] at hlen
    omega
  have hgap : 1 ≤ sepGapLength h d a :=
    Nat.succ_le_of_lt (sepGapLength_pos h d a hd ha)
  refine ⟨sepLeftStart d a, sepGapLength h d a, sepTailLength h d a,
    sepBits u, hne, sepBits_no_blank u, hgap, ?_⟩
  simp [sepWord, sepPrefix, sepSuffix, List.append_assoc]

/-- The coarsened position of a cell in the first half of a block is the block index. -/
theorem sepBlockIndex_eq {d b x : ℕ} (hd : 0 < d)
    (hlo : b * (2 * d) ≤ x) (hhi : x < b * (2 * d) + d) :
    x / (2 * d) = b := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hlo
  have helt : e < d := by omega
  have hden : 0 < 2 * d := by omega
  calc
    x / (2 * d) = (e + (2 * d) * b) / (2 * d) := by
      rw [he]
      congr 1
      ring
    _ = e / (2 * d) + b := Nat.add_mul_div_left e b hden
    _ = b := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Every padded run has a configuration at every time. -/
private theorem paddedReach_exists {α : Type} {h q : ℕ}
    (A : Machine α h q) (w : List α) :
    ∀ t, ∃ c, PaddedReach true A w t c := by
  intro t
  induction t with
  | zero =>
      exact ⟨initial A, rfl⟩
  | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases hs : ∃ e, Step true A w c e
      · obtain ⟨e, he⟩ := hs
        exact ⟨e, c, hc, Or.inl he⟩
      · refine ⟨c, c, hc, Or.inr ⟨rfl, ?_⟩⟩
        intro e he
        exact hs ⟨e, he⟩

/-- One padded transition never moves a head to the left. -/
private theorem step_pos_mono {α : Type} {h q : ℕ}
    (A : Machine α h q) (w : List α) {c d : Config h q}
    (hs : Step true A w c d) (i : Fin h) : c.pos i ≤ d.pos i := by
  rcases hs with ⟨_, a, _, _, hpos, _⟩
  rw [hpos i]
  omega

/-- Padded reachability preserves coordinatewise monotonicity in one step. -/
private theorem padded_step_pos_mono {α : Type} {h q : ℕ}
    (A : Machine α h q) (w : List α) {t : ℕ} {c : Config h q}
    (hc : PaddedReach true A w (t + 1) c) (i : Fin h) :
    ∃ d, PaddedReach true A w t d ∧ d.pos i ≤ c.pos i := by
  change ∃ d, PaddedReach true A w t d ∧
    (Step true A w d c ∨ (c = d ∧ ∀ e, ¬ Step true A w d e)) at hc
  rcases hc with ⟨d, hd, hs | ⟨heq, _⟩⟩
  · exact ⟨d, hd, step_pos_mono A w hs i⟩
  · subst c
    exact ⟨d, hd, le_rfl⟩

/-- The common data-independent schedule is coordinatewise nondecreasing. -/
private theorem schedule_mono {h q : ℕ}
    (A : Machine (Fin 3) h q)
    (N : ℕ) (f : ℕ → ℕ → Fin h → ℕ)
    (hf : ∀ (w : List (Fin 3)) (t : ℕ) (c : Config h q),
      PaddedReach true A w t c → ∀ i, c.pos i = f w.length t i) :
    ∀ t s, t ≤ s → ∀ i, f N t i ≤ f N s i := by
  let w : List (Fin 3) := List.replicate N 2
  have hw : w.length = N := by simp [w]
  have hstep (t : ℕ) (i : Fin h) : f N t i ≤ f N (t + 1) i := by
    obtain ⟨c, hc⟩ := paddedReach_exists A w (t + 1)
    obtain ⟨d, hd, hpos⟩ := padded_step_pos_mono A w hc i
    have h₁ := hf w t d hd i
    have h₂ := hf w (t + 1) c hc i
    rw [h₁, h₂, hw] at hpos
    exact hpos
  intro t s hts i
  induction s generalizing t with
  | zero =>
      have hzero : t = 0 := by omega
      subst t
      exact le_rfl
  | succ s ih =>
      by_cases hts' : t ≤ s
      · exact (ih t hts').trans (hstep s i)
      · have heq : t = s + 1 := by omega
        subst t
        exact le_rfl

/-- Some mirrored pair of blocks is missed by every pair of heads on the
common length-N padded trajectory. The chosen pair is independent of
the letters in the input. The schedule is the witness supplied by
data independence. -/
theorem exists_uncovered_sep_pair {h q : ℕ}
    (A : Machine (Fin 3) h q) (hDI : DataIndependent true A)
    (d : ℕ) (_hd : 0 < d) :
    ∃ a : ℕ, a < sepPairCount h ∧
      ∀ t (i j : Fin h), i ≠ j →
        ¬ ((Classical.choose hDI) (4 * sepPairCount h * d) t i / (2 * d) = a ∧
          (Classical.choose hDI) (4 * sepPairCount h * d) t j / (2 * d) =
            2 * sepPairCount h - 1 - a) := by
  classical
  let f := Classical.choose hDI
  have hf : ∀ (w : List (Fin 3)) (t : ℕ) (c : Config h q),
      PaddedReach true A w t c → ∀ i, c.pos i = f w.length t i :=
    Classical.choose_spec hDI
  let N := sepTotalLength h d
  let τ : ℕ → Fin h → ℕ := fun t i => f N t i / (2 * d)
  have hmono : ∀ t s, t ≤ s → ∀ i, τ t i ≤ τ s i := by
    intro t s hts i
    exact Nat.div_le_div_right (schedule_mono A N f hf t s hts i)
  have hlarge : h.choose 2 < sepPairCount h := sepPairCount_gt_choose h
  obtain ⟨a, ha, hmiss⟩ :=
    exists_uncovered h (sepPairCount h) τ hmono hlarge
  refine ⟨a, ha, ?_⟩
  intro t i j hij hpair
  apply hmiss
  exact ⟨t, i, j, hij,
    (by simpa [τ, N, sepTotalLength, f] using hpair.1),
    (by simpa [τ, N, sepTotalLength, f] using hpair.2)⟩

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.sepPairCount_gt_choose
#print axioms Agafonov.MultiheadLanguage.sepLeftEnd_le_right
#print axioms Agafonov.MultiheadLanguage.sepRightEnd_le_total
#print axioms Agafonov.MultiheadLanguage.sepGapLength_pos
#print axioms Agafonov.MultiheadLanguage.sepTailLength_pos
#print axioms Agafonov.MultiheadLanguage.sepGap_add
#print axioms Agafonov.MultiheadLanguage.sepTail_add
#print axioms Agafonov.MultiheadLanguage.sepBits_length
#print axioms Agafonov.MultiheadLanguage.sepBits_no_blank
#print axioms Agafonov.MultiheadLanguage.sepPrefix_length
#print axioms Agafonov.MultiheadLanguage.sepWord_length
#print axioms Agafonov.MultiheadLanguage.sepWord_yes_mem
#print axioms Agafonov.MultiheadLanguage.exists_uncovered_sep_pair
