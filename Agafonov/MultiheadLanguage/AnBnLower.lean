-- Agafonov/MultiheadLanguage/AnBnLower.lean
module
public import Agafonov.MultiheadLanguage.DefinitionFive
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic
@[expose] public section

/-!
# The one-head lower bound for equal unary blocks

Duris, Kralovic and Pardubska, "Tight hierarchy of data-independent
multi-head automata", Journal of Computer and System Sciences 114
(2020), Theorem 7, case h = 1.

A one-head view contains only the letter under that head: its
coincidence component is constantly true. A run on a^n b^n must
reach the first b-cell. Among q+1 such runs, two first-arrival
states agree. Keeping the prefix of the longer run and shifting the
suffix of the shorter run accepts a^m b^n with m > n.
-/

namespace Agafonov.MultiheadLanguage

/-- The word consisting of n zeroes followed by m ones. -/
private def anbnWord (n m : ℕ) : List (Fin 2) :=
  List.replicate n 0 ++ List.replicate m 1

/-- In a one-head view, equality of the observed letter determines
the entire view, even when coincidence sensing is enabled. -/
private theorem observe_oneHead_eq {q : ℕ} {w v : List (Fin 2)}
    {c d : Config 1 q} (hletter : w[c.pos 0]? = v[d.pos 0]?) :
    observe true w c = observe true v d := by
  unfold observe
  refine congrArg₂ View.mk ?_ ?_
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact hletter
  · funext i
    funext j
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    subst j
    simp

/-- A single head never moves left. -/
private theorem oneHeadStep_pos_mono {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w : List (Fin 2)}
    {c d : Config 1 q} (hstep : Step true A w c d) :
    c.pos 0 ≤ d.pos 0 := by
  rcases hstep with ⟨_, a, _, _, hpos, _⟩
  rw [hpos 0]
  omega

/-- A single step advances its head by at most one cell. -/
private theorem oneHeadStep_pos_le_succ {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w : List (Fin 2)}
    {c d : Config 1 q} (hstep : Step true A w c d) :
    d.pos 0 ≤ c.pos 0 + 1 := by
  rcases hstep with ⟨_, a, _, _, hpos, _⟩
  rw [hpos 0]
  cases hbit : a.2 0 <;> simp

/-- The target of a step is at or before the endmarker. -/
private theorem oneHeadStep_pos_bound {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w : List (Fin 2)}
    {c d : Config 1 q} (hstep : Step true A w c d) :
    d.pos 0 ≤ w.length := by
  rcases hstep with ⟨_, _, _, _, _, hbound⟩
  exact hbound 0

/-- Head positions are monotone along a finite computation. -/
private theorem oneHeadReach_pos_mono {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w : List (Fin 2)}
    {c d : Config 1 q}
    (hreach : Relation.ReflTransGen (Step true A w) c d) :
    c.pos 0 ≤ d.pos 0 := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head x y hxy hrest ih =>
      exact (oneHeadStep_pos_mono A hxy).trans ih

/-- Every configuration reached from a position within the word
remains within the endmarker. -/
private theorem oneHeadReach_pos_bound {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w : List (Fin 2)}
    {c d : Config 1 q}
    (hreach : Relation.ReflTransGen (Step true A w) c d)
    (hstart : c.pos 0 ≤ w.length) :
    d.pos 0 ≤ w.length := by
  revert hstart
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro hstart
      exact hstart
  | @head x y hxy _hrest ih =>
      intro hstart
      exact ih (oneHeadStep_pos_bound A hxy)

/-- A step can be replayed on another word when the observed letter
is unchanged and its target remains within the new endmarker. -/
private theorem oneHeadStep_congr {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w v : List (Fin 2)}
    {c d : Config 1 q}
    (hletter : w[c.pos 0]? = v[c.pos 0]?)
    (hbound : d.pos 0 ≤ v.length)
    (hstep : Step true A w c d) :
    Step true A v c d := by
  have hview := observe_oneHead_eq (q := q) hletter
  rcases hstep with ⟨hhalt, a, ha, hstate, hpos, _⟩
  refine ⟨hhalt, a, ?_, hstate, hpos, ?_⟩
  · rw [← hview]
    exact ha
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact hbound

/-- Replay a whole computation when every position it visits has
the same letter on the two words. The target bound is checked against
the new word, not inferred from equality of word lengths. -/
private theorem oneHeadReach_congr {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w v : List (Fin 2)}
    {c d : Config 1 q}
    (hreach : Relation.ReflTransGen (Step true A w) c d)
    (hbound : d.pos 0 ≤ v.length)
    (hletter : ∀ p, p ≤ d.pos 0 → w[p]? = v[p]?) :
    Relation.ReflTransGen (Step true A v) c d := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head x y hxy hrest ih =>
      have hy : y.pos 0 ≤ d.pos 0 := oneHeadReach_pos_mono A hrest
      have hx : x.pos 0 ≤ d.pos 0 :=
        (oneHeadStep_pos_mono A hxy).trans hy
      exact Relation.ReflTransGen.head
        (oneHeadStep_congr A (hletter _ hx) (hy.trans hbound) hxy) ih

/-- Shift every one-head position by a fixed nonnegative offset. -/
private def shiftConfig {q : ℕ} (δ : ℕ) (c : Config 1 q) : Config 1 q :=
  ⟨c.state, fun _ => c.pos 0 + δ⟩

/-- A single transition is preserved by shifting the tape suffix
and the head position by the same offset. -/
private theorem oneHeadStep_shift {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w v : List (Fin 2)}
    (δ : ℕ) (hlen : v.length = w.length + δ)
    {c d : Config 1 q}
    (hletter : w[c.pos 0]? = v[c.pos 0 + δ]?)
    (hstep : Step true A w c d) :
    Step true A v (shiftConfig δ c) (shiftConfig δ d) := by
  have hview : observe true w c =
      observe true v (shiftConfig δ c) := by
    apply observe_oneHead_eq
    simpa [shiftConfig] using hletter
  rcases hstep with ⟨hhalt, a, ha, hstate, hpos, hbound⟩
  refine ⟨hhalt, a, ?_, hstate, ?_, ?_⟩
  · rw [← hview]
    exact ha
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change d.pos 0 + δ = c.pos 0 + δ + (a.2 0).toNat
    rw [hpos 0]
    omega
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change d.pos 0 + δ ≤ v.length
    have hb0 := hbound 0
    rw [hlen]
    omega

/-- A finite computation in a suffix can be shifted to the
corresponding suffix of a longer word. -/
private theorem oneHeadReach_shift {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w v : List (Fin 2)}
    (δ : ℕ) (hlen : v.length = w.length + δ)
    {c d : Config 1 q}
    (hreach : Relation.ReflTransGen (Step true A w) c d)
    (lo : ℕ) (hlo : lo ≤ c.pos 0)
    (hletter : ∀ p, lo ≤ p → p ≤ d.pos 0 →
      w[p]? = v[p + δ]?) :
    Relation.ReflTransGen (Step true A v)
      (shiftConfig δ c) (shiftConfig δ d) := by
  revert lo hlo hletter
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro lo hlo hletter
      exact Relation.ReflTransGen.refl
  | @head x y hxy hrest ih =>
      intro lo hlo hletter
      have hy : y.pos 0 ≤ d.pos 0 := oneHeadReach_pos_mono A hrest
      have hx : x.pos 0 ≤ d.pos 0 :=
        (oneHeadStep_pos_mono A hxy).trans hy
      exact Relation.ReflTransGen.head
        (oneHeadStep_shift A δ hlen (hletter _ hlo hx) hxy)
        (ih lo (hlo.trans (oneHeadStep_pos_mono A hxy)) hletter)

/-- Split a computation at the first configuration whose head
position is at least n. Since a step moves by at most one, that
configuration is exactly at n. -/
private theorem oneHeadReach_firstArrival {q : ℕ}
    (A : Machine (Fin 2) 1 q) {w : List (Fin 2)}
    {c d : Config 1 q}
    (hreach : Relation.ReflTransGen (Step true A w) c d)
    (n : ℕ) (hstart : c.pos 0 < n) (hend : n ≤ d.pos 0) :
    ∃ e, Relation.ReflTransGen (Step true A w) c e ∧
      e.pos 0 = n ∧ Relation.ReflTransGen (Step true A w) e d := by
  revert hstart
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro hstart
      omega
  | @head x y hxy hrest ih =>
      intro hstart
      by_cases hy : n ≤ y.pos 0
      · have hmono := oneHeadStep_pos_mono A hxy
        have hstep := oneHeadStep_pos_le_succ A hxy
        have heq : y.pos 0 = n := by omega
        exact ⟨y, Relation.ReflTransGen.single hxy, heq, hrest⟩
      · have hylt : y.pos 0 < n := by omega
        obtain ⟨e, hpre, he, hpost⟩ := ih hylt
        exact ⟨e, Relation.ReflTransGen.head hxy hpre, he, hpost⟩

/-- The first b-cell of a^n b^m is at position n. -/
private theorem anbnWord_at_left (n m p : ℕ) (hp : p < n) :
    (anbnWord n m)[p]? = some 0 := by
  unfold anbnWord
  rw [List.getElem?_append_left (by simpa only [List.length_replicate] using hp)]
  simp [hp]

/-- Read a position in the second block of a^n b^m by its offset
from the start of that block. -/
private theorem anbnWord_at_right (n m p : ℕ) :
    (anbnWord n m)[n + p]? = (List.replicate m (1 : Fin 2))[p]? := by
  unfold anbnWord
  rw [List.getElem?_append_right (by
    simp only [List.length_replicate]
    omega)]
  simp

/-- The first cell of a nonempty second block is one. -/
private theorem anbnWord_at_boundary (n m : ℕ) (hm : 0 < m) :
    (anbnWord n m)[n]? = some 1 := by
  simpa [hm] using anbnWord_at_right n m 0

/-- A word with two positive, unequal block lengths is not in a^n b^n. -/
private theorem anbnWord_not_mem (n m : ℕ)
    (_hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) :
    anbnWord n m ∉ langAnBn := by
  intro hmem
  change ∃ r, 1 ≤ r ∧ anbnWord n m = anbnWord r r at hmem
  rcases hmem with ⟨r, hr, heq⟩
  have hrpos : 0 < r := by omega
  have h01 : (some (1 : Fin 2) : Option (Fin 2)) ≠ some 0 := by decide
  have hEqN := congrArg (fun z : List (Fin 2) => z[n]?) heq
  rw [anbnWord_at_boundary n m hm] at hEqN
  by_cases hnr : n < r
  · rw [anbnWord_at_left r r n hnr] at hEqN
    exact h01 hEqN
  · have hrle : r ≤ n := by omega
    have hEqR := congrArg (fun z : List (Fin 2) => z[r]?) heq
    rw [anbnWord_at_boundary r r hrpos] at hEqR
    by_cases hrn : r < n
    · rw [anbnWord_at_left n m r hrn] at hEqR
      exact h01.symm hEqR
    · have hnle : n ≤ r := by omega
      have hlen := congrArg List.length heq
      simp [anbnWord] at hlen
      omega

/-- An accepting run on a^n b^n must reach the first b-cell.
Otherwise every observed letter is zero, and the same run accepts
a^n b^(n+1). -/
private theorem anbn_reach_middle {q : ℕ}
    (A : Machine (Fin 2) 1 q)
    (hA : language true A = langAnBn) (n : ℕ) (hn : 0 < n)
    {d : Config 1 q}
    (hreach : Relation.ReflTransGen (Step true A (anbnWord n n))
      (initial A) d)
    (hhalt : A.halt d.state = some true) :
    n ≤ d.pos 0 := by
  by_contra hnot
  have hsmall : d.pos 0 < n := by omega
  have hbound : d.pos 0 ≤ (anbnWord n (n + 1)).length := by
    simp only [anbnWord, List.length_append, List.length_replicate]
    omega
  have hletter : ∀ p, p ≤ d.pos 0 →
      (anbnWord n n)[p]? = (anbnWord n (n + 1))[p]? := by
    intro p hp
    have hp' : p < n := lt_of_le_of_lt hp hsmall
    rw [anbnWord_at_left n n p hp', anbnWord_at_left n (n + 1) p hp']
  have hbadReach := oneHeadReach_congr A hreach hbound hletter
  have hbadAccept : Accepts true A (anbnWord n (n + 1)) :=
    ⟨d, hbadReach, hhalt⟩
  have hbadMem : anbnWord n (n + 1) ∈ langAnBn := by
    have hmem : anbnWord n (n + 1) ∈ language true A := hbadAccept
    rw [hA] at hmem
    exact hmem
  exact anbnWord_not_mem n (n + 1) hn (by omega) (by omega) hbadMem

/-- A first-arrival configuration separates an accepting computation
into a prefix ending at n and an accepting suffix beginning there. -/
private structure AnBnArrival {q : ℕ}
    (A : Machine (Fin 2) 1 q) (n : ℕ) where
  cut : Config 1 q
  before : Relation.ReflTransGen (Step true A (anbnWord n n)) (initial A) cut
  cut_pos : cut.pos 0 = n
  after : ∃ d, Relation.ReflTransGen (Step true A (anbnWord n n)) cut d ∧
    A.halt d.state = some true

/-- Every accepted equal-block word has a first-arrival decomposition. -/
private theorem anbnArrival_nonempty {q : ℕ}
    (A : Machine (Fin 2) 1 q)
    (hA : language true A = langAnBn) (n : ℕ) (hn : 0 < n)
    (hacc : Accepts true A (anbnWord n n)) :
    Nonempty (AnBnArrival A n) := by
  rcases hacc with ⟨d, hreach, hhalt⟩
  have hmiddle := anbn_reach_middle A hA n hn hreach hhalt
  have hstart : (initial A).pos 0 < n := by
    simpa [initial] using hn
  obtain ⟨cut, hbefore, hcut, hafter⟩ :=
    oneHeadReach_firstArrival A hreach n hstart hmiddle
  exact ⟨⟨cut, hbefore, hcut, ⟨d, hafter, hhalt⟩⟩⟩

/-- The suffix of a^n b^n agrees, after shifting by m-n, with the
suffix of a^m b^n beginning at position m. The endmarker is included. -/
private theorem anbnWord_suffix_letter (n m p : ℕ)
    (hnm : n ≤ m) (hp : n ≤ p) (hp' : p ≤ n + n) :
    (anbnWord n n)[p]? = (anbnWord m n)[p + (m - n)]? := by
  by_cases hlt : p < n + n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
    have hrlt : r < n := by omega
    have hidx : n + r + (m - n) = m + r := by omega
    rw [anbnWord_at_right n n r, hidx, anbnWord_at_right m n r]
  · have hpEq : p = n + n := by omega
    subst p
    have hidx : n + n + (m - n) = m + n := by omega
    rw [anbnWord_at_right n n n, hidx, anbnWord_at_right m n n]

/-- Two equal-block runs whose first-arrival states agree splice into
an accepting run on a^m b^n with m > n. -/
private theorem anbn_splice_false {q : ℕ}
    (A : Machine (Fin 2) 1 q)
    (hA : language true A = langAnBn)
    (n m : ℕ) (hn : 0 < n) (hnm : n < m)
    (small : AnBnArrival A n) (large : AnBnArrival A m)
    (hstate : large.cut.state = small.cut.state) : False := by
  obtain ⟨terminal, hafter, hhalt⟩ := small.after
  have hprefixBound : large.cut.pos 0 ≤ (anbnWord m n).length := by
    rw [large.cut_pos]
    simp only [anbnWord, List.length_append, List.length_replicate]
    omega
  have hprefixLetters : ∀ p, p ≤ large.cut.pos 0 →
      (anbnWord m m)[p]? = (anbnWord m n)[p]? := by
    intro p hp
    rw [large.cut_pos] at hp
    by_cases hlt : p < m
    · rw [anbnWord_at_left m m p hlt, anbnWord_at_left m n p hlt]
    · have hpEq : p = m := by omega
      subst p
      exact (anbnWord_at_boundary m m (by omega)).trans
        (anbnWord_at_boundary m n hn).symm
  have hprefix := oneHeadReach_congr A large.before hprefixBound hprefixLetters
  have hstartBound : small.cut.pos 0 ≤ (anbnWord n n).length := by
    rw [small.cut_pos]
    simp only [anbnWord, List.length_append, List.length_replicate]
    omega
  have hendBound := oneHeadReach_pos_bound A hafter hstartBound
  have hshiftLength : (anbnWord m n).length =
      (anbnWord n n).length + (m - n) := by
    simp only [anbnWord, List.length_append, List.length_replicate]
    omega
  have hshiftLetters : ∀ p, n ≤ p → p ≤ terminal.pos 0 →
      (anbnWord n n)[p]? = (anbnWord m n)[p + (m - n)]? := by
    intro p hpLo hpHi
    have hpBound : p ≤ n + n := by
      have h := hpHi.trans hendBound
      simpa only [anbnWord, List.length_append, List.length_replicate] using h
    exact anbnWord_suffix_letter n m p (Nat.le_of_lt hnm) hpLo hpBound
  have hlo : n ≤ small.cut.pos 0 := by
    simp [small.cut_pos]
  have hshift := oneHeadReach_shift A (m - n) hshiftLength hafter
    n hlo hshiftLetters
  have hjoin : shiftConfig (m - n) small.cut = large.cut := by
    change Config.mk small.cut.state
      (fun _ : Fin 1 => small.cut.pos 0 + (m - n)) =
      Config.mk large.cut.state large.cut.pos
    rw [Config.mk.injEq]
    refine ⟨hstate.symm, ?_⟩
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rw [small.cut_pos, large.cut_pos]
    omega
  rw [hjoin] at hshift
  have haccepted : Accepts true A (anbnWord m n) :=
    ⟨shiftConfig (m - n) terminal, hprefix.trans hshift, hhalt⟩
  have hmem : anbnWord m n ∈ langAnBn := by
    have hword : anbnWord m n ∈ language true A := haccepted
    rw [hA] at hword
    exact hword
  exact anbnWord_not_mem m n (by omega) (by omega) (by omega) hmem

/-- No one-head machine recognizes a^n b^n. -/
theorem anbn_lower : anbnLowerStatement := by
  change ¬ ∃ q : ℕ, ∃ A : Machine (Fin 2) 1 q,
    language true A = langAnBn
  rintro ⟨q, A, hA⟩
  have hacc (i : Fin (q + 1)) :
      Accepts true A (anbnWord (i.val + 1) (i.val + 1)) := by
    have hmem : anbnWord (i.val + 1) (i.val + 1) ∈ langAnBn := by
      refine ⟨i.val + 1, ?_, rfl⟩
      omega
    rw [← hA] at hmem
    exact hmem
  let arrivals : (i : Fin (q + 1)) → AnBnArrival A (i.val + 1) :=
    fun i => Classical.choice
      (anbnArrival_nonempty A hA (i.val + 1) (by omega) (hacc i))
  let stateAt : Fin (q + 1) → Fin q := fun i => (arrivals i).cut.state
  have hnot : ¬ Function.Injective stateAt :=
    Fintype.not_injective_of_card_lt stateAt (by simp)
  obtain ⟨i, j, hstate, hne⟩ := Function.not_injective_iff.mp hnot
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hval : i.val < j.val := hij
    exact anbn_splice_false A hA (i.val + 1) (j.val + 1)
      (by omega) (by omega) (arrivals i) (arrivals j) hstate.symm
  · have hval : j.val < i.val := hji
    exact anbn_splice_false A hA (j.val + 1) (i.val + 1)
      (by omega) (by omega) (arrivals j) (arrivals i) hstate

end Agafonov.MultiheadLanguage
