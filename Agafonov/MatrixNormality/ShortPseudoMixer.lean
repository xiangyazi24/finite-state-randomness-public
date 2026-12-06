module
public import Agafonov.MatrixNormality.SupportBottomComponent
public import Agafonov.MatrixNormality.SupportReachabilityBound
public import Agafonov.MatrixNormality.PseudoMixingLengthBound
@[expose] public section

/-!
# A quantitative pseudo-mixing word for the bottom support component

The support automaton has one state for each subset of the m coordinates.
A shortest path between reachable states has length at most 2^m - 1.
The synchronizing construction of Lemma 23 processes the 2^m states one
at a time, appending one such shortened path at each stage. Lemma 25
then adds one return path and two component-transfer paths. The resulting
pseudo-mixing word has length at most 2^(2*m) + 2^(m+1) - 3.

This is the constructive length estimate used in the proof of Lemma 25
and the discussion of Theorem 36 in Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, pp. 17 and 19--20, 33.
-/

namespace Agafonov

open Selector

/-- In a finite deterministic selector, a reachable state can be
reached by a word shorter than the number of states. The proof deletes
the part of a shortest word between two equal states. -/
private theorem selector_reaches_short_word
    {α Q : Type*} [Fintype Q]
    (S : Selector α Q) (p r : Q)
    (hreach : S.Reaches p r) :
    ∃ w : List α, w.length < Fintype.card Q ∧ S.run p w = r := by
  obtain ⟨w, hwlen, hwrun⟩ :=
    Selector.exists_word_satisfying_length_le_card_sub_one
      S p (fun s => s = r) hreach
  have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p⟩
  exact ⟨w, by omega, hwrun⟩

/-- A finite list of selector states can be driven into closed states
with a word whose length is at most the list length times one less than
the number of selector states. At each stage, the next state is sent to
a closed state by a shortest path; previously closed states remain
closed under every extension. This is the quantitative form of
Lemma 23, p. 17:35--44. -/
private theorem selector_exists_closed_word_of_list_bounded
    {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Selector α Q)
    (hreach : ∀ p, ∃ v : List α,
      v.length < Fintype.card Q ∧ S.ClosedState (S.run p v))
    (states : List Q) :
    ∃ u : List α,
      u.length ≤ states.length * (Fintype.card Q - 1) ∧
      ∀ p ∈ states, S.ClosedState (S.run p u) := by
  induction states with
  | nil =>
      exact ⟨[], by simp, by simp⟩
  | cons p states ih =>
      obtain ⟨u, huLen, hu⟩ := ih
      obtain ⟨v, hvLen, hv⟩ := hreach (S.run p u)
      have hvBound : v.length ≤ Fintype.card Q - 1 := by omega
      refine ⟨u ++ v, ?_, ?_⟩
      · simp only [List.length_append]
        calc
          u.length + v.length ≤
              states.length * (Fintype.card Q - 1) +
                (Fintype.card Q - 1) :=
            Nat.add_le_add huLen hvBound
          _ = (states.length + 1) * (Fintype.card Q - 1) := by
            rw [Nat.add_mul, Nat.one_mul]
      · intro r hr
        rw [List.mem_cons] at hr
        rw [Selector.run_append]
        rcases hr with rfl | hr
        · exact hv
        · exact (hu r hr).run v

/-- There is a common synchronizing word for the support automaton of
length at most 2^m(2^m - 1). The support selector has exactly 2^m
states. -/
private theorem support_exists_closed_word_bounded {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    ∃ u : List (Fin q),
      u.length ≤ 2 ^ m * (2 ^ m - 1) ∧
      ∀ G : Finset (Fin m),
        (supportSelector M).ClosedState
          ((supportSelector M).run G u) := by
  classical
  have hreach (p : Finset (Fin m)) :
      ∃ v : List (Fin q),
        v.length < Fintype.card (Finset (Fin m)) ∧
        (supportSelector M).ClosedState
          ((supportSelector M).run p v) := by
    obtain ⟨r, hr, hclosed⟩ :=
      (supportSelector M).exists_closedState_of_finite p
    obtain ⟨v, hvLen, hvRun⟩ :=
      selector_reaches_short_word (supportSelector M) p r hr
    exact ⟨v, hvLen, by rw [hvRun]; exact hclosed⟩
  let states : List (Finset (Fin m)) := Finset.univ.toList
  obtain ⟨u, huLen, hu⟩ :=
    selector_exists_closed_word_of_list_bounded
      (supportSelector M) hreach states
  have hcard : Fintype.card (Finset (Fin m)) = 2 ^ m := by simp
  have hstates : states.length = Fintype.card (Finset (Fin m)) := by
    simp [states]
  refine ⟨u, ?_, ?_⟩
  · rw [hstates, hcard] at huLen
    exact huLen
  · intro G
    exact hu G (by simp [states])

/-- A path between arbitrary supports in the support automaton can
always be shortened to length at most 2^m - 1. -/
private theorem support_reaches_short_word {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    {E G : Finset (Fin m)}
    (hreach : (supportSelector M).Reaches E G) :
    ∃ w : List (Fin q),
      w.length ≤ 2 ^ m - 1 ∧
      (supportSelector M).run E w = G := by
  obtain ⟨w, hwLen, hwRun⟩ :=
    selector_reaches_short_word (supportSelector M) E G hreach
  have hcard : Fintype.card (Finset (Fin m)) = 2 ^ m := by simp
  refine ⟨w, ?_, hwRun⟩
  rw [hcard] at hwLen
  omega

/-- Membership in a singleton support run is characterized by a
positive entry of the word matrix. -/
private theorem short_support_run_singleton_pos {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (i j : Fin m) (w : List (Fin q)) :
    j ∈ (supportSelector M).run {i} w ↔
      0 < wordMatrixList M w i j := by
  classical
  rw [supportSelector_run M hM {i} w]
  simp

/-- Every member of a support run comes from the run of one of its
initial singleton supports. -/
private theorem short_support_run_mem_iff {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (w : List (Fin q)) (j : Fin m) :
    j ∈ (supportSelector M).run E w ↔
      ∃ i ∈ E, j ∈ (supportSelector M).run {i} w := by
  classical
  rw [supportSelector_run M hM E w]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hij⟩
    exact ⟨i, hi, (short_support_run_singleton_pos M hM i j w).mpr hij⟩
  · rintro ⟨i, hi, hij⟩
    exact ⟨i, hi, (short_support_run_singleton_pos M hM i j w).mp hij⟩

/-- Inclusion of initial supports is preserved by every word. The
proof uses the union-preserving support action
supportSelector_run_union, as in §3.3 of the paper. -/
private theorem short_support_run_mono {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E F : Finset (Fin m)) (w : List (Fin q))
    (hEF : E ⊆ F) :
    (supportSelector M).run E w ⊆
      (supportSelector M).run F w := by
  have hdecomp : E ∪ (F \ E) = F := by
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hj | ⟨hj, _⟩)
      · exact hEF hj
      · exact hj
    · intro hj
      by_cases hje : j ∈ E
      · exact Or.inl hje
      · exact Or.inr ⟨hj, hje⟩
  have hUnion := supportSelector_run_union M E (F \ E) w
  rw [hdecomp] at hUnion
  intro j hj
  rw [hUnion]
  exact Finset.mem_union_left _ hj

/-- The star condition makes every coordinate reachable from every
singleton support. -/
private theorem short_star_support_member {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M) (i j : Fin m) :
    ∃ w : List (Fin q),
      j ∈ (supportSelector M).run {i} w := by
  obtain ⟨w, hw⟩ := hstar i j
  exact ⟨w, (short_support_run_singleton_pos M hM i j w).mpr hw⟩

/-- A nonempty closed support never becomes empty under a finite word. -/
private theorem short_support_closed_run_ne_empty {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (hE : (supportSelector M).ClosedState E)
    (hne : E ≠ ∅) (w : List (Fin q)) :
    (supportSelector M).run E w ≠ ∅ := by
  intro hz
  obtain ⟨v, hv⟩ := hE ∅ ⟨w, hz⟩
  rw [supportSelector_run_empty M v] at hv
  exact hne hv.symm

/-- The nonempty closed supports reachable from singleton supports. -/
private def ShortGoodBottomSupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) : Prop :=
  E.Nonempty ∧ (supportSelector M).ClosedState E ∧
    ∃ i : Fin m, (supportSelector M).Reaches {i} E

/-- A minimum-cardinality nonempty closed support is reachable back
from every nonempty closed support reached from a singleton, provided
its closed component can visit every coordinate. -/
private theorem short_support_closed_reaches_min {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m))
    (hFc : (supportSelector M).ClosedState F)
    (hmin : ∀ G, ShortGoodBottomSupport M G → F.card ≤ G.card)
    (hcover : ∀ i : Fin m,
      ∃ A, (supportSelector M).Reaches F A ∧ i ∈ A)
    (i : Fin m) (E : Finset (Fin m))
    (hr : (supportSelector M).Reaches {i} E)
    (hc : (supportSelector M).ClosedState E)
    (hne : E ≠ ∅) :
    (supportSelector M).Reaches E F := by
  obtain ⟨A, hFA, hiA⟩ := hcover i
  obtain ⟨w, hw⟩ := hr
  have hFW :
      (supportSelector M).Reaches F
        ((supportSelector M).run A w) :=
    hFA.trans ⟨w, rfl⟩
  obtain ⟨t, ht⟩ := hFc _ hFW
  have hsubA : ({i} : Finset (Fin m)) ⊆ A :=
    Finset.singleton_subset_iff.mpr hiA
  have hsubE : E ⊆ (supportSelector M).run A w := by
    rw [← hw]
    exact short_support_run_mono M {i} A w hsubA
  have hsubF :
      (supportSelector M).run E t ⊆ F := by
    have h := short_support_run_mono M E
      ((supportSelector M).run A w) t hsubE
    rwa [ht] at h
  have hGood :
      ShortGoodBottomSupport M ((supportSelector M).run E t) :=
    ⟨Finset.nonempty_iff_ne_empty.mpr
        (short_support_closed_run_ne_empty M E hc hne t),
      hc.run t,
      ⟨i, (show (supportSelector M).Reaches {i} E from ⟨w, hw⟩).trans
        ⟨t, rfl⟩⟩⟩
  exact ⟨t, Finset.eq_of_subset_of_card_le
    hsubF (hmin _ hGood)⟩

/-- The minimum support has a pseudo-mixing word which also sends every
support into a closed state. Its length is at most 2^(2*m) - 1. -/
private theorem short_support_min_pseudomixer_bounded {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m))
    (hFc : (supportSelector M).ClosedState F)
    (hmin : ∀ G, ShortGoodBottomSupport M G → F.card ≤ G.card) :
    ∃ y : List (Fin q),
      ListPseudoMixes M F y ∧
      (∀ G, (supportSelector M).ClosedState
        ((supportSelector M).run G y)) ∧
      y.length ≤ 2 ^ (2 * m) - 1 := by
  classical
  let N : ℕ := 2 ^ m
  obtain ⟨u, huLen, huAll⟩ := support_exists_closed_word_bounded M
  obtain ⟨v, hvLen, hvRun⟩ :=
    support_reaches_short_word M (hFc _ ⟨u, rfl⟩)
  let y : List (Fin q) := u ++ v
  have hFy : (supportSelector M).run F y = F := by
    dsimp [y]
    rw [Selector.run_append, hvRun]
  have hAll (G : Finset (Fin m)) :
      (supportSelector M).ClosedState
        ((supportSelector M).run G y) := by
    change (supportSelector M).ClosedState
      ((supportSelector M).run G (u ++ v))
    rw [Selector.run_append]
    exact (huAll G).run v
  have hRows (i : Fin m) (hi : i ∈ F) :
      (supportSelector M).run {i} y = F ∨
        (supportSelector M).run {i} y = ∅ := by
    by_cases hz : (supportSelector M).run {i} y = ∅
    · exact Or.inr hz
    · have hsub : (supportSelector M).run {i} y ⊆ F := by
        have hh := short_support_run_mono M {i} F y
          (Finset.singleton_subset_iff.mpr hi)
        rwa [hFy] at hh
      have hGood :
          ShortGoodBottomSupport M ((supportSelector M).run {i} y) :=
        ⟨Finset.nonempty_iff_ne_empty.mpr hz,
          hAll {i}, ⟨i, ⟨y, rfl⟩⟩⟩
      exact Or.inl
        (Finset.eq_of_subset_of_card_le hsub (hmin _ hGood))
  have hNpos : 1 ≤ N := by
    dsimp [N]
    exact Nat.succ_le_iff.mpr (Nat.two_pow_pos m)
  have huBound : u.length ≤ N * (N - 1) := by
    simpa [N] using huLen
  have hvBound : v.length ≤ N - 1 := by
    simpa [N] using hvLen
  have hmul : N * (N - 1) + (N - 1) = N * N - 1 := by
    calc
      N * (N - 1) + (N - 1) = N * N - N + (N - 1) := by
        rw [Nat.mul_sub_left_distrib]
        simp
      _ = N * N - 1 := by
        have hNN : N ≤ N * N := by
          calc
            N = N * 1 := by simp
            _ ≤ N * N := Nat.mul_le_mul_left N hNpos
        omega
  have hyLenN : y.length ≤ N * N - 1 := by
    dsimp [y]
    rw [List.length_append]
    calc
      u.length + v.length ≤ N * (N - 1) + (N - 1) :=
        Nat.add_le_add huBound hvBound
      _ = N * N - 1 := hmul
  have hpower : N * N = 2 ^ (2 * m) := by
    dsimp [N]
    calc
      (2 : ℕ) ^ m * 2 ^ m = 2 ^ (m + m) := by rw [← pow_add]
      _ = 2 ^ (2 * m) := by congr 1; omega
  have hyLen : y.length ≤ 2 ^ (2 * m) - 1 := by
    rw [← hpower]
    exact hyLenN
  exact ⟨y, ⟨hFy, hRows⟩, hAll, hyLen⟩

/-- Under a pseudo-mixing word, every sub-support of the stabilized
support either maps to the whole support or vanishes. -/
private theorem short_list_pseudomixes_subsupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F G : Finset (Fin m)) (y : List (Fin q))
    (hy : ListPseudoMixes M F y)
    (hGF : G ⊆ F) :
    (supportSelector M).run G y = F ∨
      (supportSelector M).run G y = ∅ := by
  by_cases hz : (supportSelector M).run G y = ∅
  · exact Or.inr hz
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    obtain ⟨i, hiG, hki⟩ :=
      (short_support_run_mem_iff M hM G y k).mp hk
    rcases hy.2 i (hGF hiG) with hiFull | hiEmpty
    · left
      apply Finset.Subset.antisymm
      · have hsub := short_support_run_mono M G F y hGF
        rw [hy.1] at hsub
        exact hsub
      · have hsub := short_support_run_mono M {i} G y
          (Finset.singleton_subset_iff.mpr hiG)
        rw [hiFull] at hsub
        exact hsub
    · rw [hiEmpty] at hki
      simp at hki

/-- Under condition (★), the non-null bottom component has a
pseudo-mixing word of length at most 2^(2*m) + 2^(m+1) - 3 for
every one of its supports. This is the quantitative form of
Bienvenu--Cifuentes--Gimbert, Lemma 25, pp. 19--20. -/
theorem lemma25_short_pseudo_mixer {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ F : Finset (Fin m), F.Nonempty ∧
      (supportSelector M).ClosedState F ∧
      (∀ i : Fin m, ∃ E,
        (supportSelector M).Reaches F E ∧ i ∈ E) ∧
      (∀ i : Fin m, (supportSelector M).Reaches {i} F) ∧
      (∀ (i : Fin m) (E : Finset (Fin m)),
        (supportSelector M).Reaches {i} E →
        (supportSelector M).ClosedState E → E ≠ ∅ →
        (supportSelector M).Reaches E F) ∧
      (∀ E, (supportSelector M).Reaches F E →
        ∃ w, ListPseudoMixes M E w ∧
          w.length ≤ 2 ^ (2 * m) + 2 ^ (m + 1) - 3) := by
  classical
  let T := {E : Finset (Fin m) // ShortGoodBottomSupport M E}
  have hT : Nonempty T := by
    obtain ⟨i, E, hr, hc, hne⟩ := hnon
    refine ⟨⟨E, ?_⟩⟩
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hne,
      hc, ⟨i, hr⟩⟩
  let : Nonempty T := hT
  obtain ⟨F₀, hmin₀⟩ :=
    Finite.exists_min (fun G : T => G.1.card)
  let F : Finset (Fin m) := F₀.1
  have hGood : ShortGoodBottomSupport M F := F₀.2
  have hFne : F.Nonempty := hGood.1
  have hFc : (supportSelector M).ClosedState F := hGood.2.1
  have hmin (G : Finset (Fin m)) (hG : ShortGoodBottomSupport M G) :
      F.card ≤ G.card :=
    hmin₀ ⟨G, hG⟩
  have hcover (i : Fin m) :
      ∃ E, (supportSelector M).Reaches F E ∧ i ∈ E := by
    obtain ⟨j, hj⟩ := hFne
    obtain ⟨w, hw⟩ := short_star_support_member M hM hstar j i
    refine ⟨(supportSelector M).run F w, ⟨w, rfl⟩, ?_⟩
    exact short_support_run_mono M {j} F w
      (Finset.singleton_subset_iff.mpr hj) hw
  have hEvery (i : Fin m) (E : Finset (Fin m))
      (hr : (supportSelector M).Reaches {i} E)
      (hc : (supportSelector M).ClosedState E)
      (hne : E ≠ ∅) :
      (supportSelector M).Reaches E F :=
    short_support_closed_reaches_min M F hFc hmin hcover i E hr hc hne
  obtain ⟨y, hy, hAll, hyLen⟩ :=
    short_support_min_pseudomixer_bounded M F hFc hmin
  have hLive :
      ∃ j ∈ F, (supportSelector M).run {j} y = F := by
    obtain ⟨k, hk⟩ := hFne
    have hkRun : k ∈ (supportSelector M).run F y := by
      rw [hy.1]
      exact hk
    obtain ⟨j, hj, hkj⟩ :=
      (short_support_run_mem_iff M hM F y k).mp hkRun
    rcases hy.2 j hj with hfull | hdead
    · exact ⟨j, hj, hfull⟩
    · rw [hdead] at hkj
      simp at hkj
  have hSingle (i : Fin m) :
      (supportSelector M).Reaches {i} F := by
    obtain ⟨j, _hj, hjRun⟩ := hLive
    obtain ⟨u, hju⟩ := short_star_support_member M hM hstar i j
    let G := (supportSelector M).run {i} (u ++ y)
    have hsubj :
        ({j} : Finset (Fin m)) ⊆
          (supportSelector M).run {i} u :=
      Finset.singleton_subset_iff.mpr hju
    have hFsub : F ⊆ G := by
      change F ⊆ (supportSelector M).run {i} (u ++ y)
      rw [Selector.run_append]
      have hh := short_support_run_mono M {j}
        ((supportSelector M).run {i} u) y hsubj
      simpa only [hjRun] using hh
    have hGne : G ≠ ∅ := by
      intro hz
      obtain ⟨k, hk⟩ := hFne
      have hkg : k ∈ G := hFsub hk
      rw [hz] at hkg
      simp at hkg
    have hGc : (supportSelector M).ClosedState G := by
      dsimp [G]
      rw [Selector.run_append]
      exact hAll ((supportSelector M).run {i} u)
    have hGr : (supportSelector M).Reaches {i} G :=
      ⟨u ++ y, rfl⟩
    exact hGr.trans (hEvery i G hGr hGc hGne)
  refine ⟨F, hFne, hFc, hcover, hSingle, hEvery, ?_⟩
  intro E hFE
  obtain ⟨p, hp⟩ := hFc E hFE
  have hEF : (supportSelector M).Reaches E F := ⟨p, hp⟩
  obtain ⟨p', hpLen, hpRun⟩ :=
    support_reaches_short_word M hEF
  obtain ⟨r', hrLen, hrRun⟩ :=
    support_reaches_short_word M hFE
  let w : List (Fin q) := (p' ++ y) ++ r'
  have hpow : 1 ≤ 2 ^ m :=
    Nat.succ_le_iff.mpr (Nat.two_pow_pos m)
  have hdouble : 2 * 2 ^ m = 2 ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hsquare : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by
    calc
      2 ^ (2 * m) = 2 ^ (m * 2) := by rw [Nat.mul_comm 2 m]
      _ = (2 ^ m) ^ 2 := by rw [pow_mul]
      _ = 2 ^ m * 2 ^ m := by rw [pow_two]
  have hsegments :
      (2 ^ m - 1) + (2 ^ (2 * m) - 1) + (2 ^ m - 1) =
        2 ^ (2 * m) + 2 ^ (m + 1) - 3 := by
    rw [hsquare, ← hdouble]
    have hcc : 1 * 1 ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hpow hpow
    generalize 2 ^ m * 2 ^ m = d at hcc ⊢
    omega
  have hwLen :
      w.length ≤ 2 ^ (2 * m) + 2 ^ (m + 1) - 3 := by
    dsimp [w]
    simp only [List.length_append]
    calc
      p'.length + y.length + r'.length ≤
          (2 ^ m - 1) + (2 ^ (2 * m) - 1) + (2 ^ m - 1) := by
        omega
      _ = 2 ^ (2 * m) + 2 ^ (m + 1) - 3 := hsegments
  have hwPseudo : ListPseudoMixes M E w := by
    change
      (supportSelector M).run E ((p' ++ y) ++ r') = E ∧
        ∀ i ∈ E,
          (supportSelector M).run {i} ((p' ++ y) ++ r') = E ∨
            (supportSelector M).run {i} ((p' ++ y) ++ r') = ∅
    constructor
    · calc
        (supportSelector M).run E ((p' ++ y) ++ r') =
            (supportSelector M).run
              ((supportSelector M).run E (p' ++ y)) r' := by
          rw [Selector.run_append]
        _ = (supportSelector M).run
              ((supportSelector M).run ((supportSelector M).run E p') y) r' := by
          rw [Selector.run_append]
        _ = (supportSelector M).run
              ((supportSelector M).run F y) r' := by
          rw [hpRun]
        _ = (supportSelector M).run F r' := by
          rw [hy.1]
        _ = E := hrRun
    · intro i hi
      have hsub :
          (supportSelector M).run {i} p' ⊆ F := by
        have hh := short_support_run_mono M {i} E p'
          (Finset.singleton_subset_iff.mpr hi)
        rw [hpRun] at hh
        exact hh
      rcases short_list_pseudomixes_subsupport M hM F
        ((supportSelector M).run {i} p') y hy hsub with hfull | hdead
      · left
        simp only [Selector.run_append, hfull, hrRun]
      · right
        simp only [Selector.run_append, hdead,
          supportSelector_run_empty M r']
  exact ⟨w, hwPseudo, hwLen⟩

end Agafonov
