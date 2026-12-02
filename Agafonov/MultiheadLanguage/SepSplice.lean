import Agafonov.MultiheadLanguage.SepLowerPairs
import Agafonov.MultiheadLanguage.DataIndependent
import Agafonov.MultiheadLanguage.Splice
import Agafonov.MultiheadLanguage.PatternBound
import Agafonov.YaoRivest.PatternCounting
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

/-!
# Finite-pattern splicing for separated binary runs

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, J. Comput. System Sci. 114 (2020), Theorem 17,
lower bound. A common data-independent schedule supplies an uncovered
pair of active intervals. The monotone layout records the active
intervals as distinct position types; bounded run patterns then give
the pigeonhole needed for the local splice.
-/

namespace Agafonov.MultiheadLanguage

open Agafonov.YaoRivest

/-- The position type distinguishes every interval of width d. -/
private def sepLayout (d p : ℕ) : ℕ := p / d

private theorem sepLayout_mono (d : ℕ) : Monotone (sepLayout d) := by
  intro p q hpq
  exact Nat.div_le_div_right hpq

/-- The fibre of one position type is its half-open interval. -/
private theorem sepLayout_fiber {d b p : ℕ} (hd : 0 < d) :
    sepLayout d p = b ↔ b * d ≤ p ∧ p < (b + 1) * d := by
  unfold sepLayout
  constructor
  · intro h
    have hlo : b ≤ p / d := by omega
    have hhi : p / d < b + 1 := by omega
    exact ⟨(Nat.le_div_iff_mul_le hd).mp hlo,
      (Nat.div_lt_iff_lt_mul hd).mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : b ≤ p / d := (Nat.le_div_iff_mul_le hd).2 hlo
    have hhi' : p / d < b + 1 := (Nat.div_lt_iff_lt_mul hd).2 hhi
    omega

/-- Agreement away from a changed middle segment. -/
private theorem getElem_middle_agree {α : Type*}
    (pre mid mid' post : List α) (p : ℕ)
    (hlen : mid.length = mid'.length)
    (hp : p < pre.length ∨ pre.length + mid.length ≤ p) :
    (pre ++ (mid ++ post))[p]? = (pre ++ (mid' ++ post))[p]? := by
  rcases hp with hp | hp
  · rw [List.getElem?_append_left hp, List.getElem?_append_left hp]
  · have hpre : pre.length ≤ p := by omega
    have hmid : mid.length ≤ p - pre.length := by omega
    have hmid' : mid'.length ≤ p - pre.length := by
      rw [← hlen]
      exact hmid
    calc
      _ = (mid ++ post)[p - pre.length]? :=
        List.getElem?_append_right hpre
      _ = post[p - pre.length - mid.length]? :=
        List.getElem?_append_right hmid
      _ = post[p - pre.length - mid'.length]? := by rw [hlen]
      _ = (mid' ++ post)[p - pre.length]? :=
        (List.getElem?_append_right hmid').symm
      _ = _ := (List.getElem?_append_right hpre).symm

/-- Changing the second binary run does not affect cells outside that run. -/
private theorem sepWord_right_agree (h d a : ℕ) (ha : a < sepPairCount h)
    (u v : Fin d → Bool) (p : ℕ)
    (hp : p < sepRightStart h d a ∨ sepRightStart h d a + d ≤ p) :
    (sepWord h d a u v)[p]? = (sepWord h d a u u)[p]? := by
  let pre := sepPrefix h d a u
  have hpre : pre.length = sepRightStart h d a := by
    exact sepPrefix_length h d a u ha
  have hleft :
      sepWord h d a u v =
        pre ++ (sepBits v ++ List.replicate (sepTailLength h d a) 2) := rfl
  have hright :
      sepWord h d a u u =
        pre ++ (sepBits u ++ List.replicate (sepTailLength h d a) 2) := rfl
  rw [hleft, hright]
  apply getElem_middle_agree
  · simp
  · rw [hpre, sepBits_length]
    exact hp

/-- Changing the first binary run does not affect cells outside that run. -/
private theorem sepWord_left_agree (h d a : ℕ)
    (u v : Fin d → Bool) (p : ℕ)
    (hp : p < sepLeftStart d a ∨ sepLeftStart d a + d ≤ p) :
    (sepWord h d a u v)[p]? = (sepWord h d a v v)[p]? := by
  let pre := List.replicate (sepLeftStart d a) (2 : Fin 3)
  let post :=
    List.replicate (sepGapLength h d a) (2 : Fin 3) ++
      (sepBits v ++ List.replicate (sepTailLength h d a) 2)
  have hleft :
      sepWord h d a u v = pre ++ (sepBits u ++ post) := by
    simp [sepWord, sepPrefix, sepSuffix, pre, post, List.append_assoc]
  have hright :
      sepWord h d a v v = pre ++ (sepBits v ++ post) := by
    simp [sepWord, sepPrefix, sepSuffix, pre, post, List.append_assoc]
  rw [hleft, hright]
  apply getElem_middle_agree
  · simp
  · simp [pre, sepBits_length] at hp ⊢
    exact hp

/-- A pattern misses a pair when no one configuration has heads in both
active intervals of that pair. -/
private def SepMisses {h q : ℕ} (d : ℕ)
    (a : Fin (sepPairCount h)) (l : List (Config h q)) : Prop :=
  ∀ c ∈ l, ¬ ∃ i j : Fin h, i ≠ j ∧
    c.pos i / (2 * d) = a.val ∧
    c.pos j / (2 * d) = 2 * sepPairCount h - 1 - a.val

/-- A configuration with no head pair across the two active intervals
sees the mixed word exactly as one of the two equal-run words on every
cell of a head's position type. -/
private theorem sep_mixed_agreement {q : ℕ}
    (h d : ℕ) (a : Fin (sepPairCount h)) (hd : 0 < d)
    (ha : a.val < sepPairCount h) (u v : Fin d → Bool)
    (c : Config h q)
    (hmiss : ¬ ∃ i j : Fin h, i ≠ j ∧
      c.pos i / (2 * d) = a.val ∧
      c.pos j / (2 * d) = 2 * sepPairCount h - 1 - a.val) :
    (∀ p, (∃ i, sepLayout d p = sepLayout d (c.pos i)) →
      (sepWord h d a.val u v)[p]? = (sepWord h d a.val u u)[p]?) ∨
    (∀ p, (∃ i, sepLayout d p = sepLayout d (c.pos i)) →
      (sepWord h d a.val u v)[p]? = (sepWord h d a.val v v)[p]?) := by
  by_cases hleft : ∃ i : Fin h, sepLayout d (c.pos i) = 2 * a.val
  · have hright :
        ¬ ∃ j : Fin h, sepLayout d (c.pos j) =
          2 * (2 * sepPairCount h - 1 - a.val) := by
      rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hleft
      have hne : i ≠ j := by
        intro he
        subst j
        have hv : 2 * a.val = 2 * (2 * sepPairCount h - 1 - a.val) :=
          hi.symm.trans hj
        have hleftLt : 2 * a.val < 2 * sepPairCount h := by omega
        have hrightGe :
            2 * sepPairCount h ≤ 2 * (2 * sepPairCount h - 1 - a.val) := by omega
        omega
      have hleftRange := (sepLayout_fiber hd).mp hi
      have hrightRange := (sepLayout_fiber hd).mp hj
      have hleftLo : a.val * (2 * d) ≤ c.pos i := by
        calc
          a.val * (2 * d) = (2 * a.val) * d := by ring
          _ ≤ c.pos i := hleftRange.1
      have hleftHi : c.pos i < a.val * (2 * d) + d := by
        calc
          c.pos i < (2 * a.val + 1) * d := hleftRange.2
          _ = a.val * (2 * d) + d := by ring
      have hrightLo :
          (2 * sepPairCount h - 1 - a.val) * (2 * d) ≤ c.pos j := by
        calc
          (2 * sepPairCount h - 1 - a.val) * (2 * d) =
              (2 * (2 * sepPairCount h - 1 - a.val)) * d := by ring
          _ ≤ c.pos j := hrightRange.1
      have hrightHi :
          c.pos j < (2 * sepPairCount h - 1 - a.val) * (2 * d) + d := by
        calc
          c.pos j < (2 * (2 * sepPairCount h - 1 - a.val) + 1) * d :=
            hrightRange.2
          _ = (2 * sepPairCount h - 1 - a.val) * (2 * d) + d := by ring
      have hblockLeft := sepBlockIndex_eq hd hleftLo hleftHi
      have hblockRight := sepBlockIndex_eq hd hrightLo hrightHi
      exact hmiss ⟨i, j, hne, hblockLeft, hblockRight⟩
    left
    intro p hp
    by_cases hactive :
        sepRightStart h d a.val ≤ p ∧
          p < sepRightStart h d a.val + d
    · obtain ⟨i, hi⟩ := hp
      have htypeP : sepLayout d p =
          2 * (2 * sepPairCount h - 1 - a.val) := by
        apply (sepLayout_fiber hd).2
        constructor
        · calc
            (2 * (2 * sepPairCount h - 1 - a.val)) * d =
                sepRightStart h d a.val := by
                  simp [sepRightStart]
                  ring
            _ ≤ p := hactive.1
        · calc
            p < sepRightStart h d a.val + d := hactive.2
            _ = (2 * (2 * sepPairCount h - 1 - a.val) + 1) * d := by
              simp [sepRightStart]
              ring
      have htypeHead :
          sepLayout d (c.pos i) =
            2 * (2 * sepPairCount h - 1 - a.val) := by
        rw [← hi]
        exact htypeP
      exact (hright ⟨i, htypeHead⟩).elim
    · exact sepWord_right_agree h d a.val ha u v p (by omega)
  · right
    intro p hp
    by_cases hactive :
        sepLeftStart d a.val ≤ p ∧ p < sepLeftStart d a.val + d
    · obtain ⟨i, hi⟩ := hp
      have htypeP : sepLayout d p = 2 * a.val := by
        apply (sepLayout_fiber hd).2
        constructor
        · calc
            (2 * a.val) * d = sepLeftStart d a.val := by
              simp [sepLeftStart]
            _ ≤ p := hactive.1
        · calc
            p < sepLeftStart d a.val + d := hactive.2
            _ = (2 * a.val + 1) * d := by
              simp [sepLeftStart]
              ring
      have htypeHead : sepLayout d (c.pos i) = 2 * a.val := by
        rw [← hi]
        exact htypeP
      exact (hleft ⟨i, htypeHead⟩).elim
    · exact sepWord_left_agree h d a.val u v p (by omega)

/-- A finite accepting computation together with its endpoints. -/
private structure SepRun {h q : ℕ}
    (A : Machine (Fin 3) h q) (w : List (Fin 3)) where
  trace : List (Config h q)
  terminal : Config h q
  first : trace.head? = some (initial A)
  last : trace.getLast? = some terminal
  valid : IsRun true A w trace
  accepting : A.halt terminal.state = some true

private theorem sep_run_exists {h q : ℕ}
    (A : Machine (Fin 3) h q) (hA : language true A = langSep)
    (d a : ℕ) (hd : 0 < d) (ha : a < sepPairCount h)
    (u : Fin d → Bool) :
    Nonempty (SepRun A (sepWord h d a u u)) := by
  have hmem : sepWord h d a u u ∈ language true A := by
    rw [hA]
    exact sepWord_yes_mem h d a hd ha u
  obtain ⟨ρ, c, h0, he, hr, hac⟩ :=
    (accepts_iff_exists_run true A (sepWord h d a u u)).mp hmem
  exact ⟨⟨ρ, c, h0, he, hr, hac⟩⟩

/-- Every configuration of a finite run stays at or before the endmarker. -/
private theorem sep_run_bound {h q : ℕ}
    (A : Machine (Fin 3) h q) (w : List (Fin 3))
    (ρ : List (Config h q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A w ρ) :
    ∀ c ∈ ρ, ∀ i, c.pos i ≤ w.length := by
  intro c hc i
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  cases j with
  | zero =>
      have hh : ρ[0]? = some (initial A) :=
        List.head?_eq_getElem?.symm.trans h0
      have heq : ρ[0] = initial A :=
        Option.some.inj ((getElem?_pos ρ 0 hj).symm.trans hh)
      rw [heq]
      exact Nat.zero_le _
  | succ j =>
      obtain ⟨_, _, _, _, _, hb⟩ := hr j hj
      exact hb i

/-- Every configuration in a run is reached at its actual time. -/
private theorem sep_reachAt_of_run {h q : ℕ}
    (A : Machine (Fin 3) h q) (w : List (Fin 3))
    (ρ : List (Config h q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A w ρ) :
    ∀ j, ∀ hj : j < ρ.length,
      OneWayReachAt true A w j ρ[j] := by
  intro j
  induction j with
  | zero =>
      intro hj
      have hh : ρ[0]? = some (initial A) :=
        List.head?_eq_getElem?.symm.trans h0
      have heq : ρ[0] = initial A :=
        Option.some.inj ((getElem?_pos ρ 0 hj).symm.trans hh)
      change ρ[0] = initial A
      exact heq
  | succ j ih =>
      intro hj
      have hprev : j < ρ.length := by omega
      exact ⟨ρ[j], ih hprev, hr j (by omega)⟩

/-- The position type of a cell in either active interval identifies that
entire active interval. -/
private theorem sep_pattern_miss {h q : ℕ}
    (A : Machine (Fin 3) h q) (f : ℕ → ℕ → Fin h → ℕ)
    (hf : ∀ w t c, OneWayReachAt true A w t c → ∀ i, c.pos i = f w.length t i)
    (d : ℕ) (a : Fin (sepPairCount h))
    (hunc : ∀ t (i j : Fin h), i ≠ j →
      ¬ (f (4 * sepPairCount h * d) t i / (2 * d) = a.val ∧
        f (4 * sepPairCount h * d) t j / (2 * d) =
          2 * sepPairCount h - 1 - a.val))
    (w : List (Fin 3)) (ρ : List (Config h q))
    (h0 : ρ.head? = some (initial A)) (hr : IsRun true A w ρ)
    (hlen : w.length = sepTotalLength h d) :
    SepMisses d a (pattern (sepLayout d) ρ) := by
  intro c hc
  have hcRun : c ∈ ρ :=
    (pattern_sublist (sepLayout d) ρ).subset hc
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hcRun
  have hpr := sep_reachAt_of_run A w ρ h0 hr t ht
  intro hpair
  obtain ⟨i, j, hij, hi, hj⟩ := hpair
  have hdiI :
      (ρ[t]).pos i =
        f (4 * sepPairCount h * d) t i := by
    simpa [hlen, sepTotalLength] using
      (hf w t (ρ[t]) hpr i)
  have hdiJ :
      (ρ[t]).pos j =
        f (4 * sepPairCount h * d) t j := by
    simpa [hlen, sepTotalLength] using
      (hf w t (ρ[t]) hpr j)
  have hi' :
      f (4 * sepPairCount h * d) t i / (2 * d) = a.val := by
    calc
      _ = (ρ[t]).pos i / (2 * d) := by rw [← hdiI]
      _ = a.val := hi
  have hj' :
      f (4 * sepPairCount h * d) t j / (2 * d) =
        2 * sepPairCount h - 1 - a.val := by
    calc
      _ = (ρ[t]).pos j / (2 * d) := by rw [← hdiJ]
      _ = _ := hj
  exact hunc t i j hij ⟨hi', hj'⟩

/-- A monotone layout gives a linear bound on the number of configurations
in a pattern of a run of the specified length. -/
private theorem sep_pattern_length {h q : ℕ}
    (A : Machine (Fin 3) h q) (d : ℕ) (hd : 0 < d)
    (w : List (Fin 3)) (ρ : List (Config h q))
    (h0 : ρ.head? = some (initial A)) (hr : IsRun true A w ρ)
    (hlen : w.length = sepTotalLength h d) :
    (pattern (sepLayout d) ρ).length ≤
      1 + h * (4 * sepPairCount h) := by
  have hbound : ∀ c ∈ ρ, ∀ i, sepLayout d (c.pos i) < 4 * sepPairCount h + 1 := by
    intro c hc i
    have hp := sep_run_bound A w ρ h0 hr c hc i
    have hpos : c.pos i ≤ sepTotalLength h d := by
      rw [hlen] at hp
      exact hp
    have hdiv : c.pos i / d ≤ sepTotalLength h d / d :=
      Nat.div_le_div_right hpos
    have hNdiv :
        sepTotalLength h d / d = 4 * sepPairCount h := by
      unfold sepTotalLength
      exact Nat.mul_div_cancel _ hd
    rw [hNdiv] at hdiv
    exact Nat.lt_succ_of_le hdiv
  have hp := pattern_length_le true A w (sepLayout d)
    (sepLayout_mono d) (4 * sepPairCount h + 1)
    (by simp [sepLayout]) ρ hr h0 hbound
  have hH : 4 * sepPairCount h + 1 - 1 = 4 * sepPairCount h := by omega
  rw [hH] at hp
  exact hp

private abbrev SepCode (h q N : ℕ) :=
  Fin (q + 1) × (Fin h → Fin (N + 1))

private def sepEncode {h q : ℕ} (N : ℕ) (c : Config h q) :
    SepCode h q N :=
  (⟨c.state.val, Nat.lt_succ_of_lt c.state.isLt⟩,
    fun i => ⟨min (c.pos i) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

private def sepDecode {h q : ℕ}
    (A : Machine (Fin 3) h q) (N : ℕ) (c : SepCode h q N) : Config h q :=
  ⟨if hstate : c.1.val < q then ⟨c.1.val, hstate⟩ else A.start,
    fun i => (c.2 i).val⟩

private theorem sep_decode_encode {h q : ℕ}
    (A : Machine (Fin 3) h q) (N : ℕ) (c : Config h q)
    (hc : ∀ i, c.pos i ≤ N) :
    sepDecode A N (sepEncode N c) = c := by
  cases c with
  | mk state pos =>
      unfold sepDecode sepEncode
      rw [Config.mk.injEq]
      refine ⟨?_, ?_⟩
      · simp [state.isLt]
      · funext i
        simp [Nat.min_eq_left (hc i)]

private theorem sep_decode_list {h q : ℕ}
    (A : Machine (Fin 3) h q) (N : ℕ) (l : List (Config h q))
    (hb : ∀ c ∈ l, ∀ i, c.pos i ≤ N) :
    (l.map (sepEncode N)).map (sepDecode A N) = l := by
  rw [List.map_map]
  calc
    _ = l.map id :=
      List.map_congr_left (fun c hc => sep_decode_encode A N c (hb c hc))
    _ = l := by simp

private theorem sep_code_list_inj {h q : ℕ}
    (A : Machine (Fin 3) h q) (N : ℕ) (l l' : List (Config h q))
    (hl : ∀ c ∈ l, ∀ i, c.pos i ≤ N)
    (hl' : ∀ c ∈ l', ∀ i, c.pos i ≤ N)
    (he : l.map (sepEncode N) = l'.map (sepEncode N)) : l = l' :=
  (sep_decode_list A N l hl).symm.trans
    ((congrArg (List.map (sepDecode A N)) he).trans
      (sep_decode_list A N l' hl'))

private theorem sepCode_card (h q N : ℕ) :
    Fintype.card (SepCode h q N) = (q + 1) * (N + 1) ^ h := by
  change Fintype.card (Fin (q + 1) × (Fin h → Fin (N + 1))) = _
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_fin]

private theorem sepCode_card_two {h q N : ℕ}
    (A : Machine (Fin 3) h q) : 2 ≤ Fintype.card (SepCode h q N) := by
  rw [sepCode_card]
  have hq0 : 0 < q :=
    lt_of_le_of_lt (Nat.zero_le A.start.val) A.start.isLt
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt hq0
  have hq : 2 ≤ q + 1 := Nat.succ_le_succ hq1
  have hp : 1 ≤ (N + 1) ^ h := by
    have hp' : 0 < (N + 1) ^ h := by positivity
    omega
  calc
    2 ≤ q + 1 := hq
    _ = (q + 1) * 1 := by omega
    _ ≤ (q + 1) * (N + 1) ^ h := Nat.mul_le_mul_left _ hp

/-- The splice of two equal-run computations is the mixed word. Its
acceptance contradicts the hybrid exclusion. -/
private theorem sep_splice_false
    (hyb : ∀ (h d a : ℕ), 0 < d → a < sepPairCount h →
      ∀ (u v : Fin d → Bool), u ≠ v →
        sepWord h d a u v ∉ langSep)
    (h d : ℕ) (a : Fin (sepPairCount h)) (hd : 0 < d)
    (ha : a.val < sepPairCount h)
    (A : Machine (Fin 3) h q) (hA : language true A = langSep)
    (u v : Fin d → Bool) (hne : u ≠ v)
    (r1 : SepRun A (sepWord h d a.val u u))
    (r2 : SepRun A (sepWord h d a.val v v))
    (hpat : pattern (sepLayout d) r1.trace =
      pattern (sepLayout d) r2.trace)
    (hmiss : SepMisses d a (pattern (sepLayout d) r1.trace)) :
    False := by
  have hl1 :
      (sepWord h d a.val u u).length =
        (sepWord h d a.val u v).length := by
    rw [sepWord_length h d a.val u u ha, sepWord_length h d a.val u v ha]
  have hl2 :
      (sepWord h d a.val v v).length =
        (sepWord h d a.val u v).length := by
    rw [sepWord_length h d a.val v v ha, sepWord_length h d a.val u v ha]
  have hsplit :
      ∀ c ∈ pattern (sepLayout d) r1.trace,
        (∀ p, (∃ i, sepLayout d p = sepLayout d (c.pos i)) →
          (sepWord h d a.val u v)[p]? =
            (sepWord h d a.val u u)[p]?) ∨
        (∀ p, (∃ i, sepLayout d p = sepLayout d (c.pos i)) →
          (sepWord h d a.val u v)[p]? =
            (sepWord h d a.val v v)[p]?) := by
    intro c hc
    exact sep_mixed_agreement h d a hd ha u v c (hmiss c hc)
  have hacc : Accepts true A (sepWord h d a.val u v) :=
    splice_accepts true A (sepLayout d)
      (sepWord h d a.val u u) (sepWord h d a.val v v)
      (sepWord h d a.val u v) hl1 hl2
      r1.trace r2.trace r1.terminal r2.terminal
      r1.first r1.last r1.valid r1.accepting
      r2.first r2.last r2.valid r2.accepting hpat hsplit
  have hmem : sepWord h d a.val u v ∈ language true A := hacc
  rw [hA] at hmem
  exact (hyb h d a.val hd ha u v hne) hmem

/-- Theorem 17, lower bound, assuming the hybrid exclusion. -/
theorem langSep_not_mem_RDiPrefix_of_hybrid
    (hyb : ∀ (h d a : ℕ), 0 < d → a < sepPairCount h →
      ∀ (u v : Fin d → Bool), u ≠ v →
        sepWord h d a u v ∉ langSep) :
    ∀ h : ℕ, 1 ≤ h → langSep ∉ RDiPrefix (Fin 3) h true := by
  intro h _hh
  classical
  rintro ⟨q, A, _hdet, hDI, hA⟩
  obtain ⟨f, hf, hmono⟩ := oneWayPrefixIndependent_monotone hDI
  let p := sepPairCount h
  let T := 1 + h * (4 * p)
  obtain ⟨n, hncut⟩ := exists_cutoff (q + 1) h (2 * p) T
  let d := n + 1
  let N := sepTotalLength h d
  have hd : 0 < d := by
    dsimp [d]
    omega
  have hT : 1 ≤ T := by
    dsimp [T]
    omega
  have hN : N = 4 * p * (n + 1) := by
    simp [N, d, p, sepTotalLength]
  have hcut : ((q + 1) * (4 * p * (n + 1) + 1) ^ h) ^ T < 2 ^ n := by
    have hbase :
        2 * (2 * p) * (n + 1) + 1 = 4 * p * (n + 1) + 1 := by ring
    rw [hbase] at hncut
    simpa [T] using hncut
  obtain ⟨aNat, haNat, hunc⟩ := exists_uncovered h p
    (fun t i => f (4 * p * d) t i / (2 * d))
    (fun _ _ hts i => Nat.div_le_div_right (hmono _ i hts))
    (sepPairCount_gt_choose h)
  let a : Fin p := ⟨aNat, by simpa [p] using haNat⟩
  have hC : 2 ≤ Fintype.card (SepCode h q N) := sepCode_card_two A
  have hcode : Fintype.card (SepCode h q N) ≤
      (q + 1) * (4 * p * (n + 1) + 1) ^ h := by
    rw [sepCode_card, hN]
  have hcodepow :
      Fintype.card (SepCode h q N) ^ T ≤
        ((q + 1) * (4 * p * (n + 1) + 1) ^ h) ^ T :=
    Nat.pow_le_pow_left hcode T
  have hnd : n ≤ d := by
    dsimp [d]
    omega
  have hpow : 2 ^ n ≤ 2 ^ d :=
    Nat.pow_le_pow_of_le (by decide : 1 < 2) hnd
  let startCode : SepCode h q N := sepEncode N (initial A)
  let S : Set (List (SepCode h q N)) :=
    {l | l.length ≤ T ∧ l.head? = some startCode}
  obtain ⟨hfinite, hcard⟩ := card_patterns_lt startCode hC T hT
  letI : Fintype S := hfinite.fintype
  have hcount : Fintype.card S < Fintype.card (Fin d → Bool) := by
    calc
      Fintype.card S = Nat.card S := (Nat.card_eq_fintype_card).symm
      _ = S.ncard := Nat.card_coe_set_eq S
      _ < Fintype.card (SepCode h q N) ^ T := hcard
      _ ≤ ((q + 1) * (4 * p * (n + 1) + 1) ^ h) ^ T := hcodepow
      _ < 2 ^ n := hcut
      _ ≤ 2 ^ d := hpow
      _ = Fintype.card (Fin d → Bool) := by
        rw [Fintype.card_pi_const, Fintype.card_bool]
  let run : ∀ u : Fin d → Bool, SepRun A (sepWord h d a.val u u) :=
    fun u => Classical.choice (sep_run_exists A hA d a.val hd haNat u)
  let raw : (Fin d → Bool) → List (Config h q) :=
    fun u => pattern (sepLayout d) (run u).trace
  have hlen (u : Fin d → Bool) :
      (sepWord h d a.val u u).length = N := by
    simpa [N] using sepWord_length h d a.val u u haNat
  have hrawLen (u : Fin d → Bool) : (raw u).length ≤ T := by
    exact sep_pattern_length A d hd (sepWord h d a.val u u)
      (run u).trace (run u).first (run u).valid (hlen u)
  have hrawHead (u : Fin d → Bool) :
      (raw u).head? = some (initial A) := by
    change (pattern (sepLayout d) (run u).trace).head? = _
    rw [pattern_head]
    exact (run u).first
  have hrawBound (u : Fin d → Bool) :
      ∀ c ∈ raw u, ∀ i, c.pos i ≤ N := by
    intro c hc i
    have hm : c ∈ (run u).trace :=
      (pattern_sublist (sepLayout d) (run u).trace).subset hc
    have hp' := sep_run_bound A (sepWord h d a.val u u)
      (run u).trace (run u).first (run u).valid c hm i
    rw [hlen u] at hp'
    exact hp'
  let pat : (Fin d → Bool) → S := fun u =>
    ⟨(raw u).map (sepEncode N), by
      change ((raw u).map (sepEncode N)).length ≤ T ∧
        ((raw u).map (sepEncode N)).head? = some startCode
      constructor
      · rw [List.length_map]
        exact hrawLen u
      · rw [List.head?_map, hrawHead u]
        rfl⟩
  have hrawEq (u v : Fin d → Bool) (he : pat u = pat v) :
      raw u = raw v := by
    apply sep_code_list_inj A N (raw u) (raw v)
      (hrawBound u) (hrawBound v)
    exact congrArg Subtype.val he
  have huncFin :
      ∀ t (i j : Fin h), i ≠ j →
        ¬ (f (4 * sepPairCount h * d) t i / (2 * d) = a.val ∧
          f (4 * sepPairCount h * d) t j / (2 * d) =
            2 * sepPairCount h - 1 - a.val) := by
    intro t i j hij hpair
    exact hunc ⟨t, i, j, hij, hpair⟩
  have hrawMiss (u : Fin d → Bool) : SepMisses d a (raw u) := by
    exact sep_pattern_miss A f hf d a huncFin
      (sepWord h d a.val u u) (run u).trace
      (run u).first (run u).valid (hlen u)
  have hnot : ¬ Function.Injective pat :=
    Fintype.not_injective_of_card_lt pat hcount
  obtain ⟨u, v, hsame, hne⟩ :=
    Function.not_injective_iff.mp hnot
  have hpat : raw u = raw v := hrawEq u v hsame
  exact sep_splice_false hyb h d a hd a.isLt A hA u v hne
    (run u) (run v) hpat (hrawMiss u)

/-- The same splicing lower bound for padded data independence (Theorem 17). -/
theorem langSep_not_mem_RDi_of_hybrid
    (hyb : ∀ (h d a : ℕ), 0 < d → a < sepPairCount h →
      ∀ (u v : Fin d → Bool), u ≠ v → sepWord h d a u v ∉ langSep) :
    ∀ h : ℕ, 1 ≤ h → langSep ∉ RDi (Fin 3) h true := by
  intro h hh
  rintro ⟨q, A, hd, hi, he⟩
  exact langSep_not_mem_RDiPrefix_of_hybrid hyb h hh
    ⟨q, A, hd, dataIndependent_prefix hi, he⟩

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.langSep_not_mem_RDiPrefix_of_hybrid
#print axioms Agafonov.MultiheadLanguage.langSep_not_mem_RDi_of_hybrid
