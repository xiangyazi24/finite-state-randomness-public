import Agafonov.Kamae1973.AbramovFinitePast
import Agafonov.Kamae1973.AbramovFiniteEntropyTools

/-!
# Decoding the finite binary past from capped returns

A finite scanner records the last return age and the preceding capped gaps,
oldest first. Reading the gaps in reverse reconstructs the last binary
symbols. This is the finite decoder in Kamae (1973), formula (4.24),
and the cylinder-level argument of the cold review, section 6.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The suffix of length n of a chronological word of length T. -/
def returnBinaryPastSuffix (T n : ℕ) (h : n ≤ T)
    (x : Fin T → Bool) : Fin n → Bool :=
  fun i => x ⟨T - n + i.val, by omega⟩

/-- Decode the last n binary sites from age and n predecessor gap caps. -/
def returnDecodedBinaryPast (n : ℕ)
    (q : ReturnAgeAtom n (n + 1) n) : Fin n → Bool :=
  match q with
  | none => fun _ => false
  | some (a, v) =>
      fun i =>
        decide (∃ j : Fin (n + 1),
          n - i.val = a.val + 1 +
            ∑ t : Fin n,
              if t.val < j.val then
                (v ⟨n - 1 - t.val, by omega⟩).val
              else 0)

/-- The first n-bit suffix can be read as the corresponding one-based
past ages, with the original finite scanner convention. -/
private theorem returnPastBit_suffix
    (T n : ℕ) (h : n ≤ T) (x : Fin T → Bool) (i : Fin n) :
    returnPastBit x (n - i.val) = returnBinaryPastSuffix T n h x i := by
  classical
  have hpos : 0 < n - i.val := by omega
  have hle : n - i.val ≤ T := by omega
  unfold returnPastBit returnBinaryPastSuffix
  rw [dif_pos ⟨hpos, hle⟩]
  apply congrArg x
  apply Fin.ext
  change T - (n - i.val) = T - n + i.val
  omega

/-- A present selected age determines a nonempty set for the predecessor
minimum operation. -/
private theorem returnPastPreviousAge_of_true_after
    (T : ℕ) (x : Fin T → Bool) (a c : ℕ)
    (hac : a < c) (hc : c ≤ T)
    (hbit : returnPastBit x c = true) :
    ∃ b : ℕ,
      returnPastPreviousAge T x a = some b ∧
      a < b ∧ b ≤ c ∧ returnPastBit x b = true := by
  classical
  let s : Finset ℕ :=
    (Finset.range (T + 1)).filter
      (fun b => a < b ∧ returnPastBit x b = true)
  have hmem : c ∈ s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), ⟨hac, hbit⟩⟩
  have hs : s.Nonempty := ⟨c, hmem⟩
  let b := s.min' hs
  have hbmem := Finset.min'_mem s hs
  have hbc := Finset.min'_le s c hmem
  have hbinfo : a < b ∧ returnPastBit x b = true :=
    (Finset.mem_filter.mp hbmem).2
  refine ⟨b, ?_, hbinfo.1, hbc, hbinfo.2⟩
  change (if hs' : s.Nonempty then some (s.min' hs') else none) =
    some b
  simp [hs, b]

/-- A successful predecessor lookup is strictly earlier in physical
time and still selects a true bit. -/
private theorem returnPastPreviousAge_some_spec
    (T : ℕ) (x : Fin T → Bool) (a b : ℕ)
    (h : returnPastPreviousAge T x a = some b) :
    a < b ∧ returnPastBit x b = true := by
  classical
  let s : Finset ℕ :=
    (Finset.range (T + 1)).filter
      (fun c => a < c ∧ returnPastBit x c = true)
  have hs : s.Nonempty := by
    by_contra hn
    have hnone : returnPastPreviousAge T x a = none := by
      change (if hs' : s.Nonempty then some (s.min' hs') else none) =
        none
      simp [hn]
    rw [hnone] at h
    cases h
  have hmin : s.min' hs = b := by
    have heq : returnPastPreviousAge T x a = some (s.min' hs) := by
      change (if hs' : s.Nonempty then some (s.min' hs') else none) =
        some (s.min' hs)
      simp [hs]
    rw [heq] at h
    exact Option.some.inj h
  have hbmem : b ∈ s := by
    rw [← hmin]
    exact Finset.min'_mem s hs
  exact (Finset.mem_filter.mp hbmem).2

/-- The earliest true age among the last n binary sites is a lower
bound for every other true age in that interval. -/
private theorem returnPastLatestAge_some_spec
    (T n : ℕ) (x : Fin T → Bool) (a : Fin n)
    (h : returnPastLatestAge T n x = some a) :
    returnPastBit x (a.val + 1) = true ∧
      ∀ v : Fin n, returnPastBit x (v.val + 1) = true → a ≤ v := by
  classical
  let s : Finset (Fin n) :=
    Finset.univ.filter (fun v => returnPastBit x (v.val + 1) = true)
  have hs : s.Nonempty := by
    by_contra hn
    have hnone : returnPastLatestAge T n x = none := by
      change (if hs' : s.Nonempty then some (s.min' hs') else none) =
        none
      simp [hn]
    rw [hnone] at h
    cases h
  have hmin : s.min' hs = a := by
    have heq : returnPastLatestAge T n x = some (s.min' hs) := by
      change (if hs' : s.Nonempty then some (s.min' hs') else none) =
        some (s.min' hs)
      simp [hs]
    rw [heq] at h
    exact Option.some.inj h
  have ha : a ∈ s := by
    rw [← hmin]
    exact Finset.min'_mem s hs
  constructor
  · exact (Finset.mem_filter.mp ha).2
  · intro v hv
    have hvmem : v ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    rw [← hmin]
    exact Finset.min'_le s v hvmem

/-- When no last-n selected age exists, all one-based ages at most n
have false past bits. -/
private theorem returnPastLatestAge_none_spec
    (T n : ℕ) (x : Fin T → Bool)
    (h : returnPastLatestAge T n x = none) :
    ∀ v : Fin n, returnPastBit x (v.val + 1) = false := by
  classical
  let s : Finset (Fin n) :=
    Finset.univ.filter (fun v => returnPastBit x (v.val + 1) = true)
  have hs : ¬ s.Nonempty := by
    intro hn
    have heq : returnPastLatestAge T n x = some (s.min' hn) := by
      change (if hs' : s.Nonempty then some (s.min' hs') else none) =
        some (s.min' hn)
      simp [hn]
    rw [heq] at h
    cases h
  intro v
  cases hb : returnPastBit x (v.val + 1) with
  | false => rfl
  | true =>
      have hm : v ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      exact (hs ⟨v, hm⟩).elim

/-- Every selected past age c after an initial age a is encountered
by the predecessor scanner within at most c-a steps. -/
private theorem returnPastAgeChain_hits
    (T : ℕ) (x : Fin T → Bool) (a c : ℕ)
    (hac : a ≤ c) (hc : c ≤ T)
    (hbit : returnPastBit x c = true) :
    ∃ j : ℕ, j ≤ c - a ∧
      returnPastAgeChain T x a j = some c := by
  by_cases heq : a = c
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp [returnPastAgeChain, heq]
  have halt : a < c := by omega
  have hprogress : ∀ k : ℕ, k ≤ c - a →
      (∃ j : ℕ, j ≤ k ∧ returnPastAgeChain T x a j = some c) ∨
      (∃ b : ℕ, returnPastAgeChain T x a k = some b ∧
        a + k ≤ b ∧ b < c) := by
    intro k
    induction k with
    | zero =>
        intro _
        right
        refine ⟨a, rfl, ?_, halt⟩
        simp
    | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨j, hj, hchain⟩ |
          ⟨b, hchain, hbound, hbc⟩
        · left
          exact ⟨j, by omega, hchain⟩
        · obtain ⟨b', hprev, hbb', hb'c, _⟩ :=
            returnPastPreviousAge_of_true_after T x b c hbc hc hbit
          have hnext : returnPastAgeChain T x a (k + 1) = some b' := by
            change (returnPastAgeChain T x a k).bind
              (returnPastPreviousAge T x) = some b'
            simpa [hchain] using hprev
          by_cases heq' : b' = c
          · left
            exact ⟨k + 1, le_rfl, heq' ▸ hnext⟩
          · right
            refine ⟨b', hnext, ?_, ?_⟩ <;> omega
  rcases hprogress (c - a) le_rfl with ⟨j, hj, hchain⟩ |
    ⟨b, _, hlow, hhigh⟩
  · exact ⟨j, hj, hchain⟩
  · omega

/-- Reverse the oldest-first cap word to obtain newest-first positive
gap increments for the decoder. -/
private def returnDecoderReverseLetter
    (n : ℕ) (v : Fin n → Fin (n + 2)) (t : Fin n) : ℕ :=
  (v ⟨n - 1 - t.val, by omega⟩).val

/-- Sum the first j newest-first gap increments. -/
private def returnDecoderPrefixSum
    (n : ℕ) (v : Fin n → Fin (n + 2)) (j : ℕ) : ℕ :=
  ∑ t : Fin n,
    if t.val < j then returnDecoderReverseLetter n v t else 0

/-- The decoded one-based age after j predecessor gaps. -/
private def returnDecoderAge
    (n : ℕ) (a : Fin n) (v : Fin n → Fin (n + 2)) (j : ℕ) : ℕ :=
  a.val + 1 + returnDecoderPrefixSum n v j

/-- The first j reverse gaps obey the usual finite prefix recurrence. -/
private theorem returnDecoderPrefixSum_succ
    (n : ℕ) (v : Fin n → Fin (n + 2))
    (j : ℕ) (hj : j < n) :
    returnDecoderPrefixSum n v (j + 1) =
      returnDecoderPrefixSum n v j +
        returnDecoderReverseLetter n v ⟨j, hj⟩ := by
  classical
  let t₀ : Fin n := ⟨j, hj⟩
  have hterm (t : Fin n) :
      (if t.val < j + 1 then returnDecoderReverseLetter n v t else 0) =
        (if t.val < j then returnDecoderReverseLetter n v t else 0) +
          (if t = t₀ then returnDecoderReverseLetter n v t else 0) := by
    by_cases ht : t.val < j
    · have hs : t.val < j + 1 := by omega
      have hne : t ≠ t₀ := by
        intro he
        have hv := congrArg Fin.val he
        dsimp [t₀] at hv
        omega
      simp [ht, hs, hne]
    · by_cases he : t.val = j
      · have heq : t = t₀ := Fin.ext he
        subst t
        simp [t₀]
      · have hs : ¬t.val < j + 1 := by omega
        have hne : t ≠ t₀ := by
          intro hv
          have heq := congrArg Fin.val hv
          dsimp [t₀] at heq
          omega
        simp [ht, hs, hne]
  unfold returnDecoderPrefixSum
  calc
    (∑ t : Fin n,
      if t.val < j + 1 then returnDecoderReverseLetter n v t else 0) =
        ∑ t : Fin n,
          ((if t.val < j then returnDecoderReverseLetter n v t else 0) +
            (if t = t₀ then returnDecoderReverseLetter n v t else 0)) := by
          apply Finset.sum_congr rfl
          intro t _
          exact hterm t
    _ = (∑ t : Fin n,
          if t.val < j then returnDecoderReverseLetter n v t else 0) +
        (∑ t : Fin n,
          if t = t₀ then returnDecoderReverseLetter n v t else 0) :=
      Finset.sum_add_distrib
    _ = (∑ t : Fin n,
          if t.val < j then returnDecoderReverseLetter n v t else 0) +
          returnDecoderReverseLetter n v t₀ := by
      simp

/-- The decoded age increases by the next recapped gap. -/
private theorem returnDecoderAge_succ
    (n : ℕ) (a : Fin n) (v : Fin n → Fin (n + 2))
    (j : ℕ) (hj : j < n) :
    returnDecoderAge n a v (j + 1) =
      returnDecoderAge n a v j +
        returnDecoderReverseLetter n v ⟨j, hj⟩ := by
  unfold returnDecoderAge
  rw [returnDecoderPrefixSum_succ n v j hj]
  omega

/-- The first decoded age is the most recent observed age. -/
private theorem returnDecoderAge_zero
    (n : ℕ) (a : Fin n) (v : Fin n → Fin (n + 2)) :
    returnDecoderAge n a v 0 = a.val + 1 := by
  simp [returnDecoderAge, returnDecoderPrefixSum]

/-- The next reverse decoder gap is the cap of the next difference
between successive scanner ages. -/
private theorem returnDecoderReverseLetter_history
    (T n : ℕ) (x : Fin T → Bool) (a : Fin n)
    (j : ℕ) (hj : j < n) :
    returnDecoderReverseLetter n
        (returnPastHistoryTuple T n (n + 1) n x a) ⟨j, hj⟩ =
      min
        ((returnPastAgeChain T x (a.val + 1) (j + 1)).getD 0 -
          (returnPastAgeChain T x (a.val + 1) j).getD 0)
        (n + 1) := by
  have hk : n - (n - 1 - j) = j + 1 := by omega
  simp only [returnDecoderReverseLetter, returnPastHistoryTuple,
    Fin.val_mk]
  rw [hk]
  have hsub : j + 1 - 1 = j := by omega
  rw [hsub]

/-- A successful scanner chain step exposes its previous age and the
next strictly older true age. -/
private theorem returnPastAgeChain_succ_some
    (T : ℕ) (x : Fin T → Bool) (age j b : ℕ)
    (h : returnPastAgeChain T x age (j + 1) = some b) :
    ∃ c : ℕ,
      returnPastAgeChain T x age j = some c ∧
      returnPastPreviousAge T x c = some b := by
  change (returnPastAgeChain T x age j).bind
    (returnPastPreviousAge T x) = some b at h
  cases hc : returnPastAgeChain T x age j with
  | none =>
      simp [hc] at h
  | some c =>
      refine ⟨c, rfl, ?_⟩
      simpa [hc] using h

/-- A complete chain ending at an age within the observation window
has the exact cumulative decoded age: no cap can have truncated any
gap relevant to that window. -/
private theorem returnDecoderAge_eq_chain_of_small
    (T n : ℕ) (x : Fin T → Bool) (a : Fin n)
    (j b : ℕ) (hj : j ≤ n)
    (hb : b ≤ n)
    (hchain : returnPastAgeChain T x (a.val + 1) j = some b) :
    returnDecoderAge n a
      (returnPastHistoryTuple T n (n + 1) n x a) j = b := by
  induction j generalizing b with
  | zero =>
      have hage : b = a.val + 1 := by
        change some (a.val + 1) = some b at hchain
        exact (Option.some.inj hchain).symm
      rw [hage]
      exact returnDecoderAge_zero n a _
  | succ j ih =>
      have hjlt : j < n := by omega
      obtain ⟨c, hc, hprev⟩ :=
        returnPastAgeChain_succ_some T x (a.val + 1) j b hchain
      have hlt : c < b :=
        (returnPastPreviousAge_some_spec T x c b hprev).1
      have hcsmall : c ≤ n := by omega
      have hearly := ih c (by omega) hcsmall hc
      have hrev := returnDecoderReverseLetter_history T n x a j hjlt
      rw [returnDecoderAge_succ n a _ j hjlt, hrev, hearly]
      rw [hchain, hc, Option.getD_some, Option.getD_some]
      have hgap : min (b - c) (n + 1) = b - c :=
        min_eq_left (by omega)
      rw [hgap]
      omega

/-- Every decoded age lying in the observation window is a genuinely
selected age. Missing predecessor chains contribute zero additional
length and cannot create a spurious bit. -/
private theorem returnDecoderAge_sound
    (T n : ℕ) (x : Fin T → Bool) (a : Fin n)
    (hfirst : returnPastBit x (a.val + 1) = true)
    (j : ℕ) (hj : j ≤ n)
    (hsmall :
      returnDecoderAge n a
        (returnPastHistoryTuple T n (n + 1) n x a) j ≤ n) :
    returnPastBit x
      (returnDecoderAge n a
        (returnPastHistoryTuple T n (n + 1) n x a) j) = true := by
  let v := returnPastHistoryTuple T n (n + 1) n x a
  let s : ℕ → ℕ := returnDecoderAge n a v
  have hstate : ∀ k : ℕ, k ≤ n →
      n < s k ∨
      ((returnPastAgeChain T x (a.val + 1) k = some (s k) ∨
          returnPastAgeChain T x (a.val + 1) k = none) ∧
        returnPastBit x (s k) = true) := by
    intro k
    induction k with
    | zero =>
        intro _
        right
        constructor
        · left
          simp [s, returnDecoderAge_zero, returnPastAgeChain]
        · simpa [s, returnDecoderAge_zero] using hfirst
    | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        have hstep : s (k + 1) =
            s k + returnDecoderReverseLetter n v ⟨k, hkn⟩ :=
          returnDecoderAge_succ n a v k hkn
        have hdelta := returnDecoderReverseLetter_history T n x a k hkn
        rcases ih (by omega) with hhigh | ⟨hchain, hbit⟩
        · left
          omega
        · rcases hchain with hsome | hnone
          · have hprevCases :
                (returnPastAgeChain T x (a.val + 1) (k + 1)) =
                  returnPastPreviousAge T x (s k) := by
              change (returnPastAgeChain T x (a.val + 1) k).bind
                (returnPastPreviousAge T x) =
                returnPastPreviousAge T x (s k)
              rw [hsome]
              rfl
            cases hp : returnPastPreviousAge T x (s k) with
            | none =>
                right
                have hzero : s (k + 1) = s k := by
                  rw [hstep, hdelta, hprevCases, hp, hsome]
                  simp
                constructor
                · right
                  exact hprevCases.trans hp
                · rw [hzero]
                  exact hbit
            | some b =>
                have hprops := returnPastPreviousAge_some_spec T x (s k) b hp
                have hdelta' :
                    returnDecoderReverseLetter n v ⟨k, hkn⟩ =
                      min (b - s k) (n + 1) := by
                  rw [hdelta, hprevCases, hp, hsome]
                  simp
                by_cases hgap : b - s k ≤ n + 1
                · have heq : s (k + 1) = b := by
                    rw [hstep, hdelta', min_eq_left hgap]
                    omega
                  by_cases hb : b ≤ n
                  · right
                    constructor
                    · left
                      rw [heq, hprevCases, hp]
                    · rw [heq]
                      exact hprops.2
                  · left
                    omega
                · left
                  rw [hstep, hdelta', min_eq_right (by omega)]
                  omega
          · right
            have hnoneNext :
                returnPastAgeChain T x (a.val + 1) (k + 1) = none := by
              change (returnPastAgeChain T x (a.val + 1) k).bind
                (returnPastPreviousAge T x) = none
              rw [hnone]
              rfl
            have heq : s (k + 1) = s k := by
              rw [hstep, hdelta, hnoneNext, hnone]
              simp
            constructor
            · right
              exact hnoneNext
            · rw [heq]
              exact hbit
  rcases hstate j hj with hhigh | ⟨_, hbit⟩
  · exact (False.elim (Nat.not_lt_of_ge hsmall hhigh))
  · exact hbit

/-- For a finite scanner the decoder reconstructs every bit in the final
window exactly; earlier unobserved returns do not affect this window. -/
private theorem returnFiniteHistory_decodes_suffix
    (T n : ℕ) (h : n ≤ T) (x : Fin T → Bool) :
    returnDecodedBinaryPast n
        (returnFiniteHistoryPartition T n (n + 1) n x) =
      returnBinaryPastSuffix T n h x := by
  classical
  funext i
  let age : ℕ := n - i.val
  have hage : 0 < age ∧ age ≤ n := by
    dsimp [age]
    omega
  have hbit : returnPastBit x age =
      returnBinaryPastSuffix T n h x i :=
    returnPastBit_suffix T n h x i
  cases hlatest : returnPastLatestAge T n x with
  | none =>
      simp only [returnFiniteHistoryPartition, hlatest, returnDecodedBinaryPast]
      have hfalse : returnPastBit x age = false := by
        let a : Fin n := ⟨age - 1, by omega⟩
        have h := returnPastLatestAge_none_spec T n x hlatest a
        have ha : a.val + 1 = age := by dsimp [a]; omega
        rw [ha] at h
        exact h
      change false = returnBinaryPastSuffix T n h x i
      rw [← hbit]
      exact hfalse.symm
  | some a =>
      simp only [returnFiniteHistoryPartition, hlatest, returnDecodedBinaryPast]
      let v := returnPastHistoryTuple T n (n + 1) n x a
      have hfirst := (returnPastLatestAge_some_spec T n x a hlatest).1
      have hmin := (returnPastLatestAge_some_spec T n x a hlatest).2
      have hiff :
          (∃ j : Fin (n + 1),
            age = returnDecoderAge n a v j.val) ↔
          returnPastBit x age = true := by
        constructor
        · rintro ⟨j, hj⟩
          have hsmall :
              returnDecoderAge n a v j.val ≤ n := by omega
          have hs := returnDecoderAge_sound T n x a hfirst
            j.val (by omega) hsmall
          rw [← hj] at hs
          exact hs
        · intro ht
          let aTarget : Fin n := ⟨age - 1, by omega⟩
          have hTargetIndex : aTarget.val + 1 = age := by
            dsimp [aTarget]
            omega
          have hle : a.val + 1 ≤ age := by
            have hlt := hmin aTarget (by rwa [hTargetIndex])
            have hval : a.val ≤ aTarget.val := hlt
            omega
          obtain ⟨j, hj, hchain⟩ :=
            returnPastAgeChain_hits T x (a.val + 1) age hle
              (by omega) ht
          have hjn : j ≤ n := by omega
          have hdecoded :
              returnDecoderAge n a v j = age :=
            returnDecoderAge_eq_chain_of_small T n x a j age hjn
              hage.2 hchain
          exact ⟨⟨j, by omega⟩, hdecoded.symm⟩
      change decide (∃ j : Fin (n + 1),
        age = returnDecoderAge n a v j.val) =
        returnBinaryPastSuffix T n h x i
      rw [← hbit]
      cases hb : returnPastBit x age with
      | false =>
          have hn : ¬ ∃ j : Fin (n + 1),
              age = returnDecoderAge n a v j.val := by
            intro hj
            have ht := hiff.mp hj
            rw [hb] at ht
            cases ht
          simp [hn]
      | true =>
          have he : ∃ j : Fin (n + 1),
              age = returnDecoderAge n a v j.val :=
            hiff.mpr hb
          simp [he]

/-- For the finite scanner, the mismatch mass is at most n times the
physical return shortage. In fact the decoder agrees pointwise whenever
the scanned past contains the entire observation window. -/
theorem returnFiniteHistory_decoder_error_le
    (μ : BlockFamily Bool) (n T : ℕ) (h : n ≤ T) :
    (∑ x : Fin T → Bool,
      if returnDecodedBinaryPast n
          (returnFiniteHistoryPartition T n (n + 1) n x) =
          returnBinaryPastSuffix T n h x then
        (0 : ℝ)
      else μ.law T x) ≤
      (n : ℝ) * returnShortageMass μ n (T - n) := by
  classical
  have hzero :
      (∑ x : Fin T → Bool,
        if returnDecodedBinaryPast n
            (returnFiniteHistoryPartition T n (n + 1) n x) =
            returnBinaryPastSuffix T n h x then
          (0 : ℝ)
        else μ.law T x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [if_pos (returnFiniteHistory_decodes_suffix T n h x)]
  rw [hzero]
  exact mul_nonneg (Nat.cast_nonneg n) (returnShortageMass_nonneg μ n (T - n))


/-- Prefixing one additional oldest bit does not alter the observed
last-n suffix of a chronological finite past. -/
private theorem returnBinaryPastSuffix_cons
    (T n : ℕ) (h : n ≤ T) (c : Bool)
    (u : Fin T → Bool) :
    returnBinaryPastSuffix (T + 1) n (by omega)
      (Fin.cons c u) = returnBinaryPastSuffix T n h u := by
  funext i
  have hi : i.val < n := i.isLt
  have hnew : T + 1 - n + i.val < T + 1 := by omega
  have hold : T - n + i.val < T := by omega
  have heq :
      (⟨T + 1 - n + i.val, hnew⟩ : Fin (T + 1)) =
        (⟨T - n + i.val, hold⟩ : Fin T).succ := by
    apply Fin.ext
    change T + 1 - n + i.val = T - n + i.val + 1
    omega
  dsimp only [returnBinaryPastSuffix]
  rw [heq, Fin.cons_succ]

/-- Marginalizing an arbitrary number of leading binary coordinates
preserves the law of the final n bits and the next bit, by stationarity.
This is the finite-cylinder suffix identity in Kamae (1973), (4.24). -/
private theorem returnBinaryPastSuffix_law
    (μ : BlockFamily Bool) (n T : ℕ) (h : n ≤ T)
    (v : Fin n → Bool) (b : Bool) :
    (∑ u : Fin T → Bool,
      if returnBinaryPastSuffix T n h u = v then
        μ.law (T + 1) (Fin.snoc u b)
      else 0) =
      μ.law (n + 1) (Fin.snoc v b) := by
  classical
  induction T, h using Nat.le_induction with
  | base =>
      have hsame :
          ∀ u : Fin n → Bool,
            returnBinaryPastSuffix n n (Nat.le_refl n) u = u := by
        intro u
        funext i
        simp [returnBinaryPastSuffix]
      simp only [hsame]
      simp
  | succ T h ih =>
      let e : Bool × (Fin T → Bool) ≃ (Fin (T + 1) → Bool) :=
        Fin.consEquiv (fun _ : Fin (T + 1) => Bool)
      have hrewrite :
          (∑ u : Fin (T + 1) → Bool,
            if returnBinaryPastSuffix (T + 1) n (by omega) u = v then
              μ.law (T + 2) (Fin.snoc u b) else 0) =
          ∑ u : Fin T → Bool,
            if returnBinaryPastSuffix T n h u = v then
              μ.law (T + 1) (Fin.snoc u b) else 0 := by
        calc
          _ = ∑ z : Bool × (Fin T → Bool),
              if returnBinaryPastSuffix (T + 1) n (by omega)
                  (e z) = v then
                μ.law (T + 2) (Fin.snoc (e z) b)
              else 0 := by
                exact (e.sum_comp (fun u : Fin (T + 1) → Bool =>
                  if returnBinaryPastSuffix (T + 1) n (by omega) u = v then
                    μ.law (T + 2) (Fin.snoc u b) else 0)).symm
          _ = ∑ u : Fin T → Bool, ∑ a : Bool,
              if returnBinaryPastSuffix T n h u = v then
                μ.law (T + 2) (Fin.cons a (Fin.snoc u b))
              else 0 := by
                rw [Fintype.sum_prod_type, Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro a _
                change (if returnBinaryPastSuffix (T + 1) n (by omega)
                  (Fin.cons a u) = v then
                  μ.law (T + 2) (Fin.snoc (Fin.cons a u) b) else 0) =
                    (if returnBinaryPastSuffix T n h u = v then
                      μ.law (T + 2) (Fin.cons a (Fin.snoc u b)) else 0)
                rw [returnBinaryPastSuffix_cons T n h]
                rw [Fin.cons_snoc_eq_snoc_cons]
          _ = ∑ u : Fin T → Bool,
              if returnBinaryPastSuffix T n h u = v then
                μ.law (T + 1) (Fin.snoc u b) else 0 := by
              apply Finset.sum_congr rfl
              intro u _
              by_cases hu : returnBinaryPastSuffix T n h u = v
              · simp only [if_pos hu]
                exact μ.shift_invariant (T + 1) (Fin.snoc u b)
              · simp [hu]
      exact hrewrite.trans ih

/-- Coarsening a finite joint law successively by two deterministic
functions agrees with coarsening by their composition. -/
private theorem returnFiniteJointCoarsen_comp
    {X Y Z B : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype B] (f : X → Y) (g : Y → Z)
    (J : X × B → ℝ) :
    finiteJointCoarsen g (finiteJointCoarsen f J) =
      finiteJointCoarsen (g ∘ f) J := by
  classical
  funext zb
  rcases zb with ⟨z, b⟩
  unfold finiteJointCoarsen
  calc
    (∑ y : Y,
      if g y = z then
        (∑ x : X, if f x = y then J (x, b) else 0)
      else 0) =
        ∑ y : Y, ∑ x : X,
          if g y = z ∧ f x = y then J (x, b) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : g y = z
        · simp [hy]
        · simp [hy]
    _ = ∑ x : X, ∑ y : Y,
          if g y = z ∧ f x = y then J (x, b) else 0 :=
      Finset.sum_comm
    _ = ∑ x : X, if g (f x) = z then J (x, b) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        have hterm (y : Y) :
            (if g y = z ∧ f x = y then J (x, b) else 0) =
              (if f x = y then
                (if g (f x) = z then J (x, b) else 0)
              else 0) := by
          by_cases hxy : f x = y
          · subst y
            simp
          · simp [hxy]
        calc
          (∑ y : Y,
            if g y = z ∧ f x = y then J (x, b) else 0) =
              ∑ y : Y,
                if f x = y then
                  (if g (f x) = z then J (x, b) else 0)
                else 0 := by
                  apply Finset.sum_congr rfl
                  intro y _
                  exact hterm y
          _ = if g (f x) = z then J (x, b) else 0 := by
            simp

/-- The finite scanner joint law, recapped by the explicit decoder,
is exactly the n-bit past/present cylinder table. -/
private theorem returnFiniteHistory_decoder_joint
    (μ : BlockFamily Bool) (T n : ℕ) (h : n ≤ T) :
    finiteJointCoarsen (returnDecodedBinaryPast n)
        (returnFiniteHistoryJoint μ T n (n + 1) n) =
      returnBinaryPastJoint μ n := by
  classical
  rw [returnFiniteHistoryJoint_is_coarsening]
  rw [returnFiniteJointCoarsen_comp]
  have hfun :
      (returnDecodedBinaryPast n ∘
        returnFiniteHistoryPartition T n (n + 1) n) =
        returnBinaryPastSuffix T n h := by
    funext u
    exact returnFiniteHistory_decodes_suffix T n h u
  rw [hfun]
  funext xb
  rcases xb with ⟨v, b⟩
  calc
    finiteJointCoarsen (returnBinaryPastSuffix T n h)
        (returnBinaryPastJoint μ T) (v, b) =
        (∑ u : Fin T → Bool,
          if returnBinaryPastSuffix T n h u = v then
            μ.law (T + 1) (Fin.snoc u b) else 0) := by
      unfold finiteJointCoarsen
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : returnBinaryPastSuffix T n h u = v
      · simp [hu, returnBinaryPastJoint]
      · simp [hu]
    _ = returnBinaryPastJoint μ n (v, b) :=
      returnBinaryPastSuffix_law μ n T h v b


/-- The limiting stationary age/history joint table is supported on
the exact graph of the deterministic n-bit past decoder. This replaces
an informal null-set assertion by finite-table convergence, as in
Kamae (1973), (4.24), and the cold review, section 6. -/
theorem returnAgeHistoryJoint_decodes_past
    (μ : BlockFamily Bool) (n : ℕ)
    (x : Fin n → Bool) (b : Bool) :
    (∑ q : ReturnAgeAtom n (n + 1) n,
      if returnDecodedBinaryPast n q = x then
        returnAgeHistoryJoint μ n (n + 1) n (q, b)
      else 0) =
      returnBinaryPastJoint μ n (x, b) := by
  classical
  have hlim :
      Filter.Tendsto (fun T : ℕ =>
        ∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
          else 0)
        Filter.atTop
        (nhds (∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnAgeHistoryJoint μ n (n + 1) n (q, b)
          else 0)) := by
    apply tendsto_finsetSum (Finset.univ : Finset
      (ReturnAgeAtom n (n + 1) n))
    intro q _
    by_cases hq : returnDecodedBinaryPast n q = x
    · simp only [if_pos hq]
      exact returnFiniteHistoryJoint_tendsto μ n (n + 1) n (q, b)
    · simp only [if_neg hq]
      exact tendsto_const_nhds
  have hconst : ∀ᶠ T : ℕ in Filter.atTop,
      (∑ q : ReturnAgeAtom n (n + 1) n,
        if returnDecodedBinaryPast n q = x then
          returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
        else 0) =
      returnBinaryPastJoint μ n (x, b) := by
    filter_upwards [Filter.eventually_ge_atTop n] with T hT
    have h := congrFun (returnFiniteHistory_decoder_joint μ T n hT) (x, b)
    calc
      (∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
          else 0) =
          finiteJointCoarsen (returnDecodedBinaryPast n)
            (returnFiniteHistoryJoint μ T n (n + 1) n) (x, b) := by
        unfold finiteJointCoarsen
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : returnDecodedBinaryPast n q = x
        · simp [hq]
        · simp [hq]
      _ = returnBinaryPastJoint μ n (x, b) := h
  have hlimConst :
      Filter.Tendsto (fun T : ℕ =>
        ∑ q : ReturnAgeAtom n (n + 1) n,
          if returnDecodedBinaryPast n q = x then
            returnFiniteHistoryJoint μ T n (n + 1) n (q, b)
          else 0)
        Filter.atTop (nhds (returnBinaryPastJoint μ n (x, b))) :=
    tendsto_const_nhds.congr'
      (hconst.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hlim hlimConst

/-- The finite past decoder makes Q_n a refinement of the n-bit
past; finite conditional-entropy data processing therefore bounds its
conditional entropy by the n-th entropy increment.
Kamae (1973), formula (4.24), cold review section 6. -/
theorem returnAgeEntropy_le_binaryIncrement
    (μ : BlockFamily Bool) (n : ℕ) :
    returnAgeConditionalEntropy μ n (n + 1) n ≤
      μ.blockEntropy (n + 1) - μ.blockEntropy n := by
  classical
  let J : ReturnAgeAtom n (n + 1) n × Bool → ℝ :=
    returnAgeHistoryJoint μ n (n + 1) n
  have hnonneg : ∀ z, 0 ≤ J z :=
    returnAgeHistoryJoint_nonneg μ n (n + 1) n
  have htotal : (∑ z : ReturnAgeAtom n (n + 1) n × Bool, J z) = 1 :=
    returnAgeHistoryJoint_normalized μ n (n + 1) n
  have hcoarsen :
      finiteJointCoarsen (returnDecodedBinaryPast n) J =
        returnBinaryPastJoint μ n := by
    funext z
    rcases z with ⟨x, b⟩
    calc
      finiteJointCoarsen (returnDecodedBinaryPast n) J (x, b) =
          (∑ q : ReturnAgeAtom n (n + 1) n,
            if returnDecodedBinaryPast n q = x then J (q, b) else 0) := by
        unfold finiteJointCoarsen
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : returnDecodedBinaryPast n q = x
        · simp [hq]
        · simp [hq]
      _ = returnBinaryPastJoint μ n (x, b) :=
        returnAgeHistoryJoint_decodes_past μ n x b
  have hineq :=
    finiteConditionalEntropy_le_coarsen (returnDecodedBinaryPast n)
      J hnonneg htotal
  rw [hcoarsen] at hineq
  change returnAgeConditionalEntropy μ n (n + 1) n ≤
    returnBinaryPastConditionalEntropy μ n at hineq
  rw [returnBinaryPastConditionalEntropy_eq_increment μ n] at hineq
  exact hineq

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnFiniteHistory_decoder_error_le
#print axioms Agafonov.Kamae1973.returnAgeHistoryJoint_decodes_past
#print axioms Agafonov.Kamae1973.returnAgeEntropy_le_binaryIncrement
