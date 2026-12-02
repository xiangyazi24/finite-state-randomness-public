import Agafonov.MultiheadLanguage.Theorem8Claims
import Agafonov.MultiheadLanguage.ChecksKProof
import Agafonov.MultiheadLanguage.ObliviousProof

/-!
# Assembly of the cell-equation recognizer

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 8. The four stage claims imply that the finite-state
recognizer accepts exactly the cell equations. Its oblivious control
then supplies the common data-independent head schedule.
-/

namespace Agafonov.MultiheadLanguage

/-- The first cell equation, checked by the preface. -/
private def theorem8PrefaceEquation (K n : ℕ) (w : List (SigmaK K)) : Prop :=
  ∀ s, s < theorem8Length K n →
    trackAt w s 0 = trackAt w (s / theorem8Period K) 1

/-- The unscaled cell equations, indexed by the middle blocks. -/
private def theorem8MiddleEquations (K n : ℕ) (w : List (SigmaK K)) : Prop :=
  ∀ j, 1 ≤ j → j ≤ midCount K → ∀ q, q < theorem8Block n →
    trackAt w (theorem8Block n * j + q) (j + 1) =
      trackAt w (theorem8Tail K n + q) (j + 1)

/-- The scaled cell equations, indexed by the closing family of tracks. -/
private def theorem8ScaledEquations (K n : ℕ) (w : List (SigmaK K)) : Prop :=
  ∀ i, 1 ≤ i → i + 3 ≤ K →
    ∀ q, q < theorem8Block n * (2 * midCount K - theorem8Triangular i) →
      trackAt w (theorem8Block n * (1 + theorem8Triangular i) + q)
          (midCount K + i + 1) =
        trackAt w (theorem8Tail K n +
          q / (2 * midCount K - theorem8Triangular i)) (midCount K + i + 1)

/-- The triangular offsets satisfy the recurrence used to partition the
unscaled equation indices into disjoint consecutive intervals. -/
private theorem theorem8Triangular_succ (i : ℕ) :
    theorem8Triangular (i + 2) =
      theorem8Triangular (i + 1) + (i + 1) := by
  have h := Nat.choose_succ_succ' (i + 1) 1
  simp only [Nat.reduceAdd, Nat.choose_one_right] at h
  have h' : (i + 2).choose 2 = (i + 1).choose 2 + (i + 1) := by
    have h'' := h
    rw [Nat.add_comm (i + 1) ((i + 1).choose 2)] at h''
    change (i + 2).choose 2 = (i + 1).choose 2 + (i + 1) at h''
    exact h''
  calc
    theorem8Triangular (i + 2) = (i + 2).choose 2 := by
      rw [theorem8Triangular, ← Nat.choose_two_right]
    _ = (i + 1).choose 2 + (i + 1) := h'
    _ = theorem8Triangular (i + 1) + (i + 1) := by
      rw [theorem8Triangular, ← Nat.choose_two_right]

/-- The triangular offset is monotone. -/
private theorem theorem8Triangular_mono : Monotone theorem8Triangular := by
  intro a b hab
  unfold theorem8Triangular
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  exact Nat.choose_le_choose 2 hab

/-- The middle-pair count is one more than the last triangular offset. -/
private theorem theorem8_midCount_eq (K : ℕ) :
    midCount K = theorem8Triangular (K - 2) + 1 := by
  unfold midCount theorem8Triangular
  rw [← Nat.choose_two_right]
  omega

/-- Every phase/head pair checks one index in the interval assigned to
that head. These intervals lie in the middle equation range. -/
private theorem theorem8_phase_index_bounds (K p i : ℕ)
    (hpi : p ≤ i) (hi : i + 3 < K) :
    1 ≤ p + 1 + theorem8Triangular (i + 1) ∧
      p + 1 + theorem8Triangular (i + 1) ≤ midCount K := by
  have hrec := theorem8Triangular_succ i
  have hmono : theorem8Triangular (i + 2) ≤ theorem8Triangular (K - 2) :=
    theorem8Triangular_mono (show i + 2 ≤ K - 2 by omega)
  have hm := theorem8_midCount_eq K
  constructor
  · omega
  · calc
      p + 1 + theorem8Triangular (i + 1) ≤
          theorem8Triangular (i + 1) + (i + 1) := by omega
      _ = theorem8Triangular (i + 2) := hrec.symm
      _ ≤ theorem8Triangular (K - 2) := hmono
      _ ≤ midCount K := by rw [hm]; omega

/-- Every index strictly below the closing middle equation belongs to
exactly one triangular interval. The witness gives its phase and head. -/
private theorem theorem8_triangular_decompose (r j : ℕ)
    (hj : 1 ≤ j) (hjr : j ≤ theorem8Triangular (r + 1)) :
    ∃ i p, i < r ∧ p ≤ i ∧
      j = p + 1 + theorem8Triangular (i + 1) := by
  induction r with
  | zero =>
      simp [theorem8Triangular] at hjr
      omega
  | succ r ih =>
      by_cases hsmall : j ≤ theorem8Triangular (r + 1)
      · obtain ⟨i, p, hi, hp, heq⟩ := ih hsmall
        exact ⟨i, p, by omega, hp, heq⟩
      · have hrec := theorem8Triangular_succ r
        have hjr' : j ≤ theorem8Triangular (r + 1) + (r + 1) := by
          change j ≤ theorem8Triangular (r + 2) at hjr
          rw [hrec] at hjr
          exact hjr
        refine ⟨r, j - (theorem8Triangular (r + 1) + 1), by omega, ?_, ?_⟩
        · omega
        · omega

/-- The phase equations imply all unscaled middle equations. The phase
indices cover the triangular intervals, and the closing comparison
supplies the one remaining index. -/
private theorem theorem8_middle_of_phases (K : ℕ) (hK : 3 ≤ K)
    (n : ℕ) (w : List (SigmaK K))
    (hphase : ∀ p, p < K - 3 → theorem8PhaseEq K n w p)
    (hclosing : theorem8ClosingEq K n w) :
    theorem8MiddleEquations K n w := by
  intro j hj hjm q hq
  by_cases hlast : j = midCount K
  · subst j
    exact hclosing q hq
  · have hjlt : j < midCount K := by omega
    have hm := theorem8_midCount_eq K
    have hjtri : j ≤ theorem8Triangular (K - 2) := by
      rw [hm] at hjlt
      omega
    have hKsub : K - 3 + 1 = K - 2 := by omega
    have hjtri' : j ≤ theorem8Triangular ((K - 3) + 1) := by
      rw [hKsub]
      exact hjtri
    obtain ⟨i, p, hi, hpi, hjeq⟩ :=
      theorem8_triangular_decompose (K - 3) j hj hjtri'
    have hp : p < K - 3 := by omega
    have hiK : i + 3 < K := by omega
    have hEq := (hphase p hp).2 i hpi hiK q hq
    have htrack :
        p + 1 + theorem8Triangular (i + 1) + 1 =
          p + 2 + theorem8Triangular (i + 1) := by omega
    rw [hjeq, htrack]
    simpa [theorem8Block, theorem8Tail] using hEq

/-- All ordinary equations recorded by the checks are precisely the
second components of the phase claims together with the closing claim. -/
private theorem theorem8_phase_middle_of_checks (K : ℕ)
    (n : ℕ) (w : List (SigmaK K))
    (hmiddle : theorem8MiddleEquations K n w) :
    ∀ p, p < K - 3 →
      ∀ i, p ≤ i → i + 3 < K →
        ∀ u, u < theorem8Block n →
          trackAt w
              (theorem8Block n *
                (p + 1 + theorem8Triangular (i + 1)) + u)
              (p + 2 + theorem8Triangular (i + 1)) =
            trackAt w (theorem8Tail K n + u)
              (p + 2 + theorem8Triangular (i + 1)) := by
  intro p _hp i hpi hi u hu
  let j := p + 1 + theorem8Triangular (i + 1)
  have hj := theorem8_phase_index_bounds K p i hpi hi
  have hEq := hmiddle j hj.1 hj.2 u hu
  have htrack :
      p + 1 + theorem8Triangular (i + 1) + 1 =
        p + 2 + theorem8Triangular (i + 1) := by omega
  simpa [theorem8Block, theorem8Tail, j, htrack] using hEq

/-- The scaled equations in the phase claims are exactly the scaled
equations in the definition of the language. -/
private theorem theorem8_scaled_of_phases (K : ℕ) (n : ℕ)
    (w : List (SigmaK K))
    (hphase : ∀ p, p < K - 3 → theorem8PhaseEq K n w p) :
    theorem8ScaledEquations K n w := by
  intro i hi hiK q hq
  have hp : i - 1 < K - 3 := by omega
  have hidx : i - 1 + 1 = i := by omega
  have hq' :
      q < theorem8Block n *
        (2 * midCount K - theorem8Triangular ((i - 1) + 1)) := by
    simpa [hidx] using hq
  have hEq := (hphase (i - 1) hp).1 q hq'
  have htrack : midCount K + (i - 1) + 2 = midCount K + i + 1 := by omega
  simpa [theorem8Block, theorem8Tail, hidx, htrack] using hEq

/-- Every scaled equation in the checks is supplied by its phase. -/
private theorem theorem8_phase_scaled_of_checks (K : ℕ) (n : ℕ)
    (w : List (SigmaK K))
    (hscaled : theorem8ScaledEquations K n w) :
    ∀ p, p < K - 3 →
      ∀ q, q < theorem8Block n *
        (2 * midCount K - theorem8Triangular (p + 1)) →
        trackAt w
            (theorem8Block n *
              (1 + theorem8Triangular (p + 1)) + q)
            (midCount K + p + 2) =
          trackAt w
            (theorem8Tail K n +
              q / (2 * midCount K - theorem8Triangular (p + 1)))
            (midCount K + p + 2) := by
  intro p hp q hq
  have hi : 1 ≤ p + 1 := by omega
  have hiK : p + 1 + 3 ≤ K := by omega
  have hEq := hscaled (p + 1) hi hiK q hq
  have htrack : midCount K + (p + 1) + 1 = midCount K + p + 2 := by omega
  simpa [theorem8Block, theorem8Tail, htrack] using hEq

/-- The phase and closing equations are equivalent to the two families
of cell equations in Definition 5. -/
private theorem theorem8_phase_data_iff_checks_fields (K : ℕ)
    (hK : 3 ≤ K) (n : ℕ) (w : List (SigmaK K)) :
    ((∀ p, p < K - 3 → theorem8PhaseEq K n w p) ∧
        theorem8ClosingEq K n w) ↔
      (theorem8MiddleEquations K n w ∧
        theorem8ScaledEquations K n w) := by
  constructor
  · rintro ⟨hphase, hclosing⟩
    exact ⟨theorem8_middle_of_phases K hK n w hphase hclosing,
      theorem8_scaled_of_phases K n w hphase⟩
  · rintro ⟨hmiddle, hscaled⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      exact ⟨theorem8_phase_scaled_of_checks K n w hscaled p hp,
        theorem8_phase_middle_of_checks K n w hmiddle p hp⟩
    · intro q hq
      have hmpos : 1 ≤ midCount K := by
        unfold midCount
        omega
      have hEq := hmiddle (midCount K) hmpos le_rfl q hq
      simpa [theorem8Block, theorem8Tail] using hEq

/-- A Boolean failure flag is false exactly when the proposition
represented by its true value is false. -/
private theorem bool_false_iff_not {b : Bool} {P : Prop}
    (h : b = true ↔ P) : b = false ↔ ¬ P := by
  cases b <;> simp_all

/-- Iterating the phase claim reaches the closing comparison. At each
boundary the failure bit records the preface equation and exactly the
phase equations already completed. -/
private theorem theorem8_phase_chain (K : ℕ) (hK : 3 ≤ K)
    (hP : PrefaceClaim K hK) (hH : PhaseClaim K hK)
    (w : List (SigmaK K)) (n : ℕ) (hn : 1 ≤ n)
    (hlen : w.length = theorem8Length K n) :
    ∃ τ,
      ckCtl K hK w τ = theorem8PhaseControl K hK (K - 3) ∧
      (∀ h, (ckRun K hK w τ).pos h =
        theorem8PhaseStart K n hK (K - 3) h) ∧
      (∀ s, s < τ →
        (checksMachine K hK).halt (ckRun K hK w s).state = none) ∧
      (ckBad K hK w τ = true ↔
        (¬ theorem8PrefaceEquation K n w ∨
          ∃ p, p < K - 3 ∧ ¬ theorem8PhaseEq K n w p)) := by
  have haux :
      ∀ p, p ≤ K - 3 →
        ∃ τ,
          ckCtl K hK w τ = theorem8PhaseControl K hK p ∧
          (∀ h, (ckRun K hK w τ).pos h =
            theorem8PhaseStart K n hK p h) ∧
          (∀ s, s < τ →
            (checksMachine K hK).halt (ckRun K hK w s).state = none) ∧
          (ckBad K hK w τ = true ↔
            (¬ theorem8PrefaceEquation K n w ∨
              ∃ j, j < p ∧ ¬ theorem8PhaseEq K n w j)) := by
    intro p
    induction p with
    | zero =>
        intro _hp
        rcases hP w n hn hlen with ⟨hhalt, hctl, hpos, hbad⟩
        refine ⟨theorem8Length K n + 1, hctl, hpos, ?_, ?_⟩
        · intro s hs
          exact hhalt s (by omega)
        · simpa [theorem8PrefaceEquation] using hbad
    | succ p ih =>
        intro hp
        obtain ⟨τ, hctl, hpos, hno, hbad⟩ := ih (by omega)
        have hpLt : p < K - 3 := by omega
        obtain ⟨τ', _hlt, hsegment, hctl', hpos', hbad'⟩ :=
          hH w n hn hlen τ p hpLt hctl hpos
        refine ⟨τ', hctl', hpos', ?_, ?_⟩
        · intro s hs
          by_cases hst : s < τ
          · exact hno s hst
          · exact hsegment s (by omega) hs
        · constructor
          · intro hb
            rcases hbad'.mp hb with hbBefore | hbAfter
            · rcases hbad.mp hbBefore with hpref | ⟨j, hj, hjbad⟩
              · exact Or.inl hpref
              · exact Or.inr ⟨j, by omega, hjbad⟩
            · exact Or.inr ⟨p, by omega, hbAfter⟩
          · rintro (hpref | ⟨j, hj, hjbad⟩)
            · exact hbad'.mpr (Or.inl (hbad.mpr (Or.inl hpref)))
            · by_cases hjp : j < p
              · exact hbad'.mpr
                  (Or.inl (hbad.mpr (Or.inr ⟨j, hjp, hjbad⟩)))
              · have hjEq : j = p := by omega
                subst j
                exact hbad'.mpr (Or.inr hjbad)
  exact haux (K - 3) le_rfl

/-- On a valid-length word, acceptance is equivalent to the preface,
all phase equations, and the closing equation. The first halting time
is the one supplied by the closing claim. -/
private theorem theorem8_valid_accepts_iff (K : ℕ) (hK : 3 ≤ K)
    (hP : PrefaceClaim K hK) (hH : PhaseClaim K hK)
    (hC : ClosingClaim K hK) (w : List (SigmaK K))
    (n : ℕ) (hn : 1 ≤ n)
    (hlen : w.length = theorem8Length K n) :
    w ∈ language false (checksMachine K hK) ↔
      theorem8PrefaceEquation K n w ∧
        (∀ p, p < K - 3 → theorem8PhaseEq K n w p) ∧
        theorem8ClosingEq K n w := by
  obtain ⟨τ, hctl, hpos, hno, hbad⟩ :=
    theorem8_phase_chain K hK hP hH w n hn hlen
  obtain ⟨τ', _hlt, hsegment, b, hbHalt, hbIff⟩ :=
    hC w n hn hlen τ hctl hpos
  have hnoClosing : ∀ s, s < τ' →
      (checksMachine K hK).halt (ckRun K hK w s).state = none := by
    intro s hs
    by_cases hst : s < τ
    · exact hno s hst
    · exact hsegment s (by omega) hs
  have hhaltTrue :
      (checksMachine K hK).halt (ckRun K hK w τ').state = some true ↔
        (ckBad K hK w τ = false ∧ theorem8ClosingEq K n w) := by
    constructor
    · intro htrue
      have hbtrue : b = true := Option.some.inj (hbHalt.symm.trans htrue)
      exact hbIff.mp hbtrue
    · intro hgood
      have hbtrue := hbIff.mpr hgood
      simpa [hbtrue] using hbHalt
  have hbadFalse :
      ckBad K hK w τ = false ↔
        theorem8PrefaceEquation K n w ∧
          (∀ p, p < K - 3 → theorem8PhaseEq K n w p) := by
    have hb := bool_false_iff_not hbad
    simpa [theorem8PrefaceEquation] using hb
  constructor
  · intro hmem
    obtain ⟨t, htNone, htTrue⟩ :=
      (checksMachine_accepts_iff K hK w).mp hmem
    have hle : t ≤ τ' := by
      by_contra hnot
      have hlt : τ' < t := by omega
      have hnone := htNone τ' hlt
      simp [hbHalt] at hnone
    have hge : τ' ≤ t := by
      by_contra hnot
      have hlt : t < τ' := by omega
      have hnone := hnoClosing t hlt
      simp [htTrue] at hnone
    have hEq : t = τ' := Nat.le_antisymm hle hge
    subst t
    have hgood := hhaltTrue.mp htTrue
    rcases hbadFalse.mp hgood.1 with ⟨hpref, hphase⟩
    exact ⟨hpref, hphase, hgood.2⟩
  · rintro ⟨hpref, hphase, hclosing⟩
    apply (checksMachine_accepts_iff K hK w).mpr
    refine ⟨τ', hnoClosing, ?_⟩
    exact hhaltTrue.mpr
      ⟨hbadFalse.mpr ⟨hpref, hphase⟩, hclosing⟩

/-- The length function determines its positive parameter uniquely. -/
private theorem theorem8Length_injective (K n n' : ℕ)
    (h : theorem8Length K n = theorem8Length K n') : n = n' := by
  unfold theorem8Length at h
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * (midCount K + 1))
  calc
    n * (4 * (midCount K + 1)) =
        4 * n * (midCount K + 1) := by ring
    _ = 4 * n' * (midCount K + 1) := h
    _ = n' * (4 * (midCount K + 1)) := by ring

/-- The four stage claims characterize the language of the finite-state
recognizer by the cell equations. Inputs of other lengths are rejected
by the preface-rejection claim. -/
private theorem theorem8_language_eq_checks (K : ℕ) (hK : 3 ≤ K)
    (hP : PrefaceClaim K hK) (hR : PrefaceRejectClaim K hK)
    (hH : PhaseClaim K hK) (hC : ClosingClaim K hK) :
    language false (checksMachine K hK) = {w | ChecksK K w} := by
  ext w
  change w ∈ language false (checksMachine K hK) ↔ ChecksK K w
  by_cases hvalid : ∃ n, 1 ≤ n ∧ w.length = theorem8Length K n
  · obtain ⟨n, hn, hlen⟩ := hvalid
    have hvalidIff := theorem8_valid_accepts_iff K hK hP hH hC w n hn hlen
    constructor
    · intro hmem
      obtain ⟨hpref, hphaseData⟩ := hvalidIff.mp hmem
      obtain ⟨hmiddle, hscaled⟩ :=
        (theorem8_phase_data_iff_checks_fields K hK n w).mp hphaseData
      have hfirst : ∀ p, p < w.length →
          trackAt w p 0 = trackAt w (p / (2 * (midCount K + 1))) 1 := by
        intro p hp
        have hpN : p < theorem8Length K n := by
          rw [← hlen]
          exact hp
        have h := hpref p hpN
        simpa [theorem8Period] using h
      have hmiddleCheck :
          ∀ j, 1 ≤ j → j ≤ midCount K → ∀ q, q < 2 * n →
            trackAt w (2 * n * j + q) (j + 1) =
              trackAt w (2 * n * (2 * midCount K + 1) + q) (j + 1) := by
        intro j hj hjm q hq
        have hqB : q < theorem8Block n := by
          simpa [theorem8Block] using hq
        have h := hmiddle j hj hjm q hqB
        simpa [theorem8Block, theorem8Tail] using h
      have hscaledCheck :
          ∀ i, 1 ≤ i → i + 3 ≤ K →
            ∀ q, q < 2 * n * (2 * midCount K - i * (i - 1) / 2) →
              trackAt w
                  (2 * n * (1 + i * (i - 1) / 2) + q)
                  (midCount K + i + 1) =
                trackAt w
                  (2 * n * (2 * midCount K + 1) +
                    q / (2 * midCount K - i * (i - 1) / 2))
                  (midCount K + i + 1) := by
        intro i hi hiK q hq
        have hqB : q < theorem8Block n *
            (2 * midCount K - theorem8Triangular i) := by
          simpa [theorem8Block, theorem8Triangular] using hq
        have h := hscaled i hi hiK q hqB
        simpa [theorem8Block, theorem8Tail, theorem8Triangular] using h
      refine ⟨n, hn, ?_, hfirst, hmiddleCheck, hscaledCheck⟩
      simpa [theorem8Length] using hlen
    · rintro ⟨n', hn', hlen', hfirst, hmiddleRaw, hscaledRaw⟩
      have hcheckLen : w.length = theorem8Length K n' := by
        simpa [theorem8Length] using hlen'
      have hlenEq : theorem8Length K n = theorem8Length K n' :=
        hlen.symm.trans hcheckLen
      have hnn : n = n' := theorem8Length_injective K n n' hlenEq
      subst n'
      have hpref : theorem8PrefaceEquation K n w := by
        intro p hp
        have hpW : p < w.length := by
          rw [hlen]
          exact hp
        have h := hfirst p hpW
        simpa [theorem8Period] using h
      have hmiddle : theorem8MiddleEquations K n w := by
        simpa [theorem8MiddleEquations, theorem8Block, theorem8Tail] using hmiddleRaw
      have hscaled : theorem8ScaledEquations K n w := by
        simpa [theorem8ScaledEquations, theorem8Block, theorem8Tail,
          theorem8Triangular] using hscaledRaw
      have hphaseData :=
        (theorem8_phase_data_iff_checks_fields K hK n w).mpr
          ⟨hmiddle, hscaled⟩
      exact hvalidIff.mpr ⟨hpref, hphaseData⟩
  · have hreject := hR w hvalid
    constructor
    · intro hmem
      exact (hreject hmem).elim
    · rintro ⟨n, hn, hlen, _hfirst, _hmiddle, _hscaled⟩
      exact (hvalid ⟨n, hn, by simpa [theorem8Length] using hlen⟩).elim

/-- Theorem 8, assembled from the four stage claims. -/
theorem theorem8_of_claims
    (hP : ∀ K (hK : 3 ≤ K), PrefaceClaim K hK)
    (hR : ∀ K (hK : 3 ≤ K), PrefaceRejectClaim K hK)
    (hH : ∀ K (hK : 3 ≤ K), PhaseClaim K hK)
    (hC : ∀ K (hK : 3 ≤ K), ClosingClaim K hK) :
    theorem8Statement := by
  intro K hK
  have hlang := theorem8_language_eq_checks K hK
    (hP K hK) (hR K hK) (hH K hK) (hC K hK)
  have hstruct := checksMachine_structure K hK
  have hDI : DataIndependent false (checksMachine K hK) :=
    oblivious_dataIndependent (SigmaK K) K (theorem8StateCount K)
      (checksMachine K hK) hstruct.1 hstruct.2
  refine ⟨theorem8StateCount K, checksMachine K hK,
    hstruct.1, hDI, ?_⟩
  calc
    language false (checksMachine K hK) = {w | ChecksK K w} := hlang
    _ = langK K := by
      ext w
      exact (langK_iff_checks K hK w).symm

#print axioms Agafonov.MultiheadLanguage.theorem8_of_claims

end Agafonov.MultiheadLanguage
