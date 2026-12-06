module
public import Agafonov.Algthermo.MirrorMacroGambler
public import Mathlib.Tactic.FinCases
public import Agafonov.Algthermo.StorageMassBounds
@[expose] public section

/-! Weights within one buffered macro. A matching macro uses the
matched wager at every position; an unmatched macro has at most one
position receiving a wager below the fair weight. -/

namespace Agafonov.Algthermo.Storage
open scoped BigOperators

private theorem mirror_weight_some (ε : ℚ) (a b : Bit) :
    mirrorWagerWeight ε (some a) b = if a = b then 1 - ε else ε := by
  fin_cases a <;> fin_cases b <;> simp [mirrorWagerWeight, mirrorWagerZero]

private theorem mirror_weight_none (ε : ℚ) (b : Bit) :
    mirrorWagerWeight ε none b = 1 / 2 := by
  fin_cases b <;> norm_num [mirrorWagerWeight, mirrorWagerZero]

/-- Wager at a position whose initial top and incoming macro are fixed. -/
def macroPositionWeight {k : ℕ} (ε : ℚ) (v : MirrorMacroBlock k)
    (top : MirrorMacroSymbol k) (i : Fin k) : ℚ :=
  mirrorWagerWeight ε (mirrorMacroPrediction (i,v) top) (v i)

theorem macroPositionWeight_match {k : ℕ} (ε : ℚ) (a : MirrorMacroBlock k)
    (i : Fin k) : macroPositionWeight ε (macroWordReverse a) (some a) i = 1 - ε := by
  simp [macroPositionWeight, mirrorMacroPrediction, mirror_weight_some]

theorem macroPositionWeight_match_prod {k : ℕ} (ε : ℚ) (a : MirrorMacroBlock k) :
    (∏ i : Fin k, macroPositionWeight ε (macroWordReverse a) (some a) i) = (1 - ε)^k := by
  simp [macroPositionWeight_match]

private theorem macroPositionWeight_low_spec {k : ℕ} (ε : ℚ) (he : ε ≤ 1/2)
    (v a : MirrorMacroBlock k) (i : Fin k)
    (h : macroPositionWeight ε v (some a) i < 1/2) :
    (∀ j : Fin k, j.val < i.val → v j = macroWordReverse a j) ∧
      v i ≠ macroWordReverse a i := by
  by_cases H : ∀ j : Fin k, j < i → v j = macroWordReverse a j
  · refine ⟨H, ?_⟩
    intro E
    have hh : macroPositionWeight ε v (some a) i = 1 - ε := by
      change mirrorWagerWeight ε (if (∀ j < i, v j = macroWordReverse a j) then
        some (macroWordReverse a i) else none) (v i) = 1 - ε
      rw [ite_eq_left H, E, mirror_weight_some, ite_eq_left rfl]
    rw [hh] at h
    linarith
  · have hh : macroPositionWeight ε v (some a) i = 1/2 := by
      simp [macroPositionWeight, mirrorMacroPrediction, H, mirror_weight_none]
    rw [hh] at h
    exact (lt_irrefl _ h).elim

theorem macroPositionWeight_low_unique {k : ℕ} (ε : ℚ) (he : ε ≤ 1/2)
    (v : MirrorMacroBlock k) (top : MirrorMacroSymbol k) {i j : Fin k}
    (hi : macroPositionWeight ε v top i < 1/2)
    (hj : macroPositionWeight ε v top j < 1/2) : i = j := by
  cases top with
  | none => simp [macroPositionWeight, mirrorMacroPrediction, mirror_weight_none] at hi
  | some a =>
    obtain ⟨Hi, Ei⟩ := macroPositionWeight_low_spec ε he v a i hi
    obtain ⟨Hj, Ej⟩ := macroPositionWeight_low_spec ε he v a j hj
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (Ei (Hj i h)).elim
    · exact h
    · exact (Ej (Hi j h)).elim

theorem macroPositionWeight_ge_eps {k : ℕ} (ε : ℚ) (he : ε ≤ 1/2)
    (v : MirrorMacroBlock k) (top : MirrorMacroSymbol k) (i : Fin k) :
    ε ≤ macroPositionWeight ε v top i := by
  unfold macroPositionWeight
  cases h : mirrorMacroPrediction (i,v) top with
  | none => simpa only [mirror_weight_none] using he
  | some a =>
    rw [mirror_weight_some]
    split <;> linarith

/-- A collection of wagers within one incoming macro pays at most one
subfair factor, even for a partial macro. -/
theorem macroPositionWeight_prod_ge {k : ℕ} (ε : ℚ) (hp : 0 ≤ ε) (he : ε ≤ 1/2)
    (v : MirrorMacroBlock k) (top : MirrorMacroSymbol k) (S : Finset (Fin k)) :
    ε * (1/2 : ℚ)^S.card ≤ ∏ i ∈ S, macroPositionWeight ε v top i := by
  classical
  let W := macroPositionWeight ε v top
  have hweak (i) : 0 ≤ W i := hp.trans (macroPositionWeight_ge_eps ε he v top i)
  by_cases h : ∃ j ∈ S, W j < 1/2
  · obtain ⟨j,hj,hbad⟩ := h
    have hg : ∀ i ∈ S.erase j, (1/2 : ℚ) ≤ W i := by
      intro i hi
      apply le_of_not_gt
      intro hlow
      exact (Finset.mem_erase.mp hi).1 (macroPositionWeight_low_unique ε he v top hlow hbad)
    have hprod : (1/2 : ℚ)^(S.erase j).card ≤ ∏ i ∈ S.erase j, W i := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) hg
    have hf : (1/2 : ℚ)^S.card ≤ (1/2 : ℚ)^(S.erase j).card := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      exact Finset.card_le_card (Finset.erase_subset _ _)
    change _ ≤ ∏ i ∈ S, W i
    rw [← Finset.mul_prod_erase S W hj]
    exact mul_le_mul (macroPositionWeight_ge_eps ε he v top j) (hf.trans hprod)
      (by positivity) (hweak j)
  · have hg : ∀ i ∈ S, (1/2 : ℚ) ≤ W i := by
      intro i hi
      exact le_of_not_gt (fun hi' => h ⟨i,hi,hi'⟩)
    have hprod : (1/2 : ℚ)^S.card ≤ ∏ i ∈ S, W i := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) hg
    exact (mul_le_of_le_one_left (by positivity) (he.trans (by norm_num))).trans hprod

private theorem mirrorWeight_floor (ε : ℚ) (he : ε ≤ 1/2)
    (a : Option Bit) (b : Bit) : ε ≤ mirrorWagerWeight ε a b := by
  cases a with
  | none => simpa only [mirror_weight_none] using he
  | some a =>
    rw [mirror_weight_some]
    split <;> linarith

private theorem append_causal_mass (B : Word → Wager) (w u v : Word) :
    causalWagerMass B w (u ++ v) =
      causalWagerMass B w u * causalWagerMass B (w ++ u) v := by
  induction u generalizing w with
  | nil => simp [causalWagerMass]
  | cons a u ih =>
    change ((B w).weight a : ℝ) * causalWagerMass B (w ++ [a]) (u ++ v) =
      (((B w).weight a : ℝ) * causalWagerMass B (w ++ [a]) u) *
        causalWagerMass B (w ++ (a :: u)) v
    rw [ih, show (w ++ [a]) ++ u = w ++ (a :: u) from List.append_assoc w [a] u, mul_assoc]

private theorem causal_mass_floor (B : Word → Wager) {p : ℝ} (hp : 0 ≤ p)
    (hB : ∀ w b, p ≤ (B w).weight b) (w v : Word) :
    p ^ v.length ≤ causalWagerMass B w v := by
  induction v generalizing w with
  | nil => simp [causalWagerMass]
  | cons a v ih =>
    simp only [List.length_cons, pow_succ, causalWagerMass]
    rw [mul_comm (p ^ v.length) p]
    exact mul_le_mul (hB w a) (ih _) (pow_nonneg hp _) (hp.trans (hB w a))

/-- Every unread suffix costs at most one fixed logarithmic charge per
letter, uniformly over the actual preceding stack and phase. -/
theorem mirrorMacroGambler_tape_extension (k : ℕ) (hk : 0 < k) (phase : Fin k)
    (ε : ℚ) (he : 0 < ε) (hle : ε ≤ 1/2) (τ : Timing)
    (x : Tape) (m n : ℕ) :
    let G := mirrorMacroGambler k hk phase ε he hle τ
    G.wordMass (prefixList x m) * (ε : ℝ)^n ≤ G.wordMass (prefixList x (m + n)) := by
  let G := mirrorMacroGambler k hk phase ε he hle τ
  let B := storageHistoryWager G.toPushdown.control G.timing (fun c => G.bet c.state c.top)
  have hB : ∀ w b, (ε : ℝ) ≤ (B w).weight b := by
    intro w b
    unfold B storageHistoryWager
    dsimp only [G, mirrorMacroGambler, mirrorMacroWager]
    exact_mod_cast mirrorWeight_floor ε hle _ b
  have heq (j : ℕ) : G.wordMass (prefixList x j) =
      causalWagerMass B [] (prefixList x j) :=
    storageMass_eq_causal_of_defined _ _ _ _ _
      (mirrorMacroGambler_defined k hk phase ε he hle τ _)
  have hm : 0 < G.wordMass (prefixList x m) :=
    mirrorMacroGambler_mass_pos k hk phase ε he hle τ _
  change G.wordMass (prefixList x m) * (ε : ℝ)^n ≤ G.wordMass (prefixList x (m + n))
  rw [heq (m+n), prefix_add, append_causal_mass, ← heq m, List.nil_append]
  apply mul_le_mul_of_nonneg_left _ hm.le
  simpa only [prefix_length] using
    causal_mass_floor B (by exact_mod_cast he.le) hB (prefixList x m)
      (prefixList (fun i => x (m+i)) n)

end Agafonov.Algthermo.Storage

