module
public import Agafonov.Holzer.UnaryMacros
@[expose] public section

/-!
# The power test for Monien's unary padding

The two-head test in Monien (1980), Lemmas 2–4, divides the input length by
two until it finds the first odd quotient or reaches zero. The finite control
counts successful halvings modulo the padding exponent.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

def paddingPowerStep {K : ℕ} (b : ℕ) (hb : 0 < b) (i s : Fin K)
    (t : Fin b) : HeadProg K (Fin b ⊕ Bool) :=
  headBind (divRemC 2 (by omega) i s) fun r =>
    headBind (.read i) fun a =>
      if r.val = 0 ∧ a ≠ .leftEnd then
        .ret (.inl ⟨(t.val + 1) % b, Nat.mod_lt _ hb⟩)
      else
        headSeq (clrH i) (.ret (.inr (decide (r.val = 1 ∧ a = .leftEnd ∧ t.val = 0))))

/-- Test whether the input length is a power of `2 ^ b`, using heads `i` and `s`. -/
def paddingPower {K : ℕ} (b : ℕ) (hb : 0 < b) (i s : Fin K) : HeadProg K Bool :=
  headSeq (fillH i) <| headSeq (mvH i .left) <|
    .loop inferInstance (paddingPowerStep b hb i s) ⟨0, hb⟩

/-- The two-head power test has a unique choice at every control state. -/
theorem paddingPower_det {K : ℕ} (b : ℕ) (hb : 0 < b) (i s : Fin K) :
    HeadDet (paddingPower b hb i s) := by
  unfold paddingPower
  refine headSeq_det (fillH_det i) (headSeq_det (det_mvH i _) (HeadDet.loop _ ?_))
  intro t
  unfold paddingPowerStep
  refine HeadDet.bind (divRemC_det _ _ _ _) (fun r => HeadDet.bind (HeadDet.read i) ?_)
  intro a
  split
  · exact HeadDet.ret _
  · exact headSeq_det (clrH_det i) (HeadDet.ret _)

private def paddingPowerInv {K : ℕ} (b n : ℕ) (i : Fin K) (t : Fin b)
    (c : Fin K → ℕ) : Prop :=
  (∀ j, j ≠ i → c j = 0) ∧
    ((∃ e : ℕ, c i = 2 ^ e ∧ (t.val + e) % b = 0) ↔
      ∃ r : ℕ, n = 2 ^ (b * r))

private theorem paddingPower_even (b a x : ℕ) :
    (∃ e : ℕ, x = 2 ^ e ∧ ((a + 1) % b + e) % b = 0) ↔
      (∃ e : ℕ, 2 * x = 2 ^ e ∧ (a + e) % b = 0) := by
  have hmod (e : ℕ) : ((a + 1) % b + e) % b = (a + (e + 1)) % b := by
    rw [Nat.mod_add_mod, show a + 1 + e = a + (e + 1) by omega]
  constructor
  · rintro ⟨e, he, hm⟩
    exact ⟨e + 1, by simp only [he, pow_succ, Nat.mul_comm], (hmod e).symm.trans hm⟩
  · rintro ⟨e, he, hm⟩
    cases e with
    | zero =>
      simp only [pow_zero] at he
      omega
    | succ e =>
      refine ⟨e, ?_, (hmod e).trans hm⟩
      rw [pow_succ] at he
      omega

private theorem paddingPower_terminal (b a q r : ℕ)
    (ha : a < b) (hr : r < 2) (hstop : r ≠ 0 ∨ q = 0) :
    (r = 1 ∧ q = 0 ∧ a = 0) ↔
      (∃ e : ℕ, 2 * q + r = 2 ^ e ∧ (a + e) % b = 0) := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨0, rfl, Nat.zero_mod _⟩
  · rintro ⟨e, he, hm⟩
    cases e with
    | zero =>
      simp only [pow_zero] at he
      rw [Nat.add_zero, Nat.mod_eq_of_lt ha] at hm
      exact ⟨by omega, by omega, hm⟩
    | succ e =>
      rw [pow_succ] at he
      have hpos : 0 < (2 : ℕ) ^ e := pow_pos (by omega) _
      omega

private theorem ct_paddingPowerStep {K : ℕ} (b : ℕ) (hb : 0 < b) (i s : Fin K)
    (his : i ≠ s) (w : List Bool) (t : Fin b) (c : Fin K → ℕ)
    (hc : c i ≤ w.length + 1) (hI : paddingPowerInv b w.length i t c) :
    CTr w (paddingPowerStep b hb i s t) c (fun o c' => match o with
      | .inl t' => paddingPowerInv b w.length i t' c' ∧ c' i < c i
      | .inr ok => (ok = true ↔ ∃ r : ℕ, w.length = 2 ^ (b * r)) ∧ c' = fun _ => 0) := by
  obtain ⟨hzero, hpower⟩ := hI
  unfold paddingPowerStep
  refine ct_bind (ct_divRem 2 (by omega) i s his c (hzero s his.symm) hc) ?_
  rintro r c' _ ⟨hq, hr, hs, hframe⟩
  refine ct_bind (ct_read i c') ?_
  rintro a v _ ⟨he, hleft, _⟩
  subst v
  have hsplit : c i = 2 * c' i + r.val := by
    rw [hq, hr]
    exact (Nat.div_add_mod (c i) 2).symm
  have hzero' : ∀ j, j ≠ i → c' j = 0 := by
    intro j hji
    by_cases hjs : j = s
    · subst j
      exact hs
    · rw [hframe j hji hjs, hzero j hji]
  by_cases hrun : r.val = 0 ∧ a ≠ .leftEnd
  · rw [ite_eq_left hrun]
    have hpos : 0 < c' i := Nat.pos_of_ne_zero (fun h => hrun.2 (hleft.mpr h))
    have hdouble : c i = 2 * c' i := by omega
    refine ct_ret ⟨⟨hzero', (paddingPower_even b t.val (c' i)).trans ?_⟩, by omega⟩
    simpa only [hdouble] using hpower
  · rw [ite_eq_right hrun]
    have hstop : r.val ≠ 0 ∨ c' i = 0 := by
      by_cases hrzero : r.val = 0
      · refine Or.inr (hleft.mp ?_)
        exact of_not_not (fun ha => hrun ⟨hrzero, ha⟩)
      · exact Or.inl hrzero
    refine ct_seq (ct_clr i c') ?_
    rintro c'' _ ⟨hz, hf⟩
    refine ct_ret ⟨?_, funext ?_⟩
    · rw [decide_eq_true_iff, hleft]
      have ht := paddingPower_terminal b t.val (c' i) r.val t.isLt r.isLt hstop
      rw [← hsplit] at ht
      exact ht.trans hpower
    · intro j
      by_cases hji : j = i
      · subst j
        exact hz
      · rw [hf j hji, hzero' j hji]

/-- Starting on the left endmarker, the test returns all heads to that marker
and accepts exactly lengths of the form `2 ^ (b * r)`. -/
theorem ct_paddingPower {K : ℕ} (b : ℕ) (hb : 0 < b) (i s : Fin K) (his : i ≠ s)
    (w : List Bool) :
    CTr w (paddingPower b hb i s) (fun _ => 0)
      (fun ok c' => (ok = true ↔ ∃ r : ℕ, w.length = 2 ^ (b * r)) ∧ c' = fun _ => 0) := by
  unfold paddingPower
  refine ct_seq (ct_fill i (fun _ => 0) (fun _ => Nat.zero_le _)) ?_
  rintro c _ ⟨hi, hzero⟩
  refine ct_seq (ct_dec' i c (by omega)) ?_
  rintro v _ ⟨hvi, hvframe⟩
  refine ct_loop (paddingPowerStep b hb i s) (paddingPowerInv b w.length i)
    (fun _ u => u i)
    (fun ok c' => (ok = true ↔ ∃ r : ℕ, w.length = 2 ^ (b * r)) ∧ c' = fun _ => 0)
    ?_ ⟨0, hb⟩ v ?_
  · intro t u hcap hu
    refine ct_weaken (ct_paddingPowerStep b hb i s his w t u (hcap i) hu) ?_
    intro out q hq
    cases out <;> exact hq
  · refine ⟨fun j hj => (hvframe j hj).trans (hzero j hj), ?_⟩
    change (∃ e : ℕ, v i = 2 ^ e ∧ (0 + e) % b = 0) ↔ _
    rw [show v i = w.length by omega]
    simp only [Nat.zero_add]
    constructor
    · rintro ⟨e, he, hm⟩
      obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hm
      exact ⟨r, he.trans (congrArg (fun e : ℕ => 2 ^ e) hr)⟩
    · rintro ⟨r, hr⟩
      exact ⟨b * r, hr, Nat.mod_eq_zero_of_dvd ⟨r, rfl⟩⟩


end Agafonov.Closing.Holzer2
