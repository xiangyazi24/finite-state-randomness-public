module
public import Agafonov.Holzer.UniformDescentCode
@[expose] public section

/-!
# Invariants of the coded descent

Holzer (2002), Theorem 8. Along the coded descent the heap address stays below
twice the bound of the labelled nodes plus one, the residual index and the
block size never increase, the permutation code stays below `5^5` and the
flags stay at most one. These bounds keep every coded state inside a fixed
radix.
-/

namespace Agafonov.Holzer

noncomputable section

attribute [local irreducible] uniformPermCode

theorem uniformCodeMap_lt (f : BarringtonPerm → BarringtonPerm) (c : ℕ) :
    uniformCodeMap f c < 5 ^ 5 := by
  unfold uniformCodeMap
  split_ifs
  · exact uniformPermCode_lt _
  · norm_num

/-- The invariant of a coded descent state. -/
structure DInv (B j0 big0 : ℕ) (c : DCode) : Prop where
  p_le : c.p ≤ 2 * B + 1
  ac_lt : c.ac < 5 ^ 5
  e_le : c.e ≤ 1
  s_le : c.s ≤ 1
  k_le : c.k ≤ 1
  j_le : c.j ≤ j0
  big_le : c.big ≤ big0

theorem dcMove_inv {B j0 big0 : ℕ} (c : DCode) (hc : DInv B j0 big0 c) (p ac e j f : ℕ)
    (hp : p ≤ 2 * B + 1) (hac : ac < 5 ^ 5) (he : e ≤ 1) (hj : j ≤ j0) :
    DInv B j0 big0 (dcMove c p ac e j f) := by
  have h1 := hc.s_le
  have h2 := hc.big_le
  refine ⟨hp, hac, he, ?_, hc.k_le, hj, ?_⟩
  · unfold dcMove
    show (if f = 1 then 1 - c.s else c.s) ≤ 1
    split_ifs <;> omega
  · show c.big / 8 ≤ big0
    omega

theorem inv_big {B j0 big0 : ℕ} (c : DCode) (hc : DInv B j0 big0 c) :
    DInv B j0 big0 { c with big := c.big / 8 } := by
  have h2 := hc.big_le
  exact ⟨hc.p_le, hc.ac_lt, hc.e_le, hc.s_le, hc.k_le, hc.j_le, by show c.big / 8 ≤ big0; omega⟩

theorem inv_zero {B j0 big0 : ℕ} (c : DCode) (hc : DInv B j0 big0 c) :
    DInv B j0 big0 { c with p := 0, big := c.big / 8 } := by
  have h2 := hc.big_le
  exact ⟨by show 0 ≤ 2 * B + 1; omega, hc.ac_lt, hc.e_le, hc.s_le, hc.k_le, hc.j_le,
    by show c.big / 8 ≤ big0; omega⟩

theorem inv_kst {B j0 big0 : ℕ} (c : DCode) (hc : DInv B j0 big0 c) :
    DInv B j0 big0 { c with k := 1, big := c.big / 8 } := by
  have h2 := hc.big_le
  exact ⟨hc.p_le, hc.ac_lt, hc.e_le, hc.s_le, by show 1 ≤ 1; omega, hc.j_le,
    by show c.big / 8 ≤ big0; omega⟩

theorem dcAnd_inv {B j0 big0 : ℕ} (c : DCode) (hc : DInv B j0 big0 c) (L b r e : ℕ)
    (hl : c.p ≤ B) (he : e ≤ 1) (hr : r ≤ j0) (hLr : b ≠ 0 → L - 1 - r ≤ j0) :
    DInv B j0 big0 (dcAnd c L b r e) := by
  have h1 := uniformCodeMap_lt (· * uniformBarringtonConjugatorS) c.ac
  have h2 := uniformCodeMap_lt (· * uniformBarringtonConjugatorT) c.ac
  unfold dcAnd
  split_ifs
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h1 he hr
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h2 he hr
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h1 he (hLr (by omega))
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h2 he (hLr (by omega))
  · exact inv_zero c hc

theorem dcOr_inv {B j0 big0 : ℕ} (c : DCode) (hc : DInv B j0 big0 c) (L b r e : ℕ)
    (hl : c.p ≤ B) (he : e ≤ 1) (hr : r ≤ j0) (hLr : b ≠ 0 → L - 1 - r ≤ j0) :
    DInv B j0 big0 (dcOr c L b r e) := by
  have h1 := uniformCodeMap_lt (· * uniformBarringtonConjugatorS) c.ac
  have h2 := uniformCodeMap_lt (· * uniformBarringtonConjugatorT) c.ac
  unfold dcOr
  split_ifs
  · exact inv_kst c hc
  · exact inv_zero c hc
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h2 he hr
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h1 he hr
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h2 he (hLr (by omega))
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) h1 he (hLr (by omega))
  · exact inv_zero c hc

theorem dcStep_inv (lab : ℕ → ℕ) {B j0 big0 : ℕ} (hB : ∀ p, lab p ≠ 0 → p ≤ B)
    (c : DCode) (hc : DInv B j0 big0 c) : DInv B j0 big0 (dcStep lab c) := by
  have hj := hc.j_le
  have hmod : c.j % (c.big / 8) ≤ j0 := le_trans (Nat.mod_le _ _) hj
  have hrev : c.j / (c.big / 8) ≠ 0 → c.big / 8 - 1 - c.j % (c.big / 8) ≤ j0 := by
    intro h
    have : c.big / 8 ≤ c.j := (Nat.div_pos_iff.mp (Nat.pos_of_ne_zero h)).2
    omega
  have hlab := hB c.p
  have hpl := hc.p_le
  have hel := hc.e_le
  unfold dcStep
  dsimp only
  split_ifs
  · exact inv_big c hc
  · exact dcMove_inv c hc _ _ _ _ _ (by omega) hc.ac_lt (by omega) hmod
  · exact inv_zero c hc
  · exact dcOr_inv c hc _ _ _ _ (by omega) (by omega) hmod hrev
  · exact dcAnd_inv c hc _ _ _ _ (by omega) (by omega) hmod hrev
  · exact dcAnd_inv c hc _ _ _ _ (by omega) (by omega) hmod hrev
  · exact dcOr_inv c hc _ _ _ _ (by omega) (by omega) hmod hrev
  · exact inv_big c hc

theorem dcRun_inv (lab : ℕ → ℕ) {B j0 big0 : ℕ} (hB : ∀ p, lab p ≠ 0 → p ≤ B) (t : ℕ) :
    ∀ c : DCode, DInv B j0 big0 c → DInv B j0 big0 (dcRun lab t c) := by
  induction t with
  | zero => intro c hc; exact hc
  | succ t ih => intro c hc; exact ih _ (dcStep_inv lab hB c hc)

end

end Agafonov.Holzer
