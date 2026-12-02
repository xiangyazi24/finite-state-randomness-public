import Agafonov.Holzer.GapReduction

/-!
# Polynomial-width projection completeness for GAP

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, Lemma 7
and the completeness argument underlying Corollary 16.

The projection and its semantic correctness are inherited from
GapReduction. Only the polynomial-width estimate is additional.
The source DAG may be nondeterministic independently of the flag
of the program recognizing the projected accessibility language.
-/

namespace Agafonov.Holzer

/-- Lemma 7: the square adjacency-matrix expansion preserves a
polynomial width bound. The extra unit in the exponent guarantees
a positive exponent even when the original DAG size is bounded. -/
private theorem gap_poly_width_bound (n s A e C k : ℕ)
    (hs : s ≤ A * (n + 2) ^ e) :
    C * ((s + 2) * (s + 2) + 2) ^ k ≤
      (C * (2 * ((A * 2 ^ e + 2) * (A * 2 ^ e + 2) + 1)) ^ k) *
        (n + 2) ^ ((e + e) * k + 1) := by
  let K := (A * 2 ^ e + 2) * (A * 2 ^ e + 2) + 1
  have hb : (s + 2) * (s + 2) + 1 ≤ K * (n + 1) ^ (e + e) :=
    gap_length_bound n s A e hs
  have hmat : (s + 2) * (s + 2) + 2 ≤ (2 * K) * (n + 1) ^ (e + e) := by
    calc
      (s + 2) * (s + 2) + 2 ≤ 2 * ((s + 2) * (s + 2) + 1) := by omega
      _ ≤ 2 * (K * (n + 1) ^ (e + e)) := Nat.mul_le_mul_left 2 hb
      _ = (2 * K) * (n + 1) ^ (e + e) := (Nat.mul_assoc _ _ _).symm
  have hp : (n + 1) ^ ((e + e) * k) ≤ (n + 2) ^ ((e + e) * k + 1) :=
    (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) ((e + e) * k)).trans
      (Nat.pow_le_pow_of_le (by omega : 1 < n + 2) (Nat.le_succ _))
  change C * ((s + 2) * (s + 2) + 2) ^ k ≤
    (C * (2 * K) ^ k) * (n + 2) ^ ((e + e) * k + 1)
  calc
    C * ((s + 2) * (s + 2) + 2) ^ k ≤
        C * ((2 * K) * (n + 1) ^ (e + e)) ^ k :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hmat k)
    _ = (C * (2 * K) ^ k) * (n + 1) ^ ((e + e) * k) := by
      rw [mul_pow, ← pow_mul (n + 1) (e + e) k, ← Nat.mul_assoc]
    _ ≤ (C * (2 * K) ^ k) * (n + 2) ^ ((e + e) * k + 1) :=
      Nat.mul_le_mul_left _ hp

/-- Holzer, Lemma 7 and Corollary 16: if GAP has polynomial-width
layered programs of a given determinism class, then every language
of nonuniform NL has such programs of that determinism class.
The DAG-to-GAP projection uses the unrestricted accessibility
language; determinism is required only of the GAP recognizer
when the requested target flag is true. -/
theorem HolzerGapPolyReductionStatement_holds :
    HolzerGapPolyReductionStatement := by
  intro k det hgap L hL
  obtain ⟨_hk, G, C, D, f, hC, hD, hG, hLang⟩ := hgap
  obtain ⟨B, A, e, hB, hRecognize⟩ := hL
  let K := (A * 2 ^ e + 2) * (A * 2 ^ e + 2) + 1
  let N (n : ℕ) := ((B n).size + 2) * ((B n).size + 2)
  let H (n : ℕ) : HolzerLayeredProgram n :=
    holzerBPProjection (holzerGapProjection (B n)) (G (N n))
  have hK : 0 < K := by dsimp [K]; omega
  have hCp : 0 < C * (2 * K) ^ k :=
    Nat.mul_pos hC (Nat.pow_pos (Nat.mul_pos (by decide) hK))
  have hDp : 0 < D * K ^ f := Nat.mul_pos hD (Nat.pow_pos hK)
  have he : 0 < (e + e) * k + 1 := Nat.succ_pos _
  refine ⟨(e + e) * k + 1, he, ?_⟩
  refine ⟨he, H, C * (2 * K) ^ k, D * K ^ f, (e + e) * f,
    hCp, hDp, ?_, ?_⟩
  · intro n
    have hsize := (hB n).1
    obtain ⟨hw, hd, hdet⟩ := hG (N n)
    refine ⟨?_, ?_, ?_⟩
    · change (G (N n)).width ≤ (C * (2 * K) ^ k) *
        (n + 2) ^ ((e + e) * k + 1)
      exact hw.trans (gap_poly_width_bound n (B n).size A e C k hsize)
    · change (G (N n)).depth ≤ (D * K ^ f) * (n + 1) ^ ((e + e) * f)
      exact hd.trans (gap_depth_bound n (B n).size A e D f hsize)
    · intro ht
      exact holzerBP_projection_det _ _ (hdet ht)
  · intro w
    have h := holzerGap_projection_accepts (B w.length) (hB w.length).2.1
      false (hB w.length).2.2 (HolzerBPInput w)
    have hg := gap_family_projection (B w.length) (HolzerBPInput w) false G hLang
    exact (hRecognize w).trans (h.trans hg)

end Agafonov.Holzer

#print axioms Agafonov.Holzer.HolzerGapPolyReductionStatement_holds
