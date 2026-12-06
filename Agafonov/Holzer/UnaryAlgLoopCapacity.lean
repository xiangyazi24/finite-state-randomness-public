module
public import Agafonov.Holzer.UnaryAlgFinSpec
public import Agafonov.Holzer.UnaryDiagCode
public import Agafonov.Holzer.UnaryDiagCodeEx
public import Agafonov.Holzer.UnaryDiagTotal
@[expose] public section

/-!
# Capacity of the totalized table code (Holzer, Theorem 17)

The cutoff for the input code admits widths too small to hold the full unary-header code of
the reverse-search control table. This bound concerns storing that particular table in one
register and allows evaluating its transitions from the original code.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

private theorem header_code (q : ℕ) :
    Odd (2 ^ (q + 1) - 1) ∧ codeQ (2 ^ (q + 1) - 1) = q := by
  have hform : 2 ^ (q + 1) - 1 = 2 * (2 ^ q - 1) + 1 := by
    rw [pow_succ]
    have hp : 1 ≤ (2 : ℕ) ^ q := Nat.one_le_two_pow
    omega
  refine ⟨⟨2 ^ q - 1, hform⟩, ?_⟩
  have hdiv : (2 ^ (q + 1) - 1) / 2 = 2 ^ q - 1 := by
    rw [hform]
    omega
  unfold codeQ
  rw [hdiv]
  simpa only [Nat.mul_zero, Nat.add_zero] using ones_shifted q 0

private theorem totalTab_state_bound {k : ℕ} (t : Tab k) :
    (t.q + 1) * (t.q + 1) ≤ (totalTab t).q := by
  let Q := t.q + 1
  have hb : Q ≤ Q * 3 ^ k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  let f : Fin Q × Fin Q → DState Q (Q * 3 ^ k) :=
    fun p => .probe p.1 (Fin.castLE hb p.2)
  have hf : Function.Injective f := by
    intro p p' hp
    change DState.probe p.1 (Fin.castLE hb p.2) =
      DState.probe p'.1 (Fin.castLE hb p'.2) at hp
    obtain ⟨hs, hi⟩ := DState.probe.inj hp
    exact Prod.ext hs (Fin.castLE_injective hb hi)
  have hcard := Fintype.card_le_of_injective f hf
  change Q * Q ≤ Fintype.card (DState Q (Q * 3 ^ k))
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard

private theorem capacityEntry_inv {n B w e : ℕ} (hB : 2 ≤ B) (he : Odd e) (hew : e ≤ w)
    (hcut : initCutoff n B e ≤ w) :
    RMInv B w (B ^ (w - 1)) (startRM n w e) := by
  have hw := (initCutoff_ge he).trans hcut
  have hn := (initCutoff_heads (n := n) (B := B) he).trans hcut
  have hq := (codeQ_le_code e).trans hew
  have hcap : ∀ i ≤ n + 1, ∀ r : Fin (Rn n),
      seedHeads n i (Function.update (headerRegs n w e (codeQ e) 0 0) (rE n) 1) r ≤ w := by
    intro i
    induction i with
    | zero =>
      intro _ r
      simp only [seedHeads, Function.update_apply, headerRegs]
      split_ifs <;> omega
    | succ i ih =>
      intro hi r
      rw [seedHeads, Function.update_apply]
      split_ifs
      · omega
      · exact ih (by omega) r
  refine ⟨hcap (n + 1) le_rfl, fun _ => ?_⟩
  change 1 ≤ B * B ^ (w - 1)
  have hb : 0 < B := by omega
  exact Nat.succ_le_of_lt (Nat.mul_pos hb (pow_pos hb _))

private theorem cutoff_powers (a b : ℕ) :
    ((2 : ℕ) ^ a) ^ 12 * (2 ^ b) ^ 12 = 2 ^ (12 * (b + a)) := by
  have h : a * 12 + b * 12 = 12 * (b + a) := by omega
  calc
    ((2 : ℕ) ^ a) ^ 12 * (2 ^ b) ^ 12 = 2 ^ (a * 12) * 2 ^ (b * 12) :=
      congrArg₂ Nat.mul (pow_mul (2 : ℕ) a 12).symm (pow_mul (2 : ℕ) b 12).symm
    _ = 2 ^ (a * 12 + b * 12) := (pow_add _ _ _).symm
    _ = 2 ^ (12 * (b + a)) := congrArg (fun d : ℕ => (2 : ℕ) ^ d) h

/-- For every radix, the cutoff of Holzer's Theorem 17 admits a positive-state input on
which every unary-header encoding of the totalized control table exceeds the register cap.
The bound holds for any table with the decoded state count, including one with flipped final bits. -/
theorem totalized_code_exceeds_cutoff (n B : ℕ) (hB : 2 ≤ B) :
    ∃ W M e, RMInv B W M (startRM n W e) ∧ MainLoopEntry n B W M e (startRM n W e) ∧
      0 < codeQ e ∧ ∀ (t : Tab (n + 1)), t.q = codeQ e →
        ∀ E : ℕ, codeQ E = (totalTab t).q → W < E := by
  let A := initScale n B
  let q := 20 * (A + 1)
  let e := 2 ^ (q + 1) - 1
  let j := 12 * (q + 1 + A)
  let W := e * 2 ^ j
  obtain ⟨he, hq⟩ := header_code q
  have heLt : e < 2 ^ (q + 1) := by
    change 2 ^ (q + 1) - 1 < 2 ^ (q + 1)
    have hp : 0 < (2 : ℕ) ^ (q + 1) := Nat.two_pow_pos _
    omega
  have heW : e ≤ W := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  have hscale : A ≤ 2 ^ A := (show A < 2 ^ A from Nat.lt_two_pow_self).le
  have hcut : initCutoff n B e ≤ W := calc
    initCutoff n B e = A ^ 12 * e ^ 12 := rfl
    _ ≤ (2 ^ A) ^ 12 * (2 ^ (q + 1)) ^ 12 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hscale _) (Nat.pow_le_pow_left heLt.le _)
    _ = 2 ^ j := cutoff_powers A (q + 1)
    _ ≤ W := Nat.le_mul_of_pos_left _ he.pos
  have hqpos : 0 < q := by
    change 0 < 20 * (A + 1)
    omega
  have hlin : q + 1 + j ≤ 14 * (q + 1) := by
    have hA : 12 * A ≤ q + 1 := by
      change 12 * A ≤ 20 * (A + 1) + 1
      omega
    change q + 1 + 12 * (q + 1 + A) ≤ 14 * (q + 1)
    omega
  have hlarge : 14 ≤ q + 1 := by
    change 14 ≤ 20 * (A + 1) + 1
    omega
  have hexp := hlin.trans (Nat.mul_le_mul_right (q + 1) hlarge)
  refine ⟨W, B ^ (W - 1), e, capacityEntry_inv hB he heW hcut,
    ⟨he, ⟨j, rfl⟩, hcut, rfl, rfl⟩, hq.symm ▸ hqpos, ?_⟩
  intro t ht E hE
  have hcount : (q + 1) * (q + 1) ≤ codeQ E := by
    rw [hE]
    simpa only [ht.trans hq] using totalTab_state_bound t
  have hle : q + 1 + j ≤ codeQ E := hexp.trans hcount
  have hpos : 0 < codeQ E := lt_of_lt_of_le (by omega : 0 < q + 1 + j) hle
  calc
    W < 2 ^ (q + 1) * 2 ^ j := Nat.mul_lt_mul_of_pos_right heLt (Nat.two_pow_pos j)
    _ = 2 ^ (q + 1 + j) := (pow_add _ _ _).symm
    _ ≤ 2 ^ codeQ E := Nat.pow_le_pow_right (by omega) hle
    _ ≤ E := pow_codeQ_le (hpos.trans_le (codeQ_le_code E))


end Agafonov.Holzer.Alg
