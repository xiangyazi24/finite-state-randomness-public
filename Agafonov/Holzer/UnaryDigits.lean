module
public import Agafonov.Holzer.UnaryRegs
@[expose] public section

/-!
# Digit primitives on counters

With `N = w.length + 1 = B * M`, a counter holds a number in base `B`.  Pop the
lowest digit, push a digit at the top, rotate.
-/

namespace Agafonov.Holzer

open Logspace

theorem ct_bd {K : ℕ} {ρ : Type} {w : List Bool} {P : HeadProg K ρ} {c : Fin K → ℕ}
    {Q : ρ → (Fin K → ℕ) → Prop}
    (h : (∀ j, c j ≤ w.length + 1) → CTr w P c Q) : CTr w P c Q := by
  intro u hu
  exact h (fun j => by rw [← hu]; exact cvOf_le u j) u hu

theorem ct_fill' {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ) :
    CTr w (fillH i) c
      (fun _ c' => c' i = w.length + 1 ∧ ∀ m, m ≠ i → c' m = c m) :=
  ct_bd (fun hb => ct_fill i c hb)

/-- Add `d * (N / B)` to counter `Y`, using scratch `S`. -/
def pushTopN {K : ℕ} (B : ℕ) (Y S : Fin K) (d : ℕ) : HeadProg K Unit :=
  headSeq (fillH S) (wNZ S (headSeq (moveLeftSteps S B) (incN Y d)))

theorem pushTopN_det {K : ℕ} (B : ℕ) (Y S : Fin K) (d : ℕ) : HeadDet (pushTopN B Y S d) :=
  headSeq_det (fillH_det S)
    (det_while S _ (headSeq_det (decN_det _ _) (incN_det _ _)))

theorem ct_pushTop {K : ℕ} {w : List Bool} (B M : ℕ) (Y S : Fin K) (d : ℕ)
    (hYS : Y ≠ S) (hN : w.length + 1 = B * M)
    (c : Fin K → ℕ) (_hS : c S = 0) (hx : c Y + d * M ≤ w.length + 1) :
    CTr w (pushTopN B Y S d) c
      (fun _ c' => c' Y = c Y + d * M ∧ c' S = 0 ∧
        ∀ m, m ≠ Y → m ≠ S → c' m = c m) := by
  refine ct_seq (A := fun c' => c' S = B * M ∧ c' Y = c Y ∧
      ∀ m, m ≠ Y → m ≠ S → c' m = c m)
    (ct_weaken (ct_fill' S c) ?_) ?_
  · intro _ c' ⟨h1, h2⟩
    exact ⟨by rw [h1, hN], h2 Y hYS, fun m _ hm2 => h2 m hm2⟩
  · intro c₁ _ ⟨h1, h2, h3⟩
    refine ct_weaken (ct_wNZ (w := w) S (headSeq (moveLeftSteps S B) (incN Y d))
      (fun c' => (∃ m, m ≤ M ∧ c' S = B * m ∧ c' Y + d * m = c Y + d * M) ∧
        ∀ m, m ≠ Y → m ≠ S → c' m = c m)
      (fun c' => c' S) ?_ c₁ ⟨⟨M, le_rfl, h1, by rw [h2]⟩, h3⟩) ?_
    · intro c₂ _ ⟨⟨m, hm, e1, e2⟩, hI⟩ hne
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exfalso; apply hne; rw [e1, h0]; simp
        · exact h0
      have hBm : B ≤ c₂ S := by
        rw [e1]; exact Nat.le_mul_of_pos_right _ hm1
      refine ct_seq (A := fun c' => c' S + B = c₂ S ∧ c' Y = c₂ Y ∧
          ∀ q, q ≠ S → c' q = c₂ q)
        (ct_weaken (ct_decN (w := w) S B c₂ hBm) ?_) ?_
      · intro _ c' ⟨g1, g2⟩
        exact ⟨g1, g2 Y hYS, g2⟩
      · intro c' _ ⟨g1, g2, g3⟩
        have hdm : d * m ≤ d * M := Nat.mul_le_mul_left _ hm
        have hd1 : d * m = d * (m - 1) + d := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
        refine ct_weaken (ct_incN (w := w) Y d c' (by omega)) ?_
        intro _ c'' ⟨k1, k2⟩
        refine ⟨⟨⟨m - 1, by omega, ?_, ?_⟩, ?_⟩, ?_⟩
        · rw [k2 S (Ne.symm hYS)]
          have : B * m = B * (m - 1) + B := by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            ring
          omega
        · omega
        · intro q hq1 hq2
          rw [k2 q hq1, g3 q hq2]
          exact hI q hq1 hq2
        · rw [k2 S (Ne.symm hYS)]
          have hBp : 0 < B := by
            rcases Nat.eq_zero_or_pos B with hb | hb
            · rw [hb] at hN; simp at hN
            · exact hb
          omega
    · intro _ c' ⟨⟨⟨m, hm, e1, e2⟩, hI⟩, h0⟩
      have hB : 0 < B := by
        rcases Nat.eq_zero_or_pos B with hb | hb
        · rw [hb] at hN; simp at hN
        · exact hb
      have hm0 : m = 0 := by
        rw [h0] at e1
        rcases Nat.eq_zero_or_pos m with h | h
        · exact h
        · exfalso; have := Nat.mul_pos hB h; omega
      rw [hm0] at e2
      refine ⟨by omega, h0, ?_⟩
      intro q hq1 hq2
      exact hI q hq1 hq2

end Agafonov.Holzer
