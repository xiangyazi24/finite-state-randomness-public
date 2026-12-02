import Agafonov.Holzer.UnaryAlgInitWidth

/-!
# The head program's minimum width test

For Holzer's Theorem 17, admissible widths are at least two. Two decrements
test this bound using the packed width and then restore it before the
continuation runs.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

private theorem ct_width_dec {w : List Bool} {d : ℕ}
    (hc : (primeLayout n (Rn n)).enc (widthSeed n d).reg ≤ w.length + 1) :
    CTr w (regDec (primeLayout n (Rn n)) (rWd n)) (rmCnt (widthSeed n d))
      (fun b c => (b = true ↔ 0 < d) ∧ c = rmCnt (widthSeed n (d - 1))) := by
  refine ct_weaken (ct_regDec (primeLayout n (Rn n)) (rWd n) (widthSeed n d).reg _
    (rmCnt_a _) (rmCnt_s _) hc) ?_
  rintro b c ⟨hb, ha, hs, hf⟩
  rw [widthSeed_reg] at hb ha
  refine ⟨hb, rmCnt_ext ?_ hs (fun j => ?_)⟩
  · change c (aIdx n) = _ at ha
    rw [ha]
    exact congrArg ((primeLayout n (Rn n)).enc)
      (congrArg RMState.reg (widthSeed_update n d (d - 1)))
  · rw [hf _ (slotIdx_ne_a j) (slotIdx_ne_s j), rmCnt_slot]
    rfl

private theorem ct_width_inc {w : List Bool} {B d : ℕ}
    (hpack : ∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val ≤ B) (hc : B ^ (d + 1) ≤ w.length + 1) :
    CTr w (regInc (primeLayout n (Rn n)) (rWd n)) (rmCnt (widthSeed n d))
      (fun _ c => c = rmCnt (widthSeed n (d + 1))) := by
  refine ct_weaken (ct_regInc (primeLayout n (Rn n)) (rWd n) (widthSeed n d).reg _
    (rmCnt_a _) (rmCnt_s _) ?_) ?_
  · rw [← RegLayout.enc_inc, widthSeed_reg]
    change (primeLayout n (Rn n)).enc ((widthSeed n d).setReg (rWd n) (d + 1)).reg ≤ _
    rw [widthSeed_update]
    exact (enc_le_pow hpack (widthSeed_cap n (d + 1))).trans hc
  · rintro _ c ⟨ha, hs, hf⟩
    refine rmCnt_ext ?_ hs (fun j => ?_)
    · change c (aIdx n) = _ at ha
      rw [ha, widthSeed_reg]
      exact congrArg ((primeLayout n (Rn n)).enc)
        (congrArg RMState.reg (widthSeed_update n d (d + 1)))
    · rw [hf _ (slotIdx_ne_a j) (slotIdx_ne_s j), rmCnt_slot]
      rfl

/-- Reject exponents zero and one, or restore the width before running the continuation. -/
noncomputable def withWidth (p : HeadProg (n + 2) Bool) : HeadProg (n + 2) Bool :=
  headBind (regDec (primeLayout n (Rn n)) (rWd n)) fun b =>
    if b then
      headBind (regDec (primeLayout n (Rn n)) (rWd n)) fun k =>
        if k then headSeq (regInc (primeLayout n (Rn n)) (rWd n))
          (headSeq (regInc (primeLayout n (Rn n)) (rWd n)) p)
        else .ret false
    else .ret false

/-- Testing the minimum input width preserves determinism. -/
theorem withWidth_det {p : HeadProg (n + 2) Bool} (hp : HeadDet p) :
    HeadDet (withWidth p) := by
  refine HeadDet.bind (regDec_det _ _) (fun b => ?_)
  cases b
  · exact HeadDet.ret _
  · refine HeadDet.bind (regDec_det _ _) (fun k => ?_)
    cases k
    · exact HeadDet.ret _
    · exact headSeq_det (regInc_det _ _) (headSeq_det (regInc_det _ _) hp)

/-- The width test runs its continuation from the same capped seed at widths of at least two. -/
theorem withWidth_spec {w : List Bool} {B d : ℕ} (hB : 0 < B)
    (hpack : ∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val ≤ B) (hlen : w.length + 1 = B ^ d)
    {p : HeadProg (n + 2) Bool} {A : Bool → Prop}
    (hsmall : d < 2 → A false)
    (hlarge : 2 ≤ d → CTr w p (rmCnt (widthSeed n d)) (fun b _ => A b)) :
    CTr w (withWidth p) (rmCnt (widthSeed n d)) (fun b _ => A b) := by
  have encCap (a : ℕ) (ha : a ≤ d) :
      (primeLayout n (Rn n)).enc (widthSeed n a).reg ≤ w.length + 1 := by
    rw [hlen]
    exact (enc_le_pow hpack (widthSeed_cap n a)).trans (Nat.pow_le_pow_right hB ha)
  unfold withWidth
  refine ct_bind (ct_width_dec (encCap d le_rfl)) ?_
  rintro b c _ ⟨hb, rfl⟩
  cases b
  · exact ct_ret (hsmall (by
      have hn : ¬ 0 < d := fun hd => Bool.false_ne_true (hb.mpr hd)
      omega))
  · have hd : 0 < d := hb.mp rfl
    refine ct_bind (ct_width_dec (encCap (d - 1) (by omega))) ?_
    rintro b c _ ⟨hb, rfl⟩
    cases b
    · exact ct_ret (hsmall (by
        have hn : ¬ 0 < d - 1 := fun h => Bool.false_ne_true (hb.mpr h)
        omega))
    · have hd' : 2 ≤ d := by have := hb.mp rfl; omega
      have ha : d - 1 - 1 + 1 = d - 1 := by omega
      have hs : d - 1 + 1 = d := by omega
      refine ct_seq (ct_width_inc hpack (by rw [ha, hlen]; exact Nat.pow_le_pow_right hB (by omega))) ?_
      rintro c _ rfl
      rw [ha]
      refine ct_seq (ct_width_inc hpack (by rw [hs, hlen])) ?_
      rintro c _ rfl
      rw [hs]
      exact hlarge hd'

#print axioms withWidth_det
#print axioms withWidth_spec

end Agafonov.Holzer.Alg
