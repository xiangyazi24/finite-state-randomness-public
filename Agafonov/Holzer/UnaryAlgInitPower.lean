module
public import Agafonov.Holzer.UnaryAlgInitWidth
@[expose] public section

/-!
# Input width for the unary hierarchy

For Holzer's Theorem 17, repeated division of the right-marker position by
the radix recognizes its powers and counts the exact exponent. A physical
slot holds the quotient, the packing head holds the width, and both operations
share the compiler's scratch head.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

private theorem power_tail {B d x t : ℕ} (hB : 2 ≤ B) (hx : 0 < x)
    (h : B ^ d * x = B ^ t) : ∃ j, x = B ^ j := by
  have hp : B ^ d ≤ B ^ t := h ▸ Nat.le_mul_of_pos_right _ hx
  have hdt : d ≤ t := by
    by_contra hn
    exact (not_lt_of_ge hp) (Nat.pow_lt_pow_right (by omega) (by omega))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hdt
  refine ⟨j, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < B ^ d) ?_⟩
  simpa only [pow_add] using h

private theorem widthOrigin (n l : ℕ) (i : Fin (n + 2)) :
    cvOf (headOrigin (n + 2) l) i = 1 := rfl

private theorem rmCnt_widthZero (n : ℕ) :
    (primeLayout n (Rn n)).enc (widthSeed n 0).reg = 1 := by
  simp [widthSeed, RegLayout.enc]

def powerCell (j : Fin n) (x : ℕ) : HeadProg (n + 2) (Unit ⊕ Bool) :=
  headBind (.read (slotIdx j)) fun a =>
    if a = .leftEnd ∧ x = 1 then
      headSeq (mvH (slotIdx j) .right) (.ret (.inr true))
    else .ret (.inr false)

noncomputable def widthBody (B : ℕ) (hB : 0 < B) (j : Fin n) :
    Unit → HeadProg (n + 2) (Unit ⊕ Bool) := fun _ =>
  headBind (divRemC B hB (slotIdx j) (sIdx n)) fun r =>
    if r.val = 0 then
      headSeq (regInc (primeLayout n (Rn n)) (rWd n)) (.ret (.inl ()))
    else powerCell j r.val

/-- Recognize powers of the radix and leave their exponent in the packed width register. -/
noncomputable def widthProg (B : ℕ) (hB : 0 < B) (j : Fin n) : HeadProg (n + 2) Bool :=
  headSeq (clrH (sIdx n)) <|
    headSeq (fillH (slotIdx j)) <| .loop inferInstance (widthBody B hB j) ()

/-- The input-width program is deterministic. -/
theorem widthProg_det (B : ℕ) (hB : 0 < B) (j : Fin n) : HeadDet (widthProg B hB j) := by
  refine headSeq_det (clrH_det _) (headSeq_det (fillH_det _) (HeadDet.loop _ ?_))
  intro u
  refine HeadDet.bind (divRemC_det _ _ _ _) (fun r => ?_)
  by_cases hz : r.val = 0
  · rw [ite_eq_left hz]
    exact headSeq_det (regInc_det _ _) (HeadDet.ret _)
  · rw [ite_eq_right hz]
    refine HeadDet.bind (HeadDet.read _) (fun a => ?_)
    by_cases ha : a = .leftEnd ∧ r.val = 1
    · rw [ite_eq_left ha]
      exact headSeq_det (det_mvH _ _) (HeadDet.ret _)
    · rw [ite_eq_right ha]
      exact HeadDet.ret _

/-- The successful power test supplies the exponent and its packed state. -/
def widthPost (l : ℕ) (B : ℕ) (b : Bool) (c : Fin (n + 2) → ℕ) : Prop :=
  if b then ∃ d, l + 1 = B ^ d ∧ c = rmCnt (widthSeed n d)
  else ¬ ∃ d, l + 1 = B ^ d

private def widthState (B l : ℕ) (j : Fin n) (c : Fin (n + 2) → ℕ) : Prop :=
  ∃ d x, 0 < x ∧ l + 1 = B ^ d * x ∧ c = rmCnt ((widthSeed n d).setSlot j x)

private theorem widthBody_spec (B : ℕ) (hB : 0 < B) (hBbig : 2 ≤ B) (j : Fin n)
    (hpack : ∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val ≤ B) (w : List Bool)
    (u : Unit) (c : Fin (n + 2) → ℕ) (hc : ∀ i, c i ≤ w.length + 1)
    (hi : widthState B w.length j c) :
    CTr w (widthBody B hB j u) c (fun o c' => match o with
      | .inl _ => widthState B w.length j c' ∧ c' (slotIdx j) < c (slotIdx j)
      | .inr b => widthPost w.length B b c') := by
  obtain ⟨d, x, hx, hN, rfl⟩ := hi
  let s := (widthSeed n d).setSlot j x
  have hs : rmCnt s (slotIdx j) = x := by simp [s, rmCnt_slot, RMState.setSlot]
  unfold widthBody
  refine ct_bind (ct_divRem B hB (slotIdx j) (sIdx n) (slotIdx_ne_s j) (rmCnt s)
    (rmCnt_s s) (hc _)) ?_
  rintro r c' hc' ⟨hquot, hrem, hzero, hframe⟩
  rw [hs] at hquot hrem
  have hpacked : c' (aIdx n) = (primeLayout n (Rn n)).enc (widthSeed n d).reg := by
    rw [hframe _ (slotIdx_ne_a j).symm (aIdx_ne_s n), rmCnt_a]
    rfl
  have hother : ∀ i : Fin n, i ≠ j → c' (slotIdx i) = 1 := by
    intro i hij
    rw [hframe _ (fun h => hij (slotIdx_inj h)) (slotIdx_ne_s i), rmCnt_slot]
    simp [s, RMState.setSlot, widthSeed, hij]
  by_cases hr : r.val = 0
  · rw [ite_eq_left hr]
    have heq : B * (x / B) = x := by
      have h := Nat.div_add_mod x B
      rw [← hrem, hr, Nat.add_zero] at h
      exact h
    have hy : 0 < x / B := by
      by_contra hz
      rw [show x / B = 0 by omega, Nat.mul_zero] at heq
      omega
    have hN' : w.length + 1 = B ^ (d + 1) * (x / B) := by
      rw [pow_succ, Nat.mul_assoc, heq, hN]
    have hcap : (primeLayout n (Rn n)).p (rWd n) *
        (primeLayout n (Rn n)).enc (widthSeed n d).reg ≤ w.length + 1 := by
      rw [← RegLayout.enc_inc]
      change (primeLayout n (Rn n)).enc
        ((widthSeed n d).setReg (rWd n) ((widthSeed n d).reg (rWd n) + 1)).reg ≤ _
      rw [widthSeed_update, widthSeed_reg]
      rw [hN']
      exact (enc_le_pow hpack (widthSeed_cap n (d + 1))).trans
        (Nat.le_mul_of_pos_right _ hy)
    refine ct_seq (ct_regInc (primeLayout n (Rn n)) (rWd n) (widthSeed n d).reg c'
      hpacked hzero hcap) ?_
    rintro c'' _ ⟨ha, hscratch, hf⟩
    have ha' : c'' (aIdx n) = (primeLayout n (Rn n)).enc (widthSeed n (d + 1)).reg := by
      change c'' (aIdx n) = _ at ha
      rw [ha]
      change (primeLayout n (Rn n)).enc
        ((widthSeed n d).setReg (rWd n) ((widthSeed n d).reg (rWd n) + 1)).reg = _
      rw [widthSeed_update, widthSeed_reg]
    refine ct_ret ⟨⟨d + 1, x / B, hy, hN', rmCnt_ext ha' hscratch ?_⟩, ?_⟩
    · intro i
      rw [hf _ (slotIdx_ne_a i) (slotIdx_ne_s i)]
      by_cases hij : i = j
      · subst i
        simpa [RMState.setSlot] using hquot
      · simpa [RMState.setSlot, widthSeed, hij] using hother i hij
    · rw [hf _ (slotIdx_ne_a j) (slotIdx_ne_s j), hquot, hs]
      exact Nat.div_lt_self hx (by omega)
  · rw [ite_eq_right hr]
    unfold powerCell
    refine ct_bind (ct_read (slotIdx j) c') ?_
    rintro a c'' _ ⟨heq, hleft, _⟩
    subst c''
    by_cases ha : a = .leftEnd ∧ r.val = 1
    · rw [ite_eq_left ha]
      have hq : c' (slotIdx j) = 0 := hleft.mp ha.1
      have hxe : x = 1 := by
        have h := Nat.div_add_mod x B
        rw [← hquot, hq, ← hrem, ha.2, Nat.mul_zero, Nat.zero_add] at h
        exact h.symm
      refine ct_seq (ct_inc (slotIdx j) c' (by omega)) (fun v _ hv => ?_)
      subst v
      refine ct_ret (show ∃ t, w.length + 1 = B ^ t ∧ _ from
        ⟨d, by simpa only [hxe, Nat.mul_one] using hN, rmCnt_ext ?_ ?_ ?_⟩)
      · rw [Function.update_of_ne (slotIdx_ne_a j).symm, hpacked]
      · rw [Function.update_of_ne (slotIdx_ne_s j).symm, hzero]
      · intro i
        by_cases hij : i = j
        · subst i
          simp only [Function.update_self, hq, Nat.zero_add, widthSeed]
        · rw [Function.update_of_ne (fun h => hij (slotIdx_inj h)), hother _ hij]
          rfl
    · rw [ite_eq_right ha]
      refine ct_ret (show ¬ ∃ t, w.length + 1 = B ^ t from ?_)
      rintro ⟨t, ht⟩
      obtain ⟨m, hm⟩ := power_tail hBbig hx (hN.symm.trans ht)
      cases m with
      | zero =>
        simp only [pow_zero] at hm
        exact ha ⟨hleft.mpr (by rw [hquot, hm]; exact Nat.div_eq_of_lt (by omega)),
          by rw [hrem, hm]; exact Nat.mod_eq_of_lt (by omega)⟩
      | succ m =>
        apply hr
        rw [hrem, hm, pow_succ, Nat.mul_mod_left]

/-- On every input, the width program rejects a nonpower or returns the packed exponent. -/
theorem widthProg_spec (B : ℕ) (hB : 0 < B) (hBbig : 2 ≤ B) (j : Fin n)
    (hpack : ∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val ≤ B) (w : List Bool) :
    TransferReturns w (widthProg B hB j) (headOrigin (n + 2) w.length)
      (fun b v => widthPost w.length B b (cvOf v)) := by
  have hc : cvOf (headOrigin (n + 2) w.length) = fun _ => 1 := funext (widthOrigin n w.length)
  suffices h : CTr w (widthProg B hB j) (fun _ => 1) (widthPost w.length B) by
    exact h _ hc
  unfold widthProg
  refine ct_seq (ct_clr (sIdx n) _) ?_
  rintro c _ ⟨hc, hcf⟩
  refine ct_seq (ct_fill' (slotIdx j) c) ?_
  rintro v _ ⟨hv, hvf⟩
  have hv' : v = rmCnt ((widthSeed n 0).setSlot j (w.length + 1)) := by
    apply rmCnt_ext
    · rw [hvf _ (slotIdx_ne_a j).symm, hcf _ (aIdx_ne_s n)]
      exact (rmCnt_widthZero n).symm
    · rw [hvf _ (slotIdx_ne_s j).symm, hc]
    · intro i
      by_cases hij : i = j
      · subst i
        simpa [RMState.setSlot] using hv
      · rw [hvf _ (fun h => hij (slotIdx_inj h)), hcf _ (slotIdx_ne_s i)]
        simp [RMState.setSlot, widthSeed, hij]
  refine ct_loop (widthBody B hB j) (fun _ => widthState B w.length j)
    (fun _ c' => c' (slotIdx j)) (widthPost w.length B)
    ?_ () v ⟨0, w.length + 1, by omega, by simp, hv'⟩
  intro u c' hcap hi
  refine ct_weaken (widthBody_spec B hB hBbig j hpack w u c' hcap hi) ?_
  intro o c'' ho
  cases o
  · exact ho
  · exact ho


end Agafonov.Holzer.Alg
