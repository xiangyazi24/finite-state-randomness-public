module
public import Agafonov.Closing.Holzer2.PaddingPower
public import Agafonov.Holzer.HeadDigitPrograms
public import Agafonov.Holzer.HeadSpaceRoundRegisters
public import Agafonov.Holzer.NondeterministicHierarchy
@[expose] public section

/-!
# Initial dispatch for unary padding

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemmas 2–4.
The program tests the length, handles length one in finite control, and
starts the main computation with every head on the left endmarker.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

def clearEveryHead (K : ℕ) : HeadProg K Unit :=
  headClearDigits K (Function.Embedding.refl (Fin K))

private theorem clearEveryHead_returns {K : ℕ} (w : List Bool) (u : HeadPos K w.length) :
    TransferReturns w (clearEveryHead K) u (fun _ v => cvOf v = fun _ => 0) := by
  let R : HeadReg K K := Function.Embedding.refl (Fin K)
  apply transfer_returns_weaken (transfer_returns_contract (headClearDigits_spec R) w u trivial)
  intro _ v h
  funext i
  exact (headRegValue_zero_iff R v).mp h.2 i

def lengthOneAtOrigin {K : ℕ} (s : Fin K) : HeadProg K Bool :=
  headSeq (incN s 2) (headBind (.read s) fun a => headSeq (clrH s) (.ret (decide (a = .rightEnd))))

private theorem ct_lengthOneAtOrigin {K : ℕ} {w : List Bool} (s : Fin K) (hN : 0 < w.length) :
    CTr w (lengthOneAtOrigin s) (fun _ => 0)
      (fun b v => (b = true ↔ w.length = 1) ∧ v = fun _ => 0) := by
  unfold lengthOneAtOrigin
  refine ct_seq (ct_incN s 2 (fun _ => 0) (by omega)) ?_
  intro v _ ⟨hvs, hvf⟩
  refine ct_bind (ct_read s v) ?_
  intro a z _ ⟨rfl, _, hright⟩
  refine ct_seq (ct_clr s z) ?_
  intro y _ ⟨hys, hyf⟩
  refine ct_ret ⟨?_, funext fun i => ?_⟩
  · rw [decide_eq_true_iff, hright]
    omega
  · by_cases h : i = s
    · simpa [h] using hys
    · exact (hyf i h).trans (hvf i h)

/-- Test the support, handle length one, and start the main program
from the common left endmarker (Monien, Lemmas 2–4). -/
def paddingDispatch {K : ℕ} (b : ℕ) (hb : 0 < b) (s t : Fin K)
    (one : Bool) (main : HeadProg K Bool) : HeadProg K Bool :=
  headSeq (clearEveryHead K)
    (headBind (paddingPower b hb s t) fun pass =>
      if pass then headBind (lengthOneAtOrigin s) fun small =>
        if small then .ret one else main
      else .ret false)

/-- Total execution of a first macro reduces acceptance to the
continuation (Monien, Lemmas 2–4). -/
theorem exec_accept_bind {K : ℕ} {σ : Type} [Fintype σ] {w : List Bool}
    {P : HeadProg K σ} {Q : σ → HeadProg K Bool} {u : HeadPos K w.length}
    {R : σ → HeadPos K w.length → Prop} {T : Prop}
    (hP : TransferReturns w P u R)
    (hQ : ∀ s v, R s v → ((∃ z, HeadExec w (Q s) v true z) ↔ T)) :
    (∃ z, HeadExec w (headBind P Q) u true z) ↔ T := by
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨s, v, hp, hq⟩ := (headExec_bind_iff _ _ _ _ _ _).mp h
    exact (hQ s v (hP.2 s v hp)).mp ⟨z, hq⟩
  · intro h
    obtain ⟨s, v, hp⟩ := hP.1
    obtain ⟨z, hq⟩ := (hQ s v (hP.2 s v hp)).mpr h
    exact ⟨z, .bind hp hq⟩

/-- The supported length exponent is unique (Monien, Lemmas 2–4). -/
theorem padding_exponent_eq {b r s : ℕ} (hb : 0 < b)
    (h : 2 ^ (b * r) = 2 ^ (b * s)) : r = s := by
  have he := Nat.pow_right_injective (by decide : 2 ≤ 2) h
  exact Nat.eq_of_mul_eq_mul_left hb he

private theorem ret_true_iff {K : ℕ} {w : List Bool} (s : Bool)
    (v : HeadPos K w.length) :
    (∃ z, HeadExec w (.ret s) v true z) ↔ s = true := by
  constructor
  · rintro ⟨z, hz⟩
    exact ((HeadRoundProof.execRet w v z s true).mp hz).1.symm
  · rintro rfl
    exact ⟨v, .ret true v⟩

/-- The dispatcher accepts at a supported exponent precisely when the
corresponding branch does (Monien, Lemmas 2–4). -/
theorem paddingDispatch_accepts {K : ℕ} {w : List Bool}
    (b : ℕ) (hb : 0 < b) (s t : Fin K) (hst : s ≠ t)
    (one : Bool) (main : HeadProg K Bool) (A : ℕ → Prop)
    (hOne : one = true ↔ A 0)
    (hMain : ∀ r, w.length = 2 ^ (b * (r + 1)) → ∀ u, cvOf u = (fun _ => 0) →
      ((∃ z, HeadExec w main u true z) ↔ A (r + 1)))
    (u : HeadPos K w.length) :
    (∃ z, HeadExec w (paddingDispatch b hb s t one main) u true z) ↔
      ∃ r, w.length = 2 ^ (b * r) ∧ A r := by
  unfold paddingDispatch headSeq
  refine exec_accept_bind (clearEveryHead_returns w u) ?_
  intro _ v hv
  refine exec_accept_bind (ct_paddingPower b hb s t hst w v hv) ?_
  intro pass p ⟨hpass, hp⟩
  cases pass with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ret_true_iff]
    exact ⟨False.elim, fun ⟨r, hr, _⟩ => Bool.false_ne_true (hpass.mpr ⟨r, hr⟩)⟩
  | true =>
    obtain ⟨r, hr⟩ := hpass.mp rfl
    have hpos : 0 < w.length := by rw [hr]; positivity
    simp only [ite_true]
    refine exec_accept_bind (ct_lengthOneAtOrigin s hpos p hp) ?_
    intro small z ⟨hsmall, hz⟩
    have he : (∃ x, w.length = 2 ^ (b * x) ∧ A x) ↔ A r := by
      constructor
      · rintro ⟨x, hx, ha⟩
        have := padding_exponent_eq hb (hx.symm.trans hr)
        rwa [this] at ha
      · exact fun h => ⟨r, hr, h⟩
    rw [he]
    cases r with
    | zero =>
      have hs : small = true := hsmall.mpr (by simpa using hr)
      rw [hs, ite_eq_left rfl, ret_true_iff]
      exact hOne
    | succ r =>
      have hgt : 1 < w.length := by
        have hprod : 0 < b * (r + 1) := Nat.mul_pos hb (Nat.succ_pos r)
        have hpow : b * (r + 1) < 2 ^ (b * (r + 1)) := Nat.lt_two_pow_self
        omega
      have hs : small = false := by
        cases small with
        | false => rfl
        | true => exact False.elim (by have := hsmall.mp rfl; omega)
      rw [hs, ite_eq_right Bool.false_ne_true]
      exact hMain r hr z hz

/-- A unary word is determined by its length (Monien, Lemmas 2–4). -/
theorem unaryWord_of_length (w : List (Fin 1)) : List.replicate w.length 0 = w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons, List.replicate_succ, ih, Subsingleton.elim (0 : Fin 1) a]

/-- Membership in the padding image at a fixed supported length
(Monien, Lemmas 2–4). -/
theorem unaryPad_word_iff (L : Set (List (Fin 1))) {b : ℕ} (hb : 0 < b) (r : ℕ)
    (w : List (Fin 1)) (hw : w.length = 2 ^ (b * r)) :
    w ∈ holzerUnaryPad b L ↔ List.replicate (2 ^ r) 0 ∈ L := by
  constructor
  · rintro ⟨s, hs, hws⟩
    have he : 2 ^ (b * s) = 2 ^ (b * r) := by simpa [hws] using hw
    rwa [padding_exponent_eq hb he] at hs
  · intro hr
    exact ⟨r, hr, by rw [← hw, unaryWord_of_length]⟩


end Agafonov.Closing.Holzer2
