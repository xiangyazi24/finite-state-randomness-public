import Agafonov.Holzer.UnaryAlgJumpAffine
import Agafonov.Holzer.UnaryAlgOrbAsg

/-!
# Register coefficients for exact jump updates (Holzer, Theorem 17)

A slot update stages an affine numerator and a modulus shift. Its inputs are the common
winner magnitude, the two anchor offsets, and the drift of the head being moved.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The winner's drift magnitude. -/
abbrev rJumpMag (n : ℕ) : Fin (Rn n) := rg n 68

/-- The remainder of the winner's distance modulo its drift magnitude. -/
abbrev rJumpRem (n : ℕ) : Fin (Rn n) := rg n 69

/-- The new anchor offset. -/
abbrev rJumpOffset (n : ℕ) : Fin (Rn n) := rg n 70

/-- Register indices of the six affine coefficients and the two modulus coefficients. -/
def jumpCoeffIndex (i : Fin 8) : ℕ :=
  if i.val < 6 then 33 + i.val else 57 + (i.val - 6)

private theorem jumpCoeffIndex_range (i : Fin 8) :
    (33 ≤ jumpCoeffIndex i ∧ jumpCoeffIndex i ≤ 38) ∨
    (57 ≤ jumpCoeffIndex i ∧ jumpCoeffIndex i ≤ 58) := by
  have := i.isLt
  unfold jumpCoeffIndex
  split_ifs <;> omega

private theorem jumpCoeffIndex_inj : Function.Injective jumpCoeffIndex := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold jumpCoeffIndex at h
  split_ifs at h <;> omega

/-- Read one coefficient from a signed affine form. -/
def JumpParts.part {α : Type} (c : JumpParts α) (i : Fin 8) : α :=
  match i.val with
  | 0 => c.firstPlus
  | 1 => c.firstMinus
  | 2 => c.secondPlus
  | 3 => c.secondMinus
  | 4 => c.constPlus
  | 5 => c.constMinus
  | 6 => c.shiftPlus
  | _ => c.shiftMinus

/-- The positive part of the accumulated drift. -/
def jumpPositive (ρ : Fin (Rn n) → ℕ) (h : Fin (n + 1)) : ℕ :=
  ρ (rDp n h.val) - ρ (rDn n h.val)

/-- The negative part of the accumulated drift. -/
def jumpNegative (ρ : Fin (Rn n) → ℕ) (h : Fin (n + 1)) : ℕ :=
  ρ (rDn n h.val) - ρ (rDp n h.val)

/-- Registers of an affine form, before the quotient update runs. -/
def JumpParts.InRegs (c : JumpParts ℕ) (s : RMState (Rn n) n) : Prop :=
  ∀ i, s.reg (rg n (jumpCoeffIndex i)) = c.part i

/-- The staged coefficients denote the same affine form consumed by the division blocks. -/
theorem JumpParts.inRegs_eval {c : JumpParts ℕ} {s : RMState (Rn n) n} (h : c.InRegs s)
    (N x y : ℕ) :
    affF n s.reg x y + ((s.reg (rNP n) : ℤ) - s.reg (rNM n)) * N = c.eval N x y := by
  have h0 : s.reg (rA1P n) = c.firstPlus := h 0
  have h1 : s.reg (rA1M n) = c.firstMinus := h 1
  have h2 : s.reg (rA2P n) = c.secondPlus := h 2
  have h3 : s.reg (rA2M n) = c.secondMinus := h 3
  have h4 : s.reg (rC0P n) = c.constPlus := h 4
  have h5 : s.reg (rC0M n) = c.constMinus := h 5
  have h6 : s.reg (rNP n) = c.shiftPlus := h 6
  have h7 : s.reg (rNM n) = c.shiftMinus := h 7
  unfold affF JumpParts.eval
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

/-- The drift difference is unchanged by normalizing the two counts. -/
theorem jump_normalized {a b : ℕ} :
    ((a - b : ℕ) : ℤ) - ((b - a : ℕ) : ℤ) = (a : ℤ) - b := by omega

/-- The coefficient registers modified by the affine preparation. -/
def JumpCoeffWrites (i : ℕ) : Prop := (33 ≤ i ∧ i ≤ 38) ∨ (57 ≤ i ∧ i ≤ 58)

/-- The positive and negative parts of every coefficient fit the square bound. -/
theorem jumpParts_bound {Q D e u p m : ℕ} (hD : D ≤ Q) (he : e ≤ 3 * Q)
    (hu : u ≤ 2 * Q) (hp : p ≤ Q) (hm : m ≤ Q) (l : JumpLayout) (i : Fin 8) :
    (jumpParts l D e u p m).part i ≤ 5 * Q ^ 2 := by
  have hqq : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
  have mulE (v : ℕ) (hv : v ≤ Q) : v * e ≤ 3 * Q ^ 2 := calc
    _ ≤ Q * (3 * Q) := Nat.mul_le_mul hv he
    _ = _ := by ring
  have mulU (v : ℕ) (hv : v ≤ Q) : v * u ≤ 2 * Q ^ 2 := calc
    _ ≤ Q * (2 * Q) := Nat.mul_le_mul hv hu
    _ = _ := by ring
  have mulEU (v : ℕ) (hv : v ≤ Q) : v * (e + u) ≤ 5 * Q ^ 2 := by
    rw [Nat.mul_add]
    have h1 := mulE v hv
    have h2 := mulU v hv
    omega
  have hpe := mulE p hp
  have hpu := mulU p hp
  have hme := mulE m hm
  have hmu := mulU m hm
  have hDe := mulE D hD
  have hpEU := mulEU p hp
  have hmEU := mulEU m hm
  cases l with
  | anchorWinner right side =>
    cases right <;> cases side <;> fin_cases i <;>
      simp [jumpParts, jumpPartsWith, JumpParts.part] <;> omega
  | slotWinner right =>
    cases right <;> fin_cases i <;>
      simp [jumpParts, jumpPartsWith, JumpParts.part] <;> omega
  | oldAnchor right side =>
    cases right <;> cases side <;> fin_cases i <;>
      simp [jumpParts, jumpPartsWith, JumpParts.part] <;> omega

private def jumpCoeffExpressions (h : Fin (n + 1)) (l : JumpLayout) : JumpParts (Ex (Rn n)) :=
  jumpPartsWith (.const 0) Ex.add Ex.mul l (.reg (rJumpMag n)) (.reg (rE n)) (.reg (rJumpOffset n))
    (.sub (.reg (rDp n h.val)) (.reg (rDn n h.val)))
    (.sub (.reg (rDn n h.val)) (.reg (rDp n h.val)))

private def jumpCoeffAssignment (h : Fin (n + 1)) (l : JumpLayout) (i : Fin 8) :
    Fin (Rn n) × Ex (Rn n) :=
  (rg n (jumpCoeffIndex i), (jumpCoeffExpressions h l).part i)

private def jumpCoeffList (h : Fin (n + 1)) (l : JumpLayout) : List (Fin (Rn n) × Ex (Rn n)) :=
  (List.finRange 8).flatMap fun i => [jumpCoeffAssignment h l i]

private theorem jumpCoeffMember {h : Fin (n + 1)} {l : JumpLayout} {p : Fin (Rn n) × Ex (Rn n)} :
    p ∈ jumpCoeffList h l ↔ ∃ i : Fin 8, p = jumpCoeffAssignment h l i := by
  simp [jumpCoeffList]

private theorem jumpCoeffReads (h : Fin (n + 1)) (l : JumpLayout) (i : Fin 8)
    {r : Fin (Rn n)} (hr : r ∈ ((jumpCoeffExpressions h l).part i).regs) :
    r = rJumpMag n ∨ r = rE n ∨ r = rJumpOffset n ∨ r = rDp n h.val ∨ r = rDn n h.val := by
  let Allowed := fun r : Fin (Rn n) =>
    r = rJumpMag n ∨ r = rE n ∨ r = rJumpOffset n ∨ r = rDp n h.val ∨ r = rDn n h.val
  let Reads := fun e : Ex (Rn n) => ∀ r ∈ e.regs, Allowed r
  have reg {r : Fin (Rn n)} (hr : Allowed r) : Reads (.reg r) := by
    intro k hk
    change k ∈ [r] at hk
    rw [List.mem_singleton] at hk
    rw [hk]
    exact hr
  have zero : Reads (.const 0) := fun _ h => (List.not_mem_nil h).elim
  have add {a b : Ex (Rn n)} (ha : Reads a) (hb : Reads b) : Reads (.add a b) :=
    fun r h => (List.mem_append.mp h).elim (ha r) (hb r)
  have mul {a b : Ex (Rn n)} (ha : Reads a) (hb : Reads b) : Reads (.mul a b) :=
    fun r h => (List.mem_append.mp h).elim (ha r) (hb r)
  have sub {a b : Ex (Rn n)} (ha : Reads a) (hb : Reads b) : Reads (.sub a b) :=
    fun r h => (List.mem_append.mp h).elim (ha r) (hb r)
  have mag : Reads (.reg (rJumpMag n)) := reg (Or.inl rfl)
  have off : Reads (.reg (rE n)) := reg (Or.inr (Or.inl rfl))
  have next : Reads (.reg (rJumpOffset n)) := reg (Or.inr (Or.inr (Or.inl rfl)))
  have plus : Reads (.reg (rDp n h.val)) := reg (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have minus : Reads (.reg (rDn n h.val)) := reg (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have pos := sub plus minus
  have neg := sub minus plus
  have collect (c : JumpParts (Ex (Rn n))) (h1 : Reads c.firstPlus) (h2 : Reads c.firstMinus)
      (h3 : Reads c.secondPlus) (h4 : Reads c.secondMinus) (h5 : Reads c.constPlus)
      (h6 : Reads c.constMinus) (h7 : Reads c.shiftPlus) (h8 : Reads c.shiftMinus) :
      Reads (c.part i) := by
    fin_cases i <;> assumption
  have hall : Reads ((jumpCoeffExpressions h l).part i) := by
    cases l with
    | anchorWinner right side =>
      cases right <;> cases side
      · exact collect _ mag zero zero zero (add (mul pos off) (mul neg next))
          (add (mul neg off) (mul pos next)) zero zero
      · exact collect _ mag zero zero zero (mul neg (add off next))
          (mul pos (add off next)) pos neg
      · exact collect _ mag zero zero zero (mul neg (add off next))
          (mul pos (add off next)) pos neg
      · exact collect _ mag zero zero zero (add (mul pos off) (mul neg next))
          (add (mul neg off) (mul pos next)) zero zero
    | slotWinner right =>
      cases right
      · exact collect _ mag zero pos neg (mul neg next) (mul pos next) zero zero
      · exact collect _ mag zero neg pos (mul neg next) (mul pos next) pos neg
    | oldAnchor right side =>
      cases right <;> cases side
      · exact collect _ pos neg zero zero (add (mul mag off) (mul neg next))
          (add zero (mul pos next)) (add zero zero) zero
      · exact collect _ pos neg zero zero (add zero (mul neg next))
          (add (mul mag off) (mul pos next)) (add mag zero) zero
      · exact collect _ neg pos zero zero (add (mul mag off) (mul neg next))
          (add zero (mul pos next)) (add zero pos) neg
      · exact collect _ neg pos zero zero (add zero (mul neg next))
          (add (mul mag off) (mul pos next)) (add mag pos) neg
  exact hall r hr

private theorem jumpCoeffValue (h : Fin (n + 1)) (l : JumpLayout) (i : Fin 8)
    (ρ : Fin (Rn n) → ℕ) :
    ((jumpCoeffExpressions h l).part i).eval ρ =
      (jumpParts l (ρ (rJumpMag n)) (ρ (rE n)) (ρ (rJumpOffset n))
        (jumpPositive ρ h) (jumpNegative ρ h)).part i := by
  cases l with
  | anchorWinner right side =>
    cases right <;> cases side <;> fin_cases i <;>
      rfl
  | slotWinner right =>
    cases right <;> fin_cases i <;>
      rfl
  | oldAnchor right side =>
    cases right <;> cases side <;> fin_cases i <;>
      rfl

private theorem jumpCoeffSyntax (h : Fin (n + 1)) (l : JumpLayout) (i : Fin 8) {Z : ℕ}
    (ρ : Fin (Rn n) → ℕ) :
    let e := (jumpCoeffExpressions h l).part i
    e.dep ≤ 12 ∧ e.po ≤ 6 ∧ e.cle Z ∧ e.dpos ρ := by
  cases l with
  | anchorWinner right side =>
    cases right <;> cases side <;> fin_cases i <;>
      simp [jumpCoeffExpressions, jumpPartsWith, JumpParts.part, Ex.dep, Ex.po, Ex.cle, Ex.dpos]
  | slotWinner right =>
    cases right <;> fin_cases i <;>
      simp [jumpCoeffExpressions, jumpPartsWith, JumpParts.part, Ex.dep, Ex.po, Ex.cle, Ex.dpos]
  | oldAnchor right side =>
    cases right <;> cases side <;> fin_cases i <;>
      simp [jumpCoeffExpressions, jumpPartsWith, JumpParts.part, Ex.dep, Ex.po, Ex.cle, Ex.dpos]

private theorem jumpCoeffIndependent (h : Fin (n + 1)) (l : JumpLayout) : AsgInd (jumpCoeffList h l) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hh := h.isLt
  apply asgInd_flatMap (fun i hi => by simp [AsgInd])
  refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange _) (fun i hi j hj hij p hp q hq => ?_)
  rw [List.mem_singleton] at hp hq
  subst p
  subst q
  have hI := jumpCoeffIndex_range i
  have hJ := jumpCoeffIndex_range j
  refine ⟨rg_ne (by omega) (by omega) (fun he => hij (jumpCoeffIndex_inj he.symm)), ?_⟩
  intro hr
  rcases jumpCoeffReads h l j hr with he | he | he | he | he
  all_goals exact rg_ne (by omega) (by omega) (by omega) he

private theorem jumpCoeffGood (h : Fin (n + 1)) (l : JumpLayout) :
    AsgGood (envR n) (jumpCoeffList h l) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  intro p hp
  obtain ⟨i, rfl⟩ := jumpCoeffMember.mp hp
  have hi := jumpCoeffIndex_range i
  have hh := h.isLt
  have hd : (envR n).Plain (rg n (jumpCoeffIndex i)) := plain_ge (by omega) (by omega)
  refine ⟨?_, (jumpCoeffSyntax h l i (Z := 0) (fun _ => 0)).1, hd.1, hd.2.1, hd.2.2⟩
  intro r hr
  rcases jumpCoeffReads h l i hr with rfl | rfl | rfl | rfl | rfl
  all_goals exact envR_plain (by omega) (by omega)

private theorem jumpCoeffSmall (h : Fin (n + 1)) (l : JumpLayout) (i : Fin 8)
    {r : Fin (Rn n)} (hr : r ∈ ((jumpCoeffExpressions h l).part i).regs) :
    SmallReg n r := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hh := h.isLt
  rcases jumpCoeffReads h l i hr with rfl | rfl | rfl | rfl | rfl
  all_goals exact smallReg_rg (by omega) (by omega) (by omega) (by omega)

/-- Entry data for coefficient staging. All coordinates in this structure are ghost data. -/
structure JumpCoeffInput (n : ℕ) where
  entry : RMState (Rn n) n
  Z : ℕ
  scale : ℕ

/-- A shared bound on the state-count-sized inputs to the affine numerator. -/
structure JumpCoeffCap (h : Fin (n + 1)) (a : JumpCoeffInput n) : Prop where
  magnitude : a.entry.reg (rJumpMag n) ≤ a.scale
  old_offset : a.entry.reg (rE n) ≤ 3 * a.scale
  new_offset : a.entry.reg (rJumpOffset n) ≤ 2 * a.scale
  positive : jumpPositive a.entry.reg h ≤ a.scale
  negative : jumpNegative a.entry.reg h ≤ a.scale
  fits : 5 * a.scale ^ 2 ≤ a.Z

/-- Stage all eight coefficients, preserving the source positions and all other registers. -/
theorem jumpCoefficients (B : ℕ) (h : Fin (n + 1)) (l : JumpLayout) :
    RT (S := n) B
      (fun W _ (a : JumpCoeffInput n) s => s = a.entry ∧ Good n W a.Z s.reg ∧ JumpCoeffCap h a)
      (fun W _ a s => FrameT n W a.Z JumpCoeffWrites (fun _ => False) a.entry s ∧
        (jumpParts l (a.entry.reg (rJumpMag n)) (a.entry.reg (rE n))
          (a.entry.reg (rJumpOffset n)) (jumpPositive a.entry.reg h) (jumpNegative a.entry.reg h)).InRegs s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hg := jumpCoeffGood h l
  have hi := jumpCoeffIndependent h l
  refine RT.stage (fun a : JumpCoeffInput n => a.Z) (jumpCoeffList h l) hg hi ?_ ?_
  · rintro W M a s hs ⟨rfl, hgood, hcap⟩
    refine ⟨hgood, fun p hp => ?_⟩
    obtain ⟨i, rfl⟩ := jumpCoeffMember.mp hp
    obtain ⟨_, hpow, hcle, hpos⟩ := jumpCoeffSyntax h l i (Z := a.Z) a.entry.reg
    exact Ex.ok_of_po (by have := hgood.hZ; omega)
      (fun r hr => hgood.hb _ (jumpCoeffSmall h l i hr)) hcle hpos
      ((Nat.pow_le_pow_right (by have := hgood.hZ; omega) hpow).trans hgood.hW)
  · rintro W M a s hs ⟨rfl, hgood, hcap⟩
    refine ⟨(FrameT.refl (T := JumpCoeffWrites) (J := fun _ => False) hgood).asg hg hi ?_ ?_ ?_, ?_⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := jumpCoeffMember.mp hp
      have := jumpCoeffIndex_range i
      exact rg_ne (by omega) (by omega) (by omega)
    · intro p hp _
      obtain ⟨i, rfl⟩ := jumpCoeffMember.mp hp
      change ((jumpCoeffExpressions h l).part i).eval a.entry.reg ≤ a.Z
      rw [jumpCoeffValue]
      exact (jumpParts_bound hcap.magnitude hcap.old_offset hcap.new_offset
        hcap.positive hcap.negative l i).trans hcap.fits
    · intro p hp
      obtain ⟨i, rfl⟩ := jumpCoeffMember.mp hp
      have hI := jumpCoeffIndex_range i
      exact ⟨jumpCoeffIndex i, by omega, rfl, Or.inl hI⟩
    · intro i
      have hmem : jumpCoeffAssignment h l i ∈ jumpCoeffList h l := jumpCoeffMember.mpr ⟨i, rfl⟩
      exact (asgRun_mem _ _ hi _ hmem).trans (jumpCoeffValue h l i a.entry.reg)

#print axioms JumpParts.inRegs_eval
#print axioms jump_normalized
#print axioms jumpParts_bound
#print axioms jumpCoefficients

end Agafonov.Holzer.Alg
