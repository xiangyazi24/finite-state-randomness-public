import Agafonov.Algthermo.AffineCycleSimulation
import Agafonov.Algthermo.AffineMacroNormality
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# The alphabet of a grouped affine cycle

There is one coordinate for each letter of each distinct positive
slower slope and one for each leader letter. The slope count is no
larger than the total number of heads. No pair of affine forms of
the same slope uses the same coordinate in distinct cycles.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

noncomputable section

/-- The coordinate set of the complete macro letter. -/
abbrev AffineCycleCoordinate {k m L : ℕ}
    (S : AffineCycleSchedule k m L) :=
  (Σ a : ↥(affineCycleSlowSlopes S), Fin a.val) ⊕ Fin L

/-- A macro letter is precisely an assignment of symbols to the
fresh affine coordinates. -/
def affineCycleCoordinateEquiv {k m L : ℕ} (b : ℕ)
    (S : AffineCycleSchedule k m L) :
    (AffineCycleCoordinate S → Fin b) ≃ AffineCycleLetter b S where
  toFun f := (fun a j => f (Sum.inl ⟨a,j⟩),fun j => f (Sum.inr j))
  invFun z := Sum.elim (fun a => z.1 a.1 a.2) z.2
  left_inv f := by
    funext i
    cases i with
    | inl a =>
        cases a
        rfl
    | inr j => rfl
  right_inv z := by
    apply Prod.ext
    · funext a j
      rfl
    · funext j
      rfl

/-- The natural-number alphabet size of the macro machine. -/
abbrev affineCycleAlphabetSize {k m L : ℕ} (b : ℕ)
    (S : AffineCycleSchedule k m L) :=
  b ^ Fintype.card (AffineCycleCoordinate S)

/-- Encode the macro letters by the complete product alphabet. -/
def affineCycleLetterEquiv {k m L : ℕ} (b : ℕ)
    (S : AffineCycleSchedule k m L) :
    AffineCycleLetter b S ≃ Fin (affineCycleAlphabetSize b S) :=
  (affineCycleCoordinateEquiv b S).symm.trans
    (Fintype.equivFinOfCardEq (by
      change Fintype.card (AffineCycleCoordinate S → Fin b) =
        b ^ Fintype.card (AffineCycleCoordinate S)
      simp))

/-- A positive leader period supplies a nonempty coordinate set. -/
theorem affineCycleAlphabetSize_ge {k m L b : ℕ}
    (S : AffineCycleSchedule k m L) (hL : 0 < L) (hb : 2 ≤ b) :
    2 ≤ affineCycleAlphabetSize b S := by
  letI : Nonempty (AffineCycleCoordinate S) := ⟨Sum.inr ⟨0,hL⟩⟩
  have hc : 1 ≤ Fintype.card (AffineCycleCoordinate S) := Fintype.card_pos
  have hp : 0 < b := by omega
  have H : b ^ 1 ≤ b ^ Fintype.card (AffineCycleCoordinate S) :=
    Nat.pow_le_pow_right hp hc
  exact hb.trans (by simpa only [pow_one] using H)

/-- The displacement of each fresh coordinate. -/
def affineCycleCoordinateSlope {k m L : ℕ}
    (S : AffineCycleSchedule k m L) : AffineCycleCoordinate S → ℕ
  | Sum.inl a => a.1.val
  | Sum.inr _ => L

/-- The constant offset of each fresh coordinate. -/
def affineCycleCoordinateOffset {k m L : ℕ}
    (S : AffineCycleSchedule k m L) : AffineCycleCoordinate S → ℕ
  | Sum.inl a => m+1+a.2.val
  | Sum.inr j => m+j.val

private theorem affineCycleSlowSlope_bounds {k m L : ℕ}
    (S : AffineCycleSchedule k m L) (a : ↥(affineCycleSlowSlopes S)) :
    0 < a.val ∧ a.val < L := by
  have H := a.property
  unfold affineCycleSlowSlopes at H
  exact (Finset.mem_filter.mp H).2

/-- The distinct slopes in the macro letter are at most the number
of trailing heads plus the leading head. -/
theorem affineCycleCoordinateSlope_count {k m L : ℕ}
    (S : AffineCycleSchedule k m L) :
    ((Finset.univ : Finset (AffineCycleCoordinate S)).image
      (affineCycleCoordinateSlope S)).card ≤ k+1 := by
  classical
  let U := (Finset.univ : Finset (Fin k)).image S.stride
  have hsub :
      ((Finset.univ : Finset (AffineCycleCoordinate S)).image
        (affineCycleCoordinateSlope S)) ⊆ insert L U := by
    intro a ha
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp ha
    rw [← hz]
    cases z with
    | inl z =>
        apply Finset.mem_insert_of_mem
        have H := z.1.property
        unfold affineCycleSlowSlopes at H
        exact (Finset.mem_filter.mp H).1
    | inr z =>
        exact Finset.mem_insert_self L U
  have hU : U.card ≤ k := by
    calc
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le L U).trans (Nat.add_le_add_right hU 1))

private theorem affineCycleInterval_index {s c v w p q : ℕ}
    (hp : p < s) (hq : q < s) (H : c+p+s*v = c+q+s*w) :
    v = w ∧ p = q := by
  have hv : v = w := by
    rcases lt_trichotomy v w with h | h | h
    · have D := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at D
      omega
    · exact h
    · have D := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at D
      omega
  refine ⟨hv,?_⟩
  subst w
  omega

/-- Within each slope the fresh intervals of distinct cycles are
disjoint; distinct slower slopes and the leader slope are separated
already by the slope coordinate. -/
theorem affineCycleCoordinate_fresh {k m L : ℕ}
    (S : AffineCycleSchedule k m L) :
    Function.Injective (fun z : ℕ × AffineCycleCoordinate S =>
      (affineCycleCoordinateSlope S z.2,
        affineCycleCoordinateOffset S z.2 +
          affineCycleCoordinateSlope S z.2*z.1)) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ H
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          rcases i with ⟨a,p⟩
          rcases j with ⟨a',p'⟩
          have ha : a.val = a'.val := congrArg Prod.fst H
          have he : a = a' := Subtype.ext ha
          subst a'
          have Ho : m+1+p.val+a.val*v = m+1+p'.val+a.val*w :=
            congrArg Prod.snd H
          obtain ⟨hv,hp⟩ := affineCycleInterval_index p.isLt p'.isLt Ho
          subst w
          have heq : p = p' := Fin.ext hp
          subst p'
          rfl
      | inr j =>
          have he : i.1.val = L := congrArg Prod.fst H
          have hb := (affineCycleSlowSlope_bounds S i.1).2
          omega
  | inr i =>
      cases j with
      | inl j =>
          have he : L = j.1.val := congrArg Prod.fst H
          have hb := (affineCycleSlowSlope_bounds S j.1).2
          omega
      | inr j =>
          have Ho : m+i.val+L*v = m+j.val+L*w := congrArg Prod.snd H
          obtain ⟨hv,hp⟩ := affineCycleInterval_index i.isLt j.isLt Ho
          subst w
          have heq : i = j := Fin.ext hp
          subst j
          rfl

/-- Joint affine normality at the original head count gives ordinary
normality of the actual encoded macro stream. -/
theorem affineCycleEncodedNormal {b h k m L : ℕ} (hb : 0 < b)
    (S : AffineCycleSchedule k m L) (hL : 0 < L) (hh : k+1 ≤ h)
    (x : ℕ → Fin b) (hx : JointNormal h x) :
    IsNormal (fun v => affineCycleLetterEquiv b S (affineCycleLetterAt S x v)) := by
  classical
  letI : Nonempty (AffineCycleCoordinate S) := ⟨Sum.inr ⟨0,hL⟩⟩
  let e : (AffineCycleCoordinate S → Fin b) ≃ Fin (affineCycleAlphabetSize b S) :=
    (affineCycleCoordinateEquiv b S).trans (affineCycleLetterEquiv b S)
  have hpos : ∀ i : AffineCycleCoordinate S,
      0 < affineCycleCoordinateSlope S i := by
    intro i
    cases i with
    | inl a => exact (affineCycleSlowSlope_bounds S a.1).1
    | inr j => exact hL
  have H := affine_macro_normal hb x hx (affineCycleCoordinateSlope S)
    (affineCycleCoordinateOffset S) hpos
    ((affineCycleCoordinateSlope_count S).trans hh)
    (affineCycleCoordinate_fresh S) e
  have heq :
      (fun v => affineCycleLetterEquiv b S (affineCycleLetterAt S x v)) =
        (fun v => e (fun i => x
          (affineCycleCoordinateSlope S i*v+affineCycleCoordinateOffset S i))) := by
    funext v
    have hcoords :
        (affineCycleCoordinateEquiv b S).symm (affineCycleLetterAt S x v) =
          (fun i => x
            (affineCycleCoordinateSlope S i*v+affineCycleCoordinateOffset S i)) := by
      funext i
      cases i with
      | inl a =>
          change x (v*a.1.val+(m+1)+a.2.val) =
            x (a.1.val*v+(m+1+a.2.val))
          exact congrArg x (by rw [Nat.mul_comm v a.1.val,Nat.add_assoc])
      | inr j =>
          change x (v*L+m+j.val) = x (L*v+(m+j.val))
          exact congrArg x (by rw [Nat.mul_comm v L,Nat.add_assoc])
    have hencode :
        e ((affineCycleCoordinateEquiv b S).symm (affineCycleLetterAt S x v)) =
          affineCycleLetterEquiv b S (affineCycleLetterAt S x v) := by
      change affineCycleLetterEquiv b S
        (affineCycleCoordinateEquiv b S
          ((affineCycleCoordinateEquiv b S).symm (affineCycleLetterAt S x v))) =
        affineCycleLetterEquiv b S (affineCycleLetterAt S x v)
      rw [Equiv.apply_symm_apply]
    exact hencode.symm.trans (congrArg e hcoords)
  rw [heq]
  exact H

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.affineCycleAlphabetSize_ge
#print axioms Agafonov.Algthermo.affineCycleCoordinateSlope_count
#print axioms Agafonov.Algthermo.affineCycleCoordinate_fresh
#print axioms Agafonov.Algthermo.affineCycleEncodedNormal
