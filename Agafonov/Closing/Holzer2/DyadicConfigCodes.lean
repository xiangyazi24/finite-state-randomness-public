import Agafonov.Closing.Holzer2.BussLengthRuler
import Agafonov.Holzer.LayerGapConfigSlots

/-!
# Fixed-width fields for configuration codes

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Each marked position occupies a binary field whose width comes from the
input ruler. Unused codes leave all configurations and buffers intact.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- Binary width of a marked head position (Holzer, Lemma 7). -/
def dyadicPositionBits (n : ℕ) : ℕ := bussRulerExponent n + 2

/-- The binary position field's capacity (Holzer, Lemma 7). -/
def dyadicPositionCap (n : ℕ) : ℕ := 2 ^ dyadicPositionBits n

/-- An input ruler's position fields fit both endmarkers. -/
theorem dyadicPositionCap_ge (n : ℕ) : n + 2 ≤ dyadicPositionCap n := by
  have h := (bussRulerExponent_spec n).1
  have hp : 0 < 2 ^ bussRulerExponent n := Nat.two_pow_pos _
  unfold dyadicPositionCap dyadicPositionBits
  rw [pow_add]
  change n + 2 ≤ 2 ^ bussRulerExponent n * 4
  omega

/-- The position capacity is within a constant factor of input size. -/
theorem dyadicPositionCap_le (n : ℕ) : dyadicPositionCap n ≤ 8 * (n + 1) := by
  have hr : 2 ^ bussRulerExponent n ≤ 2 * (n + 1) := by
    cases he : bussRulerExponent n with
    | zero =>
      simp only [pow_zero]
      omega
    | succ d =>
      have hlt := (bussRulerExponent_spec n).2 d (by omega)
      rw [pow_succ]
      omega
  unfold dyadicPositionCap dyadicPositionBits
  rw [pow_add]
  change 2 ^ bussRulerExponent n * 4 ≤ 8 * (n + 1)
  omega

/-- The state field depends only on the source table. -/
def dyadicStateCap (q : ℕ) : ℕ := 2 ^ (Nat.log 2 (q + 1) + 1)

private theorem dyadicStateCap_ge (q : ℕ) : q ≤ dyadicStateCap q := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (q + 1)
  unfold dyadicStateCap
  omega

private abbrev wideSlot (k q n : ℕ) :=
  Fin 1 ⊕ ((Fin (dyadicStateCap q) × (Fin k → Fin (dyadicPositionCap n))) ×
    (Fin k → Fin 2) × Fin 2)

private def wideLiveCount (k q n : ℕ) : ℕ :=
  (dyadicStateCap q * dyadicPositionCap n ^ k) * (2 ^ k * 2)

/-- Reserve half the row codes, leaving room for initialization and
the padded field values (Holzer, Lemma 7). -/
def dyadicConfigWidth (k q n : ℕ) : ℕ := 2 * wideLiveCount k q n

/-- The row-code width is an exact power of two (Holzer, Lemma 7). -/
theorem dyadicConfigWidth_pow (k q n : ℕ) :
    dyadicConfigWidth k q n =
      2 ^ (1 + (Nat.log 2 (q + 1) + 1 + dyadicPositionBits n * k) + (k + 1)) := by
  unfold dyadicConfigWidth wideLiveCount dyadicStateCap dyadicPositionCap
  simp only [pow_add, pow_mul, pow_one]
  ac_rfl

private def widenSlot (k q n : ℕ) : LayerGapConfigSlot k q n ↪ wideSlot k q n where
  toFun
    | .inl z => .inl z
    | .inr (c, v, phase) => .inr
        ((c.state.castLE (dyadicStateCap_ge q), fun i => (c.pos i).castLE (dyadicPositionCap_ge n)),
          v, phase)
  inj' := by
    intro x y h
    rcases x with z | ⟨c, v, m⟩ <;> rcases y with zz | ⟨d, w, mm⟩
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · have hpair := Prod.mk.inj (Sum.inr.inj h)
      have hcfg := Prod.mk.inj hpair.1
      have hbuf := Prod.mk.inj hpair.2
      have hs : c.state = d.state :=
        Fin.ext (congrArg (fun i : Fin (dyadicStateCap q) => i.val) hcfg.1)
      have hp : c.pos = d.pos :=
        funext fun i => Fin.ext (congrArg (fun j : Fin (dyadicPositionCap n) => j.val)
          (congrFun hcfg.2 i))
      have hc : c = d := by cases c; cases d; simp_all
      rw [hc, hbuf.1, hbuf.2]

private def wideSlotNumber (k q n : ℕ) : wideSlot k q n ≃ Fin (1 + wideLiveCount k q n) :=
  let e := (Equiv.prodCongr (Equiv.refl (Fin (dyadicStateCap q)))
    (layerGapDigitsEquiv (dyadicPositionCap n) k (Nat.two_pow_pos _))).trans finProdFinEquiv
  let buffers := ((Equiv.prodCongr (layerGapDigitsEquiv 2 k (by decide))
    (Equiv.refl (Fin 2))).trans finProdFinEquiv)
  (Equiv.sumCongr (Equiv.refl (Fin 1))
    ((Equiv.prodCongr e buffers).trans finProdFinEquiv)).trans finSumFinEquiv

private theorem wideLiveCount_pos (k q n : ℕ) : 0 < wideLiveCount k q n := by
  unfold wideLiveCount dyadicStateCap dyadicPositionCap
  positivity

/-- Embed source micro-configurations into the dyadic configuration
rows (Holzer, Lemma 7). -/
def dyadicConfigEmbedding (k q n : ℕ) :
    LayerGapConfigSlot k q n ↪ Fin (dyadicConfigWidth k q n) :=
  ((widenSlot k q n).trans (wideSlotNumber k q n).toEmbedding).trans {
    toFun := fun i => i.castLE (by unfold dyadicConfigWidth; have := wideLiveCount_pos k q n; omega)
    inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (dyadicConfigWidth k q n) => i.val) h)
  }

/-- The initialization relay and accepting slot have row number zero. -/
theorem dyadicConfigEmbedding_accept (k q n : ℕ) :
    (dyadicConfigEmbedding k q n layerGapAcceptSlot).val = 0 := rfl

/-- There are enough rows to use their number as the run horizon. -/
theorem dyadicConfigWidth_covers (k q n : ℕ) : layerGapConfigCount k q n ≤ dyadicConfigWidth k q n := by
  have h := Nat.mul_le_mul (dyadicStateCap_ge q)
    (Nat.pow_le_pow_left (dyadicPositionCap_ge n) k)
  unfold layerGapConfigCount
  exact h.trans (by
    unfold dyadicConfigWidth wideLiveCount
    have hp : 0 < 2 ^ k * 2 := by positivity
    exact (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_left _ (by decide)))

/-- Dyadic configuration widths have the same input-length exponent as
the original position tuple (Holzer, Lemma 7). -/
theorem dyadicConfigWidth_polynomial (k q n : ℕ) :
    dyadicConfigWidth k q n ≤
      (2 * (dyadicStateCap q * 8 ^ k) * (2 ^ k * 2)) * (n + 1) ^ k := by
  unfold dyadicConfigWidth wideLiveCount
  calc
    _ ≤ 2 * ((dyadicStateCap q * (8 * (n + 1)) ^ k) * (2 ^ k * 2)) := by
      gcongr
      exact dyadicPositionCap_le n
    _ = _ := by rw [mul_pow]; ac_rfl


end

end Agafonov.Closing.Holzer2
