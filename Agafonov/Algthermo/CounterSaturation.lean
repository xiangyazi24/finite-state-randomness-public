import Agafonov.Algthermo.StorageAlternatives

/-!
# Truncated nonnegative counters

Counter observations depend only on positivity. Values above a fixed
threshold can be replaced by that threshold plus one without affecting
the observed signs during a bounded sequence of bounded updates.
-/

namespace Agafonov.Algthermo.Storage

/-- Two counter vectors agree below a threshold, or both exceed it. -/
def counterAgreement {m : ℕ} (D : ℕ)
    (v w : Fin m → ℕ) : Prop :=
  ∀ i, v i = w i ∨ (D < v i ∧ D < w i)

/-- Counter values are clipped only above the chosen threshold. -/
def counterClip {m : ℕ} (D : ℕ) (v : Fin m → ℕ) :
    Fin m → ℕ :=
  fun i => min (v i) (D + 1)

/-- Counter updates saturate at zero, as in the controller transition. -/
def counterUpdated {m : ℕ}
    (v : Fin m → ℕ) (u : Fin m → ℤ) :
    Fin m → ℕ :=
  fun i => ((v i : ℤ) + u i).toNat

/-- Initial truncation preserves the threshold agreement relation. -/
theorem counterAgreement_clip {m : ℕ}
    (D : ℕ) (v : Fin m → ℕ) :
    counterAgreement D v (counterClip D v) := by
  intro i
  by_cases hsmall : v i ≤ D
  · left
    change v i = min (v i) (D + 1)
    exact (min_eq_left (by omega)).symm
  · right
    have hlarge : D < v i := by omega
    have hcap : (counterClip D v) i = D + 1 := by
      change min (v i) (D + 1) = D + 1
      exact min_eq_right (by omega)
    constructor
    · exact hlarge
    · rw [hcap]
      omega

/-- Threshold agreement implies equality of all positivity observations. -/
theorem counterAgreement_signs {m : ℕ}
    (D : ℕ) (v w : Fin m → ℕ)
    (h : counterAgreement D v w) :
    signs v = signs w := by
  funext i
  rcases h i with heq | hlarge
  · simp [signs, heq]
  · have hv : 0 < v i := by omega
    have hw : 0 < w i := by omega
    simp [signs, hv, hw]

/-- One bounded saturated update reduces the available threshold by at
most its increment bound. -/
theorem counterAgreement_step {m : ℕ}
    (D B : ℕ) (hBD : B ≤ D)
    (u : Fin m → ℤ) (hu : ∀ i, (u i).natAbs ≤ B)
    (v w : Fin m → ℕ)
    (h : counterAgreement D v w) :
    counterAgreement (D - B) (counterUpdated v u)
      (counterUpdated w u) := by
  intro i
  rcases h i with heq | ⟨hv, hw⟩
  · left
    simp [counterUpdated, heq]
  · right
    change
      D - B < ((v i : ℤ) + u i).toNat ∧
      D - B < ((w i : ℤ) + u i).toNat
    have hinc := hu i
    constructor <;> omega

/-- Iterated saturated updates of a vector, with a common increment
sequence independent of its stored values. -/
def counterUpdates {m : ℕ}
    (u : ℕ → Fin m → ℤ) (v : Fin m → ℕ) :
    ℕ → Fin m → ℕ
  | 0 => v
  | t + 1 => counterUpdated (counterUpdates u v t) (u t)

/-- Threshold agreement persists through t updates when the initial
threshold covers the total possible decrement. -/
theorem counterAgreement_updates {m : ℕ}
    (D B : ℕ) (u : ℕ → Fin m → ℤ)
    (hu : ∀ t i, (u t i).natAbs ≤ B)
    (v w : Fin m → ℕ) (h : counterAgreement D v w) :
    ∀ t, B * t ≤ D →
      counterAgreement (D - B * t)
        (counterUpdates u v t) (counterUpdates u w t) := by
  intro t
  induction t with
  | zero =>
      intro _
      simpa only [mul_zero, Nat.sub_zero, counterUpdates] using h
  | succ t ih =>
      intro hbound
      have htime : B * t + B ≤ D := by
        simpa only [Nat.mul_succ] using hbound
      have hprior : B * t ≤ D := by omega
      have hremaining : B ≤ D - B * t := by omega
      have hstep :=
        counterAgreement_step (D - B * t) B hremaining
          (u t) (hu t)
          (counterUpdates u v t) (counterUpdates u w t)
          (ih hprior)
      simpa only [counterUpdates, Nat.mul_succ, Nat.sub_sub] using hstep

/-- Clipping at B*T+1 preserves positivity throughout the first T
steps of every increment sequence bounded by B. -/
theorem counterClip_signs_updates {m : ℕ}
    (B T : ℕ) (u : ℕ → Fin m → ℤ)
    (hu : ∀ t i, (u t i).natAbs ≤ B)
    (v : Fin m → ℕ) (t : ℕ) (ht : t ≤ T) :
    signs (counterUpdates u v t) =
      signs (counterUpdates u (counterClip (B * T) v) t) := by
  have htime : B * t ≤ B * T := Nat.mul_le_mul_left B ht
  exact counterAgreement_signs (B * T - B * t)
    (counterUpdates u v t)
    (counterUpdates u (counterClip (B * T) v) t)
    (counterAgreement_updates (B * T) B u hu v
      (counterClip (B * T) v) (counterAgreement_clip (B * T) v)
      t htime)

/-- Controllers whose tables depend only on signs make identical table
decisions at configurations agreeing at a given threshold. -/
theorem counterMachine_table_agree {m : ℕ}
    (M : CounterMachine m) (D : ℕ)
    (v w : Fin m → ℕ) (h : counterAgreement D v w)
    (q : Fin M.states) (e : Option Bit) :
    M.table q (signs v) e = M.table q (signs w) e := by
  rw [counterAgreement_signs D v w h]

/-- The betting table makes the same wager on agreeing observations. -/
theorem counterGambler_bet_agree {m : ℕ}
    (G : CounterGambler m) (D : ℕ)
    (v w : Fin m → ℕ) (h : counterAgreement D v w)
    (q : Fin G.states) :
    G.bet q (signs v) = G.bet q (signs w) := by
  rw [counterAgreement_signs D v w h]

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.counterAgreement_clip
#print axioms Agafonov.Algthermo.Storage.counterAgreement_signs
#print axioms Agafonov.Algthermo.Storage.counterAgreement_step
#print axioms Agafonov.Algthermo.Storage.counterAgreement_updates
#print axioms Agafonov.Algthermo.Storage.counterClip_signs_updates
#print axioms Agafonov.Algthermo.Storage.counterMachine_table_agree
#print axioms Agafonov.Algthermo.Storage.counterGambler_bet_agree
