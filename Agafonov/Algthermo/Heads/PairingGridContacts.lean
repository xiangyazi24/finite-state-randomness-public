module
public import Agafonov.Algthermo.Heads.PairingScaleBounds
public import Agafonov.Algthermo.Heads.PairingWindowContacts
public import Agafonov.Algthermo.Heads.PairingMaskLaw
@[expose] public section

/-!
# Almost-sure contact counts at the pairing grid scales

For the adaptive three-head separation (§§5, 7), the range and
strip estimates hold simultaneously on the flag law. They can
then be used with the cursor positions of any realized gambler.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory
open scoped Classical

noncomputable section

/-- Count later endpoints meeting a previous data-root read window
in the fixed grid of the given scale. -/
def pairingGridContactCount {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    {k : ℕ} (pos : Fin k → ℕ → ℕ) (j : ℕ) : ℕ :=
  let L := pairingGridWidth j
  let U := pairingGridHorizon j
  let start := fun n => (n/L)*L
  ((Finset.range U).filter (fun r => pairingLaterCell h r < U ∧
    pairingWindowContact (pairingEarlierCell h) (pairingLaterCell h) start pos (L+1) r)).card

/-- Almost all flags give the contact bound for every collection
of valid unit-speed trailer paths at all late grid scales. -/
theorem pairingGridContacts_ae :
    ∀ᵐ f ∂(fairRootLaw (Fin 2 × ℕ)),
      let A := fun i => f (0,i)
      let B := fun i => f (1,i)
      ∃ h : pairingUnbounded A B, ∀ᶠ j : ℕ in atTop, ∀ k (pos : Fin k → ℕ → ℕ),
        (∀ i n, pos i n ≤ n) → (∀ i n, pos i (n+1) ≤ pos i n+1) →
        (pairingGridContactCount h pos j : ℝ) ≤ (k+1 : ℝ)*pairingGridContactBound j := by
  let a (i : ℕ) : Fin 2 × ℕ := (0,i)
  let b (i : ℕ) : Fin 2 × ℕ := (1,i)
  have ha : Function.Injective a := fun _ _ e => congrArg Prod.snd e
  have hb : Function.Injective b := fun _ _ e => congrArg Prod.snd e
  have hab (i j : ℕ) : a i ≠ b j := fun e => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst e)
  let d (t : ℕ) := 2^(3*(t/4))
  let w (t : ℕ) := 2^(t/4)+1
  have hw (t : ℕ) : 0 < w t := Nat.succ_pos _
  filter_upwards [pairing_ae_dyadic_count a b ha hb,
    fairRoot_ae_arbitrarilyLateFlagZero a ha,fairRoot_ae_arbitrarilyLateFlagZero b hb,
    pairing_ae_excursion_range a b ha hb hab,pairingStrideBandCount_ae_uniform a b ha hb hab d w hw]
    with f hc hA hB hr hs
  let A := fun i => f (0,i)
  let B := fun i => f (1,i)
  have h : pairingUnbounded A B := pairingCount_unbounded_of_dyadic A B hc
  refine ⟨h,?_⟩
  obtain ⟨J₁,hJ₁⟩ := eventually_atTop.mp hr
  obtain ⟨J₂,hJ₂⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop (max J₁ J₂)] with j hj k pos hp hm
  let L := pairingGridWidth j
  let U := pairingGridHorizon j
  let W := L+1
  let D := pairingGridStride j
  let R := pairingGridRange j
  let start := fun n => (n/L)*L
  have hL : 0 < L := Nat.pow_pos (by decide : 0 < 4)
  have hW : 0 < W := Nat.succ_pos _
  have hD : 0 < D := Nat.pow_pos hL
  have hJ : max J₁ J₂ ≤ 8*j := hj.trans (by omega)
  have hrow := hJ₂ (8*j) ((le_max_right _ _).trans hJ)
  have hrange := hJ₁ (8*j) ((le_max_left _ _).trans hJ)
  have hsquare : (2^(8*j))^2 = U := (pairingGridHorizon_square j).symm
  rw [hsquare] at hrow hrange
  have hpow : (2 : ℕ)^(8*j) = L^4 := by
    unfold L pairingGridWidth
    rw [show (4 : ℕ) = 2^2 by decide,← pow_mul,← pow_mul]
    congr 1
    omega
  have hwidth : w (8*j) = W := by
    unfold w W L pairingGridWidth
    rw [show 8*j/4 = 2*j by omega,show (4 : ℕ) = 2^2 by decide,pow_mul]
  have hstride : d (8*j) = D := by
    unfold d D pairingGridStride pairingGridWidth
    rw [show 8*j/4 = 2*j by omega,show (4 : ℕ) = 2^2 by decide,← pow_mul,← pow_mul]
    congr 1
    omega
  rw [hwidth,hstride] at hrow
  have hgap : ∀ r < U, pairingLaterCell h r-pairingEarlierCell h r ≤ R := by
    let R₀ := 16*(8*j+1)*L^4
    have h₀ : ∀ n ≤ U, |(pairingExcursionWalk A B n : ℝ)| ≤ (R₀ : ℝ) := by
      intro n hn
      have H := (hrange n hn).le
      change |(pairingExcursionWalk A B n : ℝ)| ≤ _ at H
      have h₁ : (2 : ℝ)^(8*j) = ((L^4 : ℕ) : ℝ) := by exact_mod_cast hpow
      rw [h₁] at H
      exact H.trans_eq (by unfold R₀; push_cast; ring)
    intro r hr
    have H := pairingCellGap_range h hA hB U R₀ h₀ r hr
    exact H.trans_eq (by unfold R₀ R pairingGridRange L; ring)
  let p := 2*pairingStrideBandBound D W
  let t := 8*(((8*j : ℕ) : ℝ)+1)
  have hp₀ : 0 ≤ p := by unfold p pairingStrideBandBound; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hlocal := pairingCellGap_interval_le h hA hB U D W hD p t hp₀ ht hrow
  have hmon : Monotone start := fun _ _ hn => Nat.mul_le_mul_right L (Nat.div_le_div_right hn)
  have hstart (n : ℕ) : start n ≤ n ∧ n < start n+W := by
    have hrem := Nat.div_add_mod n L
    rw [Nat.mul_comm L (n/L)] at hrem
    have hh := Nat.mod_lt n hL
    exact ⟨Nat.div_mul_le_self _ _,by unfold start W; omega⟩
  have H := pairingWindowContact_card_linear (pairingEarlierCell h) (pairingLaterCell h) start pos hW hmon
    (pairingLaterCell_strictMono h).monotone hstart hp hm (fun r hr _ => hgap r hr) p (D*(t+1))
    hp₀ (by positivity) hlocal
  change _ ≤ (k+1 : ℝ)*_ at H
  calc
    _ ≤ (k+1 : ℝ)*(p*U+((R/(2*W)+1 : ℕ) : ℝ)*(D*(t+1))) := H
    _ = _ := by unfold pairingGridContactBound p t R W D U L; ring

end
end Agafonov.Algthermo.Heads
