module
public import Agafonov.Algthermo.Heads.FlagPhaseGeometry
public import Agafonov.Algthermo.Heads.FlaggedInputRate
public import Agafonov.Algthermo.SelectorLagBands
@[expose] public section

/-!
# Monotone trailer contacts within a copy phase

The lag-band bound for *Selection-based multi-head Kamae–Weiss*
(§3.7.2) charges a block when a trailer approaches the copied
source. Each trailer's lag is monotone even when the machine moves
adaptively. Bounds for deterministic grid intervals can therefore
be applied to the interval of blocks in an actual copy phase.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

private theorem adaptive_lag_monotone {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (i : Fin k) :
    Monotone (fun n => n-(G.run x n).2 i) := by
  apply monotone_nat_of_le_succ
  intro n
  have hmove : (G.run x (n+1)).2 i ≤ (G.run x n).2 i+1 := by
    rw [AdaptiveMultiheadGambler.run]
    dsimp only
    exact Nat.add_le_add_left (Bool.toNat_le _ ) _
  omega

/-- The good-rank-phase blocks that are exceptional for a fixed
machine are bounded by the simultaneous backwards lag-band counts. -/
theorem flagPhase_near_count {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : FlagCopyRoots → Fin 2) (s m j H W w : ℕ) (hW : 0 < W) (hw : 0 < w)
    (hH : H ≤ flagBlockStart s)
    (hwin : 4*(2*(j+1)^6+2)+W ≤ H)
    (horizon : ∀ b < m, flagBlockStart (s+b) ≤ 2^(j+6))
    (hwidth : ∀ b < m, 10*flagBlockLength (flagBlockStart (s+b))+2*W+10 ≤ w)
    (hden : ∀ a, a+W ≤ 2^(j+6) → W ≤
      4*(retained (fun t => copyFlags x t = 1) (a+W)-retained (fun t => copyFlags x t = 1) a))
    (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hlocal : ∀ a L z, a+L ≤ s+m → s ≤ a → z ≤ 2*H →
      (((Finset.Ico a (a+L)).filter (fun b =>
        backwardFlagBand (copyFlags x) (flagBlockStart b) (2*(j+1)^6+2) H z (4*w))).card : ℝ) ≤
          r*(L : ℝ)+e) :
    let R := retained (fun t => copyFlags x t = 1)
    let goodRank (b : ℕ) :=
      let N := flagBlockStart (s+b)
      let L := flagBlockLength N
      L < (j+1)^6 ∧ (2^j-1)+(j+1)^6 < R N/2 ∧ R N/2+L < 2^(j+1)-1
    (((Finset.range m).filter (fun b => goodRank b ∧
      flaggedExceptional copyLagSchedule G x (s+b))).card : ℝ) ≤
      (k : ℝ)*(r*(m : ℝ)+(((2*H)/(2*w)+1 : ℕ) : ℝ)*e) := by
  intro R goodRank
  let N (b : ℕ) := flagBlockStart (s+b)
  let L (b : ℕ) := flagBlockLength (N b)
  let tape := flaggedRootTape copyLagSchedule x
  let p (b : ℕ) := (G.run tape (2*N b)).2
  let tracker (i : Fin k) (b : ℕ) := 2*N b-p b i
  have htrack (i : Fin k) : Monotone (tracker i) :=
    (adaptive_lag_monotone G tape i).comp
      (fun a b hab => Nat.mul_le_mul_left _ (flagBlockStart_strictMono.monotone
        (Nat.add_le_add_left hab s)))
  let valid (b : ℕ) := b < m ∧ goodRank b
  have hgeometry (b : ℕ) (hb : valid b) :
      ∃ d ≤ 2*H, (∀ z w, z ≤ d → d < z+w →
        backwardFlagBand (copyFlags x) (N b) (2*(j+1)^6+2) H z w) ∧
      (flaggedExceptional copyLagSchedule G x (s+b) →
        ∃ i : Fin k, d ≤ tracker i b+w ∧ tracker i b ≤ d+w) := by
    obtain ⟨hL,hstart,hend⟩ := hb.2
    obtain ⟨hLag,hs,hflat⟩ := flagPhase_clean (N := N b) (j := j) hstart hend
    let a := 2^j-1
    have hlag : copyLagSchedule a = (j+1)^6 := hLag
    have hbound : H ≤ N b := hH.trans (flagBlockStart_strictMono.monotone (Nat.le_add_right s b))
    have hLmin : 4 ≤ L b := by
      have hN : 2 ≤ N b := flagBlockStart_strictMono.monotone (Nat.zero_le (s+b))
      have hφ : 1 ≤ copyPhase (N b) := by
        exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).2 (by omega)
      exact Nat.pow_le_pow_left (by omega : 2 ≤ copyPhase (N b)+1) 2
    obtain ⟨d,hd,hband,hnear⟩ := flagged_lag_of_trailing_contact copyLagSchedule (copyFlags x)
      (N b) (L b) a H W (p b) hW hbound
      (fun i hi => hden i (hi.trans (horizon b hb.1))) (by rwa [hlag])
      (by rwa [hlag]) hLmin hs hflat
    refine ⟨d,hd,?_,?_⟩
    · simpa only [hlag] using hband
    · intro hx
      obtain ⟨i,hi,hi'⟩ := hnear hx
      have hw' := hwidth b hb.1
      exact ⟨i,hi.trans (Nat.add_le_add_left hw' _),hi'.trans (Nat.add_le_add_left hw' _)⟩
  let delay (b : ℕ) := if h : valid b then Classical.choose (hgeometry b h) else 0
  have hdelay (b : ℕ) (hb : valid b) : delay b ≤ 2*H ∧
      (∀ z w, z ≤ delay b → delay b < z+w →
        backwardFlagBand (copyFlags x) (N b) (2*(j+1)^6+2) H z w) ∧
      (flaggedExceptional copyLagSchedule G x (s+b) →
        ∃ i : Fin k, delay b ≤ tracker i b+w ∧ tracker i b ≤ delay b+w) := by
    simpa only [delay,dite_eq_left hb] using Classical.choose_spec (hgeometry b hb)
  have hrows (a T z : ℕ) (hT : a+T ≤ m) :
      (((Finset.Ico a (a+T)).filter
        (fun b => valid b ∧ z ≤ delay b ∧ delay b < z+4*w)).card : ℝ) ≤ r*T+e := by
    by_cases hz : z ≤ 2*H
    · have hbound := hlocal (s+a) T z (by omega) (by omega) hz
      have hinj : Function.Injective (fun b : ℕ => s+b) := fun _ _ => Nat.add_left_cancel
      have hsub : ((Finset.Ico a (a+T)).filter
          (fun b => valid b ∧ z ≤ delay b ∧ delay b < z+4*w)).image (fun b => s+b) ⊆
          (Finset.Ico (s+a) (s+a+T)).filter (fun b =>
            backwardFlagBand (copyFlags x) (flagBlockStart b) (2*(j+1)^6+2) H z (4*w)) := by
        intro b hb
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hI,hvalid,hlo,hhi⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by
          have h := Finset.mem_Ico.mp hI
          omega), (hdelay d hvalid).2.1 z (4*w) hlo hhi⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at hcard
      exact (Nat.cast_le.mpr hcard).trans hbound
    · have hempty : (Finset.Ico a (a+T)).filter
          (fun b => valid b ∧ z ≤ delay b ∧ delay b < z+4*w) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨_,hgood,hlo,_⟩ := Finset.mem_filter.mp hb
        exact hz (hlo.trans (hdelay b hgood).1)
      rw [hempty,Finset.card_empty,Nat.cast_zero]
      positivity
  have Hcount := selectorLag_anyContacts_le valid delay tracker m w (2*H) hw htrack
    (fun b _ hb => (hdelay b hb).1) r e hr he hrows
  have hsub : (Finset.range m).filter (fun b => goodRank b ∧ flaggedExceptional copyLagSchedule G x (s+b)) ⊆
      (Finset.range m).filter (fun b => valid b ∧ ∃ i : Fin k,
        delay b ≤ tracker i b+w ∧ tracker i b ≤ delay b+w) := by
    intro b hb
    obtain ⟨hbm,hbg,hbx⟩ := Finset.mem_filter.mp hb
    have hv : valid b := ⟨Finset.mem_range.mp hbm,hbg⟩
    exact Finset.mem_filter.mpr ⟨hbm,hv,(hdelay b hv).2.2 hbx⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans Hcount

end
end Agafonov.Algthermo.Heads
