module
public import Agafonov.Algthermo.Heads.SelectorGridCapital
public import Agafonov.Algthermo.Heads.SelectorGridLagGeometry
public import Agafonov.Algthermo.Heads.SelectorPhaseOccupancy
public import Agafonov.Algthermo.SelectorLagBands
@[expose] public section

/-!
# Counting near blocks in a selector phase

The lag occupation bound in *Selection-based multi-head
Kamae–Weiss* (§3.9.3) applies even when the trailer gaps are
read from the actual input. Each gap is monotone and source
contacts lie in bands about the retained-clock delays.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- Width sufficient for all read windows and source zones at
the fixed phase's physical-clock gap bound. -/
def selectorPhaseReadWidth (D j : ℕ) : ℕ := 2*selectorPhaseBudget j*(D*(j+1))

/-- Upper bound on the physical delay of a regular block. -/
def selectorPhaseDelayBound (D j : ℕ) : ℕ := 2*selectorPhaseLag j*(D*(j+1))

private theorem selectorGridGap_monotone {r k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (x : ℕ → Fin 2) (i : Fin k) :
    Monotone (fun n => n-(G.run x n).2 i) := by
  apply monotone_nat_of_le_succ
  intro n
  have H : (G.run x (n+1)).2 i ≤ (G.run x n).2 i+1 := by
    rw [AdaptiveMultiheadGambler.run]
    exact Nat.add_le_add_left (Bool.toNat_le _) _
  omega

private theorem selectorCycleBlockGood_of_miss {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : SelectorCopyRoots → Fin 2) (b j : ℕ) (hj : copyPhase (flagBlockStart b) = j)
    (hreg : selectorPhaseRegular j b)
    (hmiss : let P := selectorPosition S (S.run S.start initial) selectorCycleLag x
      let B := selectorCycleGridTime S initial x
      let pos := (G.run (selectorCycleTape S initial x) (B b)).2
      let m := B (b+1)-B b
      ∀ i u, pos i ≤ u → u ≤ pos i+m → u < initial.length+P (2*(flagBlockStart b-selectorPhaseLag j)) ∨
        initial.length+P (2*(flagBlockStart b-selectorPhaseLag j+selectorPhaseBudget j)) ≤ u) :
    selectorCycleBlockGood S initial G x b := by
  unfold selectorCycleBlockGood
  dsimp only
  rw [hj]
  exact ⟨hreg,hmiss⟩

/-- The count of non-good regular blocks is bounded by the
simultaneous row occupation estimate and the monotone gap
contact lemma. -/
theorem selectorPhaseRegular_near_count {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : SelectorCopyRoots → Fin 2) (j a m D : ℕ) (hD : 0 < D)
    (hphase : ∀ b < m, copyPhase (flagBlockStart (a+b)) = j)
    (hP : ∀ i, ∃ n, selectorCopyAtRank S (S.run S.start initial) selectorCycleLag x i n)
    (hgap : ∀ i ≤ 2^(j+4),
      selectorPosition S (S.run S.start initial) selectorCycleLag x (i+1) ≤
        selectorPosition S (S.run S.start initial) selectorCycleLag x i+D*(j+1))
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ s L b, a ≤ s → s+L ≤ a+m → b ≤ selectorPhaseDelayBound D j →
      (((Finset.Ico s (s+L)).filter (fun k => x ∈
        selectorLagRow S (S.run S.start initial) selectorCycleLag (selectorPhaseLagStart j)
          (selectorPhaseRegular j) (selectorPhaseLag j) b (4*selectorPhaseReadWidth D j) k)).card : ℝ) ≤
        p*(L : ℝ)+e) :
    (((Finset.range m).filter (fun b => selectorPhaseRegular j (a+b) ∧
      ¬ selectorCycleBlockGood S initial G x (a+b))).card : ℝ) ≤
      (k : ℝ)*(p*(m : ℝ)+
        ((selectorPhaseDelayBound D j/(2*selectorPhaseReadWidth D j)+1 : ℕ) : ℝ)*e) := by
  let s := S.run S.start initial
  let P := selectorPosition S s selectorCycleLag x
  let B := selectorCycleGridTime S initial x
  let tape := selectorCycleTape S initial x
  let R (b : ℕ) := flagBlockStart (a+b)
  let g := selectorPhaseLag j
  let L := selectorPhaseBudget j
  let W := selectorPhaseReadWidth D j
  let M := selectorPhaseDelayBound D j
  let valid (b : ℕ) := b < m ∧ selectorPhaseRegular j (a+b)
  let delay (b : ℕ) := P (2*R b)-P (2*(R b-g))
  let gap (i : Fin k) (b : ℕ) := B (a+b)-(G.run tape (B (a+b))).2 i
  have hPmono := selectorPosition_strictMono S s selectorCycleLag x hP
  have hBmono : Monotone B := fun i j h =>
    Nat.add_le_add_left (hPmono.monotone (Nat.mul_le_mul_left _ (flagBlockStart_strictMono.monotone h))) _
  have hgapmono (i : Fin k) : Monotone (gap i) :=
    (selectorGridGap_monotone G tape i).comp (hBmono.comp (fun _ _ h => Nat.add_le_add_left h a))
  have hW : 0 < W := by unfold W selectorPhaseReadWidth selectorPhaseBudget; positivity
  have hbnd (b : ℕ) (h : valid b) : 2*(R b+L) ≤ 2^(j+4) := by
    have H := h.2.2
    change R b+L < 2^(j+1)-1 at H
    have H' : (2 : ℕ)^(j+4) = 8*2^(j+1) := by
      rw [show j+4 = 3+(j+1) by omega,pow_add]
      rfl
    omega
  have hrank (b : ℕ) (h : valid b) : 2*g ≤ R b := by
    have H := h.2.1
    change 2^j-1+2*g < R b at H
    omega
  have hL : L ≤ g := by
    unfold L g selectorPhaseBudget selectorPhaseLag
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hspan (b : ℕ) (h : valid b) (u d : ℕ) (hu : u+d ≤ 2*(R b+L)) :
      P (u+d) ≤ P u+d*(D*(j+1)) :=
    selectorPosition_span P u d (D*(j+1)) (fun i hi =>
      hgap (u+i) ((Nat.add_le_add_left hi.le _).trans (hu.trans (hbnd b h))))
  have hdelay (b : ℕ) (h : valid b) : delay b ≤ M := by
    have H := hspan b h (2*(R b-g)) (2*g) (by have h := hrank b h; omega)
    rw [show 2*(R b-g)+2*g = 2*R b by have := hrank b h; omega] at H
    change P (2*R b)-P (2*(R b-g)) ≤ 2*g*(D*(j+1))
    omega
  have hhit (b : ℕ) (h : valid b) (z w : ℕ) (hlo : z ≤ delay b) (hhi : delay b < z+w) :
      x ∈ selectorLagRow S s selectorCycleLag (selectorPhaseLagStart j)
        (selectorPhaseRegular j) g z w (a+b) := by
    rw [selectorLagRow,ite_eq_left h.2]
    exact ⟨delay b,hlo,hhi,selectorPosition_pairLag S s selectorCycleLag x hP (R b) g (hrank b h)⟩
  have hcontact (b : ℕ) (h : valid b) (hbad : ¬ selectorCycleBlockGood S initial G x (a+b)) :
      ∃ i, delay b ≤ gap i b+W ∧ gap i b ≤ delay b+W := by
    have hφ := hphase b h.1
    let u := P (2*(R b-g))
    let v := P (2*(R b-g+L))
    let n := P (2*R b)
    let len := B (a+b+1)-B (a+b)
    have hs : u ≤ v := hPmono.monotone (by omega)
    have hv : v ≤ n := hPmono.monotone (by have := hrank b h; omega)
    have hwidth : v-u ≤ W := by
      have H := hspan b h (2*(R b-g)) (2*L) (by omega)
      rw [show 2*(R b-g)+2*L = 2*(R b-g+L) by omega] at H
      change v ≤ u+W at H
      omega
    have hlen : len ≤ W := by
      have hL₀ : flagBlockLength (R b) ≤ L := by
        unfold flagBlockLength L selectorPhaseBudget
        rw [hφ]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      have H := hspan b h (2*R b) (2*flagBlockLength (R b)) (by omega)
      rw [show 2*R b+2*flagBlockLength (R b) = 2*flagBlockStart (a+b+1) by
        rw [flagBlockStart]; dsimp [R]; ring] at H
      change (initial.length+P (2*flagBlockStart (a+b+1)))-(initial.length+n) ≤ W
      have hprod := Nat.mul_le_mul_right (D*(j+1)) (Nat.mul_le_mul_left 2 hL₀)
      change _ ≤ W at hprod
      omega
    apply selectorContact_lag_le (G.run tape (B (a+b))).2 initial.length u v n len W hs hv hwidth hlen
    intro hn
    apply hbad
    exact selectorCycleBlockGood_of_miss S initial G x (a+b) j hφ h.2 hn
  have hrows (i T z : ℕ) (hT : i+T ≤ m) :
      (((Finset.Ico i (i+T)).filter (fun b => valid b ∧ z ≤ delay b ∧ delay b < z+4*W)).card : ℝ) ≤
        p*(T : ℝ)+e := by
    by_cases hz : z ≤ M
    · have H := hlocal (a+i) T z (by omega) (by omega) hz
      have hsub : ((Finset.Ico i (i+T)).filter
          (fun b => valid b ∧ z ≤ delay b ∧ delay b < z+4*W)).image (fun b => a+b) ⊆
          (Finset.Ico (a+i) (a+i+T)).filter (fun b => x ∈ selectorLagRow S s selectorCycleLag
            (selectorPhaseLagStart j) (selectorPhaseRegular j) g z (4*W) b) := by
        intro v hv
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hi,hv,hlo,hhi⟩ := Finset.mem_filter.mp hb
        have hb' := Finset.mem_Ico.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hhit b hv z (4*W) hlo hhi⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)] at hc
      exact (Nat.cast_le.mpr hc).trans H
    · have H : (Finset.Ico i (i+T)).filter
          (fun b => valid b ∧ z ≤ delay b ∧ delay b < z+4*W) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨_,hv,hlo,_⟩ := Finset.mem_filter.mp hb
        exact hz (hlo.trans (hdelay b hv))
      rw [H,Finset.card_empty,Nat.cast_zero]
      positivity
  have HC := selectorLag_anyContacts_le valid delay gap m W M hW hgapmono
    (fun b _ hb => hdelay b hb) p e hp he hrows
  apply le_trans _ HC
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro b hb
  obtain ⟨hm,hreg,hbad⟩ := Finset.mem_filter.mp hb
  have hvalid : valid b := ⟨Finset.mem_range.mp hm,hreg⟩
  exact Finset.mem_filter.mpr ⟨hm,hvalid,hcontact b hvalid hbad⟩

end
end Agafonov.Algthermo.Heads
