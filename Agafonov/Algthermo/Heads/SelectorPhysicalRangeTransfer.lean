module
public import Agafonov.Algthermo.Heads.SelectorPhysicalClockTransfer
public import Agafonov.Algthermo.Heads.SelectorPairedClockRange
@[expose] public section

/-!
# Range tails for the actual matched copy-phase displacement

The completed physical range in *Selection-based multi-head
Kamae–Weiss* (§3.14.12) is checked simultaneously before selecting
an interval or a trailing head. A matching physical range failure
is contained in the corresponding free-clock range failure.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

/-- A matched complete physical pair inherits the free bound on
all its earlier signed clock displacements. -/
theorem selectorPhysicalRange_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s t : Fin q × Fin 2)
    (a b l m H k cap N M radius : ℕ) (threshold : ℝ) (hR : threshold ≤ (radius : ℝ))
    (P : Set (ℕ → Fin 2))
    (hcover : ∀ raw ∈ P, ∃ w : SelectorClockWords, w.1.length = N ∧ w.2.length = M ∧
      selectorClockWordsValid R (s,t) k cap w ∧ a+N ≤ b ∧ b+M ≤ H ∧
      SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H) :
    fairRootLaw ℕ (P ∩ {raw | ∃ i : ℕ, ∃ z : ℤ, (radius : ℤ) < |z| ∧
      selectorPhysicalClockHit R (tape raw) a b N M i z 1}) ≤
    fairRootLaw SelectorPairedRoots {y | ∃ i : ℕ, ∃ w : SelectorClockWords,
      selectorClockWordsValid R (s,t) i cap w ∧ threshold < |(selectorClockWordsDelta w : ℝ)| ∧
      y ∈ selectorClockWordEvent R (s,t) w} := by
  let bad := P ∩ {raw | ∃ i : ℕ, ∃ z : ℤ, (radius : ℤ) < |z| ∧
    selectorPhysicalClockHit R (tape raw) a b N M i z 1}
  let test : Set (SelectorPairedRoots → Fin 2) := {y | ∃ i : ℕ, ∃ w : SelectorClockWords,
      selectorClockWordsValid R (s,t) i cap w ∧ threshold < |(selectorClockWordsDelta w : ℝ)| ∧
      y ∈ selectorClockWordEvent R (s,t) w}
  apply selectorPhysicalClockTransfer_le R tape s t a b l m H k cap bad test (fun w => w.1.length = N ∧ w.2.length = M)
  · intro raw hraw
    obtain ⟨w,hN,hM,hw,ha,hb,hm⟩ := hcover raw hraw.1
    exact ⟨w,⟨hN,hM⟩,hw,hN.symm ▸ ha,hM.symm ▸ hb,hm⟩
  · intro raw hraw w hlen hw _ _ hm y hy
    obtain ⟨i,z,hz,hhit⟩ := hraw.2
    rw [← hlen.1,← hlen.2] at hhit
    obtain ⟨v,hv,hlo,hhi,hvy⟩ := selectorPhysicalClockHit_transfer R (tape raw) raw s t w.1 w.2
      a b l m H cap i z 1 hm hw.1 hw.2.1 hhit hy
    have he : selectorClockWordsDelta v = z := by omega
    refine ⟨i,v,hv,?_,hvy⟩
    have h := (show (radius : ℝ) < |(z : ℝ)| by exact_mod_cast hz)
    rw [he]
    exact hR.trans_lt h

end Agafonov.Algthermo.Heads
