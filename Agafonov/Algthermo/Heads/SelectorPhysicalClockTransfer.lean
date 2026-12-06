module
public import Agafonov.Algthermo.Heads.SelectorPhysicalPairMatch
public import Agafonov.Algthermo.Heads.SelectorClockBandConditioning
@[expose] public section

/-!
# Transferring complete physical-clock tests at a fixed interface

In *Selection-based multi-head Kamae–Weiss* (§3.14.12), the
fixed interface test may concern many earlier marked ranks.
The matching event is decomposed into the complete paired histories
at a common terminal rank. Their free cylinders are disjoint, so
all stable tests are dominated by their free paired law.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

/-- A physical bad event whose outcomes have complete matched
histories at a common terminal rank transfers to any free test
implied by all the corresponding histories. -/
theorem selectorPhysicalClockTransfer_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s t : Fin q × Fin 2) (a b l m H k cap : ℕ)
    (bad : Set (ℕ → Fin 2)) (test : Set (SelectorPairedRoots → Fin 2)) (Q : SelectorClockWords → Prop)
    (hcover : ∀ raw ∈ bad, ∃ w : SelectorClockWords, Q w ∧ selectorClockWordsValid R (s,t) k cap w ∧
      a+w.1.length ≤ b ∧ b+w.2.length ≤ H ∧
      SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H)
    (htest : ∀ raw ∈ bad, ∀ w : SelectorClockWords, Q w → selectorClockWordsValid R (s,t) k cap w →
      a+w.1.length ≤ b → b+w.2.length ≤ H →
      SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H →
      selectorClockWordEvent R (s,t) w ⊆ test) :
    fairRootLaw ℕ bad ≤ fairRootLaw SelectorPairedRoots test := by
  let W := {w : SelectorClockWords // Q w ∧ selectorClockWordsValid R (s,t) k cap w ∧
    a+w.1.length ≤ b ∧ b+w.2.length ≤ H ∧
    ∃ raw ∈ bad, SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H}
  let phys (w : W) : Set (ℕ → Fin 2) := {raw | raw ∈ bad ∧
    SelectorPhysicalPairMatch R (tape raw) raw s t w.val.1 w.val.2 a b l m H}
  let free (w : W) := selectorClockWordEvent R (s,t) w.val
  apply fairRoot_replay_union_le bad phys free test
  · intro raw hr
    obtain ⟨w,hQ,hw,h₀,h₁,hm⟩ := hcover raw hr
    exact Set.mem_iUnion.mpr ⟨⟨w,hQ,hw,h₀,h₁,raw,hr,hm⟩,hr,hm⟩
  · intro w
    exact selectorPhysicalPairMatch_cylinder_le R tape s t w.val.1 w.val.2 a b l m H k
      w.property.2.2.1 w.property.2.2.2.1 w.property.2.1.2.2.1 w.property.2.1.2.2.2 (phys w)
      (fun _ h => h.2)
  · intro w v hne
    exact Set.disjoint_left.mpr (fun x hx hy => hne (Subtype.ext
      (selectorClockWord_unique R (s,t) k cap w.val v.val w.property.2.1 v.property.2.1 x hx hy)))
  · intro w
    change MeasurableSet (selectorClockWordEvent R (s,t) w.val)
    rw [← selectorClockWordPrescription_eq]
    exact rootPrescription_measurable _
  · intro w
    obtain ⟨raw,hr,hm⟩ := w.property.2.2.2.2
    exact htest raw hr w.val w.property.1 w.property.2.1 w.property.2.2.1 w.property.2.2.2.1 hm

/-- The actual paired physical duration band at a retained rank,
with both histories completed inside prescribed physical bounds. -/
def selectorPhysicalClockHit {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (a b N M r : ℕ) (lo : ℤ) (width : ℕ) : Prop :=
  ∃ n ≤ N, ∃ m ≤ M, adaptiveFlag R x (a+n) ∧ adaptiveFlag R x (b+m) ∧
    retained (adaptiveFlag R x) (a+n) = retained (adaptiveFlag R x) a+2*r ∧
    retained (adaptiveFlag R x) (b+m) = retained (adaptiveFlag R x) b+2*r ∧
    lo ≤ (m : ℤ)-n ∧ (m : ℤ)-n < lo+width

/-- A matched pair of complete physical histories forces every
actual earlier physical-duration hit in its corresponding free band. -/
theorem selectorPhysicalClockHit_transfer {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x raw : ℕ → Fin 2) (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2))
    (a b l m H cap r : ℕ) (lo : ℤ) (width : ℕ)
    (hmatch : SelectorPhysicalPairMatch R x raw s t u v a b l m H)
    (hcap₀ : u.length ≤ cap) (hcap₁ : v.length ≤ cap)
    (hhit : selectorPhysicalClockHit R x a b u.length v.length r lo width) :
    selectorClockWordEvent R (s,t) (u,v) ⊆ selectorClockBand R (s,t) r cap lo width := by
  obtain ⟨n,hn,m',hm',hflag₀,hflag₁,hr₀,hr₁,hlo,hhi⟩ := hhit
  let p := u.take n
  let q := v.take m'
  have hp : p = selectorPhysicalHistory R x (fun i => raw (H+2*(i-a))) a n := by
    change u.take n = _
    conv_lhs => rw [hmatch.sourceWord]
    exact selectorPhysicalHistory_take _ _ _ _ _ _ hn
  have hq : q = selectorPhysicalHistory R x (fun i => raw (H+2*(i-b)+1)) b m' := by
    change v.take m' = _
    conv_lhs => rw [hmatch.frontWord]
    exact selectorPhysicalHistory_take _ _ _ _ _ _ hm'
  have hlen₀ : p.length = n := by rw [hp,selectorPhysicalHistory_length]
  have hlen₁ : q.length = m' := by rw [hq,selectorPhysicalHistory_length]
  have h₀ : selectorClockBoundary R s false r p := by
    rw [hmatch.sourceState,hp]
    exact selectorPhysicalHistory_boundary _ _ _ _ _ _ _ hflag₀ hr₀
  have h₁ : selectorClockBoundary R t true r q := by
    rw [hmatch.frontState,hq]
    exact selectorPhysicalHistory_boundary _ _ _ _ _ _ _ hflag₁ hr₁
  have hvalid : selectorClockWordsValid R (s,t) r cap (p,q) := ⟨by rw [hlen₀]; omega,by rw [hlen₁]; omega,h₀,h₁⟩
  have hdelta : selectorClockWordsDelta (p,q) = (m' : ℤ)-n := by
    simp only [selectorClockWordsDelta,hlen₀,hlen₁]
  intro y hy
  refine ⟨(p,q),hvalid,hdelta.symm ▸ hlo,hdelta.symm ▸ hhi,?_⟩
  apply selectorClockWordEvent_prefix R (s,t) (p,q) (u.drop n,v.drop m') y
  change y ∈ selectorClockWordEvent R (s,t) (p++u.drop n,q++v.drop m')
  rw [show p++u.drop n = u from List.take_append_drop n u,show q++v.drop m' = v from List.take_append_drop m' v]
  exact hy

/-- The fixed physical interface inherits any upper tail for a row
of paired free-clock band hits. The bad event may impose additional
stage, entrance, or geometric restrictions. -/
theorem selectorPhysicalClockRow_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s t : Fin q × Fin 2)
    (a b l m H k cap N M n : ℕ) (rank : ℕ → ℕ) (lo : ℤ) (width : ℕ) (threshold : ℝ)
    (bad : Set (ℕ → Fin 2))
    (hcover : ∀ raw ∈ bad, ∃ w : SelectorClockWords, w.1.length = N ∧ w.2.length = M ∧
      selectorClockWordsValid R (s,t) k cap w ∧ a+N ≤ b ∧ b+M ≤ H ∧
      SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H)
    (hcount : ∀ raw ∈ bad, threshold ≤ (bandHitCount
      (fun i : Fin n => decide (selectorPhysicalClockHit R (tape raw) a b N M (rank i.val) lo width)) : ℝ)) :
    fairRootLaw ℕ bad ≤ fairRootLaw SelectorPairedRoots {y | threshold ≤ (bandHitCount
      (fun i : Fin n => decide (y ∈ selectorClockBand R (s,t) (rank i.val) cap lo width)) : ℝ)} := by
  classical
  let test : Set (SelectorPairedRoots → Fin 2) := {y | threshold ≤ (bandHitCount
    (fun i : Fin n => decide (y ∈ selectorClockBand R (s,t) (rank i.val) cap lo width)) : ℝ)}
  apply selectorPhysicalClockTransfer_le R tape s t a b l m H k cap bad test
    (fun w => w.1.length = N ∧ w.2.length = M)
  · intro raw hraw
    obtain ⟨w,hN,hM,hw,h₀,h₁,hm⟩ := hcover raw hraw
    exact ⟨w,⟨hN,hM⟩,hw,hN.symm ▸ h₀,hM.symm ▸ h₁,hm⟩
  · intro raw hraw w hlen hw _ _ hm y hy
    have h : bandHitCount (fun i : Fin n => decide (selectorPhysicalClockHit R (tape raw) a b N M (rank i.val) lo width)) ≤
        bandHitCount (fun i : Fin n => decide (y ∈ selectorClockBand R (s,t) (rank i.val) cap lo width)) := by
      unfold bandHitCount
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hi',hhit⟩ := Finset.mem_filter.mp hi
      have hphysical : selectorPhysicalClockHit R (tape raw) a b N M (rank i.val) lo width :=
        decide_eq_true_eq.mp hhit
      have ht : selectorPhysicalClockHit R (tape raw) a b w.1.length w.2.length (rank i.val) lo width := by
        rwa [hlen.1,hlen.2]
      exact Finset.mem_filter.mpr ⟨hi',decide_eq_true
        (selectorPhysicalClockHit_transfer R (tape raw) raw s t w.1 w.2
          a b l m H cap (rank i.val) lo width hm hw.1 hw.2.1 ht hy)⟩
    exact (hcount raw hraw).trans (by exact_mod_cast h)

end Agafonov.Algthermo.Heads
