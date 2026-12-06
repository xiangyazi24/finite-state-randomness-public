module
public import Agafonov.Algthermo.Heads.BlindPreparedPhysical
public import Agafonov.Algthermo.Heads.BlindStageFinish
@[expose] public section

/-!
# The restricted blind separator

The finite extension construction in the restricted blind
separator (§§2.2–2.5) works for every finite packet of blind
record tests. The delayed diagonal combines these extensions
into one tape, with all blind record discrepancies vanishing
and the non-blind toggle maintaining a positive correlation.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

private theorem blindRational_parameters (η : ℚ) (hη : 0 < η) (hηmax : η ≤ 1/4) :
    ∃ b d : ℕ, 0 < d ∧ b ≤ d ∧ (η : ℝ) = (b : ℝ)/d := by
  let b := η.num.natAbs
  let d := η.den
  have hnum : 0 ≤ η.num := Rat.num_nonneg.mpr hη.le
  have hden : 0 < d := η.den_pos
  have he : (η : ℝ) = (b : ℝ)/d := by
    have H := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
    rw [Int.cast_natCast] at H
    unfold b d
    rw [Rat.cast_def,H]
  have hreal : (η : ℝ) ≤ 1 := by exact_mod_cast (show η ≤ 1 by linarith)
  have hbd : (b : ℝ) ≤ d := (div_le_one (Nat.cast_pos.mpr hden)).mp (he ▸ hreal)
  exact ⟨b,d,hden,by exact_mod_cast hbd,he⟩

private theorem blindPrepared_packet (η : ℚ) (hη : 0 < η) (hηmax : η ≤ 1/4) (packet : ℕ) :
    ∃ T : ℕ, ∀ u, blindPreparedWord u → T ≤ u.length →
      ∃ v, blindPreparedWord (u++v) ∧ 0 < v.length ∧ blindStagePass η packet u (u++v) := by
  let Record := Σ k : ℕ, Σ l : ℕ, {F : FeedbackTable k // SourceBlind F} × FeedbackWindow l × Fin 2
  let P : Set Record := {r | blindStageCode (.inr r) ≤ packet}
  have hP : P.Finite := (blindStagePacket_finite packet).preimage
    (show Set.InjOn (Sum.inr : Record → BlindStageTest) P from
      fun _ _ _ _ h => Sum.inr.inj h)
  let : Fintype P := hP.fintype
  let m := Fintype.card P
  let e := Fintype.equivFin P
  let record (j : Fin m) := (e.symm j).val
  let k (j : Fin m) := (record j).1
  let l (j : Fin m) := (record j).2.1
  let F (j : Fin m) : FeedbackTable (k j) := (record j).2.2.1.val
  let w (j : Fin m) : FeedbackWindow (l j) := (record j).2.2.2.1
  let a (j : Fin m) : Fin 2 := (record j).2.2.2.2
  have hF (j : Fin m) : SourceBlind (F j) := (record j).2.2.1.property
  let ε := 1/((packet : ℝ)+1)
  have hε : 0 < ε := by unfold ε; positivity
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨b,d,hd,hb,he⟩ := blindRational_parameters η hη hηmax
  obtain ⟨T,hT⟩ := blindPreparedPhysical_exists k l F hF w a (η : ℝ) ε hη' hε b d hd hb he
  refine ⟨T,?_⟩
  intro u hu hlen
  let old := blindWordTape u
  obtain ⟨hN,_,hpos⟩ := hu
  obtain ⟨y,E,hprefix,hNE,hphase,hpos',hsize,hgain,hrecords⟩ :=
    hT old u.length hlen hN hpos
  have hpre : prefixList y u.length = u := by
    apply List.ext_getElem (prefix_length y u.length)
    intro i hi hi'
    have h := hprefix i hi'
    change y i = u[i]?.getD 0 at h
    rw [List.getElem?_eq_getElem hi',Option.getD_some] at h
    simpa only [prefixList,List.getElem_ofFn] using h
  apply blindStage_finish η packet u y E hpre hNE (hN.trans hNE.le) hphase hpos' hsize hgain
  intro t ht htcode n hn hn'
  obtain ⟨r,rfl⟩ := ht
  have hr : r ∈ P := htcode
  let j : Fin m := e ⟨r,hr⟩
  have hj : record j = r := congrArg Subtype.val (e.symm_apply_apply ⟨r,hr⟩)
  let test (r : Record) : Prop :=
    |blindStageTestDiscrepancy (.inr r) y n -
      blindStageTestDiscrepancy (.inr r) y u.length| ≤ ε*((E : ℝ)-u.length)
  have H : test (record j) := hrecords j n hn hn'
  have H' : test r := hj ▸ H
  exact H'

end Agafonov.Algthermo.Heads

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Heads

/-- The exact restricted blind-feedback separation statement. -/
theorem BlindSeparator_holds : BlindSeparatorStatement := by
  apply blindSeparator_of_prepared_extensions
  intro η hη hηmax
  choose T hT using blindPrepared_packet η hη hηmax
  exact ⟨T,hT⟩

end Agafonov.Algthermo
