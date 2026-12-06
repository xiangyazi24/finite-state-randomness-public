module
public import Agafonov.Closing.Holzer2.BussStageSequence
public import Agafonov.Closing.Holzer2.BussRulerCopy
@[expose] public section

/-!
# Copying successive Buss coordinate fields

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Each stage copies one field from the current source head to a fresh
destination and carries the existing finite observations forward.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- A ruler-width copy stage that retains its incoming finite data. -/
def bussCopyStage {α : Type} {t : ℕ} (src dst : Fin (t + 2)) : BussStage α 1 t where
  control := 6
  routine := bussRulerCopy src dst
  enter := fun _ _ => 0
  finish := fun data _ => data

/-- Copy successive fields from the same source to the listed destinations. -/
def bussCopySeries {α : Type} {t : ℕ} (src : Fin (t + 2))
    (destinations : List (Fin (t + 2))) : List (BussStage α 1 t) :=
  destinations.map (bussCopyStage src)

/-- Copy consecutive fields of width `e + 2` to distinct blank tapes.
The source advances by the total field length, the ruler head is restored,
each destination receives exactly its field, and each stage costs
`2 * e + 7` steps including dispatch. -/
theorem bussCopySeries_run {α : Type} {t : ℕ} (src : Fin (t + 2)) (hs : src ≠ 0)
    (w : List Bool) (candidate : Option Bool) (e : ℕ)
    (fields : List (Fin (t + 2) × List Bool)) (time : ℕ)
    (before : BussStagePlacement α 1 t)
    (hnodup : (fields.map Prod.fst).Nodup)
    (hfields : ∀ field ∈ fields, field.1 ≠ 0 ∧ field.1 ≠ src ∧ field.2.length = e + 2 ∧
      before.heads field.1 = 0 ∧ before.cells field.1 = fun _ => none)
    (hhead : before.heads 0 = e + 1) (hcell : before.cells 0 = bussRulerIndexTape e)
    (hsrc : ∀ i < (fields.flatMap Prod.snd).length,
      before.cells src (before.heads src + i) = (fields.flatMap Prod.snd)[i]?.map Sum.inl) :
    ∃ after : BussStagePlacement α 1 t,
      BussStagesRun w candidate (bussCopySeries src (fields.map Prod.fst)) time before
        (fields.length * (2 * e + 7)) after ∧
      after.data = before.data ∧
      after.heads src = before.heads src + fields.length * (e + 2) ∧
      (∀ field ∈ fields, after.heads field.1 = field.2.length ∧
        after.cells field.1 = bussRulerCopyOverlay (fun _ => none) field.2) ∧
      (∀ i, i ≠ src → i ∉ fields.map Prod.fst → after.heads i = before.heads i) ∧
      (∀ i, i ∉ fields.map Prod.fst → after.cells i = before.cells i) := by
  induction fields generalizing time before with
  | nil =>
    refine ⟨before, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · simpa only [List.map_nil, bussCopySeries, List.length_nil, Nat.zero_mul] using
        (BussStagesRun.nil (w := w) (candidate := candidate) time before)
    · simp
    · simp
    · exact fun _ _ _ => rfl
    · exact fun _ _ => rfl
  | cons field fields ih =>
    obtain ⟨dst, bits⟩ := field
    have hnd : dst ∉ fields.map Prod.fst ∧ (fields.map Prod.fst).Nodup :=
      List.nodup_cons.mp hnodup
    obtain ⟨hd, hds, hlen, hdst, hblank⟩ := hfields (dst, bits) (List.mem_cons_self ..)
    let z := bussRulerCopyExit src dst before.heads before.cells bits
    let mid := bussStageExit (bussCopyStage src dst) before.data z
    have hr : bussContinue (bussRulerCopy src dst).toMachine w time
        (some (bussRulerCopyEntry src dst before.heads before.cells)) (2 * e + 6) = some z := by
      apply bussRulerCopy_run src dst hs hd hds.symm w e before.heads before.cells hcell bits
      · intro i hi
        have hlt : i < (bits ++ fields.flatMap Prod.snd).length := by
          simp only [List.length_append]
          omega
        have h := hsrc i hlt
        change before.cells src (before.heads src + i) = (bits ++ fields.flatMap Prod.snd)[i]?.map Sum.inl at h
        rwa [List.getElem?_append_left hi] at h
      · exact hhead
      · exact hdst
      · exact hlen
    have hb := bussRulerCopy_exit_blocked src dst w (time + (2 * e + 6)) before.heads before.cells bits
    obtain ⟨hzero, hsource, hdest, hwrite, hheads, hcells⟩ :=
      bussRulerCopy_exit_tapes src dst hs hd hds.symm before.heads before.cells bits
    change mid.heads 0 = before.heads 0 at hzero
    change mid.heads src = before.heads src + bits.length at hsource
    change mid.heads dst = bits.length at hdest
    change mid.cells dst = bussRulerCopyOverlay (before.cells dst) bits at hwrite
    change (∀ i, i ≠ src → i ≠ dst → mid.heads i = before.heads i) at hheads
    change (∀ i, i ≠ dst → mid.cells i = before.cells i) at hcells
    have htail : ∀ f ∈ fields, f.1 ≠ 0 ∧ f.1 ≠ src ∧ f.2.length = e + 2 ∧
        mid.heads f.1 = 0 ∧ mid.cells f.1 = fun _ => none := by
      intro f hf
      have hfd : f.1 ≠ dst := by
        intro h
        have hm : f.1 ∈ fields.map Prod.fst := List.mem_map_of_mem hf
        exact hnd.1 (h ▸ hm)
      obtain ⟨hf0, hfs, hfl, hfh, hfc⟩ := hfields f (List.mem_cons_of_mem _ hf)
      exact ⟨hf0, hfs, hfl, (hheads _ hfs hfd).trans hfh, (hcells _ hfd).trans hfc⟩
    have hread : ∀ i < (fields.flatMap Prod.snd).length,
        mid.cells src (mid.heads src + i) = (fields.flatMap Prod.snd)[i]?.map Sum.inl := by
      intro i hi
      have hlt : bits.length + i < (bits ++ fields.flatMap Prod.snd).length := by
        simp only [List.length_append]
        omega
      have h := hsrc (bits.length + i) hlt
      change before.cells src (before.heads src + (bits.length + i)) =
        (bits ++ fields.flatMap Prod.snd)[bits.length + i]?.map Sum.inl at h
      rw [List.getElem?_append_right (by omega : bits.length ≤ bits.length + i),
        show bits.length + i - bits.length = i by omega] at h
      rw [hcells _ hds.symm, hsource, Nat.add_assoc]
      exact h
    obtain ⟨after, hrun, hdata, hshead, hwritten, hkeepHeads, hkeepCells⟩ :=
      ih (time + (2 * e + 6) + 1) mid hnd.2 htail
        (hzero.trans hhead) ((hcells 0 hd.symm).trans hcell) hread
    refine ⟨after, ?_, hdata, ?_, ?_, ?_, ?_⟩
    · change BussStagesRun w candidate
        (bussCopyStage src dst :: bussCopySeries src (fields.map Prod.fst)) time before
        ((fields.length + 1) * (2 * e + 7)) after
      have hsteps : (fields.length + 1) * (2 * e + 7) =
          2 * e + 6 + 1 + fields.length * (2 * e + 7) := by
        rw [Nat.succ_mul]
        omega
      rw [hsteps]
      exact BussStagesRun.cons (mid := z) hr hb hrun
    · rw [hshead, hsource, hlen, List.length_cons, Nat.succ_mul]
      ac_rfl
    · intro f hf
      rcases List.mem_cons.mp hf with heq | hf
      · subst f
        rw [hblank] at hwrite
        exact ⟨(hkeepHeads dst hds hnd.1).trans hdest,
          (hkeepCells dst hnd.1).trans hwrite⟩
      · exact hwritten f hf
    · intro i his hi
      have htail' : i ∉ fields.map Prod.fst := fun h => hi (List.mem_cons_of_mem dst h)
      have hid : i ≠ dst := fun h => hi (List.mem_cons.mpr (Or.inl h))
      exact (hkeepHeads i his htail').trans (hheads i his hid)
    · intro i hi
      have htail' : i ∉ fields.map Prod.fst := fun h => hi (List.mem_cons_of_mem dst h)
      have hid : i ≠ dst := fun h => hi (List.mem_cons.mpr (Or.inl h))
      exact (hkeepCells i htail').trans (hcells i hid)


end Agafonov.Closing.Holzer2
