import Agafonov.Closing.Holzer2.BussBitScan
import Agafonov.Closing.Holzer2.BussCountedBitScan
import Agafonov.Closing.Holzer2.BussFiniteTests
import Agafonov.Closing.Holzer2.BussRulerCopySeries

/-!
# Read the fields of one live-slot payload

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The buffer and mode have a fixed total width. Copy one ruler-width
word per coordinate to its selected tape, then read the state field
and its high padding up to the first blank.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The numerical mode-and-buffer word and the state field capped at
`q`. The cap itself signals an invalid state number. -/
abbrev BussPayloadData (k q : ℕ) := Fin (2 ^ (k + 1)) × Fin (q + 1)

private abbrev PrefixFold (k : ℕ) := Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1))
private abbrev StateFold (q : ℕ) := Fin (q + 1) × Fin (q + 1)

private def payloadPrefixInitial (k : ℕ) (_ : Option Bool) : PrefixFold k :=
  let h := Nat.two_pow_pos (k + 1)
  (⟨0, h⟩, ⟨1 % 2 ^ (k + 1), Nat.mod_lt _ h⟩)

private abbrev payloadPrefixStep (k : ℕ) :=
  bussFiniteResidueStep (2 ^ (k + 1)) (Nat.two_pow_pos (k + 1))

private abbrev payloadPrefixRoutine {t : ℕ} (k : ℕ) (src : Fin (t + 2)) :
    BussRoutine 1 t (Fintype.card (Fin (k + 2) × PrefixFold k)) :=
  bussCountedBitScan (k + 1) src (payloadPrefixInitial k) (payloadPrefixStep k)

private def payloadPrefixStage {t : ℕ} (k q : ℕ) (src : Fin (t + 2)) : BussStage (BussPayloadData k q) 1 t where
  control := _
  routine := payloadPrefixRoutine k src
  enter := fun b _ => (payloadPrefixRoutine k src).start b
  finish := fun data s => ((bussCountedBitScanRead (σ := PrefixFold k) (k + 1) s).2.1, data.2)

private def payloadStateInitial (q : ℕ) (_ : Option Bool) : StateFold q :=
  (0, ⟨min q 1, Nat.lt_succ_of_le (min_le_left _ _)⟩)

private abbrev payloadStateRoutine {t : ℕ} (q : ℕ) (src : Fin (t + 2)) :
    BussRoutine 1 t (Fintype.card (Bool × StateFold q)) :=
  bussBitScan src (payloadStateInitial q) (bussFiniteCutoffStep q) (fun _ => false)

private def payloadStateStage {t : ℕ} (k q : ℕ) (src : Fin (t + 2)) : BussStage (BussPayloadData k q) 1 t where
  control := _
  routine := payloadStateRoutine q src
  enter := fun b _ => (payloadStateRoutine q src).start b
  finish := fun data s => (data.1, ((bussBitScanCode (StateFold q)).symm s).2.1)

/-- Read the low fixed-width fields, copy the variable-width positions,
and read the remaining state and padding digits. -/
def bussPayloadStages {t : ℕ} (k q : ℕ) (src : Fin (t + 2)) (dst : List (Fin (t + 2))) :
    List (BussStage (BussPayloadData k q) 1 t) :=
  payloadPrefixStage k q src :: bussCopySeries src dst ++ [payloadStateStage k q src]

private theorem runPayloadPrefixStage {t : ℕ} (k q : ℕ) (src : Fin (t + 2)) (w : List Bool)
    (candidate : Option Bool) (time : ℕ) (lo : List Bool)
    (before : BussStagePlacement (BussPayloadData k q) 1 t)
    (hlen : lo.length = k + 1)
    (hread : ∀ i < k + 1, before.cells src (before.heads src + i) = lo[i]?.map Sum.inl) :
    let S := payloadPrefixStage k q src
    ∃ after, BussStagesRun w candidate [S] time before (k + 2) after ∧
      after.data.1.val = bussLowValue lo % 2 ^ (k + 1) ∧ after.cells = before.cells ∧
      after.heads src = before.heads src + (k + 1) ∧
      ∀ i, i ≠ src → after.heads i = before.heads i := by
  let S := payloadPrefixStage k q src
  let F := payloadPrefixRoutine k src
  let start := payloadPrefixInitial k candidate
  let res := lo.foldl (payloadPrefixStep k) start
  let z := bussCountedBitScanConfig (k + 1) src (payloadPrefixInitial k) (payloadPrefixStep k)
    before.heads before.cells (before.heads src + (k + 1)) 0 res
  let after := bussStageExit S before.data z
  have he : bussStageEntry S candidate before =
      bussCountedBitScanConfig (k + 1) src (payloadPrefixInitial k) (payloadPrefixStep k)
        before.heads before.cells (before.heads src) ⟨k + 1, Nat.lt_succ_self _⟩ start := by
    apply bussConfig_eq
    · rfl
    · exact (Function.update_eq_self _ _).symm
    · rfl
  have hr : bussContinue F.toMachine w time (some (bussStageEntry S candidate before)) (k + 1) = some z := by
    rw [he]
    exact bussCountedBitScan_continue (k + 1) src (payloadPrefixInitial k) (payloadPrefixStep k)
      w time lo before.heads before.cells (before.heads src) start hlen hread
  have hb := bussCountedBitScan_blocked (k + 1) src (payloadPrefixInitial k) (payloadPrefixStep k)
    w (time + (k + 1)) before.heads before.cells (before.heads src + (k + 1)) res
  have ht := bussCountedBitScanConfig_tapes (k + 1) src (payloadPrefixInitial k) (payloadPrefixStep k)
    before.heads before.cells (before.heads src + (k + 1)) 0 res
  refine ⟨after, ?_, ?_, ht.1, ht.2.1, ht.2.2⟩
  · exact BussStagesRun.cons hr hb (BussStagesRun.nil _ _)
  · change (bussCountedBitScanRead (σ := PrefixFold k) (k + 1) z.state).2.1.val = _
    rw [bussCountedBitScan_decode]
    exact (bussFiniteResidue_spec (2 ^ (k + 1)) (Nat.two_pow_pos _) lo).1

private theorem payloadFieldLength {t : ℕ} (e : ℕ) (fields : List (Fin (t + 2) × List Bool))
    (hwidth : ∀ f ∈ fields, f.2.length = e + 2) :
    (fields.flatMap Prod.snd).length = fields.length * (e + 2) := by
  induction fields with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons f fs ih =>
      change (f.2 ++ fs.flatMap Prod.snd).length = (fs.length + 1) * (e + 2)
      rw [List.length_append, Nat.succ_mul, hwidth f List.mem_cons_self]
      rw [ih (fun field hf => hwidth field (List.mem_cons_of_mem _ hf)), Nat.add_comm]

private theorem runPayloadStateStage {t : ℕ} (k q : ℕ) (src : Fin (t + 2)) (w : List Bool)
    (candidate : Option Bool) (time : ℕ) (hi : List Bool)
    (before : BussStagePlacement (BussPayloadData k q) 1 t)
    (hread : ∀ i ≤ hi.length, before.cells src (before.heads src + i) = hi[i]?.map Sum.inl) :
    let S := payloadStateStage k q src
    ∃ after, BussStagesRun w candidate [S] time before (hi.length + 2) after ∧
      after.data.1 = before.data.1 ∧ after.data.2.val = min q (bussLowValue hi) ∧
      after.cells = before.cells ∧ after.heads src = before.heads src + hi.length ∧
      ∀ i, i ≠ src → after.heads i = before.heads i := by
  let S := payloadStateStage k q src
  let F := payloadStateRoutine q src
  let start := payloadStateInitial q candidate
  let res := hi.foldl (bussFiniteCutoffStep q) start
  let z := bussBitScanConfig src (payloadStateInitial q) (bussFiniteCutoffStep q) (fun _ => false)
    before.heads before.cells (before.heads src + hi.length) true res
  let after := bussStageExit S before.data z
  have he : bussStageEntry S candidate before =
      bussBitScanConfig src (payloadStateInitial q) (bussFiniteCutoffStep q) (fun _ => false)
        before.heads before.cells (before.heads src) false start := by
    apply bussConfig_eq
    · rfl
    · exact (Function.update_eq_self _ _).symm
    · rfl
  have hr : bussContinue F.toMachine w time (some (bussStageEntry S candidate before)) (hi.length + 1) =
      some z := by
    rw [he]
    exact bussBitScan_continue src (payloadStateInitial q) (bussFiniteCutoffStep q) (fun _ => false)
      w time hi before.heads before.cells (before.heads src) start hread
  have hb := bussBitScan_blocked src (payloadStateInitial q) (bussFiniteCutoffStep q) (fun _ => false)
    w (time + (hi.length + 1)) before.heads before.cells (before.heads src + hi.length) res
  refine ⟨after, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · exact BussStagesRun.cons hr hb (BussStagesRun.nil _ _)
  · change ((bussBitScanCode (StateFold q)).symm z.state).2.1.val = _
    rw [bussBitScan_decode]
    exact (bussFiniteCutoff_spec q hi).1
  · exact Function.update_self _ _ _
  · intro i h
    exact Function.update_of_ne h _ _

/-- The payload reader uses the contiguous mode-and-buffer prefix,
position slices and state suffix from the same physical source tape. -/
theorem bussPayloadStages_run {t : ℕ} (k q e : ℕ) (src : Fin (t + 2)) (hs : src ≠ 0)
    (w : List Bool) (candidate : Option Bool) (time : ℕ) (lo hi : List Bool)
    (fields : List (Fin (t + 2) × List Bool)) (before : BussStagePlacement (BussPayloadData k q) 1 t)
    (hlen : lo.length = k + 1) (hnd : (fields.map Prod.fst).Nodup)
    (hfields : ∀ field ∈ fields, field.1 ≠ 0 ∧ field.1 ≠ src ∧ field.2.length = e + 2 ∧
      before.heads field.1 = 0 ∧ before.cells field.1 = fun _ => none)
    (hhead : before.heads 0 = e + 1) (hcell : before.cells 0 = bussRulerIndexTape e)
    (hread : ∀ i, before.cells src (before.heads src + i) =
      ((lo ++ fields.flatMap Prod.snd) ++ hi)[i]?.map Sum.inl) :
    ∃ after, BussStagesRun w candidate (bussPayloadStages k q src (fields.map Prod.fst)) time before
        (k + 2 + fields.length * (2 * e + 7) + (hi.length + 2)) after ∧
      after.data.1.val = bussLowValue lo % 2 ^ (k + 1) ∧ after.data.2.val = min q (bussLowValue hi) ∧
      (∀ field ∈ fields, after.heads field.1 = field.2.length ∧
        after.cells field.1 = bussRulerCopyOverlay (fun _ => none) field.2) ∧
      (∀ i, i ≠ src → i ∉ fields.map Prod.fst → after.heads i = before.heads i) ∧
      (∀ i, i ∉ fields.map Prod.fst → after.cells i = before.cells i) := by
  have hlo (i : ℕ) (hi : i < k + 1) : before.cells src (before.heads src + i) = lo[i]?.map Sum.inl := by
    rw [hread, List.getElem?_append_left, List.getElem?_append_left (by omega : i < lo.length)]
    rw [List.length_append]
    omega
  obtain ⟨s, hp, hprefix, hcells, hsource, hheads⟩ := runPayloadPrefixStage k q src w candidate time lo before hlen hlo
  let digits := fields.flatMap Prod.snd
  have hcopy (i : ℕ) (hi : i < digits.length) : s.cells src (s.heads src + i) = digits[i]?.map Sum.inl := by
    change i < (fields.flatMap Prod.snd).length at hi
    rw [hcells, hsource, Nat.add_assoc, hread, List.getElem?_append_left, List.getElem?_append_right (by omega : lo.length ≤ k + 1 + i),
      hlen, Nat.add_sub_cancel_left]
    rw [List.length_append, hlen]
    omega
  have hsfields (f : Fin (t + 2) × List Bool) (hf : f ∈ fields) :
      f.1 ≠ 0 ∧ f.1 ≠ src ∧ f.2.length = e + 2 ∧ s.heads f.1 = 0 ∧ s.cells f.1 = fun _ => none := by
    obtain ⟨h0, hd, hlen, hblank, hc⟩ := hfields f hf
    exact ⟨h0, hd, hlen, (hheads f.1 hd).trans hblank, (congrFun hcells f.1).trans hc⟩
  let a := k + 2
  let b := fields.length * (2 * e + 7)
  obtain ⟨v, hv, hdata, hps, hfields', hframe, hcframe⟩ := bussCopySeries_run src hs w candidate e fields
    (time + a) s hnd hsfields ((hheads 0 hs.symm).trans hhead) ((congrFun hcells 0).trans hcell) hcopy
  have hn : src ∉ fields.map Prod.fst := by
    intro h
    obtain ⟨field, hf, he⟩ := List.mem_map.mp h
    exact (hfields field hf).2.1 he
  have hdigits : digits.length = fields.length * (e + 2) :=
    payloadFieldLength e fields (fun f hf => (hfields f hf).2.2.1)
  have hhi (i : ℕ) (_ : i ≤ hi.length) : v.cells src (v.heads src + i) = hi[i]?.map Sum.inl := by
    rw [hcframe _ hn, hcells, hps, ← hdigits, hsource, Nat.add_assoc, Nat.add_assoc, hread]
    have hi' : lo.length + digits.length ≤ k + 1 + (digits.length + i) := by omega
    rw [List.getElem?_append_right (by simpa only [List.length_append] using hi'), List.length_append, hlen]
    have he : k + 1 + (digits.length + i) - (k + 1 + digits.length) = i := by omega
    rw [he]
  obtain ⟨z, hz, hzlow, hzhi, hzc, _, hzh⟩ := runPayloadStateStage k q src w candidate
    (time + a + b) hi v hhi
  refine ⟨z, ?_, ?_, hzhi, ?_, ?_, ?_⟩
  · have hrest := hv.append (by simpa only [Nat.add_assoc] using hz)
    have htail : BussStagesRun w candidate
        (bussCopySeries src (fields.map Prod.fst) ++ [payloadStateStage k q src])
        (time + (k + 2)) s (b + (hi.length + 2)) z := hrest
    change BussStagesRun w candidate (bussPayloadStages k q src (fields.map Prod.fst))
      time before (k + 2 + b + (hi.length + 2)) z
    rw [show k + 2 + b + (hi.length + 2) = k + 2 + (b + (hi.length + 2)) by omega]
    exact hp.append htail
  · rw [hzlow, hdata]
    exact hprefix
  · intro f hf
    obtain ⟨hh, hc⟩ := hfields' f hf
    exact ⟨(hzh f.1 (hfields f hf).2.1).trans hh, (congrFun hzc f.1).trans hc⟩
  · intro i hsrc hn
    exact (hzh i hsrc).trans ((hframe i hsrc hn).trans (hheads i hsrc))
  · intro i hn
    exact (congrFun hzc i).trans ((hcframe i hn).trans (congrFun hcells i))


end

end Agafonov.Closing.Holzer2
