module
public import Agafonov.Holzer.LayerGapWalkInvariant
@[expose] public section

/-!
# Indexed selection and suffix alignment

Holzer (2002), Lemma 7. Each skipped source indicator advances the
target by exactly one row (or one terminal tag). The old source
then seeks the header of the same layer that contains that target.
-/
namespace Agafonov.Holzer

/-- One target-row advance, with the regular and terminal formats
kept distinct (Lemma 7). -/
def LayerGapSkipOne (terminal : Bool) (xs ys : List Bool) : Prop :=
  if terminal then ∃ b, xs=layerGapCode (layerGapTag b)++ys
  else ∃ r : LayerGapRow, xs=layerGapRowBits r++ys

/-- Advance a specified number of target rows. -/
def LayerGapSkipMany (terminal : Bool) : ℕ → List Bool → List Bool → Prop
  | 0,xs,ys => xs=ys
  | j+1,xs,ys => ∃ zs, LayerGapSkipOne terminal xs zs ∧
      LayerGapSkipMany terminal j zs ys

private theorem gap_skip_regular_sound (N : ℕ) :
    ∀ (xs ys : List Bool) (det i : Bool), xs.length≤N →
    LayerGapCont det (.skip i false) (!i) xs ys →
    ∃ r rest, xs=layerGapRowBits r++rest ∧
      LayerGapCont det (.select i false) i ys rest := by
  induction N with
  | zero =>
      intro xs ys det i hn h
      obtain ⟨t,rest,_,he,_,_⟩ := (layerGap_cont_read det _ (!i) xs ys rfl rfl).mp h
      have hl := congrArg List.length he
      rw [List.length_append,layerGap_code_length] at hl
      omega
  | succ N ih =>
      intro xs ys det i hn h
      obtain ⟨t,rest,next,he,hnext,hf⟩ :=
        (layerGap_cont_read det _ (!i) xs ys rfl rfl).mp h
      have hl : rest.length≤N := by
        have hh := congrArg List.length he
        rw [List.length_append,layerGap_code_length] at hh
        omega
      cases t with
      | zero =>
          have hh : next=.skip i false := by cases det <;> exact List.mem_singleton.mp hnext
          subst next
          obtain ⟨r,tail,hr,ha⟩ := ih rest ys det i hl hf
          exact ⟨false::r,tail,by
            rw [he,hr,layerGap_rowBits_cons,List.append_assoc]; rfl,ha⟩
      | one =>
          have hh : next=.skip i false := by cases det <;> exact List.mem_singleton.mp hnext
          subst next
          obtain ⟨r,tail,hr,ha⟩ := ih rest ys det i hl hf
          exact ⟨true::r,tail,by
            rw [he,hr,layerGap_rowBits_cons,List.append_assoc]; rfl,ha⟩
      | row =>
          have hh : next=.select i false := by cases det <;> exact List.mem_singleton.mp hnext
          subst next
          exact ⟨[],rest,he,(layerGap_cont_swap det _ i ys rest).mp hf⟩
      | layer => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hnext
      | last => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hnext
      | accept => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hnext
      | reject => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hnext
      | endMark => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hnext

private theorem gap_skip_regular_complete (det i : Bool) (r : LayerGapRow)
    (rest ys : List Bool) (ha : LayerGapCont det (.select i false) i ys rest) :
    LayerGapCont det (.skip i false) (!i) (layerGapRowBits r++rest) ys := by
  induction r with
  | nil =>
      rw [layerGap_rowBits_nil,layerGap_cont_token det _ (!i) _ rest ys rfl rfl]
      refine ⟨.select i false,?_,(layerGap_cont_swap det _ i ys rest).mpr ha⟩
      cases det <;> exact List.mem_singleton_self _
  | cons b r ih =>
      rw [layerGap_rowBits_cons,List.append_assoc,layerGap_cont_token det _ (!i) _ _ ys rfl rfl]
      refine ⟨.skip i false,?_,ih⟩
      cases det <;> cases b <;> exact List.mem_singleton_self _

/-- Skipping consumes exactly one complete row or tag on the target
head and leaves the source unchanged (Lemma 7). -/
theorem layerGap_skip_decompose (det i terminal : Bool) (xs ys : List Bool) :
    LayerGapCont det (.skip i terminal) i xs ys ↔
      ∃ rest, LayerGapSkipOne terminal ys rest ∧
        LayerGapCont det (.select i terminal) i xs rest := by
  rw [← layerGap_cont_swap det _ i xs ys]
  cases terminal with
  | false =>
      constructor
      · intro h
        obtain ⟨r,rest,he,ha⟩ := gap_skip_regular_sound ys.length ys xs det i le_rfl h
        exact ⟨rest,⟨r,he⟩,ha⟩
      · rintro ⟨rest,⟨r,rfl⟩,ha⟩
        exact gap_skip_regular_complete det i r rest xs ha
  | true =>
      rw [layerGap_cont_read det _ (!i) ys xs rfl rfl]
      constructor
      · rintro ⟨t,rest,next,he,hn,ha⟩
        cases t with
        | accept =>
            have hh : next=.select i true := by cases det <;> exact List.mem_singleton.mp hn
            subst next
            exact ⟨rest,⟨true,he⟩,(layerGap_cont_swap det _ i xs rest).mp ha⟩
        | reject =>
            have hh : next=.select i true := by cases det <;> exact List.mem_singleton.mp hn
            subst next
            exact ⟨rest,⟨false,he⟩,(layerGap_cont_swap det _ i xs rest).mp ha⟩
        | zero => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hn
        | one => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hn
        | row => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hn
        | layer => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hn
        | last => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hn
        | endMark => cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hn
      · rintro ⟨rest,⟨b,he⟩,ha⟩
        refine ⟨layerGapTag b,rest,.select i true,he,?_,
          (layerGap_cont_swap det _ i xs rest).mpr ha⟩
        cases det <;> cases b <;> exact List.mem_singleton_self _

/-- The old source becomes the new scout after finding the next
header. In the terminal case it scans the entire terminal body. -/
def layerGapAfterSeek (i terminal : Bool) : LayerGapPhase :=
  if terminal then .terminalValidate i false else .validate i false false 0

private theorem gap_seek_row (det i terminal : Bool) (r : LayerGapRow)
    (xs ys : List Bool) :
    LayerGapCont det (.seek i terminal) i (layerGapRowBits r++xs) ys ↔
      LayerGapCont det (.seek i terminal) i xs ys := by
  induction r with
  | nil =>
      rw [layerGap_rowBits_nil,layerGap_cont_token det _ i _ xs ys rfl rfl]
      cases det <;> simp [layerGapTokenNext,layerGapNextSingle]
  | cons b r ih =>
      rw [layerGap_rowBits_cons,List.append_assoc,layerGap_cont_token det _ i _ _ ys rfl rfl]
      have hh : layerGapTokenNext det (.seek i terminal) (layerGapIndicator b) =
          [.seek i terminal] := by cases det <;> cases b <;> rfl
      rw [hh]
      simpa only [List.mem_singleton,exists_eq_left] using ih

private theorem gap_seek_rows (det i terminal : Bool) (rs : LayerGapLayer)
    (xs ys : List Bool) :
    LayerGapCont det (.seek i terminal) i (layerGapRowsBits rs++xs) ys ↔
      LayerGapCont det (.seek i terminal) i xs ys := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      rw [layerGap_rowsBits_cons,List.append_assoc,gap_seek_row,ih]

/-- Seek crosses the remainder of the already validated layer,
including empty rows, and consumes its next header. -/
theorem layerGap_seek_decompose (det i terminal : Bool) (r : LayerGapRow)
    (rs : LayerGapLayer) (body ys : List Bool) :
    LayerGapCont det (.seek i terminal) i
      (layerGapRowBits r++layerGapRowsBits rs++layerGapCode (layerGapHeader terminal)++body) ys ↔
    LayerGapCont det (layerGapAfterSeek i terminal) i body ys := by
  simp only [List.append_assoc]
  rw [gap_seek_row,gap_seek_rows,layerGap_cont_token det _ i _ body ys rfl rfl]
  have hh : layerGapTokenNext det (.seek i terminal) (layerGapHeader terminal) =
      [layerGapAfterSeek i terminal] := by cases det <;> cases terminal <;> rfl
  rw [hh]
  simp

private theorem gap_filter_tail_bound (det b : Bool) (r : LayerGapRow)
    (h : ((b::r).filter id).length≤layerGapDegreeCap det) :
    (r.filter id).length≤layerGapDegreeCap det := by
  cases b <;> simp at h <;> omega

private theorem gap_no_later_true (r : LayerGapRow)
    (hv : ((true::r).filter id).length≤layerGapDegreeCap true)
    (j : ℕ) : r[j]? ≠ some true := by
  intro h
  have hm := List.mem_filter.mpr ⟨List.mem_of_getElem? h,show id true = true from rfl⟩
  have hp : 0 < (r.filter id).length := by
    cases he : r.filter id with
    | nil =>
        rw [he] at hm
        exact (List.not_mem_nil hm).elim
    | cons a as => simp
  have hz : ((true::r).filter id).length = (r.filter id).length + 1 := by
    simp
  rw [hz] at hv
  change (r.filter id).length + 1 ≤ 1 at hv
  omega

private theorem gap_select_next (det i terminal b : Bool) :
    layerGapTokenNext det (.select i terminal) (layerGapIndicator b) =
      if b then (if det then [.seek i terminal] else [.seek i terminal,.skip i terminal])
      else [.skip i terminal] := by
  cases det <;> cases b <;> rfl

/-- The chosen edge index equals the number of skipped target rows.
In degree-one mode skipping a true indicator is unnecessary and
impossible; the row's syntactic degree bound guarantees that no
later true indicator can be lost (Holzer, Lemma 7). -/
theorem layerGap_select_decompose (det i terminal : Bool) (r : LayerGapRow)
    (rs : LayerGapLayer) (body ys : List Bool)
    (hv : (r.filter id).length≤layerGapDegreeCap det) :
    LayerGapCont det (.select i terminal) i
      (layerGapRowBits r++layerGapRowsBits rs++layerGapCode (layerGapHeader terminal)++body) ys ↔
      ∃ j rest, r[j]?=some true ∧ LayerGapSkipMany terminal j ys rest ∧
        LayerGapCont det (layerGapAfterSeek i terminal) i body rest := by
  simp only [List.append_assoc]
  induction r generalizing ys with
  | nil =>
      rw [layerGap_rowBits_nil,layerGap_cont_token det _ i _ _ ys rfl rfl]
      cases det <;> simp [layerGapTokenNext,layerGapNextSingle]
  | cons b r ih =>
      have hb := gap_filter_tail_bound det b r hv
      have hseek (v : List Bool) :
          LayerGapCont det (.seek i terminal) i
            (layerGapRowBits r ++ (layerGapRowsBits rs ++
              (layerGapCode (layerGapHeader terminal) ++ body))) v ↔
          LayerGapCont det (layerGapAfterSeek i terminal) i body v := by
        simpa only [List.append_assoc] using
          layerGap_seek_decompose det i terminal r rs body v
      rw [layerGap_rowBits_cons,List.append_assoc,layerGap_cont_token det _ i _ _ ys rfl rfl,
        gap_select_next]
      cases b with
      | false =>
          simp only [Bool.false_eq_true,ite_false,List.mem_singleton,exists_eq_left]
          rw [layerGap_skip_decompose]
          constructor
          · rintro ⟨mid,hm,ha⟩
            obtain ⟨j,rest,hj,hd,hf⟩ := (ih mid hb).mp ha
            exact ⟨j+1,rest,hj,⟨mid,hm,hd⟩,hf⟩
          · rintro ⟨j,rest,hj,hd,hf⟩
            cases j with
            | zero => cases hj
            | succ j =>
                obtain ⟨mid,hm,hd'⟩ := hd
                exact ⟨mid,hm,(ih mid hb).mpr ⟨j,rest,hj,hd',hf⟩⟩
      | true =>
          cases det with
          | true =>
              simp only [ite_true,List.mem_singleton,exists_eq_left]
              rw [hseek ys]
              constructor
              · intro h
                exact ⟨0,ys,rfl,rfl,h⟩
              · rintro ⟨j,rest,hj,hd,hf⟩
                cases j with
                | zero =>
                    change ys=rest at hd
                    subst rest
                    exact hf
                | succ j => exact (gap_no_later_true r hv j hj).elim
          | false =>
              simp only [ite_true,Bool.false_eq_true,ite_false]
              constructor
              · rintro ⟨next,hn,ha⟩
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
                rcases hn with rfl | rfl
                · exact ⟨0,ys,rfl,rfl,(hseek ys).mp ha⟩
                · obtain ⟨mid,hm,ht⟩ := (layerGap_skip_decompose false i terminal _ ys).mp ha
                  obtain ⟨j,rest,hj,hd,hf⟩ := (ih mid hb).mp ht
                  exact ⟨j+1,rest,hj,⟨mid,hm,hd⟩,hf⟩
              · rintro ⟨j,rest,hj,hd,hf⟩
                cases j with
                | zero =>
                    change ys=rest at hd
                    subst rest
                    exact ⟨.seek i terminal,List.mem_cons_self,
                      (hseek ys).mpr hf⟩
                | succ j =>
                    obtain ⟨mid,hm,hd'⟩ := hd
                    exact ⟨.skip i terminal,List.mem_cons_of_mem _ (List.mem_singleton_self _),
                      (layerGap_skip_decompose false i terminal _ ys).mpr
                        ⟨mid,hm,(ih mid hb).mpr ⟨j,rest,hj,hd',hf⟩⟩⟩

private theorem gap_indicator_injective : Function.Injective layerGapIndicator := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem gap_indicator_not_row (b : Bool) : layerGapIndicator b ≠ .row := by
  cases b <;> decide

private theorem gap_row_prefix (r s : LayerGapRow) (xs ys : List Bool)
    (h : layerGapRowBits r++xs=layerGapRowBits s++ys) : r=s ∧ xs=ys := by
  induction r generalizing s with
  | nil =>
      cases s with
      | nil =>
          rw [layerGap_rowBits_nil] at h
          exact ⟨rfl,(layerGap_code_prefix h).2⟩
      | cons b s =>
          rw [layerGap_rowBits_nil,layerGap_rowBits_cons,List.append_assoc] at h
          exact (gap_indicator_not_row b (layerGap_code_prefix h).1.symm).elim
  | cons a r ih =>
      cases s with
      | nil =>
          rw [layerGap_rowBits_cons,List.append_assoc,layerGap_rowBits_nil] at h
          exact (gap_indicator_not_row a (layerGap_code_prefix h).1).elim
      | cons b s =>
          simp only [layerGap_rowBits_cons,List.append_assoc] at h
          obtain ⟨hab,hrs⟩ := layerGap_code_prefix h
          have he := gap_indicator_injective hab
          obtain ⟨rfl,rfl⟩ := ih s hrs
          subst b
          exact ⟨rfl,rfl⟩

private theorem gap_header_not_row (terminal : Bool) : layerGapHeader terminal ≠ .row := by
  cases terminal <;> decide

private theorem gap_header_not_indicator (terminal b : Bool) :
    layerGapHeader terminal ≠ layerGapIndicator b := by
  cases terminal <;> cases b <;> decide

private theorem gap_skip_at_header (terminal : Bool) (body v : List Bool) :
    ¬ LayerGapSkipOne false (layerGapCode (layerGapHeader terminal)++body) v := by
  rintro ⟨r,hr⟩
  cases r with
  | nil =>
      rw [layerGap_rowBits_nil] at hr
      exact gap_header_not_row terminal (layerGap_code_prefix hr).1
  | cons b r =>
      rw [layerGap_rowBits_cons,List.append_assoc] at hr
      exact gap_header_not_indicator terminal b (layerGap_code_prefix hr).1

/-- A regular target suffix after j skips is precisely the serialized
list drop, and the skip cannot cross a layer header. -/
theorem layerGap_skip_rows_exact (j : ℕ) (rs : LayerGapLayer)
    (terminal : Bool) (body v : List Bool) :
    LayerGapSkipMany false j
      (layerGapRowsBits rs++layerGapCode (layerGapHeader terminal)++body) v ↔
      j≤rs.length ∧ v=layerGapRowsBits (rs.drop j)++
        layerGapCode (layerGapHeader terminal)++body := by
  induction j generalizing rs with
  | zero =>
      change (layerGapRowsBits rs++layerGapCode (layerGapHeader terminal)++body=v) ↔ _
      simp [eq_comm]
  | succ j ih =>
      cases rs with
      | nil =>
          constructor
          · rintro ⟨mid,hm,_⟩
            exact (gap_skip_at_header terminal body mid hm).elim
          · intro h
            have hh := h.1
            simp at hh
      | cons r rs =>
          have he : layerGapRowsBits (r::rs) ++ layerGapCode (layerGapHeader terminal) ++ body =
              layerGapRowBits r ++ (layerGapRowsBits rs ++
                layerGapCode (layerGapHeader terminal) ++ body) := by
            simp only [layerGap_rowsBits_cons,List.append_assoc]
          rw [he]
          constructor
          · rintro ⟨mid,⟨s,hs⟩,hrest⟩
            obtain ⟨_,he⟩ := gap_row_prefix r s _ mid hs
            subst mid
            obtain ⟨hj,hv⟩ := (ih rs).mp hrest
            exact ⟨Nat.succ_le_succ hj,hv⟩
          · rintro ⟨hj,hv⟩
            exact ⟨_,⟨r,rfl⟩,(ih rs).mpr ⟨Nat.le_of_succ_le_succ hj,hv⟩⟩

private theorem gap_tag_injective : Function.Injective layerGapTag := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem gap_end_not_tag (b : Bool) : LayerGapToken.endMark ≠ layerGapTag b := by
  cases b <;> decide

/-- Terminal skips consume tags, not regular row delimiters, and
cannot cross End (Holzer, Lemma 7). -/
theorem layerGap_skip_tags_exact (j : ℕ) (ts : List Bool) (v : List Bool) :
    LayerGapSkipMany true j (layerGapTerminalBody ts) v ↔
      j≤ts.length ∧ v=layerGapTerminalBody (ts.drop j) := by
  induction j generalizing ts with
  | zero =>
      change (layerGapTerminalBody ts=v) ↔ _
      simp [eq_comm]
  | succ j ih =>
      cases ts with
      | nil =>
          constructor
          · rintro ⟨mid,⟨b,hb⟩,_⟩
            exact (gap_end_not_tag b (layerGap_code_prefix hb).1).elim
          · intro h
            have hh := h.1
            simp at hh
      | cons b ts =>
          have he := layerGap_terminalBody_cons b ts
          rw [he]
          constructor
          · rintro ⟨mid,⟨c,hc⟩,hr⟩
            obtain ⟨_,hh⟩ := layerGap_code_prefix hc
            subst mid
            obtain ⟨hj,hv⟩ := (ih ts).mp hr
            exact ⟨Nat.succ_le_succ hj,hv⟩
          · rintro ⟨hj,hv⟩
            exact ⟨_,⟨b,rfl⟩,(ih ts).mpr ⟨Nat.le_of_succ_le_succ hj,hv⟩⟩

/-- A selected terminal suffix starts in an Accept tag iff the
corresponding declarative terminal lookup is true. -/
theorem layerGap_terminal_lookup (ts : List Bool) (j : ℕ) :
    (∃ rest, layerGapTerminalBody (ts.drop j)=layerGapCode .accept++rest) ↔
      ts[j]?=some true := by
  induction j generalizing ts with
  | zero =>
      cases ts with
      | nil =>
          constructor
          · rintro ⟨rest,he⟩
            have ht := (layerGap_code_prefix (show layerGapCode .endMark++[]=
              layerGapCode .accept++rest from he)).1
            cases ht
          · intro h
            cases h
      | cons b ts =>
          change (∃ rest, layerGapTerminalBody (b::ts)=layerGapCode .accept++rest) ↔ some b=some true
          have he : layerGapTerminalBody (b::ts)=layerGapCode (layerGapTag b)++layerGapTerminalBody ts := by
            simp [layerGapTerminalBody,layerGap_tagBits_cons,List.append_assoc]
          rw [he]
          constructor
          · rintro ⟨rest,hr⟩
            have hh := (layerGap_code_prefix hr).1
            cases b with
            | false => cases hh
            | true => rfl
          · intro h
            have hh := Option.some.inj h
            subst b
            exact ⟨_,rfl⟩
  | succ j ih =>
      cases ts with
      | nil =>
          constructor
          · rintro ⟨rest,he⟩
            have ht := (layerGap_code_prefix (show layerGapCode .endMark++[]=
              layerGapCode .accept++rest from he)).1
            cases ht
          · intro h
            cases h
      | cons b ts => exact ih ts

/-- No selected source row can begin at the next layer header. -/
theorem layerGap_select_at_header (det i terminal nextTerminal : Bool)
    (body ys : List Bool) :
    ¬ LayerGapCont det (.select i terminal) i
      (layerGapCode (layerGapHeader nextTerminal)++body) ys := by
  rw [layerGap_cont_token det _ i _ body ys rfl rfl]
  cases det <;> cases nextTerminal <;>
    simp [layerGapHeader,layerGapTokenNext,layerGapNextSingle]

/-- Numerical row lookup is equivalent to the first row of its
list drop, with a specified remaining suffix. -/
theorem layerGap_lookup_drop {α : Type} (rs : List α) (j : ℕ) (r : α) :
    rs[j]?=some r ↔ ∃ tail, rs.drop j=r::tail := by
  induction j generalizing rs with
  | zero =>
      cases rs with
      | nil => simp
      | cons s rs => simp
  | succ j ih =>
      cases rs with
      | nil => simp
      | cons s rs => exact ih rs

end Agafonov.Holzer
