module
public import Agafonov.Holzer.LayerGapWalk
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# Token-boundary and whole-layer invariants

Holzer (2002), Lemma 7. The operational acceptance predicate below
is only a finite suffix path, not a new machine or grammar.
The validator decomposition applies to arbitrary binary suffixes.
-/
namespace Agafonov.Holzer

open Relation

/-- A continuation from an arbitrary bit-controller configuration (Lemma 7). -/
def LayerGapFinish (det : Bool) (c : LayerGapStreamConfig LayerGapControl) : Prop :=
  ∃ u, ReflTransGen (LayerGapStreamStep (layerGapActions det)) c (.first .done,u)

/-- Token-boundary continuation, with the two residuals oriented by i. -/
def LayerGapCont (det : Bool) (p : LayerGapPhase) (i : Bool)
    (xs ys : List Bool) : Prop :=
  LayerGapFinish det (.first p,layerGapPair i xs ys)

theorem layerGap_cont_swap (det : Bool) (p : LayerGapPhase) (i : Bool)
    (xs ys : List Bool) :
    LayerGapCont det p (!i) ys xs ↔ LayerGapCont det p i xs ys := by
  unfold LayerGapCont
  rw [layerGap_pair_swap]

private theorem gap_finish_step (det : Bool)
    (c : LayerGapStreamConfig LayerGapControl) (h : c.1 ≠ .first .done) :
    LayerGapFinish det c ↔
      ∃ d, LayerGapStreamStep (layerGapActions det) c d ∧ LayerGapFinish det d := by
  constructor
  · rintro ⟨u,hu⟩
    rcases hu.cases_head with he | ⟨d,hd,hr⟩
    · exact (h (congrArg Prod.fst he)).elim
    · exact ⟨d,hd,u,hr⟩
  · rintro ⟨d,hd,u,hu⟩
    exact ⟨u,hu.head hd⟩

private theorem gap_readBy_mem {σ : Type} (v : Bool → HolzerTapeSym Bool)
    (i : Option Bool) (f : Bool → List σ) {s : σ} {o : Option Bool}
    (h : (s,o) ∈ layerGapReadBy v i f) : ∃ b, s ∈ f b := by
  cases i with
  | none => simp [layerGapReadBy] at h
  | some i =>
      cases hv : v i with
      | left => simp [layerGapReadBy,hv] at h
      | right => simp [layerGapReadBy,hv] at h
      | letter b =>
          rw [layerGapReadBy,hv] at h
          obtain ⟨a,ha,he⟩ := List.mem_map.mp h
          have hs : a = s := congrArg Prod.fst he
          subst a
          exact ⟨b,ha⟩

private theorem gap_first_shape (det : Bool) (p : LayerGapPhase)
    (u : LayerGapTape) (z : LayerGapStreamConfig LayerGapControl)
    (hc : layerGapCheckHead p = none)
    (h : LayerGapStreamStep (layerGapActions det) (.first p,u) z) :
    ∃ a, z.1 = .second p a := by
  obtain ⟨o,ho,_,_⟩ := h
  change (z.1,o) ∈ layerGapActions det (.first p) (layerGapView u) at ho
  simp only [layerGapActions,hc] at ho
  obtain ⟨a,ha⟩ := gap_readBy_mem _ _ _ ho
  exact ⟨a,List.mem_singleton.mp ha⟩

private theorem gap_second_shape (det : Bool) (p : LayerGapPhase) (a : Bool)
    (u : LayerGapTape) (z : LayerGapStreamConfig LayerGapControl)
    (h : LayerGapStreamStep (layerGapActions det) (.second p a,u) z) :
    ∃ b, z.1 = .third p a b := by
  obtain ⟨o,ho,_,_⟩ := h
  change (z.1,o) ∈ layerGapActions det (.second p a) (layerGapView u) at ho
  rw [layerGapActions] at ho
  obtain ⟨b,hb⟩ := gap_readBy_mem _ _ _ ho
  exact ⟨b,List.mem_singleton.mp hb⟩

/-- Every successful continuation from a reading phase begins with a
complete token read; a partial final block cannot be accepted (Lemma 7). -/
theorem layerGap_cont_read (det : Bool) (p : LayerGapPhase) (i : Bool)
    (xs ys : List Bool) (hr : layerGapReadHead p = some i)
    (hc : layerGapCheckHead p = none) :
    LayerGapCont det p i xs ys ↔
      ∃ t rest next, xs = layerGapCode t ++ rest ∧
        next ∈ layerGapTokenNext det p t ∧ LayerGapCont det next i rest ys := by
  have hp : p ≠ .done := by
    intro h
    subst p
    cases hr
  constructor
  · intro h
    obtain ⟨a,ha,hf⟩ := (gap_finish_step det _ (by
      change LayerGapControl.first p ≠ .first .done
      intro he
      exact hp (LayerGapControl.first.inj he))).mp h
    obtain ⟨b,hb⟩ := gap_first_shape det p _ a hc ha
    obtain ⟨c,hs,hsf⟩ := (gap_finish_step det a (by rw [hb]; simp)).mp hf
    have hs' : LayerGapStreamStep (layerGapActions det) (.second p b,a.2) c := by
      have he : a = (.second p b,a.2) := Prod.ext hb rfl
      rw [← he]
      exact hs
    obtain ⟨d,hd⟩ := gap_second_shape det p b _ c hs'
    obtain ⟨z,hz,hfin⟩ := (gap_finish_step det c (by rw [hd]; simp)).mp hsf
    obtain ⟨v,w,x,rest,next,he,hn,hz'⟩ :=
      (layerGap_token_macro_iff det p i xs ys z hr hc).mp ⟨a,c,ha,hs,hz⟩
    refine ⟨layerGapDecode v w x,rest,next,?_,hn,?_⟩
    · rw [layerGap_decode_code]
      exact he
    · rw [hz'] at hfin
      exact hfin
  · rintro ⟨t,rest,next,he,hn,hf⟩
    obtain ⟨a,b,c,ht,ht'⟩ : ∃ a b c, layerGapCode t = [a,b,c] ∧
        layerGapDecode a b c = t := by cases t <;> exact ⟨_,_,_,rfl,rfl⟩
    have hm : LayerGapThreeSteps (layerGapActions det)
        (.first p,layerGapPair i xs ys) (.first next,layerGapPair i rest ys) :=
      (layerGap_token_macro_iff det p i xs ys _ hr hc).mpr
        ⟨a,b,c,rest,next,by rw [he,ht]; rfl,by rw [ht']; exact hn,rfl⟩
    obtain ⟨u,v,hu,hv,hz⟩ := hm
    obtain ⟨out,hout⟩ := hf
    exact ⟨out,((hout.head hz).head hv).head hu⟩

/-- On a specified token prefix the next phase and both residuals
are exactly those of the token transition table. -/
theorem layerGap_cont_token (det : Bool) (p : LayerGapPhase) (i : Bool)
    (t : LayerGapToken) (xs ys : List Bool)
    (hr : layerGapReadHead p = some i) (hc : layerGapCheckHead p = none) :
    LayerGapCont det p i (layerGapCode t ++ xs) ys ↔
      ∃ next ∈ layerGapTokenNext det p t, LayerGapCont det next i xs ys := by
  rw [layerGap_cont_read det p i _ ys hr hc]
  constructor
  · rintro ⟨u,rest,next,he,hn,hf⟩
    obtain ⟨rfl,rfl⟩ := layerGap_code_prefix he
    exact ⟨next,hn,hf⟩
  · rintro ⟨next,hn,hf⟩
    exact ⟨t,xs,next,rfl,hn,hf⟩

theorem layerGap_cont_done (det i : Bool) (xs ys : List Bool) :
    LayerGapCont det .done i xs ys :=
  ⟨_,.refl⟩

/-- End is followed by physical Right, even for a partial extra block. -/
theorem layerGap_cont_end (det i : Bool) (xs ys : List Bool) :
    LayerGapCont det (.endCheck i) i xs ys ↔
      xs = [] ∧ LayerGapCont det (.terminalTarget (!i)) (!i) ys xs := by
  unfold LayerGapCont
  rw [gap_finish_step det _ (by simp)]
  constructor
  · rintro ⟨z,hz,hf⟩
    obtain ⟨he,rfl⟩ := (layerGap_end_check_iff det i xs ys z).mp hz
    rw [layerGap_pair_swap]
    exact ⟨he,hf⟩
  · rintro ⟨he,hf⟩
    rw [layerGap_pair_swap] at hf
    exact ⟨_,(layerGap_end_check_iff det i xs ys _).mpr ⟨he,rfl⟩,hf⟩

/-- The selected terminal tag must be Accept, regardless of its suffix. -/
theorem layerGap_cont_target (det i : Bool) (xs ys : List Bool) :
    LayerGapCont det (.terminalTarget i) i xs ys ↔
      ∃ rest, xs = layerGapCode .accept ++ rest := by
  rw [layerGap_cont_read det _ i xs ys rfl rfl]
  constructor
  · rintro ⟨t,rest,next,he,hn,_⟩
    cases t <;> cases det <;> simp [layerGapTokenNext,layerGapNextSingle] at hn
    all_goals exact ⟨rest,he⟩
  · rintro ⟨rest,he⟩
    refine ⟨.accept,rest,.done,he,?_,layerGap_cont_done det i rest ys⟩
    cases det <;> simp [layerGapTokenNext,layerGapNextSingle]

def layerGapRowBits (r : LayerGapRow) : List Bool :=
  layerGapEncode (layerGapRowTokens r)
def layerGapRowsBits (rs : LayerGapLayer) : List Bool :=
  layerGapEncode (layerGapRowsTokens rs)
def layerGapHeader (terminal : Bool) : LayerGapToken :=
  if terminal then .last else .layer
def layerGapTagBits (ts : List Bool) : List Bool :=
  layerGapEncode (ts.map layerGapTag)
def layerGapTerminalBody (ts : List Bool) : List Bool :=
  layerGapTagBits ts ++ layerGapCode .endMark

theorem layerGap_rowBits_nil : layerGapRowBits [] = layerGapCode .row := rfl
theorem layerGap_rowBits_cons (b : Bool) (r : LayerGapRow) :
    layerGapRowBits (b::r) =
      layerGapCode (layerGapIndicator b) ++ layerGapRowBits r := rfl
theorem layerGap_rowsBits_nil : layerGapRowsBits [] = [] := rfl
theorem layerGap_rowsBits_cons (r : LayerGapRow) (rs : LayerGapLayer) :
    layerGapRowsBits (r::rs) = layerGapRowBits r ++ layerGapRowsBits rs := by
  simp [layerGapRowsBits,layerGapRowsTokens,layerGapRowBits,layerGapEncode]
theorem layerGap_tagBits_nil : layerGapTagBits [] = [] := rfl
theorem layerGap_tagBits_cons (b : Bool) (ts : List Bool) :
    layerGapTagBits (b::ts) = layerGapCode (layerGapTag b) ++ layerGapTagBits ts := rfl

/-- The increment is only used below the degree cap. -/
def layerGapIncCount (c : Fin 3) : Fin 3 :=
  ⟨(c.val+1)%3,by omega⟩

theorem layerGap_incCount_val (det : Bool) (c : Fin 3)
    (h : c.val < layerGapDegreeCap det) :
    (layerGapIncCount c).val = c.val+1 := by
  cases det <;> simp [layerGapDegreeCap] at h <;>
    exact Nat.mod_eq_of_lt (by omega)

theorem layerGap_validate_one_next (det i seen dirty : Bool) (c : Fin 3) :
    layerGapTokenNext det (.validate i seen dirty c) .one =
      if c.val < layerGapDegreeCap det then
        [.validate i seen true (layerGapIncCount c)] else [] := by
  cases det <;> fin_cases c <;> rfl

theorem layerGap_validate_header_next (det i seen dirty terminal : Bool)
    (c : Fin 3) :
    layerGapTokenNext det (.validate i seen dirty c) (layerGapHeader terminal) =
      if seen && !dirty then [.select (!i) terminal] else [] := by
  cases det <;> cases seen <;> cases dirty <;> cases terminal <;> rfl

/-- The exact grammar invariant of the three validator registers.
A remaining nonempty row list continues the partially read row;
the first count includes the already read ones. The empty list
may exit only between rows and after a completed row (Lemma 7). -/
def LayerGapScanRows (det seen dirty : Bool) (c : Fin 3) :
    LayerGapLayer → Prop
  | [] => seen=true ∧ dirty=false
  | r::rs => c.val+(r.filter id).length ≤ layerGapDegreeCap det ∧
      ∀ s ∈ rs, (s.filter id).length ≤ layerGapDegreeCap det

private theorem gap_validate_header_mem (det i seen dirty terminal : Bool)
    (c : Fin 3) (next : LayerGapPhase)
    (h : next ∈ layerGapTokenNext det (.validate i seen dirty c)
      (layerGapHeader terminal)) :
    seen = true ∧ dirty = false ∧ next = .select (!i) terminal := by
  rw [layerGap_validate_header_next] at h
  by_cases hg : (seen && !dirty) = true
  · rw [ite_eq_left hg] at h
    have hs : seen = true ∧ dirty = false := by
      cases seen <;> cases dirty <;> simp_all
    exact ⟨hs.1,hs.2,List.mem_singleton.mp h⟩
  · rw [ite_eq_right hg] at h
    exact (List.not_mem_nil h).elim

private theorem gap_validate_sound_aux (N : ℕ) :
    ∀ (xs ys : List Bool) (det i seen dirty : Bool) (c : Fin 3),
    xs.length ≤ N → c.val ≤ layerGapDegreeCap det →
    LayerGapCont det (.validate i seen dirty c) i xs ys →
    ∃ rs terminal rest, LayerGapScanRows det seen dirty c rs ∧
      xs = layerGapRowsBits rs ++ layerGapCode (layerGapHeader terminal) ++ rest ∧
      LayerGapCont det (.select (!i) terminal) (!i) ys rest := by
  induction N with
  | zero =>
      intro xs ys det i seen dirty c hlen _ h
      obtain ⟨t,rest,_,he,_,_⟩ :=
        (layerGap_cont_read det _ i xs ys rfl rfl).mp h
      have hh := congrArg List.length he
      rw [List.length_append,layerGap_code_length] at hh
      omega
  | succ N ih =>
      intro xs ys det i seen dirty c hlen hc h
      obtain ⟨t,rest,next,he,hn,hf⟩ :=
        (layerGap_cont_read det _ i xs ys rfl rfl).mp h
      have hl : rest.length ≤ N := by
        have hh := congrArg List.length he
        rw [List.length_append,layerGap_code_length] at hh
        omega
      cases t with
      | zero =>
          have hh : next = .validate i seen true c := by
            cases det <;> exact List.mem_singleton.mp hn
          subst next
          obtain ⟨rs,terminal,tail,hrows,hr,ha⟩ := ih rest ys det i seen true c hl hc hf
          cases rs with
          | nil => simp [LayerGapScanRows] at hrows
          | cons r rs =>
              refine ⟨(false::r)::rs,terminal,tail,?_,?_,ha⟩
              · simpa only [LayerGapScanRows,List.filter_cons,Bool.false_eq_true,
                  id_eq,ite_false] using hrows
              · rw [he,hr,layerGap_rowsBits_cons,layerGap_rowsBits_cons,layerGap_rowBits_cons]
                simp only [List.append_assoc]; rfl
      | one =>
          rw [layerGap_validate_one_next] at hn
          split at hn
          · rename_i hlt
            have hh := List.mem_singleton.mp hn
            subst next
            have hinc := layerGap_incCount_val det c hlt
            have hb : (layerGapIncCount c).val ≤ layerGapDegreeCap det := by omega
            obtain ⟨rs,terminal,tail,hrows,hr,ha⟩ :=
              ih rest ys det i seen true (layerGapIncCount c) hl hb hf
            cases rs with
            | nil => simp [LayerGapScanRows] at hrows
            | cons r rs =>
                refine ⟨(true::r)::rs,terminal,tail,?_,?_,ha⟩
                · change (layerGapIncCount c).val+(r.filter id).length ≤ _ ∧ _ at hrows
                  refine ⟨?_,hrows.2⟩
                  have hh := hrows.1
                  change c.val+((true::r).filter id).length ≤ _
                  simp only [List.filter_cons,id_eq,ite_true,List.length_cons]
                  omega
                · rw [he,hr,layerGap_rowsBits_cons,layerGap_rowsBits_cons,layerGap_rowBits_cons]
                  simp only [List.append_assoc]; rfl
          · simp at hn
      | row =>
          have hh : next = .validate i true false 0 := by
            cases det <;> exact List.mem_singleton.mp hn
          subst next
          obtain ⟨rs,terminal,tail,hrows,hr,ha⟩ :=
            ih rest ys det i true false 0 hl (Nat.zero_le _) hf
          refine ⟨[]::rs,terminal,tail,⟨by simpa using hc,?_⟩,?_,ha⟩
          · cases rs with
            | nil => simp
            | cons r rs =>
                intro s hs
                rcases List.mem_cons.mp hs with rfl | hs
                · have hfirst := hrows.1
                  change 0 + (s.filter id).length ≤ layerGapDegreeCap det at hfirst
                  omega
                · exact hrows.2 s hs
          · rw [he,hr,layerGap_rowsBits_cons,layerGap_rowBits_nil]
            simp only [List.append_assoc]
      | layer =>
          have hh := gap_validate_header_mem det i seen dirty false c next hn
          obtain ⟨rfl,rfl,rfl⟩ := hh
          exact ⟨[],false,rest,⟨rfl,rfl⟩,he,
            (layerGap_cont_swap det _ i rest ys).mpr hf⟩
      | last =>
          have hh := gap_validate_header_mem det i seen dirty true c next hn
          obtain ⟨rfl,rfl,rfl⟩ := hh
          exact ⟨[],true,rest,⟨rfl,rfl⟩,he,
            (layerGap_cont_swap det _ i rest ys).mpr hf⟩
      | accept => cases det <;> exact (List.not_mem_nil hn).elim
      | reject => cases det <;> exact (List.not_mem_nil hn).elim
      | endMark => cases det <;> exact (List.not_mem_nil hn).elim

private theorem gap_validate_row (det i : Bool) (r : LayerGapRow)
    (xs ys : List Bool) (seen dirty : Bool) (c : Fin 3)
    (h : c.val+(r.filter id).length ≤ layerGapDegreeCap det) :
    LayerGapCont det (.validate i seen dirty c) i (layerGapRowBits r++xs) ys ↔
      LayerGapCont det (.validate i true false 0) i xs ys := by
  induction r generalizing seen dirty c with
  | nil =>
      rw [layerGap_rowBits_nil,layerGap_cont_token det _ i .row xs ys rfl rfl]
      cases det <;> simp [layerGapTokenNext,layerGapNextSingle]
  | cons b r ih =>
      rw [layerGap_rowBits_cons,List.append_assoc]
      cases b with
      | false =>
          have hh : c.val+(r.filter id).length ≤ layerGapDegreeCap det := by
            simpa using h
          rw [layerGap_cont_token det _ i _ _ ys rfl rfl]
          have hn : layerGapTokenNext det (.validate i seen dirty c)
              (layerGapIndicator false) = [.validate i seen true c] := by
            cases det <;> rfl
          rw [hn]
          simpa only [List.mem_singleton,exists_eq_left] using ih seen true c hh
      | true =>
          have hh : c.val+((r.filter id).length+1) ≤ layerGapDegreeCap det := by
            simpa using h
          have hlt : c.val < layerGapDegreeCap det := by omega
          have hinc := layerGap_incCount_val det c hlt
          have hc : (layerGapIncCount c).val+(r.filter id).length ≤ layerGapDegreeCap det := by omega
          rw [layerGap_cont_token det _ i _ _ ys rfl rfl]
          change (∃ next ∈ layerGapTokenNext det (.validate i seen dirty c) .one, _) ↔ _
          rw [layerGap_validate_one_next,ite_eq_left hlt]
          simpa only [List.mem_singleton,exists_eq_left] using ih seen true (layerGapIncCount c) hc

private theorem gap_validate_complete (det i : Bool) (rs : LayerGapLayer)
    (terminal : Bool) (rest ys : List Bool) (seen dirty : Bool) (c : Fin 3)
    (hv : LayerGapScanRows det seen dirty c rs)
    (ha : LayerGapCont det (.select (!i) terminal) (!i) ys rest) :
    LayerGapCont det (.validate i seen dirty c) i
      (layerGapRowsBits rs ++ layerGapCode (layerGapHeader terminal) ++ rest) ys := by
  induction rs generalizing seen dirty c with
  | nil =>
      obtain ⟨rfl,rfl⟩ := hv
      rw [layerGap_rowsBits_nil,List.nil_append,layerGap_cont_token det _ i _ _ ys rfl rfl,
        layerGap_validate_header_next]
      exact ⟨_,List.mem_singleton_self _,(layerGap_cont_swap det _ i rest ys).mp ha⟩
  | cons r rs ih =>
      obtain ⟨hr,hrs⟩ := hv
      rw [layerGap_rowsBits_cons,List.append_assoc,List.append_assoc,
        gap_validate_row det i r _ ys seen dirty c hr]
      have htail : LayerGapScanRows det true false 0 rs := by
        cases rs with
        | nil => exact ⟨rfl,rfl⟩
        | cons s ss =>
            refine ⟨?_,fun u hu => hrs u (List.mem_cons_of_mem s hu)⟩
            simpa only [Fin.val_zero,Nat.zero_add] using hrs s List.mem_cons_self
      simpa only [List.append_assoc] using ih true false 0 htail

/-- Arbitrary binary validator suffixes admit exactly the declarative
row decomposition, with the correct orientation after the header. -/
theorem layerGap_validate_decompose (det i seen dirty : Bool) (c : Fin 3)
    (xs ys : List Bool) (hc : c.val ≤ layerGapDegreeCap det) :
    LayerGapCont det (.validate i seen dirty c) i xs ys ↔
      ∃ rs terminal rest, LayerGapScanRows det seen dirty c rs ∧
        xs = layerGapRowsBits rs ++ layerGapCode (layerGapHeader terminal) ++ rest ∧
        LayerGapCont det (.select (!i) terminal) (!i) ys rest := by
  constructor
  · exact gap_validate_sound_aux xs.length xs ys det i seen dirty c le_rfl hc
  · rintro ⟨rs,terminal,rest,hv,rfl,ha⟩
    exact gap_validate_complete det i rs terminal rest ys seen dirty c hv ha

/-- A fresh validator requires a nonempty list of rows and checks
every row, including ones the target will never select (Lemma 7). -/
theorem layerGap_validate_fresh (det i : Bool) (xs ys : List Bool) :
    LayerGapCont det (.validate i false false 0) i xs ys ↔
      ∃ rs terminal rest, rs ≠ [] ∧
        (∀ r ∈ rs, (r.filter id).length ≤ layerGapDegreeCap det) ∧
        xs = layerGapRowsBits rs ++ layerGapCode (layerGapHeader terminal) ++ rest ∧
        LayerGapCont det (.select (!i) terminal) (!i) ys rest := by
  rw [layerGap_validate_decompose det i false false 0 xs ys (Nat.zero_le _)]
  constructor
  · rintro ⟨rs,t,rest,hv,he,ha⟩
    cases rs with
    | nil => simp [LayerGapScanRows] at hv
    | cons r rs =>
        refine ⟨r::rs,t,rest,List.cons_ne_nil _ _,?_,he,ha⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · simpa only [Fin.val_zero,Nat.zero_add] using hv.1
        · exact hv.2 s hs
  · rintro ⟨rs,t,rest,hn,hv,he,ha⟩
    cases rs with
    | nil => exact (hn rfl).elim
    | cons r rs =>
        refine ⟨r::rs,t,rest,⟨?_,?_⟩,he,ha⟩
        · simpa only [Fin.val_zero,Nat.zero_add] using hv r List.mem_cons_self
        · exact fun s hs => hv s (List.mem_cons_of_mem r hs)

/-- Terminal serialization consumes one tag at a time (Lemma 7). -/
theorem layerGap_terminalBody_cons (b : Bool) (ts : List Bool) :
    layerGapTerminalBody (b::ts) =
      layerGapCode (layerGapTag b) ++ layerGapTerminalBody ts := by
  change layerGapTagBits (b::ts) ++ layerGapCode .endMark =
    layerGapCode (layerGapTag b) ++ (layerGapTagBits ts ++ layerGapCode .endMark)
  rw [layerGap_tagBits_cons,List.append_assoc]

private theorem gap_terminal_end_mem (det i seen : Bool) (next : LayerGapPhase)
    (h : next ∈ layerGapTokenNext det (.terminalValidate i seen) .endMark) :
    seen = true ∧ next = .endCheck i := by
  cases seen with
  | false => cases det <;> exact (List.not_mem_nil h).elim
  | true => cases det <;> exact ⟨rfl,List.mem_singleton.mp h⟩

private theorem gap_terminal_sound_aux (N : ℕ) :
    ∀ (xs ys : List Bool) (det i seen : Bool), xs.length ≤ N →
    LayerGapCont det (.terminalValidate i seen) i xs ys →
    ∃ ts, (seen=true ∨ ts≠[]) ∧ xs=layerGapTerminalBody ts ∧
      ∃ rest, ys=layerGapCode .accept++rest := by
  induction N with
  | zero =>
      intro xs ys det i seen hlen h
      obtain ⟨t,rest,_,he,_,_⟩ := (layerGap_cont_read det _ i xs ys rfl rfl).mp h
      have hh := congrArg List.length he
      rw [List.length_append,layerGap_code_length] at hh
      omega
  | succ N ih =>
      intro xs ys det i seen hlen h
      obtain ⟨t,rest,next,he,hn,hf⟩ := (layerGap_cont_read det _ i xs ys rfl rfl).mp h
      have hl : rest.length ≤ N := by
        have hh := congrArg List.length he
        rw [List.length_append,layerGap_code_length] at hh
        omega
      cases t with
      | accept =>
          have hh : next=.terminalValidate i true := by cases det <;> exact List.mem_singleton.mp hn
          subst next
          obtain ⟨ts,_,ht,ha⟩ := ih rest ys det i true hl hf
          exact ⟨true::ts,Or.inr (List.cons_ne_nil _ _),by
            (rw [he,ht,layerGap_terminalBody_cons]; rfl),ha⟩
      | reject =>
          have hh : next=.terminalValidate i true := by cases det <;> exact List.mem_singleton.mp hn
          subst next
          obtain ⟨ts,_,ht,ha⟩ := ih rest ys det i true hl hf
          exact ⟨false::ts,Or.inr (List.cons_ne_nil _ _),by
            (rw [he,ht,layerGap_terminalBody_cons]; rfl),ha⟩
      | endMark =>
          have hh := gap_terminal_end_mem det i seen next hn
          obtain ⟨rfl,rfl⟩ := hh
          obtain ⟨rfl,ha⟩ := (layerGap_cont_end det i rest ys).mp hf
          exact ⟨[],Or.inl rfl,by exact he,(layerGap_cont_target det (!i) ys []).mp ha⟩
      | zero => cases det <;> exact (List.not_mem_nil hn).elim
      | one => cases det <;> exact (List.not_mem_nil hn).elim
      | row => cases det <;> exact (List.not_mem_nil hn).elim
      | layer => cases det <;> exact (List.not_mem_nil hn).elim
      | last => cases det <;> exact (List.not_mem_nil hn).elim

private theorem gap_terminal_complete (det i : Bool) (ts : List Bool)
    (ys : List Bool) (seen : Bool) (hv : seen=true ∨ ts≠[])
    (ha : ∃ rest, ys=layerGapCode .accept++rest) :
    LayerGapCont det (.terminalValidate i seen) i (layerGapTerminalBody ts) ys := by
  induction ts generalizing seen with
  | nil =>
      have hs : seen=true := hv.resolve_right (by simp)
      subst seen
      change LayerGapCont det (.terminalValidate i true) i (layerGapCode .endMark++[]) ys
      rw [layerGap_cont_token det _ i _ [] ys rfl rfl]
      refine ⟨.endCheck i,?_,(layerGap_cont_end det i [] ys).mpr
        ⟨rfl,(layerGap_cont_target det (!i) ys []).mpr ha⟩⟩
      cases det <;> exact List.mem_singleton_self _
  | cons b ts ih =>
      change LayerGapCont det (.terminalValidate i seen) i
        (layerGapTagBits (b::ts)++layerGapCode .endMark) ys
      rw [layerGap_tagBits_cons,List.append_assoc,layerGap_cont_token det _ i _ _ ys rfl rfl]
      refine ⟨.terminalValidate i true,?_,ih true (Or.inl rfl)⟩
      cases det <;> cases b <;> exact List.mem_singleton_self _

/-- The terminal scout validates the entire nonempty terminal body
and the Right marker. The target then reads exactly an Accept tag. -/
theorem layerGap_terminal_decompose (det i seen : Bool) (xs ys : List Bool) :
    LayerGapCont det (.terminalValidate i seen) i xs ys ↔
      ∃ ts, (seen=true ∨ ts≠[]) ∧ xs=layerGapTerminalBody ts ∧
        ∃ rest, ys=layerGapCode .accept++rest := by
  constructor
  · exact gap_terminal_sound_aux xs.length xs ys det i seen le_rfl
  · rintro ⟨ts,hv,rfl,ha⟩
    exact gap_terminal_complete det i ts ys seen hv ha

end Agafonov.Holzer
