module
public import Agafonov.Holzer.LayerGapSelection
@[expose] public section

/-!
# Semantic bridge for the layered accessibility walk

Holzer (2002), Lemma 7. The scout and target residuals are two
positions in the same serialization. Completeness uses induction on
the layer list. Soundness parses arbitrary binary suffixes and
inducts on the length of the unread scout suffix.
-/

namespace Agafonov.Holzer

private theorem gapEq_encode_append (a b : List LayerGapToken) :
    layerGapEncode (a ++ b) = layerGapEncode a ++ layerGapEncode b := by
  induction a with
  | nil => rfl
  | cons t a ih =>
      rw [List.cons_append,layerGap_encode_cons,layerGap_encode_cons,ih,List.append_assoc]

/-- The fixed-size token serialization is injective (Holzer, Lemma 7). -/
theorem layerGap_agree_encode_injective : Function.Injective layerGapEncode := by
  intro a b h
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons t b =>
          rw [layerGap_encode_cons] at h
          have hl := congrArg List.length h
          change 0 = (layerGapCode t ++ layerGapEncode b).length at hl
          rw [List.length_append,layerGap_code_length] at hl
          omega
  | cons t a ih =>
      cases b with
      | nil =>
          rw [layerGap_encode_cons] at h
          have hl := congrArg List.length h
          change (layerGapCode t ++ layerGapEncode a).length = 0 at hl
          rw [List.length_append,layerGap_code_length] at hl
          omega
      | cons u b =>
          rw [layerGap_encode_cons,layerGap_encode_cons] at h
          obtain ⟨he,ht⟩ := layerGap_code_prefix h
          rw [he,ih ht]

private theorem gapEq_indicator_injective : Function.Injective layerGapIndicator := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem gapEq_indicator_not_row (b : Bool) :
    layerGapIndicator b ≠ .row := by
  cases b <;> decide

private theorem gapEq_header_injective : Function.Injective layerGapHeader := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem gapEq_header_not_row (t : Bool) :
    layerGapHeader t ≠ .row := by
  cases t <;> decide

private theorem gapEq_header_not_indicator (t b : Bool) :
    layerGapHeader t ≠ layerGapIndicator b := by
  cases t <;> cases b <;> decide

-- A closing Row delimiter makes the row code prefix-free.
private theorem gapEq_row_prefix (r s : LayerGapRow) (xs ys : List Bool)
    (h : layerGapRowBits r ++ xs = layerGapRowBits s ++ ys) :
    r = s ∧ xs = ys := by
  induction r generalizing s with
  | nil =>
      cases s with
      | nil =>
          rw [layerGap_rowBits_nil] at h
          exact ⟨rfl,(layerGap_code_prefix h).2⟩
      | cons b s =>
          rw [layerGap_rowBits_nil,layerGap_rowBits_cons,List.append_assoc] at h
          exact (gapEq_indicator_not_row b (layerGap_code_prefix h).1.symm).elim
  | cons a r ih =>
      cases s with
      | nil =>
          rw [layerGap_rowBits_cons,List.append_assoc,layerGap_rowBits_nil] at h
          exact (gapEq_indicator_not_row a (layerGap_code_prefix h).1).elim
      | cons b s =>
          simp only [layerGap_rowBits_cons,List.append_assoc] at h
          obtain ⟨hab,hrs⟩ := layerGap_code_prefix h
          have he := gapEq_indicator_injective hab
          obtain ⟨rfl,rfl⟩ := ih s hrs
          subst b
          exact ⟨rfl,rfl⟩

-- No regular row begins at either header.
private theorem gapEq_header_row_disjoint (t : Bool) (r : LayerGapRow)
    (xs ys : List Bool) :
    layerGapCode (layerGapHeader t) ++ xs ≠ layerGapRowBits r ++ ys := by
  intro h
  cases r with
  | nil =>
      rw [layerGap_rowBits_nil] at h
      exact gapEq_header_not_row t (layerGap_code_prefix h).1
  | cons b r =>
      rw [layerGap_rowBits_cons,List.append_assoc] at h
      exact gapEq_header_not_indicator t b (layerGap_code_prefix h).1

-- A complete layer body and its following header have a unique split.
private theorem gapEq_rows_header_unique (rs ss : LayerGapLayer)
    (t u : Bool) (xs ys : List Bool)
    (h : layerGapRowsBits rs ++ layerGapCode (layerGapHeader t) ++ xs =
      layerGapRowsBits ss ++ layerGapCode (layerGapHeader u) ++ ys) :
    rs = ss ∧ t = u ∧ xs = ys := by
  induction rs generalizing ss with
  | nil =>
      cases ss with
      | nil =>
          change layerGapCode (layerGapHeader t) ++ xs =
            layerGapCode (layerGapHeader u) ++ ys at h
          obtain ⟨he,ht⟩ := layerGap_code_prefix h
          exact ⟨rfl,gapEq_header_injective he,ht⟩
      | cons s ss =>
          simp only [layerGap_rowsBits_nil,List.nil_append,layerGap_rowsBits_cons,
            List.append_assoc] at h
          exact (gapEq_header_row_disjoint t s xs _ h).elim
  | cons r rs ih =>
      cases ss with
      | nil =>
          simp only [layerGap_rowsBits_nil,List.nil_append,layerGap_rowsBits_cons,
            List.append_assoc] at h
          exact (gapEq_header_row_disjoint u r ys _ h.symm).elim
      | cons s ss =>
          simp only [layerGap_rowsBits_cons,List.append_assoc] at h
          obtain ⟨he,ht⟩ := gapEq_row_prefix r s _ _ h
          have ht' : layerGapRowsBits rs ++ layerGapCode (layerGapHeader t) ++ xs =
              layerGapRowsBits ss ++ layerGapCode (layerGapHeader u) ++ ys := by
            simpa only [List.append_assoc] using ht
          obtain ⟨hr,hu,hys⟩ := ih ss ht'
          have hrows : r::rs = s::ss := by rw [he,hr]
          exact ⟨hrows,hu,hys⟩

/-- The residual after a layer header; the empty layer list denotes
the terminal body after Last (Holzer, Lemma 7). -/
def layerGapAgreeBody : List LayerGapLayer → List Bool → List Bool
  | [], tags => layerGapTerminalBody tags
  | rs :: rest, tags =>
      layerGapRowsBits rs ++ layerGapCode (layerGapHeader rest.isEmpty) ++
        layerGapAgreeBody rest tags

/-- The target residual at a selected row or terminal tag. A drop
beyond the available rows or tags never creates an edge (Lemma 7). -/
def layerGapAgreeTarget : List LayerGapLayer → List Bool → ℕ → List Bool
  | [], tags, j => layerGapTerminalBody (tags.drop j)
  | rs :: rest, tags, j =>
      layerGapRowsBits (rs.drop j) ++ layerGapCode (layerGapHeader rest.isEmpty) ++
        layerGapAgreeBody rest tags

/-- Local validity of a list of regular layers, allowing an empty
remaining list at the terminal stage (Holzer, Lemma 7). -/
def LayerGapLanguageEqValid (det : Bool) (layers : List LayerGapLayer) : Prop :=
  ∀ rs ∈ layers, rs ≠ [] ∧
    ∀ r ∈ rs, (r.filter id).length ≤ layerGapDegreeCap det

private def gapAgreeWidth : List LayerGapLayer → List Bool → ℕ
  | [], tags => tags.length
  | rs :: _, _ => rs.length

private theorem gapEq_encoded (ls : List LayerGapLayer) (tags : List Bool) :
    layerGapEncode (ls.flatMap layerGapLayerTokens ++ layerGapTerminalTokens tags) =
      layerGapCode (layerGapHeader ls.isEmpty) ++ layerGapAgreeBody ls tags := by
  induction ls with
  | nil =>
      change layerGapEncode (.last :: (tags.map layerGapTag ++ [.endMark])) =
        layerGapCode .last ++ layerGapTerminalBody tags
      exact congrArg (fun v => layerGapCode .last ++ v)
        (gapEq_encode_append (tags.map layerGapTag) [.endMark])
  | cons rs rest ih =>
      rw [List.flatMap_cons,List.append_assoc,gapEq_encode_append,ih]
      change (layerGapCode .layer ++ layerGapRowsBits rs) ++
          (layerGapCode (layerGapHeader rest.isEmpty) ++ layerGapAgreeBody rest tags) =
        layerGapCode .layer ++ (layerGapRowsBits rs ++
          layerGapCode (layerGapHeader rest.isEmpty) ++ layerGapAgreeBody rest tags)
      simp only [List.append_assoc]

private theorem gapEq_target_zero (ls : List LayerGapLayer) (tags : List Bool) :
    layerGapAgreeTarget ls tags 0 = layerGapAgreeBody ls tags := by
  cases ls <;> rfl

private theorem gapEq_skip_exact (ls : List LayerGapLayer) (tags : List Bool)
    (j : ℕ) (v : List Bool) :
    LayerGapSkipMany ls.isEmpty j (layerGapAgreeBody ls tags) v ↔
      j ≤ gapAgreeWidth ls tags ∧ v = layerGapAgreeTarget ls tags j := by
  cases ls with
  | nil => exact layerGap_skip_tags_exact j tags v
  | cons rs rest =>
      exact layerGap_skip_rows_exact j rs rest.isEmpty (layerGapAgreeBody rest tags) v

private theorem gapEq_reach_bound (ls : List LayerGapLayer) (tags : List Bool)
    (j : ℕ) (h : LayerGapReach ls tags j) : j ≤ gapAgreeWidth ls tags := by
  cases ls with
  | nil =>
      change tags[j]? = some true at h
      obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp h
      exact hj.le
  | cons rs rest =>
      obtain ⟨r,_,hr,_,_⟩ := h
      obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hr
      exact hj.le

-- The selected source row is known by its drop. The next layer body
-- is deliberately arbitrary here: this lemma also serves soundness.
private theorem gapEq_select_reduce (det i terminal : Bool) (rs : LayerGapLayer)
    (j : ℕ) (body : List Bool)
    (hv : ∀ r ∈ rs, (r.filter id).length ≤ layerGapDegreeCap det) :
    LayerGapCont det (.select i terminal) i
      (layerGapRowsBits (rs.drop j) ++ layerGapCode (layerGapHeader terminal) ++ body) body ↔
      ∃ r : LayerGapRow, ∃ k : ℕ, ∃ v : List Bool,
        rs[j]? = some r ∧ r[k]? = some true ∧
        LayerGapSkipMany terminal k body v ∧
        LayerGapCont det (layerGapAfterSeek i terminal) i body v := by
  cases hd : rs.drop j with
  | nil =>
      change LayerGapCont det (.select i terminal) i
        (layerGapCode (layerGapHeader terminal) ++ body) body ↔ _
      constructor
      · intro h
        exact (layerGap_select_at_header det i terminal terminal body body h).elim
      · rintro ⟨r,_,_,hr,_,_,_⟩
        obtain ⟨tail,ht⟩ := (layerGap_lookup_drop rs j r).mp hr
        rw [hd] at ht
        cases ht
  | cons r tail =>
      have hr : rs[j]? = some r :=
        (layerGap_lookup_drop rs j r).mpr ⟨tail,hd⟩
      have hc := hv r (List.mem_of_getElem? hr)
      rw [layerGap_rowsBits_cons,layerGap_select_decompose det i terminal r tail body body hc]
      constructor
      · rintro ⟨k,v,hbit,hskip,hf⟩
        exact ⟨r,k,v,hr,hbit,hskip,hf⟩
      · rintro ⟨s,k,v,hs,hbit,hskip,hf⟩
        have he : r = s := Option.some.inj (hr.symm.trans hs)
        subst s
        exact ⟨k,v,hbit,hskip,hf⟩

-- Use the arbitrary-word validator lemma, then the prefix-free row
-- and header grammar to fix its witnesses on a known serialization.
private theorem gapEq_validate_exact (det i terminal : Bool)
    (rs : LayerGapLayer) (body ys : List Bool) (hn : rs ≠ [])
    (hv : ∀ r ∈ rs, (r.filter id).length ≤ layerGapDegreeCap det) :
    LayerGapCont det (.validate i false false 0) i
      (layerGapRowsBits rs ++ layerGapCode (layerGapHeader terminal) ++ body) ys ↔
      LayerGapCont det (.select (!i) terminal) (!i) ys body := by
  rw [layerGap_validate_fresh]
  constructor
  · rintro ⟨ss,t,rest,_,_,he,hf⟩
    obtain ⟨rfl,rfl,rfl⟩ := gapEq_rows_header_unique rs ss terminal t body rest he
    exact hf
  · intro h
    exact ⟨rs,terminal,body,hn,hv,rfl,h⟩

-- Lift one declarative edge through the operational skip and seek.
private theorem gapEq_select_compose (det i : Bool) (rs : LayerGapLayer)
    (rest : List LayerGapLayer) (tags : List Bool) (j : ℕ)
    (hc : ∀ r ∈ rs, (r.filter id).length ≤ layerGapDegreeCap det)
    (ih : ∀ k, LayerGapCont det (layerGapAfterSeek i rest.isEmpty) i
      (layerGapAgreeBody rest tags) (layerGapAgreeTarget rest tags k) ↔
        LayerGapReach rest tags k) :
    LayerGapCont det (.select i rest.isEmpty) i
      (layerGapAgreeTarget (rs::rest) tags j) (layerGapAgreeBody rest tags) ↔
      LayerGapReach (rs::rest) tags j := by
  change LayerGapCont det (.select i rest.isEmpty) i
    (layerGapRowsBits (rs.drop j) ++ layerGapCode (layerGapHeader rest.isEmpty) ++
      layerGapAgreeBody rest tags) (layerGapAgreeBody rest tags) ↔ _
  rw [gapEq_select_reduce det i rest.isEmpty rs j (layerGapAgreeBody rest tags) hc]
  constructor
  · rintro ⟨r,k,v,hr,hbit,hskip,hf⟩
    obtain ⟨_,rfl⟩ := (gapEq_skip_exact rest tags k v).mp hskip
    exact ⟨r,k,hr,hbit,(ih k).mp hf⟩
  · rintro ⟨r,k,hr,hbit,hreach⟩
    exact ⟨r,k,layerGapAgreeTarget rest tags k,hr,hbit,
      (gapEq_skip_exact rest tags k _).mpr
        ⟨gapEq_reach_bound rest tags k hreach,rfl⟩,(ih k).mpr hreach⟩

/-- Whole-word reachability on a fixed valid serialization. The
induction is over regular layers; at each step the scout becomes
the target and the old target the new scout (Holzer, Lemma 7). -/
theorem layerGap_agree_afterSeek (det : Bool) (ls : List LayerGapLayer)
    (tags : List Bool) (hv : LayerGapLanguageEqValid det ls) (ht : tags ≠ [])
    (i : Bool) (j : ℕ) :
    LayerGapCont det (layerGapAfterSeek i ls.isEmpty) i
      (layerGapAgreeBody ls tags) (layerGapAgreeTarget ls tags j) ↔
      LayerGapReach ls tags j := by
  induction ls generalizing i j with
  | nil =>
      change LayerGapCont det (.terminalValidate i false) i
        (layerGapTerminalBody tags) (layerGapTerminalBody (tags.drop j)) ↔
        tags[j]? = some true
      rw [layerGap_terminal_decompose]
      constructor
      · rintro ⟨_,_,_,ha⟩
        exact (layerGap_terminal_lookup tags j).mp ha
      · intro h
        exact ⟨tags,Or.inr ht,rfl,(layerGap_terminal_lookup tags j).mpr h⟩
  | cons rs rest ih =>
      have hrow : rs ≠ [] ∧
          ∀ r ∈ rs, (r.filter id).length ≤ layerGapDegreeCap det :=
        hv rs List.mem_cons_self
      have htail : LayerGapLanguageEqValid det rest :=
        fun s hs => hv s (List.mem_cons_of_mem rs hs)
      change LayerGapCont det (.validate i false false 0) i
        (layerGapRowsBits rs ++ layerGapCode (layerGapHeader rest.isEmpty) ++
          layerGapAgreeBody rest tags)
        (layerGapAgreeTarget (rs::rest) tags j) ↔ _
      rw [gapEq_validate_exact det i rest.isEmpty rs
        (layerGapAgreeBody rest tags) _ hrow.1 hrow.2]
      exact gapEq_select_compose det (!i) rs rest tags j hrow.2
        (fun k => ih htail (!i) k)

/-- After validation of the current layer, selection at an arbitrary
source row succeeds exactly for a declarative path from that row.
In particular an out-of-range source index cannot succeed (Lemma 7). -/
theorem layerGap_agree_select (det i : Bool) (rs : LayerGapLayer)
    (rest : List LayerGapLayer) (tags : List Bool)
    (hv : LayerGapLanguageEqValid det (rs::rest)) (ht : tags ≠ []) (j : ℕ) :
    LayerGapCont det (.select i rest.isEmpty) i
      (layerGapAgreeTarget (rs::rest) tags j) (layerGapAgreeBody rest tags) ↔
      LayerGapReach (rs::rest) tags j := by
  have htail : LayerGapLanguageEqValid det rest :=
    fun s hs => hv s (List.mem_cons_of_mem rs hs)
  exact gapEq_select_compose det i rs rest tags j
    (hv rs List.mem_cons_self).2
    (fun k => layerGap_agree_afterSeek det rest tags htail ht i k)

-- Soundness on arbitrary bits. The target is known to be the result
-- of exactly j whole-row (or whole-tag) skips of the scout's suffix.
-- No grammar assumption is made about either residual.
private theorem gapEq_sound_aux (N : ℕ) :
    ∀ (det i terminal : Bool) (xs ys : List Bool) (j : ℕ),
      xs.length ≤ N →
      LayerGapSkipMany terminal j xs ys →
      LayerGapCont det (layerGapAfterSeek i terminal) i xs ys →
      ∃ ls : List LayerGapLayer, ∃ tags : List Bool,
        ls.isEmpty = terminal ∧ tags ≠ [] ∧ LayerGapLanguageEqValid det ls ∧
        xs = layerGapAgreeBody ls tags ∧ LayerGapReach ls tags j := by
  induction N with
  | zero =>
      intro det i terminal xs ys j hlen _ h
      have hr : layerGapReadHead (layerGapAfterSeek i terminal) = some i := by
        cases terminal <;> rfl
      have hc : layerGapCheckHead (layerGapAfterSeek i terminal) = none := by
        cases terminal <;> rfl
      obtain ⟨t,tail,_,he,_,_⟩ :=
        (layerGap_cont_read det _ i xs ys hr hc).mp h
      have hl := congrArg List.length he
      rw [List.length_append,layerGap_code_length] at hl
      omega
  | succ N ih =>
      intro det i terminal xs ys j hlen hskip h
      cases terminal with
      | true =>
          change LayerGapCont det (.terminalValidate i false) i xs ys at h
          obtain ⟨tags,ht,he,ha⟩ :=
            (layerGap_terminal_decompose det i false xs ys).mp h
          have htags : tags ≠ [] := ht.resolve_left (by decide)
          rw [he] at hskip
          obtain ⟨_,hy⟩ := (layerGap_skip_tags_exact j tags ys).mp hskip
          rw [hy] at ha
          exact ⟨[],tags,rfl,htags,by simp [LayerGapLanguageEqValid],he,
            (layerGap_terminal_lookup tags j).mp ha⟩
      | false =>
          change LayerGapCont det (.validate i false false 0) i xs ys at h
          obtain ⟨rs,t,tail,hn,hcap,he,hselect⟩ :=
            (layerGap_validate_fresh det i xs ys).mp h
          rw [he] at hskip
          obtain ⟨_,hy⟩ := (layerGap_skip_rows_exact j rs t tail ys).mp hskip
          rw [hy] at hselect
          obtain ⟨r,k,v,hr,hbit,hsk,hf⟩ :=
            (gapEq_select_reduce det (!i) t rs j tail hcap).mp hselect
          have hl : tail.length ≤ N := by
            have hh := congrArg List.length he
            simp only [List.length_append,layerGap_code_length] at hh
            omega
          obtain ⟨ls,tags,hflag,htags,hvalid,htail,hreach⟩ :=
            ih det (!i) t tail v k hl hsk hf
          refine ⟨rs::ls,tags,rfl,htags,?_,?_,⟨r,k,hr,hbit,hreach⟩⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs
            · exact ⟨hn,hcap⟩
            · exact hvalid s hs
          · change xs = layerGapRowsBits rs ++ layerGapCode (layerGapHeader ls.isEmpty) ++
              layerGapAgreeBody ls tags
            rw [he,hflag,← htail]

/-- Arbitrary binary scout suffixes admitting a successful
continuation have a valid graph serialization and the indicated
declarative path (Holzer, Lemma 7). -/
theorem layerGap_agree_sound (det i terminal : Bool) (xs ys : List Bool)
    (j : ℕ) (hskip : LayerGapSkipMany terminal j xs ys)
    (h : LayerGapCont det (layerGapAfterSeek i terminal) i xs ys) :
    ∃ ls : List LayerGapLayer, ∃ tags : List Bool,
      ls.isEmpty = terminal ∧ tags ≠ [] ∧ LayerGapLanguageEqValid det ls ∧
      xs = layerGapAgreeBody ls tags ∧ LayerGapReach ls tags j :=
  gapEq_sound_aux xs.length det i terminal xs ys j le_rfl hskip h

private theorem gapEq_initFirst_next (det : Bool) (t : LayerGapToken)
    (next : LayerGapPhase) :
    next ∈ layerGapTokenNext det .initFirst t ↔ t = .layer ∧ next = .initSecond := by
  cases det <;> cases t <;> simp [layerGapTokenNext,layerGapNextSingle]

private theorem gapEq_initSecond_next (det : Bool) :
    layerGapTokenNext det .initSecond .layer = [.validate true false false 0] := by
  cases det <;> rfl

-- The two initial reads consume the same Layer token on both heads.
private theorem gapEq_initial (det : Bool) (w : List Bool) :
    w ∈ layerGapOperationalLanguage det ↔
      ∃ xs, w = layerGapCode .layer ++ xs ∧
        LayerGapCont det (.validate true false false 0) true xs xs := by
  have hp : layerGapPair false w w = fun _ => w := by
    funext b
    cases b <;> rfl
  have he : (w ∈ layerGapOperationalLanguage det) ↔
      LayerGapCont det .initFirst false w w := by
    change LayerGapFinish det (.first .initFirst,fun _ => w) ↔
      LayerGapFinish det (.first .initFirst,layerGapPair false w w)
    rw [hp]
  rw [he,layerGap_cont_read det .initFirst false w w rfl rfl]
  constructor
  · rintro ⟨t,xs,next,hw,hn,hf⟩
    obtain ⟨rfl,rfl⟩ := (gapEq_initFirst_next det t next).mp hn
    rw [hw] at hf
    have hs := (layerGap_cont_swap det .initSecond false xs
      (layerGapCode .layer ++ xs)).mpr hf
    obtain ⟨p,hp',ha⟩ :=
      (layerGap_cont_token det .initSecond true .layer xs xs rfl rfl).mp hs
    rw [gapEq_initSecond_next] at hp'
    have hnext := List.mem_singleton.mp hp'
    subst p
    exact ⟨xs,hw,ha⟩
  · rintro ⟨xs,hw,hf⟩
    refine ⟨.layer,xs,.initSecond,hw,
      (gapEq_initFirst_next det .layer .initSecond).mpr ⟨rfl,rfl⟩,?_⟩
    rw [hw]
    apply (layerGap_cont_swap det .initSecond false xs
      (layerGapCode .layer ++ xs)).mp
    apply (layerGap_cont_token det .initSecond true .layer xs xs rfl rfl).mpr
    refine ⟨.validate true false false 0,?_,hf⟩
    rw [gapEq_initSecond_next]
    exact List.mem_singleton_self _

/-- The graph language and the operational one-way walk coincide on
all binary words, including malformed encodings (Holzer, Lemma 7). -/
theorem layerGap_graph_operational (det : Bool) :
    HolzerLayerGap det = layerGapOperationalLanguage det := by
  ext w
  constructor
  · rintro ⟨I,hv,hw,hr⟩
    obtain ⟨hne,htags,hrows⟩ := hv
    have hf : I.layers.isEmpty = false := by
      cases he : I.layers with
      | nil => exact (hne he).elim
      | cons r rs => rfl
    have hbody : I.word = layerGapCode .layer ++ layerGapAgreeBody I.layers I.terminal := by
      calc
        I.word = layerGapCode (layerGapHeader I.layers.isEmpty) ++
            layerGapAgreeBody I.layers I.terminal :=
          gapEq_encoded I.layers I.terminal
        _ = layerGapCode .layer ++ layerGapAgreeBody I.layers I.terminal :=
          congrArg (fun t => layerGapCode (layerGapHeader t) ++
            layerGapAgreeBody I.layers I.terminal) hf
    have hcont := (layerGap_agree_afterSeek det I.layers I.terminal hrows htags true 0).mpr hr
    rw [gapEq_target_zero,hf] at hcont
    exact (gapEq_initial det w).mpr
      ⟨layerGapAgreeBody I.layers I.terminal,hw.symm.trans hbody,hcont⟩
  · intro h
    obtain ⟨xs,hw,hf⟩ := (gapEq_initial det w).mp h
    obtain ⟨ls,tags,hflag,htags,hrows,hbody,hreach⟩ :=
      layerGap_agree_sound det true false xs xs 0 rfl hf
    have hne : ls ≠ [] := by
      intro he
      rw [he] at hflag
      cases hflag
    let I : LayerGapInstance := ⟨ls,tags⟩
    have hword : I.word = w := by
      calc
        I.word = layerGapCode (layerGapHeader ls.isEmpty) ++
            layerGapAgreeBody ls tags := gapEq_encoded ls tags
        _ = layerGapCode .layer ++ layerGapAgreeBody ls tags :=
          congrArg (fun t => layerGapCode (layerGapHeader t) ++
            layerGapAgreeBody ls tags) hflag
        _ = layerGapCode .layer ++ xs :=
          congrArg (fun v => layerGapCode .layer ++ v) hbody.symm
        _ = w := hw.symm
    exact ⟨I,⟨hne,htags,hrows⟩,hword,hreach⟩

/-- Layered accessibility with outdegree at most one or two is
recognized by the corresponding two-head one-way machine (Lemma 7). -/
theorem holzerLayerGap_oneWay (det : Bool) :
    HolzerLayerGap det ∈ HolzerUniformClass Bool 2 det true := by
  rw [layerGap_graph_operational det]
  exact layerGap_operational_oneWay det


end Agafonov.Holzer
