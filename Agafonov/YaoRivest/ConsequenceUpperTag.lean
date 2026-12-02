import Agafonov.YaoRivest.ConsequenceTagMachine
import Agafonov.YaoRivest.ConsequenceUpper

/-!
# The two-head upper bound for the tagged language

Yao and Rivest, k+1 heads are better than k, JACM 25 (1978),
Theorem 4 (D9). The comparison branch is proved on the regular
grammar, and regular intersection excludes every malformed word.
-/

namespace Agafonov.MultiheadLanguage

private theorem tag_bit_cell (a : Fin 2) :
    upperTagBit (some (yrBinaryLetter a)) := ⟨a,rfl⟩

private theorem tag_bit_ne_star (a : Fin 2) :
    yrBinaryLetter a ≠ yrFieldSep := by
  intro h
  have he := congrArg Fin.val h
  change a.val = 2 at he
  have ha := a.isLt
  omega

private theorem tag_bit_ne_cent (a : Fin 2) :
    yrBinaryLetter a ≠ yrTagSep := by
  intro h
  have he := congrArg Fin.val h
  change a.val = 3 at he
  have ha := a.isLt
  omega

private theorem tag_end_excludes_bit {x : Option yrSigmaFour}
    (he : upperTagEnd x) (hb : upperTagBit x) : False := by
  obtain ⟨a,ha⟩ := hb
  rcases he with h | h
  · rw [h] at ha
    cases ha
  · exact tag_bit_ne_star a (Option.some.inj (ha.symm.trans h))

private theorem tag_tail_end (fs : List UpperTagField) :
    upperTagEnd (upperTagTail fs).head? := by
  cases fs with
  | nil => exact Or.inl rfl
  | cons f fs => exact Or.inr rfl

private theorem tag_end_no_mismatch {x y : Option yrSigmaFour}
    (hx : upperTagEnd x) (hy : upperTagEnd y) :
    ¬ upperTagMismatch x y := by
  rintro (⟨hb,_⟩ | ⟨_,hb⟩ | ⟨hb,_,_⟩)
  · exact tag_end_excludes_bit hx hb
  · exact tag_end_excludes_bit hy hb
  · exact tag_end_excludes_bit hx hb

private theorem tag_same_bit_no_mismatch (a : Fin 2) :
    ¬ upperTagMismatch (some (yrBinaryLetter a)) (some (yrBinaryLetter a)) := by
  rintro (⟨hb,he⟩ | ⟨he,hb⟩ | ⟨_,_,hne⟩)
  · exact tag_end_excludes_bit he hb
  · exact tag_end_excludes_bit he hb
  · exact hne rfl

private theorem tag_diff_bits (a b : Fin 2) (h : a ≠ b) :
    upperTagMismatch (some (yrBinaryLetter a)) (some (yrBinaryLetter b)) :=
  Or.inr (Or.inr ⟨tag_bit_cell a,tag_bit_cell b,
    fun he => h (upper_tag_binary_inj (Option.some.inj he))⟩)

private theorem tag_values_cases (x y : List yrSigmaFour) :
    UpperTagRun .values x y ↔ upperTagMismatch x.head? y.head? ∨
      ∃ a : Fin 2, ∃ u v, x = yrBinaryLetter a::u ∧ y = yrBinaryLetter a::v ∧
        UpperTagRun .values u v := by
  constructor
  · intro h
    cases h with
    | mismatch hm => exact Or.inl hm
    | valueBit hr => exact Or.inr ⟨_,_,_,rfl,rfl,hr⟩
  · rintro (hm | ⟨a,u,v,rfl,rfl,hr⟩)
    · exact .mismatch hm
    · exact .valueBit hr

private theorem tag_tags_cases (x y : List yrSigmaFour) :
    UpperTagRun .tags x y ↔
      (∃ u v, x = yrTagSep::u ∧ y = yrTagSep::v ∧ UpperTagRun .values u v) ∨
      (∃ a : Fin 2, ∃ u v, x = yrBinaryLetter a::u ∧ y = yrBinaryLetter a::v ∧
        UpperTagRun .tags u v) := by
  constructor
  · intro h
    cases h with
    | tagCent hr => exact Or.inl ⟨_,_,rfl,rfl,hr⟩
    | tagBit hr => exact Or.inr ⟨_,_,_,rfl,rfl,hr⟩
  · rintro (⟨u,v,rfl,rfl,hr⟩ | ⟨a,u,v,rfl,rfl,hr⟩)
    · exact .tagCent hr
    · exact .tagBit hr

private theorem tag_same_value_bit (a : Fin 2) (x y : List yrSigmaFour) :
    UpperTagRun .values (yrBinaryLetter a::x) (yrBinaryLetter a::y) ↔
      UpperTagRun .values x y := by
  constructor
  · intro h
    rcases (tag_values_cases _ _).mp h with hm | ⟨c,u,v,hu,hv,hr⟩
    · exact (tag_same_bit_no_mismatch a hm).elim
    · rw [← (List.cons.inj hu).2,← (List.cons.inj hv).2] at hr
      exact hr
  · exact UpperTagRun.valueBit

private theorem tag_values_iff (u v : List (Fin 2)) (fs gs : List UpperTagField) :
    UpperTagRun .values (u.map yrBinaryLetter ++ upperTagTail fs)
      (v.map yrBinaryLetter ++ upperTagTail gs) ↔ u ≠ v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil =>
          change UpperTagRun .values (upperTagTail fs) (upperTagTail gs) ↔
            ([] : List (Fin 2)) ≠ []
          constructor
          · intro h
            rcases (tag_values_cases _ _).mp h with hm | ⟨a,x,y,hx,hy,hr⟩
            · exact (tag_end_no_mismatch (tag_tail_end fs) (tag_tail_end gs) hm).elim
            · have hb : upperTagBit (upperTagTail fs).head? := ⟨a,congrArg List.head? hx⟩
              exact (tag_end_excludes_bit (tag_tail_end fs) hb).elim
          · intro h
            exact (h rfl).elim
      | cons b v =>
          constructor
          · intro _ he
            cases he
          · intro _
            apply UpperTagRun.mismatch
            exact Or.inr (Or.inl ⟨tag_tail_end fs,tag_bit_cell b⟩)
  | cons a u ih =>
      cases v with
      | nil =>
          constructor
          · intro _
            exact List.cons_ne_nil _ _
          · intro _
            apply UpperTagRun.mismatch
            exact Or.inl ⟨tag_bit_cell a,tag_tail_end gs⟩
      | cons b v =>
          by_cases hab : a = b
          · subst b
            change UpperTagRun .values
              (yrBinaryLetter a::(u.map yrBinaryLetter ++ upperTagTail fs))
              (yrBinaryLetter a::(v.map yrBinaryLetter ++ upperTagTail gs)) ↔
              a::u ≠ a::v
            rw [tag_same_value_bit,ih]
            exact ⟨fun h he => h (List.cons.inj he).2,
              fun h he => h (congrArg (List.cons a) he)⟩
          · constructor
            · intro _ he
              exact hab (List.cons.inj he).1
            · intro _
              apply UpperTagRun.mismatch
              exact tag_diff_bits a b hab

private theorem tag_cent_values (x y : List yrSigmaFour) :
    UpperTagRun .tags (yrTagSep::x) (yrTagSep::y) ↔ UpperTagRun .values x y := by
  constructor
  · intro h
    rcases (tag_tags_cases _ _).mp h with ⟨u,v,hu,hv,hr⟩ | ⟨a,u,v,hu,hv,hr⟩
    · rw [← (List.cons.inj hu).2,← (List.cons.inj hv).2] at hr
      exact hr
    · exact (tag_bit_ne_cent a (List.cons.inj hu).1.symm).elim
  · exact UpperTagRun.tagCent

private theorem tag_same_tag_bit (a : Fin 2) (x y : List yrSigmaFour) :
    UpperTagRun .tags (yrBinaryLetter a::x) (yrBinaryLetter a::y) ↔
      UpperTagRun .tags x y := by
  constructor
  · intro h
    rcases (tag_tags_cases _ _).mp h with ⟨u,v,hu,hv,hr⟩ | ⟨b,u,v,hu,hv,hr⟩
    · exact (tag_bit_ne_cent a (List.cons.inj hu).1).elim
    · rw [← (List.cons.inj hu).2,← (List.cons.inj hv).2] at hr
      exact hr
  · exact UpperTagRun.tagBit

private theorem tag_tags_iff (t s : List (Fin 2)) (x y : List yrSigmaFour) :
    UpperTagRun .tags (t.map yrBinaryLetter ++ yrTagSep::x)
      (s.map yrBinaryLetter ++ yrTagSep::y) ↔
      t = s ∧ UpperTagRun .values x y := by
  induction t generalizing s with
  | nil =>
      cases s with
      | nil =>
          change UpperTagRun .tags (yrTagSep::x) (yrTagSep::y) ↔
            ([] : List (Fin 2)) = [] ∧ UpperTagRun .values x y
          rw [tag_cent_values]
          exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      | cons b s =>
          constructor
          · intro h
            change UpperTagRun .tags (yrTagSep::x)
              (yrBinaryLetter b::(s.map yrBinaryLetter ++ yrTagSep::y)) at h
            rcases (tag_tags_cases _ _).mp h with ⟨u,v,hu,hv,hr⟩ | ⟨a,u,v,hu,hv,hr⟩
            · exact (tag_bit_ne_cent b (List.cons.inj hv).1).elim
            · exact (tag_bit_ne_cent a (List.cons.inj hu).1.symm).elim
          · rintro ⟨he,_⟩
            cases he
  | cons a t ih =>
      cases s with
      | nil =>
          constructor
          · intro h
            change UpperTagRun .tags
              (yrBinaryLetter a::(t.map yrBinaryLetter ++ yrTagSep::x)) (yrTagSep::y) at h
            rcases (tag_tags_cases _ _).mp h with ⟨u,v,hu,hv,hr⟩ | ⟨b,u,v,hu,hv,hr⟩
            · exact (tag_bit_ne_cent a (List.cons.inj hu).1).elim
            · exact (tag_bit_ne_cent b (List.cons.inj hv).1.symm).elim
          · rintro ⟨he,_⟩
            cases he
      | cons b s =>
          by_cases hab : a = b
          · subst b
            change UpperTagRun .tags
              (yrBinaryLetter a::(t.map yrBinaryLetter ++ yrTagSep::x))
              (yrBinaryLetter a::(s.map yrBinaryLetter ++ yrTagSep::y)) ↔
              a::t = a::s ∧ UpperTagRun .values x y
            rw [tag_same_tag_bit,ih]
            exact ⟨fun h => ⟨congrArg (List.cons a) h.1,h.2⟩,
              fun h => ⟨(List.cons.inj h.1).2,h.2⟩⟩
          · constructor
            · intro h
              change UpperTagRun .tags
                (yrBinaryLetter a::(t.map yrBinaryLetter ++ yrTagSep::x))
                (yrBinaryLetter b::(s.map yrBinaryLetter ++ yrTagSep::y)) at h
              rcases (tag_tags_cases _ _).mp h with ⟨u,v,hu,hv,hr⟩ | ⟨c,u,v,hu,hv,hr⟩
              · exact (tag_bit_ne_cent a (List.cons.inj hu).1).elim
              · have hac := upper_tag_binary_inj (List.cons.inj hu).1
                have hbc := upper_tag_binary_inj (List.cons.inj hv).1
                exact (hab (hac.trans hbc.symm)).elim
            · rintro ⟨he,_⟩
              exact (hab (List.cons.inj he).1).elim

private theorem tag_tape_components (f : UpperTagField) (fs : List UpperTagField) :
    upperTagTape (f::fs) =
      f.1.map yrBinaryLetter ++ yrTagSep::(f.2.map yrBinaryLetter ++ upperTagTail fs) := by
  simp only [upper_tag_tape_cons,upper_tag_field_word,List.append_assoc,List.cons_append]

/-- D9: once the two heads are placed at field beginnings, the
comparison accepts exactly equal tags and unequal values. -/
theorem upper_tag_compare_fields (f g : UpperTagField) (fs gs : List UpperTagField) :
    UpperTagRun .tags (upperTagTape (f::fs)) (upperTagTape (g::gs)) ↔
      f.1 = g.1 ∧ f.2 ≠ g.2 := by
  rw [tag_tape_components f fs,tag_tape_components g gs,tag_tags_iff,tag_values_iff]

private theorem tag_field_clean (f : UpperTagField) :
    yrFieldSep ∉ yrTaggedField f.1 f.2 := by
  rw [upper_tag_field_word]
  intro h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    exact tag_bit_ne_star a ha
  · rcases List.mem_cons.mp h with h | h
    · exact (by decide : yrFieldSep ≠ yrTagSep) h
    · obtain ⟨a,_,ha⟩ := List.mem_map.mp h
      exact tag_bit_ne_star a ha

private theorem tag_seek_left_cases (x y : List yrSigmaFour) :
    UpperTagRun .seekLeft x y ↔
      UpperTagRun .seekRight x y ∨ UpperTagRun .skipLeft x y := by
  constructor
  · intro h
    cases h with
    | chooseLeft hr => exact Or.inl hr
    | enterLeft hr => exact Or.inr hr
  · rintro (h | h)
    · exact .chooseLeft h
    · exact .enterLeft h

private theorem tag_seek_right_cases (x y : List yrSigmaFour) :
    UpperTagRun .seekRight x y ↔
      UpperTagRun .tags x y ∨ UpperTagRun .skipRight x y := by
  constructor
  · intro h
    cases h with
    | chooseRight hr => exact Or.inl hr
    | enterRight hr => exact Or.inr hr
  · rintro (h | h)
    · exact .chooseRight h
    · exact .enterRight h

private theorem tag_skip_left_cases (x y : List yrSigmaFour) :
    UpperTagRun .skipLeft x y ↔
      (∃ u, x = yrFieldSep::u ∧ UpperTagRun .seekLeft u y) ∨
      (∃ a u, a ≠ yrFieldSep ∧ x = a::u ∧ UpperTagRun .skipLeft u y) := by
  constructor
  · intro h
    cases h with
    | starLeft hr => exact Or.inl ⟨_,rfl,hr⟩
    | scanLeft ha hr => exact Or.inr ⟨_,_,ha,rfl,hr⟩
  · rintro (⟨u,rfl,hr⟩ | ⟨a,u,ha,rfl,hr⟩)
    · exact .starLeft hr
    · exact .scanLeft ha hr

private theorem tag_skip_right_cases (x y : List yrSigmaFour) :
    UpperTagRun .skipRight x y ↔
      (∃ v, y = yrFieldSep::v ∧ UpperTagRun .seekRight x v) ∨
      (∃ a v, a ≠ yrFieldSep ∧ y = a::v ∧ UpperTagRun .skipRight x v) := by
  constructor
  · intro h
    cases h with
    | starRight hr => exact Or.inl ⟨_,rfl,hr⟩
    | scanRight ha hr => exact Or.inr ⟨_,_,ha,rfl,hr⟩
  · rintro (⟨v,rfl,hr⟩ | ⟨a,v,ha,rfl,hr⟩)
    · exact .starRight hr
    · exact .scanRight ha hr

private theorem tag_skip_left (u y : List yrSigmaFour) (fs : List UpperTagField)
    (hclean : yrFieldSep ∉ u) :
    UpperTagRun .skipLeft (u ++ upperTagTail fs) y ↔
      fs ≠ [] ∧ UpperTagRun .seekLeft (upperTagTape fs) y := by
  induction u with
  | nil =>
      cases fs with
      | nil =>
          constructor
          · intro h
            change UpperTagRun .skipLeft [] y at h
            cases h
          · exact fun h => (h.1 rfl).elim
      | cons f fs =>
          change UpperTagRun .skipLeft (yrFieldSep::upperTagTape (f::fs)) y ↔ _
          constructor
          · intro h
            rcases (tag_skip_left_cases _ _).mp h with ⟨v,hv,hr⟩ | ⟨a,v,ha,hv,hr⟩
            · exact ⟨List.cons_ne_nil _ _,by rw [(List.cons.inj hv).2]; exact hr⟩
            · exact (ha (List.cons.inj hv).1.symm).elim
          · exact fun h => .starLeft h.2
  | cons a u ih =>
      have ha : a ≠ yrFieldSep := fun he => hclean (List.mem_cons.mpr (Or.inl he.symm))
      have hu : yrFieldSep ∉ u := fun h => hclean (List.mem_cons_of_mem _ h)
      change UpperTagRun .skipLeft (a::(u ++ upperTagTail fs)) y ↔ _
      constructor
      · intro h
        rcases (tag_skip_left_cases _ _).mp h with ⟨v,hv,hr⟩ | ⟨b,v,hb,hv,hr⟩
        · exact (ha (List.cons.inj hv).1).elim
        · rw [← (List.cons.inj hv).2] at hr
          exact (ih hu).mp hr
      · intro h
        exact .scanLeft ha ((ih hu).mpr h)

private theorem tag_skip_right (x v : List yrSigmaFour) (fs : List UpperTagField)
    (hclean : yrFieldSep ∉ v) :
    UpperTagRun .skipRight x (v ++ upperTagTail fs) ↔
      fs ≠ [] ∧ UpperTagRun .seekRight x (upperTagTape fs) := by
  induction v with
  | nil =>
      cases fs with
      | nil =>
          constructor
          · intro h
            change UpperTagRun .skipRight x [] at h
            cases h
          · exact fun h => (h.1 rfl).elim
      | cons f fs =>
          change UpperTagRun .skipRight x (yrFieldSep::upperTagTape (f::fs)) ↔ _
          constructor
          · intro h
            rcases (tag_skip_right_cases _ _).mp h with ⟨v,hv,hr⟩ | ⟨a,v,ha,hv,hr⟩
            · exact ⟨List.cons_ne_nil _ _,by rw [(List.cons.inj hv).2]; exact hr⟩
            · exact (ha (List.cons.inj hv).1.symm).elim
          · exact fun h => .starRight h.2
  | cons a v ih =>
      have ha : a ≠ yrFieldSep := fun he => hclean (List.mem_cons.mpr (Or.inl he.symm))
      have hv : yrFieldSep ∉ v := fun h => hclean (List.mem_cons_of_mem _ h)
      change UpperTagRun .skipRight x (a::(v ++ upperTagTail fs)) ↔ _
      constructor
      · intro h
        rcases (tag_skip_right_cases _ _).mp h with ⟨u,hu,hr⟩ | ⟨b,u,hb,hu,hr⟩
        · exact (ha (List.cons.inj hu).1).elim
        · rw [← (List.cons.inj hu).2] at hr
          exact (ih hv).mp hr
      · intro h
        exact .scanRight ha ((ih hv).mpr h)

private theorem tag_seek_right_fields (f : UpperTagField) (as fs : List UpperTagField)
    (hne : fs ≠ []) :
    UpperTagRun .seekRight (upperTagTape (f::as)) (upperTagTape fs) ↔
      ∃ g ∈ fs, f.1 = g.1 ∧ f.2 ≠ g.2 := by
  induction fs with
  | nil => exact (hne rfl).elim
  | cons g gs ih =>
      have hskip : UpperTagRun .skipRight (upperTagTape (f::as)) (upperTagTape (g::gs)) ↔
          gs ≠ [] ∧ UpperTagRun .seekRight (upperTagTape (f::as)) (upperTagTape gs) := by
        rw [upper_tag_tape_cons g gs]
        exact tag_skip_right _ _ _ (tag_field_clean g)
      rw [tag_seek_right_cases,upper_tag_compare_fields,hskip]
      constructor
      · rintro (h | ⟨hgs,h⟩)
        · exact ⟨g,List.mem_cons_self,h⟩
        · obtain ⟨z,hz,he⟩ := (ih hgs).mp h
          exact ⟨z,List.mem_cons_of_mem _ hz,he⟩
      · rintro ⟨z,hz,he⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl he
        · have hgs : gs ≠ [] := by
            intro h
            rw [h] at hz
            exact List.not_mem_nil hz
          exact Or.inr ⟨hgs,(ih hgs).mpr ⟨z,hz,he⟩⟩

private theorem tag_seek_left_fields (fs gs : List UpperTagField)
    (hf : fs ≠ []) (hg : gs ≠ []) :
    UpperTagRun .seekLeft (upperTagTape fs) (upperTagTape gs) ↔
      ∃ f ∈ fs, ∃ g ∈ gs, f.1 = g.1 ∧ f.2 ≠ g.2 := by
  induction fs with
  | nil => exact (hf rfl).elim
  | cons f fs ih =>
      have hskip : UpperTagRun .skipLeft (upperTagTape (f::fs)) (upperTagTape gs) ↔
          fs ≠ [] ∧ UpperTagRun .seekLeft (upperTagTape fs) (upperTagTape gs) := by
        rw [upper_tag_tape_cons f fs]
        exact tag_skip_left _ _ _ (tag_field_clean f)
      rw [tag_seek_left_cases,tag_seek_right_fields f fs gs hg,hskip]
      constructor
      · rintro (h | ⟨hfs,h⟩)
        · exact ⟨f,List.mem_cons_self,h⟩
        · obtain ⟨z,hz,he⟩ := (ih hfs).mp h
          exact ⟨z,List.mem_cons_of_mem _ hz,he⟩
      · rintro ⟨z,hz,he⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl he
        · have hfs : fs ≠ [] := by
            intro h
            rw [h] at hz
            exact List.not_mem_nil hz
          exact Or.inr ⟨hfs,(ih hfs).mpr ⟨z,hz,he⟩⟩

/-- D9: on a nonempty field list, independent nondeterministic
selection followed by comparison detects exactly a conflicting pair. -/
theorem upper_tag_run_fields (fs : List UpperTagField) (hne : fs ≠ []) :
    UpperTagRun .seekLeft (upperTagTape fs) (upperTagTape fs) ↔ upperTagConflict fs :=
  tag_seek_left_fields fs fs hne hne

/-- Theorem 4, upper direction. Malformed inputs are rejected by
intersection with the regular positive even-field grammar. Unlike
Theorem 2, the tagged language is not a full complement. -/
theorem yrLangTag_upper_holds (hI : c1IntersectionRegularStatement)
    (_hU : c1UnionStatement) : yrLangTag ∈ R yrSigmaFour 2 false := by
  let A := c1Machine upperTagControl
  let L := language false A
  have hL : L ∈ R yrSigmaFour 2 false := ⟨_,A,rfl⟩
  have hm : L ∩ upperTagShape ∈ R yrSigmaFour 2 false :=
    (hI yrSigmaFour inferInstance 2 (by decide) false L upperTagShape
      upper_tag_shape_regular).2 hL
  have he : L ∩ upperTagShape = yrLangTag := by
    ext w
    rw [upper_tag_language_iff]
    change (w ∈ language false (c1Machine upperTagControl) ∧ w ∈ upperTagShape) ↔ _
    rw [upper_tag_run_iff]
    constructor
    · rintro ⟨hr,fs,hpos,hmod,hw⟩
      rw [hw] at hr
      exact ⟨fs,hpos,hmod,hw,
        (upper_tag_run_fields fs (List.ne_nil_of_length_pos hpos)).mp hr⟩
    · rintro ⟨fs,hpos,hmod,hw,hc⟩
      refine ⟨?_,fs,hpos,hmod,hw⟩
      rw [hw]
      exact (upper_tag_run_fields fs (List.ne_nil_of_length_pos hpos)).mpr hc
  rw [he] at hm
  exact hm

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.upper_tag_compare_fields
#print axioms Agafonov.MultiheadLanguage.upper_tag_run_fields
#print axioms Agafonov.MultiheadLanguage.yrLangTag_upper_holds
