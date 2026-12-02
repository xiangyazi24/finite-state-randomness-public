import Agafonov.YaoRivest.Consequences
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# The regular tagged-field grammar

Yao and Rivest, k+1 heads are better than k, JACM 25 (1978),
Theorem 4 (D9). A field has exactly one tag separator. There
are positively many pairs of fields; empty binary components
are permitted.
-/

namespace Agafonov.MultiheadLanguage

abbrev UpperTagField := List (Fin 2) × List (Fin 2)

/-- D9: reassemble a list of tagged fields. -/
def upperTagTape (fs : List UpperTagField) : List yrSigmaFour :=
  [yrFieldSep].intercalate (fs.map fun f => yrTaggedField f.1 f.2)

/-- D9: the suffix after the value of the current field. -/
def upperTagTail (fs : List UpperTagField) : List yrSigmaFour :=
  if fs = [] then [] else yrFieldSep :: upperTagTape fs

/-- D9: well-formed words have a positive even number of fields. -/
def upperTagShape : Set (List yrSigmaFour) :=
  {w | ∃ fs : List UpperTagField, 0 < fs.length ∧ fs.length % 2 = 0 ∧
    w = upperTagTape fs}

/-- D9: a conflicting pair in a single parsed list of fields. -/
def upperTagConflict (fs : List UpperTagField) : Prop :=
  ∃ f ∈ fs, ∃ g ∈ fs, f.1 = g.1 ∧ f.2 ≠ g.2

/-- D9: the tag/value separator is literally between the two binary words. -/
theorem upper_tag_field_word (t u : List (Fin 2)) :
    yrTaggedField t u = t.map yrBinaryLetter ++ yrTagSep :: u.map yrBinaryLetter := by
  simp only [yrTaggedField,List.intercalate_cons_cons,List.intercalate_singleton,
    List.append_assoc,List.singleton_append]

/-- D9: the field decomposition is valid also at the last field. -/
theorem upper_tag_tape_cons (f : UpperTagField) (fs : List UpperTagField) :
    upperTagTape (f::fs) = yrTaggedField f.1 f.2 ++ upperTagTail fs := by
  cases fs with
  | nil => simp [upperTagTape,upperTagTail]
  | cons g gs =>
      simp only [upperTagTape,upperTagTail,if_neg (List.cons_ne_nil g gs),
        List.map_cons,List.intercalate_cons_cons,List.append_assoc,List.singleton_append]

/-- D9: binary embeddings do not meet either separator. -/
theorem upper_tag_binary_val (a : Fin 2) : (yrBinaryLetter a).val < 2 := a.isLt

/-- D9: equality of two embedded binary letters is exact equality. -/
theorem upper_tag_binary_inj : Function.Injective yrBinaryLetter := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun z : yrSigmaFour => z.val) h

private theorem upper_tag_bit_sep (a : Fin 2) : yrBinaryLetter a ≠ yrFieldSep := by
  intro h
  have he := congrArg Fin.val h
  change a.val = 2 at he
  have ha := a.isLt
  omega

private theorem upper_tag_bit_cent (a : Fin 2) : yrBinaryLetter a ≠ yrTagSep := by
  intro h
  have he := congrArg Fin.val h
  change a.val = 3 at he
  have ha := a.isLt
  omega

/-- D9: an arbitrary binary letter has the unique binary preimage. -/
theorem upper_tag_bit_preimage (a : yrSigmaFour) (h : a.val < 2) :
    ∃ c : Fin 2, yrBinaryLetter c = a :=
  ⟨⟨a.val,h⟩,Fin.ext rfl⟩

/-- D9: a word's frozen tuple encoding agrees with the list encoding. -/
theorem upper_tag_tuple_tape (b : ℕ) (t u : Fin (2*b) → List (Fin 2)) :
    upperTagTape (List.ofFn (fun i => (t i,u i))) = yrTaggedWord b t u := by
  unfold upperTagTape yrTaggedWord
  rw [List.map_ofFn]
  rfl

/-- D9: the frozen language uses precisely a positive even list of
fields containing a conflicting pair. -/
theorem upper_tag_language_iff (w : List yrSigmaFour) :
    w ∈ yrLangTag ↔ ∃ fs : List UpperTagField, 0 < fs.length ∧ fs.length % 2 = 0 ∧
      w = upperTagTape fs ∧ upperTagConflict fs := by
  constructor
  · rintro ⟨b,hb,t,u,hw,i,j,ht,hu⟩
    let fs := List.ofFn (fun l : Fin (2*b) => (t l,u l))
    have hn : fs.length = 2*b := List.length_ofFn
    refine ⟨fs,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩
    · exact hw.trans (upper_tag_tuple_tape b t u).symm
    · exact (t i,u i)
    · exact List.mem_ofFn.mpr ⟨i,rfl⟩
    · exact (t j,u j)
    · exact List.mem_ofFn.mpr ⟨j,rfl⟩
    · exact ht
    · exact hu
  · rintro ⟨fs,hpos,heven,hw,f,hf,g,hg,ht,hu⟩
    let b := fs.length/2
    have hn : fs.length = 2*b := by
      change fs.length = 2*(fs.length/2)
      omega
    have hb : 1 ≤ b := by
      change 1 ≤ fs.length/2
      omega
    let v (i : Fin (2*b)) : UpperTagField := fs.get (Fin.cast hn.symm i)
    let t (i : Fin (2*b)) := (v i).1
    let u (i : Fin (2*b)) := (v i).2
    have hlist : List.ofFn v = fs := by
      apply List.ext_getElem
      · exact List.length_ofFn.trans hn.symm
      · intro n _hleft _hright
        rw [List.getElem_ofFn]
        rfl
    have htu : (fun i => (t i,u i)) = v := by
      funext i
      exact Prod.eta _
    have hword : w = yrTaggedWord b t u := by
      rw [← upper_tag_tuple_tape,htu,hlist]
      exact hw
    have hf' : f ∈ List.ofFn v := by rw [hlist]; exact hf
    have hg' : g ∈ List.ofFn v := by rw [hlist]; exact hg
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hf'
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hg'
    refine ⟨b,hb,t,u,hword,i,j,?_,?_⟩
    · change (v i).1 = (v j).1
      rw [hi,hj]
      exact ht
    · change (v i).2 ≠ (v j).2
      rw [hi,hj]
      exact hu

private def upperShapeStep : Option (Bool × Bool) → yrSigmaFour → Option (Bool × Bool)
  | none,_ => none
  | some (p,m),a =>
      if a.val < 2 then some (p,m)
      else if a = yrTagSep then if m then none else some (p,true)
      else if a = yrFieldSep then if m then some (!p,false) else none
      else none

private def upperShapeDFA : DFA yrSigmaFour (Option (Bool × Bool)) where
  start := some (false,false)
  step := upperShapeStep
  accept := {some (true,true)}

private theorem upper_shape_bit (p m : Bool) (a : yrSigmaFour) (ha : a.val < 2) :
    upperShapeDFA.step (some (p,m)) a = some (p,m) := by
  simp [upperShapeDFA,upperShapeStep,ha]

private theorem upper_shape_cent (p m : Bool) :
    upperShapeDFA.step (some (p,m)) yrTagSep = if m then none else some (p,true) := by
  have hn : ¬ yrTagSep.val < 2 := by decide
  simp [upperShapeDFA,upperShapeStep,hn]

private theorem upper_shape_star (p m : Bool) :
    upperShapeDFA.step (some (p,m)) yrFieldSep = if m then some (!p,false) else none := by
  have hn : ¬ yrFieldSep.val < 2 := by decide
  have he : yrFieldSep ≠ yrTagSep := by decide
  simp [upperShapeDFA,upperShapeStep,hn,he]

private theorem upper_shape_sink (u : List yrSigmaFour) :
    upperShapeDFA.evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons a u ih =>
      rw [DFA.evalFrom_cons]
      exact ih

private theorem upper_shape_nonbit (a : yrSigmaFour) (ha : ¬ a.val < 2)
    (hs : a ≠ yrFieldSep) : a = yrTagSep := by
  have hlt := a.isLt
  have hv : a.val ≠ 2 := fun he => hs (Fin.ext he)
  apply Fin.ext
  change a.val = 3
  omega

private theorem upper_bit_cons (a : Fin 2) (w : List yrSigmaFour) :
    (∃ u : List (Fin 2), yrBinaryLetter a :: w = u.map yrBinaryLetter) ↔
      ∃ u : List (Fin 2), w = u.map yrBinaryLetter := by
  constructor
  · rintro ⟨u,hu⟩
    cases u with
    | nil => cases hu
    | cons c u => exact ⟨u,(List.cons.inj hu).2⟩
  · rintro ⟨u,rfl⟩
    exact ⟨a::u,rfl⟩

private theorem upper_cent_not_binary (w : List yrSigmaFour) :
    ¬ ∃ u : List (Fin 2), yrTagSep :: w = u.map yrBinaryLetter := by
  rintro ⟨u,hu⟩
  cases u with
  | nil => cases hu
  | cons c u => exact upper_tag_bit_cent c (List.cons.inj hu).1.symm

private theorem upper_bit_field (a : Fin 2) (w : List yrSigmaFour) :
    (∃ t u, yrBinaryLetter a :: w = yrTaggedField t u) ↔
      ∃ t u, w = yrTaggedField t u := by
  constructor
  · rintro ⟨t,u,he⟩
    rw [upper_tag_field_word] at he
    cases t with
    | nil => exact (upper_tag_bit_cent a (List.cons.inj he).1).elim
    | cons c t =>
        exact ⟨t,u,(List.cons.inj he).2.trans (upper_tag_field_word t u).symm⟩
  · rintro ⟨t,u,rfl⟩
    refine ⟨a::t,u,?_⟩
    simp only [upper_tag_field_word,List.map_cons,List.cons_append]

private theorem upper_cent_field (w : List yrSigmaFour) :
    (∃ t u, yrTagSep :: w = yrTaggedField t u) ↔
      ∃ u : List (Fin 2), w = u.map yrBinaryLetter := by
  constructor
  · rintro ⟨t,u,he⟩
    rw [upper_tag_field_word] at he
    cases t with
    | nil => exact ⟨u,(List.cons.inj he).2⟩
    | cons c t => exact (upper_tag_bit_cent c (List.cons.inj he).1.symm).elim
  · rintro ⟨u,rfl⟩
    exact ⟨[],u,(upper_tag_field_word [] u).symm⟩

private theorem upper_shape_value (p : Bool) (w : List yrSigmaFour)
    (hs : yrFieldSep ∉ w) :
    upperShapeDFA.evalFrom (some (p,true)) w = some (p,true) ↔
      ∃ u : List (Fin 2), w = u.map yrBinaryLetter := by
  induction w with
  | nil =>
      exact ⟨fun _ => ⟨[],rfl⟩,fun _ => rfl⟩
  | cons a w ih =>
      have hs' : yrFieldSep ∉ w := fun h => hs (List.mem_cons_of_mem _ h)
      rw [DFA.evalFrom_cons]
      by_cases ha : a.val < 2
      · rw [upper_shape_bit p true a ha,ih hs']
        obtain ⟨c,rfl⟩ := upper_tag_bit_preimage a ha
        exact (upper_bit_cons c w).symm
      · have he := upper_shape_nonbit a ha (fun h => hs (by rw [← h]; exact List.mem_cons_self))
        subst a
        rw [upper_shape_cent]
        change upperShapeDFA.evalFrom none w = some (p,true) ↔ _
        rw [upper_shape_sink]
        constructor
        · intro h
          cases h
        · intro h
          exact (upper_cent_not_binary w h).elim

private theorem upper_shape_field (p : Bool) (w : List yrSigmaFour)
    (hs : yrFieldSep ∉ w) :
    upperShapeDFA.evalFrom (some (p,false)) w = some (p,true) ↔
      ∃ t u, w = yrTaggedField t u := by
  induction w with
  | nil =>
      constructor
      · intro h
        cases h
      · rintro ⟨t,u,he⟩
        rw [upper_tag_field_word] at he
        have hh := congrArg List.length he
        simp only [List.length_nil,List.length_append,List.length_cons,List.length_map] at hh
        omega
  | cons a w ih =>
      have hs' : yrFieldSep ∉ w := fun h => hs (List.mem_cons_of_mem _ h)
      rw [DFA.evalFrom_cons]
      by_cases ha : a.val < 2
      · rw [upper_shape_bit p false a ha,ih hs']
        obtain ⟨c,rfl⟩ := upper_tag_bit_preimage a ha
        exact (upper_bit_field c w).symm
      · have he := upper_shape_nonbit a ha (fun h => hs (by rw [← h]; exact List.mem_cons_self))
        subst a
        rw [upper_shape_cent]
        change upperShapeDFA.evalFrom (some (p,true)) w = some (p,true) ↔ _
        rw [upper_shape_value p w hs']
        exact (upper_cent_field w).symm

private theorem upper_shape_parity (p m : Bool) (w : List yrSigmaFour)
    (hs : yrFieldSep ∉ w) (z : Bool × Bool)
    (he : upperShapeDFA.evalFrom (some (p,m)) w = some z) : z.1 = p := by
  induction w generalizing m with
  | nil => exact congrArg Prod.fst (Option.some.inj he).symm
  | cons a w ih =>
      have hs' : yrFieldSep ∉ w := fun h => hs (List.mem_cons_of_mem _ h)
      rw [DFA.evalFrom_cons] at he
      by_cases ha : a.val < 2
      · rw [upper_shape_bit p m a ha] at he
        exact ih m hs' he
      · have hc := upper_shape_nonbit a ha (fun h => hs (by rw [← h]; exact List.mem_cons_self))
        subst a
        rw [upper_shape_cent] at he
        cases m
        · exact ih true hs' he
        · change upperShapeDFA.evalFrom none w = some z at he
          rw [upper_shape_sink] at he
          cases he

private def upperTagParity (n : ℕ) (p : Bool) : Bool :=
  if n % 2 = 0 then !p else p

private theorem upper_parity_succ (n : ℕ) (p : Bool) :
    upperTagParity (n+1) p = upperTagParity n (!p) := by
  by_cases hn : n%2 = 0
  · have h : (n+1)%2 ≠ 0 := by omega
    cases p <;> simp [upperTagParity,hn,h]
  · have h : (n+1)%2 = 0 := by omega
    cases p <;> simp [upperTagParity,hn,h]

private theorem upper_shape_fields (fs : List (List yrSigmaFour))
    (hne : fs ≠ []) (hs : ∀ f ∈ fs, yrFieldSep ∉ f)
    (p r : Bool) :
    upperShapeDFA.evalFrom (some (p,false)) ([yrFieldSep].intercalate fs) =
      some (r,true) ↔
      (∀ f ∈ fs, ∃ t u, f = yrTaggedField t u) ∧ r = upperTagParity fs.length p := by
  induction fs generalizing p r with
  | nil => exact (hne rfl).elim
  | cons f fs ih =>
      have hf := hs f (List.mem_cons_self)
      have hfs : ∀ g ∈ fs, yrFieldSep ∉ g := fun g hg => hs g (List.mem_cons_of_mem _ hg)
      cases fs with
      | nil =>
          rw [List.intercalate_singleton]
          constructor
          · intro he
            have hp : r = p := upper_shape_parity p false f hf (r,true) he
            subst r
            refine ⟨?_,by rfl⟩
            intro g hg
            have hg' := List.mem_singleton.mp hg
            subst g
            exact (upper_shape_field p f hf).mp he
          · rintro ⟨h,hp⟩
            have hp' : r = p := hp
            rw [hp']
            exact (upper_shape_field p f hf).mpr (h f (List.mem_cons_self))
      | cons g gs =>
          have hne' : g::gs ≠ [] := List.cons_ne_nil _ _
          rw [List.intercalate_cons_of_ne_nil hne',DFA.evalFrom_of_append,
            DFA.evalFrom_of_append]
          constructor
          · intro he
            cases hz : upperShapeDFA.evalFrom (some (p,false)) f with
            | none =>
                rw [hz,upper_shape_sink,upper_shape_sink] at he
                cases he
            | some z =>
                have hp := upper_shape_parity p false f hf z hz
                rcases z with ⟨p',m⟩
                change p' = p at hp
                subst p'
                cases m
                · rw [hz,DFA.evalFrom_singleton,upper_shape_star] at he
                  change upperShapeDFA.evalFrom none _ = _ at he
                  rw [upper_shape_sink] at he
                  cases he
                · rw [hz,DFA.evalFrom_singleton,upper_shape_star] at he
                  have ht := (ih hne' hfs (!p) r).mp he
                  refine ⟨?_,?_⟩
                  · intro z hz'
                    rcases List.mem_cons.mp hz' with hzf | hz'
                    · subst z
                      exact (upper_shape_field p f hf).mp hz
                    · exact ht.1 z hz'
                  · rw [List.length_cons,upper_parity_succ]
                    exact ht.2
          · rintro ⟨h,hr⟩
            have hhead := (upper_shape_field p f hf).mpr (h f (List.mem_cons_self))
            rw [hhead,DFA.evalFrom_singleton,upper_shape_star]
            apply (ih hne' hfs (!p) r).mpr
            refine ⟨fun z hz => h z (List.mem_cons_of_mem _ hz),?_⟩
            rw [List.length_cons,upper_parity_succ] at hr
            exact hr

private theorem upper_tag_no_star (f : UpperTagField) :
    yrFieldSep ∉ yrTaggedField f.1 f.2 := by
  rw [upper_tag_field_word]
  intro h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    exact upper_tag_bit_sep a ha
  · rcases List.mem_cons.mp h with h | h
    · exact (by decide : yrFieldSep ≠ yrTagSep) h
    · obtain ⟨a,_,ha⟩ := List.mem_map.mp h
      exact upper_tag_bit_sep a ha

private theorem upper_split_clean (w : List yrSigmaFour) :
    ∀ f ∈ w.splitOn yrFieldSep, yrFieldSep ∉ f := by
  induction w with
  | nil => simp
  | cons a w ih =>
      rw [List.splitOn_cons_eq_if_modifyHead]
      by_cases ha : a = yrFieldSep
      · subst a
        have hself : (yrFieldSep == yrFieldSep) = true := by decide
        rw [if_pos hself]
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp
        · exact ih f hf
      · simp only [beq_iff_eq,if_neg ha]
        obtain ⟨v,vs,hv⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil yrFieldSep w)
        rw [hv] at ih ⊢
        intro f hf
        change f ∈ (a::v)::vs at hf
        rcases List.mem_cons.mp hf with rfl | hf
        · intro h
          rcases List.mem_cons.mp h with h | h
          · exact ha h.symm
          · exact ih v (List.mem_cons_self) h
        · exact ih f (List.mem_cons_of_mem _ hf)

private theorem upper_fields_choose (fs : List (List yrSigmaFour))
    (h : ∀ f ∈ fs, ∃ t u, f = yrTaggedField t u) :
    ∃ gs : List UpperTagField, fs = gs.map (fun f => yrTaggedField f.1 f.2) := by
  induction fs with
  | nil => exact ⟨[],rfl⟩
  | cons f fs ih =>
      obtain ⟨t,u,he⟩ := h f (List.mem_cons_self)
      obtain ⟨gs,hgs⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
      exact ⟨(t,u)::gs,by rw [List.map_cons,← hgs,← he]⟩

/-- Theorem 4, D9: the positive even tagged-field grammar is regular.
The first flag counts separators modulo two and the second records
whether the unique tag separator in the current field has been read. -/
theorem upper_tag_shape_regular :
    Language.IsRegular (show Language yrSigmaFour from upperTagShape) := by
  refine ⟨Option (Bool × Bool),inferInstance,upperShapeDFA,?_⟩
  ext w
  change upperShapeDFA.evalFrom (some (false,false)) w = some (true,true) ↔
    ∃ fs : List UpperTagField, 0 < fs.length ∧ fs.length % 2 = 0 ∧ w = upperTagTape fs
  constructor
  · intro he
    let fs := w.splitOn yrFieldSep
    have hne : fs ≠ [] := List.splitOn_ne_nil yrFieldSep w
    have hw : [yrFieldSep].intercalate fs = w := List.intercalate_splitOn yrFieldSep
    rw [← hw] at he
    obtain ⟨hfields,hpar⟩ := (upper_shape_fields fs hne (upper_split_clean w) false true).mp he
    have hmod : fs.length % 2 = 0 := by
      by_contra hn
      simp [upperTagParity,hn] at hpar
    obtain ⟨gs,hgs⟩ := upper_fields_choose fs hfields
    have hlen : fs.length = gs.length := by
      rw [hgs,List.length_map]
    have hp : 0 < fs.length := List.length_pos_iff.mpr hne
    refine ⟨gs,by omega,by omega,?_⟩
    exact hw.symm.trans (congrArg (List.intercalate [yrFieldSep]) hgs)
  · rintro ⟨gs,hpos,hmod,rfl⟩
    let fs := gs.map (fun f => yrTaggedField f.1 f.2)
    have hlen : fs.length = gs.length :=
      List.length_map (fun f : UpperTagField => yrTaggedField f.1 f.2)
    have hne : fs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hclean (f : List yrSigmaFour) (hf : f ∈ fs) : yrFieldSep ∉ f := by
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
      exact upper_tag_no_star g
    change upperShapeDFA.evalFrom (some (false,false)) ([yrFieldSep].intercalate fs) = _
    apply (upper_shape_fields fs hne hclean false true).mpr
    constructor
    · intro f hf
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
      exact ⟨g.1,g.2,rfl⟩
    · simp [upperTagParity,hlen,hmod]

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.upper_tag_field_word
#print axioms Agafonov.MultiheadLanguage.upper_tag_tape_cons
#print axioms Agafonov.MultiheadLanguage.upper_tag_binary_val
#print axioms Agafonov.MultiheadLanguage.upper_tag_binary_inj
#print axioms Agafonov.MultiheadLanguage.upper_tag_bit_preimage
#print axioms Agafonov.MultiheadLanguage.upper_tag_tuple_tape
#print axioms Agafonov.MultiheadLanguage.upper_tag_language_iff
#print axioms Agafonov.MultiheadLanguage.upper_tag_shape_regular
