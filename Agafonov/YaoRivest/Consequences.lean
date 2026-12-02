import Agafonov.YaoRivest.Theorem1Languages
import Mathlib.Computability.DFA
import Mathlib.Data.List.OfFn
import Init.Data.List.SplitOn

/-!
# Consequences of the one-way multi-head hierarchy

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25(2) (1978),
337–340, Section 3: items C1, D7, Theorem 2, D8, Theorem 3,
D9, Theorem 4 and C2 of the paper-phase dossier.

The contracts use the existing R, RD, Sigma3, sep and langPal.
No transition semantics or acceptance convention is changed.
The closure contracts quantify over finite alphabets and positive
head counts, with either sensing flag. Positive recognition bounds
are nonsensing; negative bounds exclude even sensing deterministic
machines. The separation alphabets are fixed independently of k.

The cold audit's E13, E14, E17 and E19 are reflected below:
finite alphabet binders, bound tagged fields, fixed suitable
alphabets for strictness, and the full complement in Theorem 2.
Only word-grammar and class-inclusion sanity facts are proved here.
The numbered consequence statements themselves are Prop definitions.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

/-! ### C1: finite-alphabet closure contracts -/

/-- C1, deterministic complement, for the ordinary and sensing classes.
Cold audit, C1: "Complementation uses a deterministic finite-state
stutter cutoff before exchanging terminal outcomes; it is not
arbitrary-state flipping." No termination hypothesis on the given
recognizer is added: an active deadlock or an infinite run rejects
under the existing Accepts, so a future proof must totalize first.
E13: the alphabet is finite. Complements are in the full free monoid. -/
def c1ComplementStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (k : ℕ), 1 ≤ k →
    ∀ (sense : Bool) (L : Set (List α)),
      L ∈ RD α k sense → Lᶜ ∈ RD α k sense

/-- C1, intersection with a regular language for both deterministic
and nondeterministic machines, with either sensing flag.
Use Mathlib's genuine finite-DFA regularity predicate. The cold audit
requires the existing head's DFA state to be updated on consumed
letters and its scan completed after early acceptance. -/
def c1IntersectionRegularStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (k : ℕ), 1 ≤ k →
    ∀ (sense : Bool) (L K : Set (List α)),
      Language.IsRegular (show Language α from K) →
      (L ∈ RD α k sense → L ∩ K ∈ RD α k sense) ∧
      (L ∈ R α k sense → L ∩ K ∈ R α k sense)

/-- C1, finite nondeterministic union. The finite index set may be
empty. Cold audit: "Finite nondeterministic union chooses a branch
in the control." This does not assert nondeterministic complement
closure or unrestricted nondeterministic intersection. -/
def c1UnionStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (k : ℕ), 1 ≤ k →
    ∀ (sense : Bool) (m : ℕ) (L : Fin m → Set (List α)),
      (∀ i, L i ∈ R α k sense) →
        {w | ∃ i : Fin m, w ∈ L i} ∈ R α k sense

/-! ### D7 and Theorem 2: the full complement of a fixed palindrome language -/

/-- D4: F_b is the grammar of exactly 2b binary fields separated by
the existing sep. Splitting a word over Sigma3 at sep leaves only
binary letters in its fields. Empty fields and unequal field lengths
are allowed, as in langPal. The paper uses this for b ≥ 1. -/
def yrFields (b : ℕ) : Set (List Sigma3) :=
  {w | (w.splitOn sep).length = 2 * b}

/-- D4 sanity check: the existing L_b lies in its field grammar. -/
theorem yr_langPal_subset_fields (b : ℕ) :
    langPal b ⊆ yrFields b := by
  intro w hw
  exact hw.1

/-- D7: the least pair count strictly beyond the k-head threshold. -/
def yrThreshold (k : ℕ) : ℕ := k.choose 2 + 1

/-- D7 sanity check: the chosen pair count is always positive. -/
theorem yr_threshold_pos (k : ℕ) : 1 ≤ yrThreshold k :=
  Nat.succ_pos _

/-- D7: M_k is the full complement of L_{C(k,2)+1}, not only its
well-formed mismatch part. Cold audit E19: "The malformed-language
branch must be outside the intersection with" F_b. -/
def yrLangComplement (k : ℕ) : Set (List Sigma3) :=
  (langPal (yrThreshold k))ᶜ

/-- D7 sanity check, also the audit's malformed-input counterexample:
the empty word has one field, hence belongs to every M_k. -/
theorem yr_lang_complement_empty_mem (k : ℕ) :
    ([] : List Sigma3) ∈ yrLangComplement k := by
  change ([] : List Sigma3) ∉ langPal (yrThreshold k)
  intro h
  have hn := h.1
  change 1 = 2 * (k.choose 2 + 1) at hn
  omega

/-- Theorem 2, including k = 1. The audit confirms the statement,
but requires the regular malformed-input branch in addition to
the guessed mismatch branch. E19 prescribes their union, with
grammar validation on the latter branch only. For instance the
empty word belongs to M_k but has no matched pair to guess.
The lower bound is strengthened to sensing deterministic machines
using C1 and the sensing lower direction of the existing Theorem 1. -/
def yrTheorem2Statement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    yrLangComplement k ∈ R Sigma3 2 false ∧
    yrLangComplement k ∉ RD Sigma3 k true

/-! ### D8 and Theorem 3: one language for all deterministic head counts -/

/-- D8: M is the union, over positive b, of F_b minus L_b.
The same word must satisfy the positive even-field grammar and
fail the palindrome condition. Unlike M_k, M does not contain
malformed words. No uniform field length is required. -/
def yrLangMismatch : Set (List Sigma3) :=
  {w | ∃ b : ℕ, 1 ≤ b ∧ w ∈ yrFields b ∧ w ∉ langPal b}

/-- D8 sanity check: on any fixed positive field grammar the single
language M agrees with the complement of L_b. The field count fixes b
uniquely, a fact needed by the complement/intersection lower proof. -/
theorem yr_lang_mismatch_on_fields (b : ℕ) (hb : 1 ≤ b)
    (w : List Sigma3) (hw : w ∈ yrFields b) :
    w ∈ yrLangMismatch ↔ w ∉ langPal b := by
  constructor
  · rintro ⟨c, _, hc, hn⟩
    have he : c = b := by
      change (w.splitOn sep).length = 2 * b at hw
      change (w.splitOn sep).length = 2 * c at hc
      omega
    subst c
    exact hn
  · intro hn
    exact ⟨b, hb, hw, hn⟩

/-- D8 sanity check: zero separators are excluded, even for the
empty word. This distinguishes D8 from the full complement in D7. -/
theorem yr_lang_mismatch_empty_not_mem :
    ([] : List Sigma3) ∉ yrLangMismatch := by
  rintro ⟨b, _, hb, _⟩
  change 1 = 2 * b at hb
  omega

/-- D8 sanity check: a two-field word with different binary values
is in the single mismatch language. -/
theorem yr_lang_mismatch_example :
    ([0, sep, 1] : List Sigma3) ∈ yrLangMismatch := by
  refine ⟨1, by decide, ?_, ?_⟩
  · change (([0, sep, 1] : List Sigma3).splitOn sep).length = 2 * 1
    decide
  · change ¬ ((([0, sep, 1] : List Sigma3).splitOn sep).length = 2 * 1 ∧
      (([0, sep, 1] : List Sigma3).splitOn sep).reverse =
        ([0, sep, 1] : List Sigma3).splitOn sep)
    decide

/-- D8 sanity check using the existing equal-length mirrored slices
of Theorem 1: none is a mismatch word. -/
theorem yr_slice_not_mismatch (b n : ℕ) (hb : 1 ≤ b)
    (f : Fin b → Fin n → Bool) :
    Agafonov.YaoRivest.fieldsWord b n
      (Agafonov.YaoRivest.sliceTuple b n f) ∉ yrLangMismatch := by
  have hp := Agafonov.YaoRivest.sliceWord_mem_langPal b n hb f
  have hf := yr_langPal_subset_fields b hp
  exact fun hm => (yr_lang_mismatch_on_fields b hb _ hf).mp hm hp

/-- Theorem 3. Cold audit: "The regular check restricts to even
positive field counts." In particular 0*0*1 is not in M even though
a comparison of its first and last fields finds a mismatch.
The word count is not a finite-control integer register in a
recognizer. The lower bound excludes every positive deterministic
head count, also with sensing. No minimal-three-head claim is made. -/
def yrTheorem3Statement : Prop :=
  yrLangMismatch ∈ R Sigma3 3 false ∧
    ∀ k : ℕ, 1 ≤ k → yrLangMismatch ∉ RD Sigma3 k true

/-! ### D9: the uniquely parsed tagged language -/

/-- D9: the four-letter alphabet, with binary symbols 0 and 1,
field separator 2 (star), and tag/value separator 3 (cent sign).
It does not include the implicit endmarker of the automaton. -/
abbrev yrSigmaFour := Fin 4

/-- D9: the separator between fields. -/
def yrFieldSep : yrSigmaFour := 2

/-- D9: the fresh separator between the tag and value in one field. -/
def yrTagSep : yrSigmaFour := 3

/-- D9: embed the two-letter alphabet without identifying either
binary letter with a separator. -/
def yrBinaryLetter (a : Fin 2) : yrSigmaFour :=
  ⟨a.val, Nat.lt_trans a.isLt (by decide : 2 < 4)⟩

private theorem yr_binary_word_no_large (u : List (Fin 2))
    (s : yrSigmaFour) (hs : 2 ≤ s.val) : s ∉ u.map yrBinaryLetter := by
  intro hm
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
  have he : a.val = s.val := congrArg Fin.val ha
  have hb := a.isLt
  omega

private theorem yr_binary_letter_inj (a b : Fin 2)
    (h : yrBinaryLetter a = yrBinaryLetter b) : a = b :=
  Fin.ext (by have h' := congrArg Fin.val h; exact h')

/-- D9: t ¢ u. Both t and u are arbitrary finite binary words and
may be empty. Intercalating two binary lists inserts exactly one
tag/value separator. -/
def yrTaggedField (t u : List (Fin 2)) : List yrSigmaFour :=
  [yrTagSep].intercalate [t.map yrBinaryLetter, u.map yrBinaryLetter]

/-- D9 sanity check: splitting a tagged field at the fresh separator
recovers exactly the two binary words, even when one or both is empty. -/
theorem yr_tagged_field_parse (t u : List (Fin 2)) :
    (yrTaggedField t u).splitOn yrTagSep =
      [t.map yrBinaryLetter, u.map yrBinaryLetter] := by
  unfold yrTaggedField
  refine List.splitOn_intercalate yrTagSep ?_ (by simp)
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact yr_binary_word_no_large t yrTagSep (by decide)
  · have he := List.mem_singleton.mp hl
    subst l
    exact yr_binary_word_no_large u yrTagSep (by decide)

/-- D9 sanity check: two encodings of a single field are equal only
if both the tags and the values are equal. -/
theorem yr_tagged_field_unique (t u t' u' : List (Fin 2))
    (h : yrTaggedField t u = yrTaggedField t' u') :
    t = t' ∧ u = u' := by
  have he := congrArg (fun w : List yrSigmaFour => w.splitOn yrTagSep) h
  rw [yr_tagged_field_parse t u, yr_tagged_field_parse t' u'] at he
  have ht : t.map yrBinaryLetter = t'.map yrBinaryLetter := (List.cons.inj he).1
  have hu : u.map yrBinaryLetter = u'.map yrBinaryLetter :=
    (List.cons.inj (List.cons.inj he).2).1
  exact ⟨(List.map_inj_right yr_binary_letter_inj).mp ht,
    (List.map_inj_right yr_binary_letter_inj).mp hu⟩

private theorem yr_tagged_field_no_star (t u : List (Fin 2)) :
    yrFieldSep ∉ yrTaggedField t u := by
  rw [yrTaggedField, List.intercalate_cons_cons, List.intercalate_singleton]
  have h1 := yr_binary_word_no_large t yrFieldSep (by decide)
  have h2 := yr_binary_word_no_large u yrFieldSep (by decide)
  have hs : yrFieldSep ≠ yrTagSep := by decide
  simp [h1, h2, hs]

/-- D9: concatenate 2b tagged fields, in order, with star between
consecutive fields and no final star. Index i is zero-based.
There is no restriction to a canonical binary index tag. -/
def yrTaggedWord (b : ℕ) (t u : Fin (2 * b) → List (Fin 2)) :
    List yrSigmaFour :=
  [yrFieldSep].intercalate (List.ofFn (fun i => yrTaggedField (t i) (u i)))

/-- D9 sanity check: the outer field parser recovers the whole tuple
of encoded fields at every positive pair count. -/
theorem yr_tagged_word_parse (b : ℕ) (hb : 1 ≤ b)
    (t u : Fin (2 * b) → List (Fin 2)) :
    (yrTaggedWord b t u).splitOn yrFieldSep =
      List.ofFn (fun i => yrTaggedField (t i) (u i)) := by
  unfold yrTaggedWord
  apply List.splitOn_intercalate
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact yr_tagged_field_no_star (t i) (u i)
  · intro he
    have hz := List.ofFn_eq_nil_iff.mp he
    omega

/-- D9 sanity check: the encoded word has exactly 2b fields.
In particular the number of pairs is determined by the word. -/
theorem yr_tagged_word_field_count (b : ℕ) (hb : 1 ≤ b)
    (t u : Fin (2 * b) → List (Fin 2)) :
    ((yrTaggedWord b t u).splitOn yrFieldSep).length = 2 * b := by
  rw [yr_tagged_word_parse b hb t u, List.length_ofFn]

/-- D9 sanity check: at a fixed positive b, parsing is injective
in the tag and value tuples separately. Together with field count
this gives uniqueness of the grammar's parsing. -/
theorem yr_tagged_word_unique (b : ℕ) (hb : 1 ≤ b)
    (t u t' u' : Fin (2 * b) → List (Fin 2))
    (h : yrTaggedWord b t u = yrTaggedWord b t' u') :
    t = t' ∧ u = u' := by
  have he := congrArg (fun w : List yrSigmaFour => w.splitOn yrFieldSep) h
  rw [yr_tagged_word_parse b hb t u, yr_tagged_word_parse b hb t' u'] at he
  have hf := List.ofFn_injective he
  constructor
  · funext i
    exact (yr_tagged_field_unique (t i) (u i) (t' i) (u' i) (congrFun hf i)).1
  · funext i
    exact (yr_tagged_field_unique (t i) (u i) (t' i) (u' i) (congrFun hf i)).2

/-- D9: F_b^tag, the well-formed grammar with exactly 2b tagged
fields, each consisting of a binary tag and binary value separated
by one fresh separator. A zero pair count is excluded. -/
def yrTaggedShape (b : ℕ) : Set (List yrSigmaFour) :=
  {w | 1 ≤ b ∧ ∃ t u : Fin (2 * b) → List (Fin 2),
    w = yrTaggedWord b t u}

/-- D9 sanity check: every word in the tagged grammar has its
specified positive even field count. -/
theorem yr_tagged_shape_count (b : ℕ) (w : List yrSigmaFour)
    (hw : w ∈ yrTaggedShape b) :
    (w.splitOn yrFieldSep).length = 2 * b := by
  obtain ⟨hb, t, u, rfl⟩ := hw
  exact yr_tagged_word_field_count b hb t u

/-- D9, corrected by E14. Cold audit: "there exist b ≥ 1 and tuples"
of binary tags and values; the two compared indices must belong
to those same tuples. More precisely, L^tag consists of all
well-formed even positive field counts for which two fields have
equal tags but unequal values. Distinct indices follow from
unequal values. The lower-bound binary-index assignment is only
a subfamily; it is not imposed here. Both tags and values may be
empty or have unequal lengths across fields. -/
def yrLangTag : Set (List yrSigmaFour) :=
  {w | ∃ b : ℕ, 1 ≤ b ∧
    ∃ t u : Fin (2 * b) → List (Fin 2),
      w = yrTaggedWord b t u ∧
      ∃ i j : Fin (2 * b), t i = t j ∧ u i ≠ u j}

/-- D9 sanity check: the empty word has no positive even number of
tagged fields and is rejected. -/
theorem yr_lang_tag_empty_not_mem :
    ([] : List yrSigmaFour) ∉ yrLangTag := by
  rintro ⟨b, hb, t, u, hw, _⟩
  have hc := yr_tagged_word_field_count b hb t u
  rw [← hw] at hc
  change 1 = 2 * b at hc
  omega

/-- D9 sanity check: two fields with the same empty tag and with
different values (empty and the single bit zero) give a witness.
This also tests that canonical nonempty tags are not required. -/
theorem yr_lang_tag_nonempty :
    ∃ w : List yrSigmaFour, w ∈ yrLangTag := by
  let t : Fin (2 * 1) → List (Fin 2) := fun _ => []
  let u : Fin (2 * 1) → List (Fin 2) := fun i => if i = 0 then [] else [0]
  refine ⟨yrTaggedWord 1 t u, 1, by decide, t, u, rfl, 0, 1, rfl, ?_⟩
  change ([] : List (Fin 2)) ≠ [0]
  decide

/-- Theorem 4: a single two-head nondeterministic language excludes
every positive deterministic head count, even with sensing.
E14 binds the tagged pair count. E18 repairs the fixed-layout
proof: each decorated interval depends on its own payload only,
and its length is common across candidate tapes. The cold audit
notes that binary tags 1 and 10 have different lengths; a
complemented totalized deterministic machine and the fixed-layout
splice, rather than the equal-length formula literally applied
to decorated fields, are required for the lower proof.
Neither a fixed tag assignment nor a length restriction is added
to the language itself. -/
def yrTheorem4Statement : Prop :=
  yrLangTag ∈ R yrSigmaFour 2 false ∧
    ∀ k : ℕ, 1 ≤ k → yrLangTag ∉ RD yrSigmaFour k true

/-! ### C2: strictness on a fixed alphabet -/

/-- P1 sanity check for C2: a deterministic witness is also a
nondeterministic witness with the same alphabet, head count and
sensing flag. This is only inclusion, not the asserted strictness. -/
theorem yr_rd_subset_r (α : Type) (k : ℕ) (sense : Bool) :
    RD α k sense ⊆ R α k sense := by
  intro L hL
  obtain ⟨q, A, _, hA⟩ := hL
  exact ⟨q, A, hA⟩

/-- C2, corrected alphabet scope (E17). Cold audit: "The proper
inclusions must be over a fixed alphabet supporting the witnesses".
We choose Sigma3, the alphabet of D7/Theorem 2. The same-sensing
strict inclusion is stated for both flag values; the nonsensing
upper and sensing lower witness yields either case after padding
heads. No assertion for every finite alphabet is made: in particular
all nonsensing unary classes are regular, and the empty alphabet has
only two languages. The paper's strict-subset glyph is intentional. -/
def c2Statement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ sense : Bool,
    RD Sigma3 k sense ⊂ R Sigma3 k sense

end

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.yr_langPal_subset_fields
#print axioms Agafonov.MultiheadLanguage.yr_threshold_pos
#print axioms Agafonov.MultiheadLanguage.yr_lang_complement_empty_mem
#print axioms Agafonov.MultiheadLanguage.yr_lang_mismatch_on_fields
#print axioms Agafonov.MultiheadLanguage.yr_lang_mismatch_empty_not_mem
#print axioms Agafonov.MultiheadLanguage.yr_lang_mismatch_example
#print axioms Agafonov.MultiheadLanguage.yr_slice_not_mismatch
#print axioms Agafonov.MultiheadLanguage.yr_tagged_field_parse
#print axioms Agafonov.MultiheadLanguage.yr_tagged_field_unique
#print axioms Agafonov.MultiheadLanguage.yr_tagged_word_parse
#print axioms Agafonov.MultiheadLanguage.yr_tagged_word_field_count
#print axioms Agafonov.MultiheadLanguage.yr_tagged_word_unique
#print axioms Agafonov.MultiheadLanguage.yr_tagged_shape_count
#print axioms Agafonov.MultiheadLanguage.yr_lang_tag_empty_not_mem
#print axioms Agafonov.MultiheadLanguage.yr_lang_tag_nonempty
#print axioms Agafonov.MultiheadLanguage.yr_rd_subset_r
