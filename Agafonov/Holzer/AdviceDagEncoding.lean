module
public import Agafonov.Holzer.ComplexityStatement
public import Agafonov.Holzer.UniformStatement
public import Agafonov.Holzer.HeadProgram
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Ring
@[expose] public section
/-!
# Unary-addressed DAG advice
Holzer (2002), Theorem 24. The advice is a self-delimiting sequence
of fixed-width tokens; the input suffix is not encoded. A query stores
the positive distance of the original bit from the right endmarker.
-/
namespace Agafonov.Holzer
/-- The finite instruction alphabet, including field and table delimiters
(Holzer, Theorem 24). -/
inductive AdviceDagToken where
  | u | f | record | query | split | relay | accept | reject | endMark
  deriving DecidableEq

/-- The finite set of all constructors of AdviceDagToken. -/
instance : Fintype AdviceDagToken where
  elems := {.u,.f,.record,.query,.split,.relay,.accept,.reject,.endMark}
  complete := by
    intro x
    cases x <;> simp
def adviceDagTokenWidth : ℕ := 4
/-- Nine distinct four-bit blocks; the other blocks are invalid. -/
def adviceDagTokenCode : AdviceDagToken → List Bool
  | .u       => [false,false,false,false]
  | .f       => [false,false,false,true]
  | .record  => [false,false,true,false]
  | .query   => [false,false,true,true]
  | .split   => [false,true,false,false]
  | .relay   => [false,true,false,true]
  | .accept  => [false,true,true,false]
  | .reject  => [false,true,true,true]
  | .endMark => [true,false,false,false]
theorem adviceDagTokenCode_length (t : AdviceDagToken) :
    (adviceDagTokenCode t).length = adviceDagTokenWidth := by
  cases t <;> rfl
theorem adviceDagTokenCode_injective : Function.Injective adviceDagTokenCode := by
  intro a b
  cases a <;> cases b <;> decide
/-- A complete token is uniquely determined even with arbitrary suffixes. -/
theorem adviceDagTokenCode_prefix {a b : AdviceDagToken} {xs ys : List Bool}
    (h : adviceDagTokenCode a ++ xs = adviceDagTokenCode b ++ ys) :
    a = b ∧ xs = ys := by
  have hh := List.append_inj h (by rw [adviceDagTokenCode_length,adviceDagTokenCode_length])
  exact ⟨adviceDagTokenCode_injective hh.1,hh.2⟩
/-- The finite block decoder rejects unused or incomplete codes. -/
def adviceDagDecodeToken : List Bool → Option AdviceDagToken
  | [false,false,false,false] => some .u
  | [false,false,false,true] => some .f
  | [false,false,true,false] => some .record
  | [false,false,true,true] => some .query
  | [false,true,false,false] => some .split
  | [false,true,false,true] => some .relay
  | [false,true,true,false] => some .accept
  | [false,true,true,true] => some .reject
  | [true,false,false,false] => some .endMark
  | _ => none
theorem adviceDagDecodeToken_code (t : AdviceDagToken) :
    adviceDagDecodeToken (adviceDagTokenCode t) = some t := by cases t <;> rfl
def adviceDagEncode (ts : List AdviceDagToken) : List Bool :=
  ts.flatMap adviceDagTokenCode
theorem adviceDagEncode_cons (t : AdviceDagToken) (ts : List AdviceDagToken) :
    adviceDagEncode (t::ts) = adviceDagTokenCode t ++ adviceDagEncode ts := rfl
theorem adviceDagEncode_append (ts us : List AdviceDagToken) :
    adviceDagEncode (ts++us) = adviceDagEncode ts ++ adviceDagEncode us := by
  exact List.flatMap_append
theorem adviceDagEncode_length (ts : List AdviceDagToken) :
    (adviceDagEncode ts).length = adviceDagTokenWidth * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [adviceDagEncode_cons,List.length_append,adviceDagTokenCode_length,ih,List.length_cons]; ring
/-- A unary field consists of its tallies followed by F. -/
def adviceDagField (k : ℕ) : List AdviceDagToken :=
  List.replicate k .u ++ [.f]
theorem adviceDagField_length (k : ℕ) :
    (adviceDagField k).length = k+1 := by
  simp [adviceDagField]
theorem adviceDagField_succ (k : ℕ) :
    adviceDagField (k+1) = .u :: adviceDagField k := by
  simp only [adviceDagField,List.replicate_succ,List.cons_append]
/-- No unary field is a proper prefix of another unary field. -/
theorem adviceDagField_prefix {a b : ℕ} {xs ys : List AdviceDagToken}
    (h : adviceDagField a ++ xs = adviceDagField b ++ ys) :
    a=b ∧ xs=ys := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      change AdviceDagToken.f :: xs = .f :: ys at h
      exact ⟨rfl,(List.cons.inj h).2⟩
    | succ b =>
      rw [adviceDagField_succ] at h
      change AdviceDagToken.f :: xs = .u :: (adviceDagField b ++ ys) at h
      cases (List.cons.inj h).1
  | succ a ih =>
    rw [adviceDagField_succ] at h
    cases b with
    | zero =>
      change AdviceDagToken.u :: (adviceDagField a ++ xs) = .f :: ys at h
      cases (List.cons.inj h).1
    | succ b =>
      rw [adviceDagField_succ] at h
      change AdviceDagToken.u :: (adviceDagField a ++ xs) =
        .u :: (adviceDagField b ++ ys) at h
      have hrec : a=b ∧ xs=ys := by apply ih; exact (List.cons.inj h).2
      obtain ⟨he,hr⟩ := hrec
      exact ⟨congrArg Nat.succ he,hr⟩
/-- The fields of a record contain only ordinary natural numbers. -/
inductive AdviceDagBody where
  | query (distance ifZero one : ℕ)
  | split (left right : ℕ)
  | relay (target : ℕ)
  | accept
  | reject
  deriving DecidableEq
def adviceDagBodyTag : AdviceDagBody → AdviceDagToken
  | .query _ _ _ => .query
  | .split _ _ => .split
  | .relay _ => .relay
  | .accept => .accept
  | .reject => .reject
def adviceDagBodyFields : AdviceDagBody → List ℕ
  | .query d l r => [d,l,r]
  | .split l r => [l,r]
  | .relay a => [a]
  | .accept => []
  | .reject => []
def adviceDagFields (xs : List ℕ) : List AdviceDagToken :=
  xs.flatMap adviceDagField
def adviceDagBodyTokens (body : AdviceDagBody) : List AdviceDagToken :=
  adviceDagBodyTag body :: adviceDagFields (adviceDagBodyFields body)
def adviceDagNodeBody {n b : ℕ} : HolzerDagNode n b → AdviceDagBody
  | .query i l r => .query (n-i.val) l.val r.val
  | .split l r => .split l.val r.val
  | .relay a => .relay a.val
  | .accept => .accept
  | .reject => .reject
structure AdviceDagRecord where
  key : ℕ
  body : AdviceDagBody
  deriving DecidableEq
def adviceDagRecordTokens (r : AdviceDagRecord) : List AdviceDagToken :=
  .record :: (adviceDagField r.key ++ adviceDagBodyTokens r.body)
def adviceDagRecordAt {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    AdviceDagRecord := ⟨v.val,adviceDagNodeBody (B.nodes v)⟩
def adviceDagRecords {n : ℕ} (B : HolzerDagProgram n) : List AdviceDagRecord :=
  List.ofFn (adviceDagRecordAt B)
def adviceDagPrefixTokens {n : ℕ} (B : HolzerDagProgram n) : List AdviceDagToken :=
  adviceDagField B.start.val ++ (adviceDagRecords B).flatMap adviceDagRecordTokens
def adviceDagTokens {n : ℕ} (B : HolzerDagProgram n) : List AdviceDagToken :=
  adviceDagPrefixTokens B ++ [.endMark]
/-- The original input is appended without any modification (Theorem 24). -/
def adviceDagCode {n : ℕ} (B : HolzerDagProgram n) : List Bool :=
  adviceDagEncode (adviceDagTokens B)
private theorem adviceDagFields_prefix {as bs : List ℕ} {xs ys : List AdviceDagToken}
    (hlen : as.length = bs.length)
    (h : adviceDagFields as ++ xs = adviceDagFields bs ++ ys) :
    as=bs ∧ xs=ys := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨rfl,h⟩
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      change (adviceDagField a ++ adviceDagFields as) ++ xs =
        (adviceDagField b ++ adviceDagFields bs) ++ ys at h
      simp only [List.append_assoc] at h
      obtain ⟨he,hr⟩ := adviceDagField_prefix h
      have hl : as.length=bs.length := by simpa using hlen
      have hrec : as=bs ∧ xs=ys := by apply ih <;> assumption
      obtain ⟨ht,hs⟩ := hrec
      subst b
      subst bs
      exact ⟨rfl,hs⟩
private theorem adviceDagBody_arity (a b : AdviceDagBody)
    (h : adviceDagBodyTag a = adviceDagBodyTag b) :
    (adviceDagBodyFields a).length = (adviceDagBodyFields b).length := by
  cases a <;> cases b <;> (first | rfl | cases h)
private theorem adviceDagBody_ext (a b : AdviceDagBody)
    (htag : adviceDagBodyTag a = adviceDagBodyTag b)
    (hfields : adviceDagBodyFields a = adviceDagBodyFields b) : a=b := by
  cases a <;> cases b <;> simp_all [adviceDagBodyTag,adviceDagBodyFields]
/-- The tag determines the number of fields, so both tag and numeric
fields are recovered uniquely, independently of the remainder. -/
theorem adviceDagBody_prefix {a b : AdviceDagBody} {xs ys : List AdviceDagToken}
    (h : adviceDagBodyTokens a ++ xs = adviceDagBodyTokens b ++ ys) :
    a=b ∧ xs=ys := by
  change adviceDagBodyTag a :: (adviceDagFields (adviceDagBodyFields a) ++ xs) =
    adviceDagBodyTag b :: (adviceDagFields (adviceDagBodyFields b) ++ ys) at h
  obtain ⟨ht,hr⟩ := List.cons.inj h
  obtain ⟨hf,hs⟩ := adviceDagFields_prefix (adviceDagBody_arity a b ht) hr
  exact ⟨adviceDagBody_ext a b ht hf,hs⟩
theorem adviceDagRecord_prefix {a b : AdviceDagRecord} {xs ys : List AdviceDagToken}
    (h : adviceDagRecordTokens a ++ xs = adviceDagRecordTokens b ++ ys) :
    a=b ∧ xs=ys := by
  cases a with
  | mk ka ba =>
    cases b with
    | mk kb bb =>
      change AdviceDagToken.record :: ((adviceDagField ka ++ adviceDagBodyTokens ba) ++ xs) =
        .record :: ((adviceDagField kb ++ adviceDagBodyTokens bb) ++ ys) at h
      have hh := (List.cons.inj h).2
      simp only [List.append_assoc] at hh
      obtain ⟨hk,hr⟩ := adviceDagField_prefix hh
      obtain ⟨hb,hs⟩ := adviceDagBody_prefix hr
      subst kb
      subst bb
      exact ⟨rfl,hs⟩
private theorem adviceDagRecords_prefix {as bs : List AdviceDagRecord}
    {xs ys : List AdviceDagToken}
    (h : as.flatMap adviceDagRecordTokens ++ .endMark::xs =
      bs.flatMap adviceDagRecordTokens ++ .endMark::ys) :
    as=bs ∧ xs=ys := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil =>
      change AdviceDagToken.endMark::xs = .endMark::ys at h
      exact ⟨rfl,(List.cons.inj h).2⟩
    | cons b bs =>
      change AdviceDagToken.endMark::xs =
        .record :: ((adviceDagField b.key ++ adviceDagBodyTokens b.body) ++
          bs.flatMap adviceDagRecordTokens ++ .endMark::ys) at h
      cases (List.cons.inj h).1
  | cons a as ih =>
    cases bs with
    | nil =>
      change AdviceDagToken.record :: ((adviceDagField a.key ++ adviceDagBodyTokens a.body) ++
        as.flatMap adviceDagRecordTokens ++ .endMark::xs) = .endMark::ys at h
      cases (List.cons.inj h).1
    | cons b bs =>
      simp only [List.flatMap_cons,List.append_assoc] at h
      obtain ⟨he,hr⟩ := adviceDagRecord_prefix h
      have hrec : as=bs ∧ xs=ys := by apply ih; exact hr
      obtain ⟨ht,hs⟩ := hrec
      subst b
      subst bs
      exact ⟨rfl,hs⟩
/-- Relational token decoder: read a start field, the record sequence,
and exactly one terminating End, leaving the remaining tokens untouched. -/
def AdviceDagTokenParse (ts : List AdviceDagToken) (start : ℕ)
    (records : List AdviceDagRecord) (rest : List AdviceDagToken) : Prop :=
  ts = adviceDagField start ++ (records.flatMap adviceDagRecordTokens ++ .endMark::rest)
theorem adviceDagTokenParse_unique {ts : List AdviceDagToken}
    {s t : ℕ} {rs ss : List AdviceDagRecord} {xs ys : List AdviceDagToken}
    (h : AdviceDagTokenParse ts s rs xs) (h' : AdviceDagTokenParse ts t ss ys) :
    s=t ∧ rs=ss ∧ xs=ys := by
  have hh : adviceDagField s ++ (rs.flatMap adviceDagRecordTokens ++ .endMark::xs) =
      adviceDagField t ++ (ss.flatMap adviceDagRecordTokens ++ .endMark::ys) :=
    h.symm.trans h'
  obtain ⟨he,hr⟩ := adviceDagField_prefix hh
  exact ⟨he,adviceDagRecords_prefix hr⟩
theorem adviceDagTokenParse_code {n : ℕ} (B : HolzerDagProgram n)
    (rest : List AdviceDagToken) :
    AdviceDagTokenParse (adviceDagTokens B ++ rest)
      B.start.val (adviceDagRecords B) rest := by
  unfold AdviceDagTokenParse adviceDagTokens adviceDagPrefixTokens
  simp only [List.append_assoc]; rfl
private theorem adviceDagField_noEnd (k : ℕ) : AdviceDagToken.endMark ∉ adviceDagField k := by
  simp [adviceDagField]
private theorem adviceDagFields_noEnd (ks : List ℕ) :
    AdviceDagToken.endMark ∉ adviceDagFields ks := by
  intro h
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  exact adviceDagField_noEnd k hk
private theorem adviceDagBody_noEnd (b : AdviceDagBody) :
    AdviceDagToken.endMark ∉ adviceDagBodyTokens b := by
  intro h
  rcases List.mem_cons.mp h with hh | hh
  · cases b <;> cases hh
  · exact adviceDagFields_noEnd _ hh
private theorem adviceDagRecord_noEnd (r : AdviceDagRecord) :
    AdviceDagToken.endMark ∉ adviceDagRecordTokens r := by
  intro h
  rcases List.mem_cons.mp h with hh | hh
  · cases hh
  · rcases List.mem_append.mp hh with hf | hb
    · exact adviceDagField_noEnd _ hf
    · exact adviceDagBody_noEnd _ hb
private theorem adviceDagGrammar_noEnd (s : ℕ) (rs : List AdviceDagRecord) :
    AdviceDagToken.endMark ∉ adviceDagField s ++ rs.flatMap adviceDagRecordTokens := by
  intro h
  rcases List.mem_append.mp h with hf | hr
  · exact adviceDagField_noEnd _ hf
  · obtain ⟨r,_,hm⟩ := List.mem_flatMap.mp hr
    exact adviceDagRecord_noEnd r hm
/-- Aligned first-End decoding: every preceding block is a valid token
other than End, and the remaining bits are not decoded. -/
def AdviceDagAlignedEnd (z : List Bool) (pre : List AdviceDagToken) (w : List Bool) : Prop :=
  AdviceDagToken.endMark ∉ pre ∧
    z = adviceDagEncode pre ++ (adviceDagTokenCode .endMark ++ w)
private theorem adviceDag_aligned_prefix {as bs : List AdviceDagToken}
    {xs ys : List Bool} (ha : AdviceDagToken.endMark ∉ as)
    (hb : AdviceDagToken.endMark ∉ bs)
    (h : adviceDagEncode as ++ (adviceDagTokenCode .endMark ++ xs) =
      adviceDagEncode bs ++ (adviceDagTokenCode .endMark ++ ys)) :
    as=bs ∧ xs=ys := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil =>
      change adviceDagTokenCode .endMark ++ xs = adviceDagTokenCode .endMark ++ ys at h
      exact ⟨rfl,(adviceDagTokenCode_prefix h).2⟩
    | cons b bs =>
      rw [adviceDagEncode_cons,List.append_assoc] at h
      change adviceDagTokenCode .endMark ++ xs =
        adviceDagTokenCode b ++ (adviceDagEncode bs ++ (adviceDagTokenCode .endMark ++ ys)) at h
      have he := (adviceDagTokenCode_prefix h).1
      subst b
      exact (hb List.mem_cons_self).elim
  | cons a as ih =>
    rw [adviceDagEncode_cons,List.append_assoc] at h
    cases bs with
    | nil =>
      change adviceDagTokenCode a ++ (adviceDagEncode as ++ (adviceDagTokenCode .endMark ++ xs)) =
        adviceDagTokenCode .endMark ++ ys at h
      have he := (adviceDagTokenCode_prefix h).1
      subst a
      exact (ha List.mem_cons_self).elim
    | cons b bs =>
      rw [adviceDagEncode_cons,List.append_assoc] at h
      obtain ⟨he,hr⟩ := adviceDagTokenCode_prefix h
      have ha' : AdviceDagToken.endMark ∉ as :=
        fun hm => ha (List.mem_cons_of_mem a hm)
      have hb' : AdviceDagToken.endMark ∉ bs :=
        fun hm => hb (List.mem_cons_of_mem b hm)
      have hrec : as=bs ∧ xs=ys := by apply ih <;> assumption
      obtain ⟨ht,hs⟩ := hrec
      subst b
      subst bs
      exact ⟨rfl,hs⟩
theorem adviceDagAlignedEnd_unique {z : List Bool} {as bs : List AdviceDagToken}
    {xs ys : List Bool} (h : AdviceDagAlignedEnd z as xs)
    (h' : AdviceDagAlignedEnd z bs ys) : as=bs ∧ xs=ys :=
  adviceDag_aligned_prefix h.1 h'.1 (h.2.symm.trans h'.2)
/-- Binary grammar decoding stops before the unmodified original input. -/
def AdviceDagBinaryParse (z : List Bool) (s : ℕ) (rs : List AdviceDagRecord)
    (w : List Bool) : Prop :=
  AdviceDagAlignedEnd z (adviceDagField s ++ rs.flatMap adviceDagRecordTokens) w
theorem adviceDagBinaryParse_code {n : ℕ} (B : HolzerDagProgram n) (w : List Bool) :
    AdviceDagBinaryParse (adviceDagCode B ++ w) B.start.val (adviceDagRecords B) w := by
  refine ⟨adviceDagGrammar_noEnd _ _,?_⟩
  unfold adviceDagCode adviceDagTokens adviceDagPrefixTokens
  rw [adviceDagEncode_append,List.append_assoc]; rfl
theorem adviceDagBinaryParse_unique {z : List Bool} {s t : ℕ}
    {rs ss : List AdviceDagRecord} {xs ys : List Bool}
    (h : AdviceDagBinaryParse z s rs xs) (h' : AdviceDagBinaryParse z t ss ys) :
    s=t ∧ rs=ss ∧ xs=ys := by
  obtain ⟨hp,hw⟩ := adviceDagAlignedEnd_unique h h'
  obtain ⟨he,hr⟩ := adviceDagField_prefix hp
  have ht := congrArg (fun a : List AdviceDagToken => a ++ [.endMark]) hr
  have hrec : rs=ss ∧ ([] : List AdviceDagToken)=[] := adviceDagRecords_prefix ht
  exact ⟨he,hrec.1,hw⟩
/-- The record offset is computed from the header and the lengths of
the preceding records; it is independent of the raw input. -/
def adviceDagBefore {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    List AdviceDagToken :=
  adviceDagField B.start.val ++ ((adviceDagRecords B).take v.val).flatMap adviceDagRecordTokens
def adviceDagTokenOffset {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) : ℕ :=
  (adviceDagBefore B v).length
theorem adviceDagRecords_length {n : ℕ} (B : HolzerDagProgram n) :
    (adviceDagRecords B).length = B.size := by
  simp [adviceDagRecords]
theorem adviceDagRecords_get {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    (adviceDagRecords B)[v.val]'(by rw [adviceDagRecords_length]; exact v.isLt) =
      adviceDagRecordAt B v := by
  exact List.getElem_ofFn (f := adviceDagRecordAt B) (i := v.val)
    (by simpa only [List.length_ofFn] using v.isLt)
private theorem adviceDagRecords_split {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    adviceDagRecords B = (adviceDagRecords B).take v.val ++
      adviceDagRecordAt B v :: (adviceDagRecords B).drop (v.val+1) := by
  have hv : v.val < (adviceDagRecords B).length := by
    rw [adviceDagRecords_length]
    exact v.isLt
  have hd := List.drop_eq_getElem_cons hv
  rw [adviceDagRecords_get B v] at hd
  calc
    adviceDagRecords B = (adviceDagRecords B).take v.val ++
        (adviceDagRecords B).drop v.val := (List.take_append_drop _ _).symm
    _ = _ := congrArg (fun tail => (adviceDagRecords B).take v.val ++ tail) hd
theorem adviceDag_record_decompose {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    adviceDagTokens B = adviceDagBefore B v ++
      (adviceDagRecordTokens (adviceDagRecordAt B v) ++
        (((adviceDagRecords B).drop (v.val+1)).flatMap adviceDagRecordTokens ++ [.endMark])) := by
  have he := congrArg (fun rs => rs.flatMap adviceDagRecordTokens) (adviceDagRecords_split B v)
  simp only [List.flatMap_append,List.flatMap_cons] at he
  unfold adviceDagTokens adviceDagPrefixTokens adviceDagBefore
  rw [he]
  simp only [List.append_assoc]
theorem adviceDag_record_offset {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    (adviceDagTokens B).drop (adviceDagTokenOffset B v) =
      adviceDagRecordTokens (adviceDagRecordAt B v) ++
        (((adviceDagRecords B).drop (v.val+1)).flatMap adviceDagRecordTokens ++ [.endMark]) := by
  unfold adviceDagTokenOffset
  rw [adviceDag_record_decompose B v]
  exact List.drop_left
/-- A record parsed at its computed offset has exactly the key and
body of that node, regardless of the records that follow it. -/
theorem adviceDag_record_decode {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size)
    (r : AdviceDagRecord) (tail : List AdviceDagToken)
    (h : (adviceDagTokens B).drop (adviceDagTokenOffset B v) =
      adviceDagRecordTokens r ++ tail) :
    r.key = v.val ∧ r.body = adviceDagNodeBody (B.nodes v) := by
  rw [adviceDag_record_offset B v] at h
  have he := (adviceDagRecord_prefix h).1
  subst r
  exact ⟨rfl,rfl⟩
private theorem adviceDagBody_length_bound {n b : ℕ} (v : HolzerDagNode n b) :
    (adviceDagBodyTokens (adviceDagNodeBody v)).length ≤ 3*b+n+6 := by
  cases v with
  | query i l r =>
    have hi := i.isLt
    have hl := l.isLt
    have hr := r.isLt
    simp [adviceDagNodeBody,adviceDagBodyTokens,adviceDagBodyFields,adviceDagFields,adviceDagField_length]; omega
  | split l r =>
    have hl := l.isLt
    have hr := r.isLt
    simp [adviceDagNodeBody,adviceDagBodyTokens,adviceDagBodyFields,adviceDagFields,adviceDagField_length]; omega
  | relay a =>
    have ha := a.isLt
    simp [adviceDagNodeBody,adviceDagBodyTokens,adviceDagBodyFields,adviceDagFields,adviceDagField_length]; omega
  | accept => change 1 ≤ 3*b+n+6; omega
  | reject => change 1 ≤ 3*b+n+6; omega
theorem adviceDag_record_length_bound {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    (adviceDagRecordTokens (adviceDagRecordAt B v)).length ≤ 4*B.size+n+8 := by
  have hb := adviceDagBody_length_bound (B.nodes v)
  have hv := v.isLt
  change (adviceDagField v.val ++ adviceDagBodyTokens (adviceDagNodeBody (B.nodes v))).length + 1 ≤ _
  rw [List.length_append,adviceDagField_length]
  omega
private theorem adviceDag_flatMap_bound {α β : Type} (f : α → List β)
    (xs : List α) (K : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ K) :
    (xs.flatMap f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    calc
      _ ≤ K + xs.length*K := Nat.add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
      _ = _ := Nat.add_comm _ _
theorem adviceDagCode_length_bound {n : ℕ} (B : HolzerDagProgram n) :
    (adviceDagCode B).length ≤ adviceDagTokenWidth*(B.size+2+B.size*(4*B.size+n+8)) := by
  have hrec : ∀ r ∈ adviceDagRecords B, (adviceDagRecordTokens r).length ≤ 4*B.size+n+8 := by
    intro r hr
    have hm : r ∈ List.ofFn (adviceDagRecordAt B) := hr
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hm
    exact adviceDag_record_length_bound B v
  have hlen := adviceDag_flatMap_bound adviceDagRecordTokens (adviceDagRecords B) _ hrec
  rw [adviceDagRecords_length] at hlen
  have hs := B.start.isLt
  unfold adviceDagCode
  rw [adviceDagEncode_length]
  apply Nat.mul_le_mul_left
  unfold adviceDagTokens adviceDagPrefixTokens
  simp only [List.length_append,adviceDagField_length,List.length_cons,List.length_nil]
  omega
/-- A size bound polynomial in n+2 gives one positive coefficient and
one exponent polynomial in n+1 for the advice family (Theorem 24). -/
theorem adviceDagCode_family_polynomial (B : (n : ℕ) → HolzerDagProgram n)
    (C e : ℕ) (hsize : ∀ n, (B n).size ≤ C*(n+2)^e) :
    ∃ D d : ℕ, 0 < D ∧ ∀ n, (adviceDagCode (B n)).length ≤ D*(n+1)^d := by
  let K := C*2^e
  refine ⟨4*(K+2+K*(4*K+8)),(e+1)*2,by omega,?_⟩
  intro n
  let P := (n+1)^(e+1)
  have hp : 0 < P := Nat.pow_pos (Nat.succ_pos n)
  have hnp : n+1 ≤ P := by
    change n+1 ≤ (n+1)^(e+1)
    calc
      n+1 = (n+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hb : (B n).size ≤ K*P := by
    calc
      _ ≤ C*(n+2)^e := hsize n
      _ ≤ C*(2*(n+1))^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
      _ = K*(n+1)^e := by dsimp only [K]; rw [mul_pow]; ring
      _ ≤ K*P := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ e))
  have hinner : 4*(B n).size+n+8 ≤ (4*K+8)*P := by
    have hfour := Nat.mul_le_mul_left 4 hb
    calc
      _ ≤ 4*(K*P)+8*P := by omega
      _ = _ := by ring
  have hsmall : (B n).size+2 ≤ (K+2)*P := by
    calc
      _ ≤ K*P+2*P := by omega
      _ = _ := by ring
  have hsq : P ≤ P*P := by
    calc
      P = P*1 := (Nat.mul_one _).symm
      _ ≤ P*P := Nat.mul_le_mul_left _ hp
  calc
    _ ≤ 4*((B n).size+2+(B n).size*(4*(B n).size+n+8)) :=
      adviceDagCode_length_bound (B n)
    _ ≤ 4*((K+2)*P+ (K*P)*((4*K+8)*P)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hsmall (Nat.mul_le_mul hb hinner))
    _ ≤ 4*((K+2)*(P*P)+(K*P)*((4*K+8)*P)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hsq) le_rfl)
    _ = 4*(K+2+K*(4*K+8))*P^2 := by ring
    _ = _ := by dsimp only [P]; rw [← pow_mul]
/-- The right marker is at total length plus one; the original
zero-based input index is independent of the advice length. -/
theorem adviceDag_query_distance {n : ℕ} (B : HolzerDagProgram n)
    (w : List Bool) (hw : w.length=n) (i : Fin n) :
    (adviceDagCode B ++ w).length+1-((adviceDagCode B).length+i.val+1) = n-i.val := by
  simp only [List.length_append,hw]
  omega
theorem adviceDag_query_distance_bounds {n : ℕ} (i : Fin n) :
    0 < n-i.val ∧ n-i.val ≤ n := by
  have hi := i.isLt
  omega
/-- The physical cell of a raw suffix bit contains that bit. This is
length-generic so no transport inside a dependent word is required. -/
theorem adviceDag_suffix_read (pre w : List Bool) (i : Fin w.length) :
    HolzerRead (pre++w) ⟨pre.length+i.val+1,by
      rw [List.length_append]
      have hi := i.isLt
      omega⟩ = .letter (HolzerBPInput w i) := by
  have hi := i.isLt
  have hl : pre.length+i.val+1 ≠ 0 := by omega
  have hr : pre.length+i.val+1 ≠ (pre++w).length+1 := by
    rw [List.length_append]
    omega
  unfold HolzerRead
  rw [dite_eq_right hl,dite_eq_right hr]
  congr 1
  change (pre++w)[pre.length+i.val]'(by
    rw [List.length_append]
    omega) = w[i.val]'i.isLt
  have ha : (pre++w)[pre.length+i.val]'(by
    rw [List.length_append]
    omega) = w[i.val]'i.isLt := by
    simpa only [Nat.add_comm] using (List.getElem_append_right' pre i.isLt).symm
  exact ha
/-- The fixed two-head interpreter supplier. The word length equality
is used only to transport the input index; the program is not cast.
The class witness carries the two-way flag, so no one-way claim is
made (Holzer, Theorem 24). -/
def HolzerDagInterpreterStatement (det : Bool) : Prop :=
  ∃ q : ℕ, ∃ M : HolzerMachine Bool 2 q,
    (det = true → HolzerDeterministic M.instruction) ∧
    ∀ (n : ℕ) (B : HolzerDagProgram n), HolzerDagOrdered B →
      (det = true → HolzerDagDeterministic B) →
      ∀ (w : List Bool) (hw : w.length = n),
        HolzerUniformAccepts M (adviceDagCode B ++ w) ↔
          HolzerDagAccepts B (fun i => HolzerBPInput w (Fin.cast hw.symm i))
/-- The advice inclusion required after the interpreter is supplied. -/
def HolzerAdviceBPToHeadsStatement : Prop :=
  ∀ det : Bool, HolzerPolySizeBPClass det ⊆
    HolzerAdvicePoly (HolzerUniformClass Bool 2 det false)
theorem holzerDagInterpreter_implies_adviceBPToHeads
    (h : ∀ det, HolzerDagInterpreterStatement det) :
    HolzerAdviceBPToHeadsStatement := by
  intro det L hL
  obtain ⟨B,C,e,hB,hLang⟩ := hL
  obtain ⟨q,M,hdet,hRun⟩ := h det
  obtain ⟨D,d,hD,hlen⟩ :=
    adviceDagCode_family_polynomial B C e (fun n => (hB n).1)
  have hM : HolzerUniformLanguage M ∈ HolzerUniformClass Bool 2 det false :=
    ⟨inferInstance,⟨false⟩,by decide,q,M,hdet,(fun he => by cases he),rfl⟩
  refine ⟨HolzerUniformLanguage M,hM,(fun n => adviceDagCode (B n)),D,d,hD,hlen,?_⟩
  intro w
  change w ∈ L ↔ HolzerUniformAccepts M (adviceDagCode (B w.length) ++ w)
  exact (hLang w).trans (hRun w.length (B w.length) (hB w.length).2.1
    (hB w.length).2.2 w rfl).symm
end Agafonov.Holzer
