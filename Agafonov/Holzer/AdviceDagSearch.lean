module
public import Agafonov.Holzer.AdviceTokenReader
public import Mathlib.Data.Fintype.Option
@[expose] public section

/-!
# Record comparison and search for unary-addressed advice

Holzer (2002), Theorem 24. Records are scanned by a token head and a
right-distance counter head. The programs below use only finite control;
their successful-execution contracts are stated relative to aligned
record and token predicates.
-/

namespace Agafonov.Holzer

open Logspace

/-- A record is aligned at its physical tag cell. -/
def RecordAt (z : List Bool) (a : ℕ) (r : AdviceDagRecord) : Prop :=
  AdviceTokensAt z a (adviceDagRecordTokens r)

/-- A consecutive record list is aligned and followed by its End token. -/
def AdviceRecordsAt (z : List Bool) (a : ℕ) (rs : List AdviceDagRecord) : Prop :=
  AdviceTokensAt z a (rs.flatMap adviceDagRecordTokens ++ [.endMark])

/-- No two records in the list have the same key. -/
def AdviceRecordKeysUnique (rs : List AdviceDagRecord) : Prop :=
  ∀ ⦃r s : AdviceDagRecord⦄, r ∈ rs → s ∈ rs → r.key = s.key → r = s

def restoreBody (_ : Unit) : HeadProg 2 (Unit ⊕ Unit) :=
  headSeq backToken (headBind peekToken fun t =>
    match t with
    | some .u =>
        headSeq (.act (headMoveAt adviceC .left)) (.ret (Sum.inl ()))
    | some .record => .ret (Sum.inr ())
    | _ => .fail)

/-- Repeatedly restore C while moving H back to the record tag. -/
def restoreToRecord : HeadProg 2 Unit :=
  .loop (inferInstance : Fintype Unit) restoreBody ()

/-- Consume one U token on H and decrement the right-distance counter. -/
def advancePair : HeadProg 2 Unit :=
  headBind readToken (fun _ => .act (headMoveAt adviceC .right))

/-- One comparison iteration. The U branch advances both heads unless
C is already at Right; the F branch succeeds exactly at Right. -/
def adviceCompareBody (_ : Unit) : HeadProg 2 (Unit ⊕ Bool) :=
  headBind peekToken fun t =>
    match t with
    | some .u =>
        headBind (.read adviceC) fun s =>
          if s=.rightEnd then
            headSeq restoreToRecord (.ret (Sum.inr false))
          else
            headSeq advancePair (.ret (Sum.inl ()))
    | some .f =>
        headBind (.read adviceC) fun s =>
          if s=.rightEnd then .ret (Sum.inr true)
          else headSeq restoreToRecord (.ret (Sum.inr false))
    | _ => .fail

/-- Compare the unary key at H with the value held as C's right distance. -/
def compareKey : HeadProg 2 Bool :=
  .loop (inferInstance : Fintype Unit) adviceCompareBody ()

/-- Skip a statically specified sequence of unary fields. The list
values are syntax only; the program uses its finite field count. -/
def skipFields : List ℕ → HeadProg 2 Unit
  | [] => .ret ()
  | _::ks => headSeq skipField (skipFields ks)

def skipBodyTag : AdviceDagToken → HeadProg 2 Unit
  | .query => skipFields [0,0,0]
  | .split => skipFields [0,0]
  | .relay => skipFields [0]
  | .accept => skipFields []
  | .reject => skipFields []
  | _ => .fail

/-- Skip a body beginning at its tag, leaving H at the next record or End. -/
def skipRecordBody : HeadProg 2 Unit :=
  headBind readToken fun t =>
    match t with
    | some tag => skipBodyTag tag
    | none => .fail

/-- Skip one complete record beginning at its Rec token. -/
def skipRecord : HeadProg 2 Unit :=
  headBind readToken fun t =>
    match t with
    | some .record => headSeq skipField skipRecordBody
    | _ => .fail

/-- A search iteration compares the current record and skips it only
when the comparison mismatches. -/
def searchBody (_ : Unit) : HeadProg 2 (Unit ⊕ Unit) :=
  headBind readToken fun t =>
    match t with
    | some .record =>
        headBind compareKey fun b =>
          if b then .ret (Sum.inr ())
          else headSeq skipRecord (.ret (Sum.inl ()))
    | _ => .fail

/-- Search consecutive records from their first Rec token. A successful
return leaves H at the matching key's F token and C at Right. -/
def searchRecord : HeadProg 2 Unit :=
  .loop (inferInstance : Fintype Unit) searchBody ()

/-- The backward-restoration body is globally deterministic. -/
private theorem restoreBody_det : HeadDet (restoreBody ()) := by
  unfold restoreBody
  apply headSeq_det backToken_det
  apply HeadDet.bind peekToken_det
  intro t
  cases t with
  | none => exact HeadDet.fail
  | some t =>
      cases t with
      | u => exact headSeq_det (HeadDet.act _) (HeadDet.ret (Sum.inl ()))
      | record => exact HeadDet.ret (Sum.inr ())
      | _ => exact HeadDet.fail

/-- Backward restoration is globally deterministic. -/
private theorem restoreToRecord_det : HeadDet restoreToRecord := by
  unfold restoreToRecord
  apply HeadDet.loop
  intro _
  exact restoreBody_det

/-- Advancing the token and counter heads is globally deterministic. -/
private theorem advancePair_det : HeadDet advancePair := by
  unfold advancePair
  exact HeadDet.bind readToken_det (fun _ => HeadDet.act _)

/-- Every comparison iteration is globally deterministic. -/
private theorem compareBody_det : HeadDet (adviceCompareBody ()) := by
  unfold adviceCompareBody
  apply HeadDet.bind peekToken_det
  intro t
  cases t with
  | none => exact HeadDet.fail
  | some t =>
      cases t with
      | u =>
          apply HeadDet.bind (HeadDet.read adviceC)
          intro s
          by_cases hs : s=.rightEnd
          · simp [hs]
            exact headSeq_det restoreToRecord_det (HeadDet.ret (Sum.inr false))
          · simp [hs]
            exact headSeq_det advancePair_det (HeadDet.ret (Sum.inl ()))
      | f =>
          apply HeadDet.bind (HeadDet.read adviceC)
          intro s
          by_cases hs : s=.rightEnd
          · simp [hs]
            exact HeadDet.ret (Sum.inr true)
          · simp [hs]
            exact headSeq_det restoreToRecord_det (HeadDet.ret (Sum.inr false))
      | _ => exact HeadDet.fail

/-- Comparison is globally syntactically deterministic. -/
theorem compareKey_det : HeadDet compareKey := by
  unfold compareKey
  apply HeadDet.loop
  intro _
  exact compareBody_det

private theorem skipFields_det (ks : List ℕ) : HeadDet (skipFields ks) := by
  induction ks with
  | nil => exact HeadDet.ret ()
  | cons _ ks ih => exact headSeq_det skipField_det ih

private theorem skipBodyTag_det (t : AdviceDagToken) : HeadDet (skipBodyTag t) := by
  cases t with
  | query => exact skipFields_det _
  | split => exact skipFields_det _
  | relay => exact skipFields_det _
  | accept => exact skipFields_det _
  | reject => exact skipFields_det _
  | _ => exact HeadDet.fail

/-- Body skipping is globally syntactically deterministic. -/
theorem skipRecordBody_det : HeadDet skipRecordBody := by
  unfold skipRecordBody
  apply HeadDet.bind readToken_det
  intro t
  cases t with
  | none => exact HeadDet.fail
  | some t => exact skipBodyTag_det t

/-- Whole-record skipping is globally syntactically deterministic. -/
theorem skipRecord_det : HeadDet skipRecord := by
  unfold skipRecord
  apply HeadDet.bind readToken_det
  intro t
  cases t with
  | none => exact HeadDet.fail
  | some t =>
      cases t with
      | record => exact headSeq_det skipField_det skipRecordBody_det
      | _ => exact HeadDet.fail

/-- A search iteration is globally syntactically deterministic. -/
private theorem searchBody_det : HeadDet (searchBody ()) := by
  unfold searchBody
  apply HeadDet.bind readToken_det
  intro t
  cases t with
  | none => exact HeadDet.fail
  | some t =>
      cases t with
      | record =>
          apply HeadDet.bind compareKey_det
          intro b
          cases b with
          | false => exact headSeq_det skipRecord_det (HeadDet.ret (Sum.inl ()))
          | true => exact HeadDet.ret (Sum.inr ())
      | _ => exact HeadDet.fail
/-- Record search is globally syntactically deterministic. -/
theorem searchRecord_det : HeadDet searchRecord := by
  unfold searchRecord
  apply HeadDet.loop
  intro _
  exact searchBody_det
/-- The record keys generated from Fin-indexed DAG nodes are distinct. -/
theorem adviceDagRecords_keys_unique {n : ℕ} (B : HolzerDagProgram n) :
    AdviceRecordKeysUnique (adviceDagRecords B) := by
  intro r s hr hs hkey
  have hr' : r ∈ List.ofFn (adviceDagRecordAt B) := by
    simpa [adviceDagRecords] using hr
  have hs' : s ∈ List.ofFn (adviceDagRecordAt B) := by
    simpa [adviceDagRecords] using hs
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hr'
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hs'
  have hval : i.val=j.val := by
    have he : (adviceDagRecordAt B i).key=(adviceDagRecordAt B j).key := by
      rw [hi,hj]
      exact hkey
    simpa [adviceDagRecordAt] using he
  have hij : i=j := Fin.ext hval
  calc
    r = adviceDagRecordAt B i := hi.symm
    _ = adviceDagRecordAt B j := by rw [hij]
    _ = s := hj
end Agafonov.Holzer
namespace Agafonov.Holzer
open Logspace
/-! Exact two-head execution contracts (Holzer, Theorem 24). -/
abbrev scanCell {n : ℕ} (p : HeadPos 2 n) := (p adviceH).val
local notation "CV" => adviceCounterValue
private theorem counter_balance (z : List Bool) (p : HeadPos 2 z.length) :
    CV z p+(p adviceC).val=z.length+1 := by
  have h := (p adviceC).isLt; unfold adviceCounterValue; omega
private theorem counter_eq {z : List Bool} {p q : HeadPos 2 z.length}
    (h : CV z p=CV z q) : p adviceC=q adviceC := by
  apply Fin.ext; have hp := counter_balance z p; have hq := counter_balance z q; omega
private theorem search_pos_ext {z : List Bool} {p q : HeadPos 2 z.length}
    (hh : scanCell p=scanCell q) (hc : CV z p=CV z q) : p=q := by
  funext i; fin_cases i
  · exact Fin.ext hh
  · exact counter_eq hc
private theorem search_pos_exists (z : List Bool) (a v : ℕ)
    (ha : a≤z.length+1) (hv : v≤z.length+1) :
    ∃ p : HeadPos 2 z.length, scanCell p=a ∧ CV z p=v := by
  let p : HeadPos 2 z.length := fun i => if i=adviceH then ⟨a,by omega⟩ else ⟨z.length+1-v,by omega⟩
  refine ⟨p,rfl,?_⟩
  change z.length+1-(z.length+1-v)=v; omega
private theorem tokens_split (z : List Bool) (a : ℕ) (xs ys : List AdviceDagToken) :
    AdviceTokensAt z a (xs++ys) ↔ AdviceTokensAt z a xs ∧ AdviceTokensAt z (a+4*xs.length) ys := by
  induction xs generalizing a with
  | nil => exact ⟨fun h => ⟨.nil _,h⟩,fun h => h.2⟩
  | cons t ts ih =>
      rw [List.cons_append,adviceTokensAt_cons_iff,adviceTokensAt_cons_iff,ih]
      have he : a+4+4*ts.length=a+4*(t::ts).length := by
        simp only [List.length_cons]
        omega
      rw [he]
      exact and_assoc.symm
private theorem search_bits_bound (z : List Bool) (a : ℕ) (bs : List Bool)
    (h : AdviceBitsAt z a bs) (ha : a≤z.length+1) : a+bs.length≤z.length+1 := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
      obtain ⟨hb,ht⟩ := h; obtain ⟨hl,hi,_⟩ := (adviceBitAt_index_iff z a b).mp hb; have hh := ih (a+1) ht (by omega); simp only [List.length_cons]; omega
private theorem token_bound {z : List Bool} {a : ℕ} {t : AdviceDagToken} (h : AdviceTokenAt z a t) :
    a+4≤z.length+1 := by
  have ha : a≤z.length+1 := by
    cases t <;> (have hb := h.1; obtain ⟨hl,hi,_⟩ := (adviceBitAt_index_iff z a _).mp hb; omega)
  have hb := search_bits_bound z a (adviceDagTokenCode t) h ha; rw [adviceDagTokenCode_length] at hb; exact hb
private theorem search_tokens_bound {z : List Bool} {a : ℕ} {ts : List AdviceDagToken}
    (h : AdviceTokensAt z a ts) (ha : a≤z.length+1) : a+4*ts.length≤z.length+1 := by
  induction ts generalizing a with
  | nil => exact ha
  | cons t ts ih =>
      obtain ⟨ht,hs⟩ := (adviceTokensAt_cons_iff z a t ts).mp h; have hh := ih hs (token_bound ht); simp only [List.length_cons]; omega
private theorem read_known (z : List Bool) (p : HeadPos 2 z.length) (t : AdviceDagToken)
    (h : AdviceTokenAt z (scanCell p) t) :
    ∃ q, HeadExec z readToken p (some t) q ∧ scanCell q=scanCell p+4 ∧ CV z q=CV z p := by
  obtain ⟨q,hq,hc⟩ := search_pos_exists z (scanCell p+4) (CV z p) (token_bound h) (by have he := counter_balance z p; omega); exact ⟨q,(readToken_on_token_iff z p q t _ h).mpr ⟨rfl,hq,counter_eq hc⟩,hq,hc⟩
private theorem peek_known (z : List Bool) (p : HeadPos 2 z.length) (t : AdviceDagToken)
    (h : AdviceTokenAt z (scanCell p) t) : HeadExec z peekToken p (some t) p :=
  (peekToken_iff z p p _).mpr ⟨_,adviceDagTokenCode_length t,h,(adviceDagDecodeToken_code t).symm,rfl⟩
private theorem back_known (z : List Bool) (p : HeadPos 2 z.length) (a : ℕ)
    (h : scanCell p=a+4) : ∃ q, HeadExec z backToken p () q ∧ scanCell q=a ∧ CV z q=CV z p := by
  have hp := (p adviceH).isLt; obtain ⟨q,hq,hc⟩ := search_pos_exists z a (CV z p) (by change scanCell p<z.length+2 at hp; omega)
    (by have he := counter_balance z p; omega)
  have he : (q adviceH).val+4=(p adviceH).val := by
    change scanCell q+4=scanCell p
    rw [hq,h]
  exact ⟨q,(backToken_iff z p q).mpr ⟨he,counter_eq hc⟩,hq,hc⟩
private theorem counter_move (z : List Bool) (p q : HeadPos 2 z.length) (d : HolzerDir)
    (hh : scanCell q=scanCell p) (hc : ((q adviceC).val:ℤ)=((p adviceC).val:ℤ)+HolzerOffset d) :
    HeadExec z (.act (headMoveAt adviceC d)) p () q := by
  apply (headExec_moveAt_iff z adviceC d p q).mpr
  refine ⟨?_,hc⟩
  intro i hi; fin_cases i
  · exact Fin.ext hh
  · exact (hi (by decide)).elim
private theorem advancePair_exists (z : List Bool) (p : HeadPos 2 z.length)
    (ht : AdviceTokenAt z (scanCell p) .u) (hv : 0<CV z p) :
    ∃ q, HeadExec z advancePair p () q ∧ scanCell q=scanCell p+4 ∧ CV z q+1=CV z p := by
  obtain ⟨u,hu,hh,hc⟩ := read_known z p .u ht; obtain ⟨q,hq,hv'⟩ := search_pos_exists z (scanCell p+4) (CV z p-1) (token_bound ht)
    (by have hb := counter_balance z p; omega)
  have hm := counter_move z u q .right (hq.trans hh.symm) (by
    have hb := counter_balance z u; have hb' := counter_balance z q; simp only [HolzerOffset]; omega)
  exact ⟨q,HeadExec.bind hu hm,hq,by omega⟩
private theorem restore_exists (z : List Bool) (a j : ℕ) (p : HeadPos 2 z.length)
    (hr : AdviceTokenAt z a .record) (ht : ∀ l<j, AdviceTokenAt z (a+4*(l+1)) .u)
    (hp : scanCell p=a+4*(j+1)) (hc : CV z p+j≤z.length+1) :
    ∃ q, HeadExec z restoreToRecord p () q ∧ scanCell q=a ∧ CV z q=CV z p+j := by
  induction j generalizing p with
  | zero =>
      obtain ⟨q,hb,hq,hv⟩ := back_known z p a (by omega); have hpeek := peek_known z q .record (by rw [hq]; exact hr); have hbody : HeadExec z (restoreBody ()) p (.inr ()) q := HeadExec.bind hb (HeadExec.bind hpeek (HeadExec.ret _ q))
      exact ⟨q,HeadExec.loopDone hbody,hq,by omega⟩
  | succ j ih =>
      obtain ⟨u,hu,hh,hv⟩ := back_known z p (a+4*(j+1)) (by omega); have hpeek := peek_known z u .u (by rw [hh]; exact ht j (by omega)); obtain ⟨v,hvh,hvc⟩ := search_pos_exists z (scanCell u) (CV z u+1)
        (Nat.le_of_lt_succ (u adviceH).isLt) (by omega)
      have hm := counter_move z u v .left hvh (by
        have hb := counter_balance z u; have hb' := counter_balance z v; simp only [HolzerOffset]; omega)
      have hbody : HeadExec z (restoreBody ()) p (.inl ()) v :=
        HeadExec.bind hu (HeadExec.bind hpeek (HeadExec.bind hm (HeadExec.ret _ v)))
      obtain ⟨q,hq,hqh,hqc⟩ := ih v (fun l hl => ht l (by omega)) (by omega) (by omega); exact ⟨q,HeadExec.loopAgain hbody hq,hqh,by omega⟩
private theorem right_counter (z : List Bool) (p : HeadPos 2 z.length) :
    headMarkInput (HolzerRead z (p adviceC))=.rightEnd ↔ CV z p=0 := by
  rw [headMark_right_iff]; have h := counter_balance z p; omega
private def ComparePost (z : List Bool) (a j k : ℕ) (p : HeadPos 2 z.length)
    (b : Bool) (q : HeadPos 2 z.length) : Prop :=
  (b=true ∧ k=CV z p ∧ scanCell q=a+4*(j+k+1) ∧ CV z q=0) ∨
  (b=false ∧ k≠CV z p ∧ scanCell q=a ∧ CV z q=CV z p+j)
private theorem compare_mismatch (z : List Bool) (a j k : ℕ) (p : HeadPos 2 z.length)
    (hr : AdviceTokenAt z a .record) (ht : ∀ l<j, AdviceTokenAt z (a+4*(l+1)) .u)
    (hp : scanCell p=a+4*(j+1)) (hc : CV z p+j≤z.length+1)
    (hne : k≠CV z p) (hbody : ∀ q, HeadExec z restoreToRecord p () q → HeadExec z (adviceCompareBody ()) p (.inr false) q) :
    ∃ b q, HeadExec z compareKey p b q ∧ ComparePost z a j k p b q := by
  obtain ⟨q,hq,hh,hv⟩ := restore_exists z a j p hr ht hp hc; exact ⟨false,q,HeadExec.loopDone (hbody q hq),Or.inr ⟨rfl,hne,hh,hv⟩⟩
private theorem compare_exists (z : List Bool) (a j k : ℕ) (p : HeadPos 2 z.length)
    (hr : AdviceTokenAt z a .record) (ht : ∀ l<j, AdviceTokenAt z (a+4*(l+1)) .u)
    (hp : scanCell p=a+4*(j+1)) (hc : CV z p+j≤z.length+1)
    (hf : AdviceTokensAt z (scanCell p) (adviceDagField k)) :
    ∃ b q, HeadExec z compareKey p b q ∧ ComparePost z a j k p b q := by
  induction k generalizing j p with
  | zero =>
      have htok := ((adviceTokensAt_cons_iff z _ .f []).mp hf).1; have hpeek := peek_known z p .f htok
      by_cases hz : CV z p=0
      · have hbody : HeadExec z (adviceCompareBody ()) p (.inr true) p := by
          unfold adviceCompareBody; refine HeadExec.bind hpeek (HeadExec.bind (HeadExec.read adviceC p) ?_)
          rw [ite_eq_left ((right_counter z p).mpr hz)]; exact HeadExec.ret _ p
        exact ⟨true,p,HeadExec.loopDone hbody,Or.inl ⟨rfl,hz.symm,by omega,hz⟩⟩
      · apply compare_mismatch z a j 0 p hr ht hp hc (Ne.symm hz)
        intro q hq; unfold adviceCompareBody; refine HeadExec.bind hpeek (HeadExec.bind (HeadExec.read adviceC p) ?_)
        rw [ite_eq_right (fun h => hz ((right_counter z p).mp h))]; exact HeadExec.bind hq (HeadExec.ret _ q)
  | succ k ih =>
      rw [adviceDagField_succ] at hf; obtain ⟨hu,hf⟩ := (adviceTokensAt_cons_iff z _ .u _).mp hf; have hpeek := peek_known z p .u hu
      by_cases hz : CV z p=0
      · apply compare_mismatch z a j (k+1) p hr ht hp hc (by omega)
        intro q hq; unfold adviceCompareBody; refine HeadExec.bind hpeek (HeadExec.bind (HeadExec.read adviceC p) ?_)
        rw [ite_eq_left ((right_counter z p).mpr hz)]; exact HeadExec.bind hq (HeadExec.ret _ q)
      · obtain ⟨v,hv,hh,hvc⟩ := advancePair_exists z p hu (by omega)
        have hbody : HeadExec z (adviceCompareBody ()) p (.inl ()) v := by
          unfold adviceCompareBody; refine HeadExec.bind hpeek (HeadExec.bind (HeadExec.read adviceC p) ?_)
          rw [ite_eq_right (fun h => hz ((right_counter z p).mp h))]; exact HeadExec.bind hv (HeadExec.ret _ v)
        have ht' : ∀ l<j+1, AdviceTokenAt z (a+4*(l+1)) .u := by
          intro l hl; by_cases he : l=j
          · subst l; rw [← hp]; exact hu
          · exact ht l (by omega)
        obtain ⟨b,q,hq,hpost⟩ := ih (j+1) v ht' (by omega) (by omega) (by rw [hh]; exact hf)
        refine ⟨b,q,HeadExec.loopAgain hbody hq,?_⟩
        rcases hpost with ⟨hb,he,hqh,hqc⟩ | ⟨hb,he,hqh,hqc⟩
        · exact Or.inl ⟨hb,by omega,by omega,hqc⟩
        · exact Or.inr ⟨hb,by omega,hqh,by omega⟩
private theorem record_parts {z : List Bool} {a : ℕ} {r : AdviceDagRecord} (h : RecordAt z a r) :
    AdviceTokenAt z a .record ∧ AdviceTokensAt z (a+4) (adviceDagField r.key) ∧
      AdviceTokensAt z (a+4+4*(r.key+1)) (adviceDagBodyTokens r.body) := by
  obtain ⟨ht,hs⟩ := (adviceTokensAt_cons_iff z a .record _).mp h; obtain ⟨hf,hb⟩ := (tokens_split z (a+4) _ _).mp hs; rw [adviceDagField_length] at hb; exact ⟨ht,hf,hb⟩
private theorem compare_entry (z : List Bool) (a : ℕ) (r : AdviceDagRecord) (p : HeadPos 2 z.length)
    (ha : RecordAt z a r) (hp : scanCell p=a+4) :
    ∃ b q, HeadExec z compareKey p b q ∧ ComparePost z a 0 r.key p b q := by
  obtain ⟨hr,hf,_⟩ := record_parts ha; exact compare_exists z a 0 r.key p hr (by intro l hl; omega) (by omega)
    (by have h := counter_balance z p; omega) (by rw [hp]; exact hf)
/-- Equality leaves H on F and C on Right; inequality restores both
the record tag and the original counter (Holzer, Theorem 24). -/
theorem compareKey_iff (z : List Bool) (a : ℕ) (r : AdviceDagRecord)
    (p q : HeadPos 2 z.length) (b : Bool) (ha : RecordAt z a r) (hp : scanCell p=a+4) :
    HeadExec z compareKey p b q ↔
      (b=true ∧ r.key=CV z p ∧ scanCell q=a+4+4*r.key ∧ CV z q=0) ∨
      (b=false ∧ r.key≠CV z p ∧ scanCell q=a ∧ q adviceC=p adviceC) := by
  obtain ⟨c,u,hu,hout⟩ := compare_entry z a r p ha hp
  constructor
  · intro h; obtain ⟨he,hq⟩ := headExec_det_unique h compareKey_det c u hu
    subst c; subst u
    rcases hout with ⟨hb,he,hh,hv⟩ | ⟨hb,he,hh,hv⟩
    · exact Or.inl ⟨hb,he,by omega,hv⟩
    · exact Or.inr ⟨hb,he,hh,counter_eq (by omega : CV z q=CV z p)⟩
  · intro h
    have he : b=c ∧ q=u := by
      rcases h with ⟨hb,hk,hh,hv⟩ | ⟨hb,hk,hh,hv⟩ <;> rcases hout with ⟨hc,he,huH,huV⟩ | ⟨hc,he,huH,huV⟩
      · exact ⟨hb.trans hc.symm,search_pos_ext (by omega) (by omega)⟩
      · exact (he hk).elim
      · exact (hk he).elim
      · have hv' : CV z q=CV z p := by unfold adviceCounterValue; rw [hv]
        exact ⟨hb.trans hc.symm,search_pos_ext (by omega) (by omega)⟩
    obtain ⟨rfl,rfl⟩ := he; exact hu
private theorem skipField_exists (z : List Bool) (k : ℕ) (p : HeadPos 2 z.length)
    (h : AdviceTokensAt z (scanCell p) (adviceDagField k)) :
    ∃ q, HeadExec z skipField p () q ∧ scanCell q=scanCell p+4*(k+1) ∧ CV z q=CV z p := by
  have hp : scanCell p≤z.length+1 := Nat.le_of_lt_succ (p adviceH).isLt; have hb := search_tokens_bound h hp; rw [adviceDagField_length] at hb; obtain ⟨q,hq,hc⟩ := search_pos_exists z _ (CV z p) hb (by have he := counter_balance z p; omega)
  exact ⟨q,(skipField_iff z k p q h).mpr ⟨hq,counter_eq hc⟩,hq,hc⟩
private theorem skipFields_exists (z : List Bool) (ks : List ℕ) (p : HeadPos 2 z.length)
    (h : AdviceTokensAt z (scanCell p) (adviceDagFields ks)) :
    ∃ q, HeadExec z (skipFields ks) p () q ∧ scanCell q=scanCell p+4*(adviceDagFields ks).length ∧ CV z q=CV z p := by
  induction ks generalizing p with
  | nil => exact ⟨p,HeadExec.ret () p,rfl,rfl⟩
  | cons k ks ih =>
      obtain ⟨hf,ht⟩ := (tokens_split z (scanCell p) (adviceDagField k) (adviceDagFields ks)).mp h; obtain ⟨u,hu,hh,hc⟩ := skipField_exists z k p hf; rw [adviceDagField_length,← hh] at ht; obtain ⟨q,hq,hqh,hqc⟩ := ih u ht
      refine ⟨q,HeadExec.bind hu hq,?_,hqc.trans hc⟩
      change scanCell q=scanCell p+4*(adviceDagField k++adviceDagFields ks).length; rw [List.length_append,adviceDagField_length]; omega
private theorem scan_exact {z : List Bool} {P : HeadProg 2 Unit} (hd : HeadDet P)
    (p q : HeadPos 2 z.length) (a : ℕ)
    (h : ∃ u, HeadExec z P p () u ∧ scanCell u=a ∧ CV z u=CV z p) :
    HeadExec z P p () q ↔ scanCell q=a ∧ q adviceC=p adviceC := by
  obtain ⟨u,hu,hh,hc⟩ := h
  constructor
  · intro hq; have he := (headExec_det_unique hq hd () u hu).2; subst q; exact ⟨hh,counter_eq hc⟩
  · rintro ⟨hq,hv⟩
    have he : CV z q=CV z p := by
      unfold adviceCounterValue
      rw [hv]
    have hqu := search_pos_ext (hq.trans hh.symm) (he.trans hc.symm)
    subst q
    exact hu
private theorem skipBody_exists (z : List Bool) (b : AdviceDagBody) (p : HeadPos 2 z.length)
    (h : AdviceTokensAt z (scanCell p) (adviceDagBodyTokens b)) :
    ∃ q, HeadExec z skipRecordBody p () q ∧ scanCell q=scanCell p+4*(adviceDagBodyTokens b).length ∧ CV z q=CV z p := by
  obtain ⟨ht,hf⟩ := (adviceTokensAt_cons_iff z _ (adviceDagBodyTag b) _).mp h; obtain ⟨u,hu,hh,hc⟩ := read_known z p _ ht; rw [← hh] at hf; obtain ⟨q,hq,hqh,hqc⟩ := skipFields_exists z (adviceDagBodyFields b) u hf
  have hrun : HeadExec z (skipBodyTag (adviceDagBodyTag b)) u () q := by cases b <;> exact hq
  refine ⟨q,HeadExec.bind hu hrun,?_,hqc.trans hc⟩
  change scanCell q=scanCell p+4*((adviceDagFields (adviceDagBodyFields b)).length+1); omega
/-- Skip exactly the tagged body, preserving C (Holzer, Theorem 24). -/
theorem skipRecordBody_iff (z : List Bool) (b : AdviceDagBody) (p q : HeadPos 2 z.length)
    (h : AdviceTokensAt z (scanCell p) (adviceDagBodyTokens b)) :
    HeadExec z skipRecordBody p () q ↔ scanCell q=scanCell p+4*(adviceDagBodyTokens b).length ∧ q adviceC=p adviceC :=
  scan_exact skipRecordBody_det p q _ (skipBody_exists z b p h)
private theorem skipRecord_exists (z : List Bool) (a : ℕ) (r : AdviceDagRecord) (p : HeadPos 2 z.length)
    (h : RecordAt z a r) (hp : scanCell p=a) :
    ∃ q, HeadExec z skipRecord p () q ∧ scanCell q=a+4*(adviceDagRecordTokens r).length ∧ CV z q=CV z p := by
  obtain ⟨ht,hf,hb⟩ := record_parts h; obtain ⟨u,hu,hh,hc⟩ := read_known z p .record (by rw [hp]; exact ht); obtain ⟨v,hv,hvh,hvc⟩ := skipField_exists z r.key u (by rw [hh,hp]; exact hf)
  obtain ⟨q,hq,hqh,hqc⟩ := skipBody_exists z r.body v (by rw [hvh,hh,hp]; exact hb)
  refine ⟨q,HeadExec.bind hu (HeadExec.bind hv hq),?_,hqc.trans (hvc.trans hc)⟩
  change scanCell q=a+4*((adviceDagField r.key++adviceDagBodyTokens r.body).length+1); rw [List.length_append,adviceDagField_length]; omega
/-- Skip the complete aligned record, including its key (Theorem 24). -/
theorem skipRecord_iff (z : List Bool) (a : ℕ) (r : AdviceDagRecord) (p q : HeadPos 2 z.length)
    (h : RecordAt z a r) (hp : scanCell p=a) :
    HeadExec z skipRecord p () q ↔ scanCell q=a+4*(adviceDagRecordTokens r).length ∧ q adviceC=p adviceC :=
  scan_exact skipRecord_det p q _ (skipRecord_exists z a r p h hp)
private theorem search_fail_noExec {ρ : Type} {z : List Bool} {p q : HeadPos 2 z.length}
    {r : ρ} (h : HeadExec z (.fail : HeadProg 2 ρ) p r q) : False := by cases h
/-- An invalid record tag, including a decoded none, has no normal exit. -/
theorem skipRecord_bad_tag {z : List Bool} {p u q : HeadPos 2 z.length} {t : Option AdviceDagToken}
    (ht : HeadExec z readToken p t u) (hn : t≠some .record) : ¬ HeadExec z skipRecord p () q := by
  intro h; unfold skipRecord at h
  obtain ⟨s,v,hs,hv⟩ := (headExec_bind_iff z _ _ p q ()).mp h
  have he := (headExec_det_unique hs readToken_det t u ht).1
  rw [he] at hv
  cases t with
  | none => exact search_fail_noExec hv
  | some tag =>
      cases tag with
      | record => exact (hn rfl).elim
      | _ => exact search_fail_noExec hv
private theorem unit_loop_iff {ρ : Type} (z : List Bool) (body : Unit → HeadProg 2 (Unit⊕ρ))
    (p q : HeadPos 2 z.length) (r : ρ) :
    HeadExec z (.loop inferInstance body ()) p r q ↔ HeadExec z (body ()) p (.inr r) q ∨
      ∃ u, HeadExec z (body ()) p (.inl ()) u ∧ HeadExec z (.loop inferInstance body ()) u r q := by
  constructor
  · intro h; cases h with
    | loopDone h => exact Or.inl h
    | loopAgain h h' => exact Or.inr ⟨_,h,h'⟩
  · rintro (h | ⟨u,h,h'⟩)
    · exact HeadExec.loopDone h
    · exact HeadExec.loopAgain h h'
private theorem search_body_hit (z : List Bool) (a : ℕ) (r : AdviceDagRecord) (p : HeadPos 2 z.length)
    (ha : RecordAt z a r) (hp : scanCell p=a) (he : r.key=CV z p) :
    ∃ q, HeadExec z (searchBody ()) p (.inr ()) q ∧ scanCell q=a+4+4*r.key ∧ CV z q=0 := by
  obtain ⟨ht,_,_⟩ := record_parts ha; obtain ⟨u,hu,hh,hc⟩ := read_known z p .record (by rw [hp]; exact ht); obtain ⟨b,q,hq,_⟩ := compare_entry z a r u ha (by omega)
  rcases (compareKey_iff z a r u q b ha (by omega)).mp hq with ⟨rfl,_,hqh,hqc⟩ | ⟨_,hne,_⟩
  · exact ⟨q,HeadExec.bind hu (HeadExec.bind hq (HeadExec.ret _ q)),hqh,hqc⟩
  · exact (hne (he.trans hc.symm)).elim
private theorem search_body_miss (z : List Bool) (a : ℕ) (r : AdviceDagRecord) (p : HeadPos 2 z.length)
    (ha : RecordAt z a r) (hp : scanCell p=a) (he : r.key≠CV z p) :
    ∃ q, HeadExec z (searchBody ()) p (.inl ()) q ∧ scanCell q=a+4*(adviceDagRecordTokens r).length ∧ CV z q=CV z p := by
  obtain ⟨ht,_,_⟩ := record_parts ha; obtain ⟨u,hu,hh,hc⟩ := read_known z p .record (by rw [hp]; exact ht); obtain ⟨b,v,hv,_⟩ := compare_entry z a r u ha (by omega)
  rcases (compareKey_iff z a r u v b ha (by omega)).mp hv with ⟨_,hk,_⟩ | ⟨rfl,_,hvh,hvc⟩
  · exact (he (hk.trans hc)).elim
  · have he' : CV z v=CV z p := by unfold adviceCounterValue at hc ⊢; rw [hvc]; exact hc
    have hsame := search_pos_ext (hvh.trans hp.symm) he'; subst v; obtain ⟨q,hq,hqh,hqc⟩ := skipRecord_exists z a r p ha hp; exact ⟨q,HeadExec.bind hu (HeadExec.bind hv (HeadExec.bind hq (HeadExec.ret _ q))),hqh,hqc⟩
private theorem search_end (z : List Bool) (p q : HeadPos 2 z.length) (ht : AdviceTokenAt z (scanCell p) .endMark) :
    ¬ HeadExec z searchRecord p () q := by
  intro h; rw [searchRecord,unit_loop_iff] at h
  have bad (s : Unit⊕Unit) (v : HeadPos 2 z.length) (h : HeadExec z (searchBody ()) p s v) : False := by
    unfold searchBody at h
    obtain ⟨t,u,hu,hv⟩ := (headExec_bind_iff z _ _ p v s).mp h
    have he := ((readToken_on_token_iff z p u .endMark t ht).mp hu).1
    rw [he] at hv
    exact search_fail_noExec hv
  rcases h with h | ⟨u,h,_⟩
  · exact bad _ q h
  · exact bad _ u h
private theorem search_list (z : List Bool) (rs : List AdviceDagRecord) (a : ℕ) (p q : HeadPos 2 z.length)
    (ha : AdviceRecordsAt z a rs) (hp : scanCell p=a) :
    HeadExec z searchRecord p () q ↔ ∃ pre r suf, rs=pre++r::suf ∧ r.key=CV z p ∧
      (∀ s∈pre, s.key≠CV z p) ∧ scanCell q=a+4*(pre.flatMap adviceDagRecordTokens).length+4+4*r.key ∧ CV z q=0 := by
  induction rs generalizing a p with
  | nil =>
      have ht := ((adviceTokensAt_cons_iff z a .endMark []).mp ha).1
      constructor
      · intro h; exact (search_end z p q (by rw [hp]; exact ht) h).elim
      · rintro ⟨pre,r,suf,h,_,_,_,_⟩; cases pre <;> cases h
  | cons r rs ih =>
      have hsplit : AdviceTokensAt z a (adviceDagRecordTokens r++(rs.flatMap adviceDagRecordTokens++[.endMark])) := by
        change AdviceTokensAt z a ((adviceDagRecordTokens r++rs.flatMap adviceDagRecordTokens)++[.endMark]) at ha; rw [List.append_assoc] at ha; exact ha
      obtain ⟨hr,ht⟩ := (tokens_split z a _ _).mp hsplit
      by_cases he : r.key=CV z p
      · obtain ⟨u,hu,huh,huc⟩ := search_body_hit z a r p hr hp he
        constructor
        · intro h; have hrun : HeadExec z searchRecord p () u := HeadExec.loopDone hu
          have hqu := (headExec_det_unique h searchRecord_det () u hrun).2; exact ⟨[],r,rs,rfl,he,by simp,by rw [hqu]; exact huh,by rw [hqu]; exact huc⟩
        · rintro ⟨pre,s,suf,hl,hk,hn,hqh,hqc⟩
          cases pre with
          | nil =>
              have hrs := (List.cons.inj hl).1; subst s; have hqu : q=u := search_pos_ext (by change scanCell q=a+0+4+4*r.key at hqh; omega) (hqc.trans huc.symm); subst q; exact HeadExec.loopDone hu
          | cons t pre =>
              have htr := (List.cons.inj hl).1; subst t; exact (hn r List.mem_cons_self he).elim
      · obtain ⟨u,hu,huh,huc⟩ := search_body_miss z a r p hr hp he
        have hstep : HeadExec z searchRecord p () q ↔ HeadExec z searchRecord u () q := by
          constructor
          · intro h; rw [searchRecord,unit_loop_iff] at h
            rcases h with h | ⟨v,h,hv⟩
            · have hh := (headExec_det_unique h searchBody_det (.inl ()) u hu).1; cases hh
            · have hh := (headExec_det_unique h searchBody_det (.inl ()) u hu).2; subst v; exact hv
          · exact fun h => HeadExec.loopAgain hu h
        rw [hstep,ih _ u ht huh]
        constructor
        · rintro ⟨pre,s,suf,hl,hk,hn,hqh,hqc⟩
          refine ⟨r::pre,s,suf,congrArg (List.cons r) hl,hk.trans huc,?_,?_,hqc⟩
          · intro t ht'; rcases List.mem_cons.mp ht' with rfl | ht'
            · exact he
            · exact fun e => hn t ht' (e.trans huc.symm)
          · rw [List.flatMap_cons,List.length_append]; omega
        · rintro ⟨pre,s,suf,hl,hk,hn,hqh,hqc⟩
          cases pre with
          | nil =>
              have hh := (List.cons.inj hl).1; subst s; exact (he hk).elim
          | cons t pre =>
              change r::rs=t::(pre++s::suf) at hl
              have htr := (List.cons.inj hl).1
              have htail := (List.cons.inj hl).2
              refine ⟨pre,s,suf,htail,hk.trans huc.symm,?_,?_,hqc⟩
              · intro t' ht' e; exact hn t' (List.mem_cons_of_mem t ht') (e.trans huc)
              · rw [List.flatMap_cons,List.length_append,← htr] at hqh; omega
/-- Search stops at the first matching key, with C zero and H on F.
Uniqueness of keys is not needed (Holzer, Theorem 24). -/
theorem searchRecord_iff (z : List Bool) (a : ℕ) (rs : List AdviceDagRecord)
    (p q : HeadPos 2 z.length) (ha : AdviceRecordsAt z a rs)
    (_hu : AdviceRecordKeysUnique rs) (hp : scanCell p=a) :
    HeadExec z searchRecord p () q ↔ ∃ pre r suf, rs=pre++r::suf ∧ r.key=CV z p ∧
      (∀ s∈pre, s.key≠CV z p) ∧ scanCell q=a+4*(pre.flatMap adviceDagRecordTokens).length+4+4*r.key ∧ CV z q=0 :=
  search_list z rs a p q ha hp
end Agafonov.Holzer
