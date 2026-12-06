module
public import Agafonov.Holzer.AdviceDagSearch
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! # Physical access to unary DAG advice
Holzer (2002), Theorem 24. Coordinates are physical cells, and the
numeric register is the right distance of the counter head. -/
namespace Agafonov.Holzer
open Logspace

abbrev dagScanCell {n : ℕ} (p : HeadPos 2 n) := (p adviceH).val
local notation "CV" => adviceCounterValue

/-- The two physical coordinates determine the configuration (Theorem 24). -/
def DagAccessAt (z : List Bool) (p : HeadPos 2 z.length) (a d : ℕ) : Prop :=
  dagScanCell p=a ∧ CV z p=d

/-- Physical position of the first record (Theorem 24). -/
def dagFirstRecord {n : ℕ} (B : HolzerDagProgram n) : ℕ :=
  1+4*(B.start.val+1)

/-- The counter holds the current node and H is at the first record. -/
def DagAccessReady {n : ℕ} (B : HolzerDagProgram n) (w : List Bool)
    (v : Fin B.size) (p : HeadPos 2 (adviceDagCode B++w).length) : Prop :=
  DagAccessAt (adviceDagCode B++w) p (dagFirstRecord B) v.val

/-- Physical cell plus right distance is the marked tape length. -/
theorem dag_counter_balance (z : List Bool) (p : HeadPos 2 z.length) :
    CV z p+(p adviceC).val=z.length+1 := by
  have h := (p adviceC).isLt
  unfold adviceCounterValue
  omega

/-- Equality of the two numerical coordinates is equality of positions. -/
theorem dag_access_ext {z : List Bool} {p q : HeadPos 2 z.length}
    (hh : dagScanCell p=dagScanCell q) (hc : CV z p=CV z q) : p=q := by
  funext i
  fin_cases i
  · exact Fin.ext hh
  · apply Fin.ext
    show (p adviceC).val=(q adviceC).val
    have hp := dag_counter_balance z p
    have hq := dag_counter_balance z q
    omega

/-- Every bounded pair of numerical coordinates is realizable. -/
theorem dag_access_exists (z : List Bool) (a d : ℕ)
    (ha : a≤z.length+1) (hd : d≤z.length+1) :
    ∃ p : HeadPos 2 z.length, DagAccessAt z p a d := by
  let p : HeadPos 2 z.length := fun i =>
    if i=adviceH then ⟨a,by omega⟩ else ⟨z.length+1-d,by omega⟩
  refine ⟨p,rfl,?_⟩
  change z.length+1-(z.length+1-d)=d
  omega

private theorem dag_counter_eq {z : List Bool} {p q : HeadPos 2 z.length}
    (hc : CV z p=CV z q) : p adviceC=q adviceC := by
  apply Fin.ext
  have hp := dag_counter_balance z p
  have hq := dag_counter_balance z q
  omega

/-- Split a list of aligned tokens at a token boundary. -/
theorem dag_tokens_append (z : List Bool) (a : ℕ) (xs ys : List AdviceDagToken) :
    AdviceTokensAt z a (xs++ys) ↔
      AdviceTokensAt z a xs ∧ AdviceTokensAt z (a+4*xs.length) ys := by
  induction xs generalizing a with
  | nil => exact ⟨fun h => ⟨.nil _,h⟩,fun h => h.2⟩
  | cons t ts ih =>
      rw [List.cons_append,adviceTokensAt_cons_iff,adviceTokensAt_cons_iff,ih]
      have he : a+4+4*ts.length=a+4*(t::ts).length := by
        simp only [List.length_cons]
        omega
      rw [he]
      exact and_assoc.symm

private theorem dag_bits_prefix (pre bs tail : List Bool) :
    AdviceBitsAt (pre++(bs++tail)) (pre.length+1) bs := by
  induction bs generalizing pre with
  | nil => trivial
  | cons b bs ih =>
      have hb : AdviceBitAt (pre++((b::bs)++tail)) (pre.length+1) b := by
        refine ⟨by simp only [List.length_append,List.length_cons]; omega,?_⟩
        have hr := adviceDag_suffix_read pre (b::(bs++tail)) ⟨0,by simp⟩
        exact congrArg headMarkInput hr
      have ht := ih (pre++[b])
      have he : (pre++[b])++(bs++tail)=pre++((b::bs)++tail) := by
        simp only [List.append_assoc,List.cons_append,List.nil_append]
      rw [he] at ht
      simp only [List.length_append,List.length_cons,List.length_nil] at ht
      exact ⟨hb,ht⟩

/-- Every encoded token is aligned after the preceding encoded prefix. -/
theorem dag_tokens_encoded (pre ts : List AdviceDagToken) (w : List Bool) :
    AdviceTokensAt (adviceDagEncode (pre++ts)++w) (1+4*pre.length) ts := by
  apply (adviceTokensAt_encode_iff _ _ _).mpr
  rw [adviceDagEncode_append,List.append_assoc]
  have hb := dag_bits_prefix (adviceDagEncode pre) (adviceDagEncode ts) w
  rw [adviceDagEncode_length] at hb
  change AdviceBitsAt (adviceDagEncode pre++(adviceDagEncode ts++w))
    (4*pre.length+1) (adviceDagEncode ts) at hb
  rw [show 4*pre.length+1=1+4*pre.length by omega] at hb
  exact hb

private theorem dag_bits_bound (z : List Bool) (a : ℕ) (bs : List Bool)
    (h : AdviceBitsAt z a bs) (ha : a≤z.length+1) : a+bs.length≤z.length+1 := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
      obtain ⟨hb,ht⟩ := h
      obtain ⟨hl,hi,_⟩ := (adviceBitAt_index_iff z a b).mp hb
      have hh := ih (a+1) ht (by omega)
      simp only [List.length_cons]
      omega

/-- Aligned tokens end no later than the right endmarker. -/
theorem dag_tokens_bound {z : List Bool} {a : ℕ} {ts : List AdviceDagToken}
    (ht : AdviceTokensAt z a ts) (ha : a≤z.length+1) :
    a+4*ts.length≤z.length+1 := by
  have hb := dag_bits_bound z a _ ((adviceTokensAt_encode_iff z a ts).mp ht) ha
  rw [adviceDagEncode_length] at hb
  exact hb

private theorem dag_token_bound {z : List Bool} {a : ℕ} {t : AdviceDagToken}
    (ht : AdviceTokenAt z a t) : a+4≤z.length+1 := by
  have ha : a≤z.length+1 := by
    cases t <;> (have hb := ht.1; obtain ⟨hl,hi,_⟩ := (adviceBitAt_index_iff z a _).mp hb; omega)
  have hb := dag_bits_bound z a (adviceDagTokenCode t) ht ha
  rw [adviceDagTokenCode_length] at hb
  exact hb

/-- The start field and the subsequent record list are aligned on the tape. -/
theorem dag_header_records {n : ℕ} (B : HolzerDagProgram n) (w : List Bool) :
    AdviceTokensAt (adviceDagCode B++w) 1 (adviceDagField B.start.val) ∧
      AdviceRecordsAt (adviceDagCode B++w) (dagFirstRecord B) (adviceDagRecords B) := by
  have ht := dag_tokens_encoded [] (adviceDagTokens B) w
  change AdviceTokensAt (adviceDagCode B++w) 1 (adviceDagTokens B) at ht
  unfold adviceDagTokens adviceDagPrefixTokens at ht
  rw [List.append_assoc] at ht
  have hs := (dag_tokens_append _ 1 _ _).mp ht
  rw [adviceDagField_length] at hs
  exact hs

/-- A known token has an actual read and preserves the counter. -/
theorem dag_read_exists (z : List Bool) (p : HeadPos 2 z.length)
    (t : AdviceDagToken) (ht : AdviceTokenAt z (dagScanCell p) t) :
    ∃ q, HeadExec z readToken p (some t) q ∧
      DagAccessAt z q (dagScanCell p+4) (CV z p) := by
  have hc := dag_counter_balance z p
  obtain ⟨q,hq,hv⟩ := dag_access_exists z _ (CV z p) (dag_token_bound ht) (by omega)
  exact ⟨q,(readToken_on_token_iff z p q t _ ht).mpr ⟨rfl,hq,dag_counter_eq hv⟩,hq,hv⟩

/-- A known unary field can always be skipped. -/
theorem dag_skip_exists (z : List Bool) (k : ℕ) (p : HeadPos 2 z.length)
    (ht : AdviceTokensAt z (dagScanCell p) (adviceDagField k)) :
    ∃ q, HeadExec z skipField p () q ∧ DagAccessAt z q (dagScanCell p+4*(k+1)) (CV z p) := by
  have hb := dag_tokens_bound ht (Nat.le_of_lt_succ (p adviceH).isLt)
  rw [adviceDagField_length] at hb
  have hc := dag_counter_balance z p
  obtain ⟨q,hq,hv⟩ := dag_access_exists z _ (CV z p) hb (by omega)
  exact ⟨q,(skipField_iff z k p q ht).mpr ⟨hq,dag_counter_eq hv⟩,hq,hv⟩

/-- A known unary field is loadable into a zero counter. -/
theorem dag_load_exists (z : List Bool) (k : ℕ) (p : HeadPos 2 z.length)
    (ht : AdviceTokensAt z (dagScanCell p) (adviceDagField k)) (hz : CV z p=0) :
    ∃ q, HeadExec z loadField p () q ∧ DagAccessAt z q (dagScanCell p+4*(k+1)) k := by
  have hb := dag_tokens_bound ht (Nat.le_of_lt_succ (p adviceH).isLt)
  rw [adviceDagField_length] at hb
  have hc := dag_counter_balance z p
  obtain ⟨q,hq,hv⟩ := dag_access_exists z _ k hb (by omega)
  exact ⟨q,(loadField_iff z k p q ht).mpr ⟨hq,by omega,by omega⟩,hq,hv⟩

/-- Rewinding C preserves the physical scan coordinate. -/
theorem dag_rewind_counter (z : List Bool) (p : HeadPos 2 z.length) :
    ∃ q, HeadExec z rewindC p () q ∧ DagAccessAt z q (dagScanCell p) 0 := by
  obtain ⟨q,hq,hv⟩ := dag_access_exists z (dagScanCell p) 0
    (Nat.le_of_lt_succ (p adviceH).isLt) (by omega)
  exact ⟨q,(rewindC_iff z p q).mpr ⟨Fin.ext hq,hv⟩,hq,hv⟩

private theorem dag_rewind_scan (z : List Bool) (p : HeadPos 2 z.length) :
    ∃ q, HeadExec z rewindH p () q ∧ DagAccessAt z q 0 (CV z p) := by
  have hc := dag_counter_balance z p
  obtain ⟨q,hq,hv⟩ := dag_access_exists z 0 (CV z p) (by omega) (by omega)
  exact ⟨q,(rewindH_iff z p q).mpr ⟨hq,dag_counter_eq hv⟩,hq,hv⟩

def dagRight : HeadProg 2 Unit := .act (headMoveAt adviceH .right)

private theorem dag_right_from_left (z : List Bool) (p : HeadPos 2 z.length)
    (hp : dagScanCell p=0) :
    ∃ q, HeadExec z dagRight p () q ∧ DagAccessAt z q 1 (CV z p) := by
  have hc := dag_counter_balance z p
  obtain ⟨q,hq,hv⟩ := dag_access_exists z 1 (CV z p) (by omega) (by omega)
  refine ⟨q,(headExec_moveAt_iff z adviceH .right p q).mpr ⟨?_,?_⟩,hq,hv⟩
  · intro i hi
    fin_cases i
    · exact (hi (by simp)).elim
    · exact dag_counter_eq hv
  · change (dagScanCell q : ℤ)=(dagScanCell p : ℤ)+HolzerOffset .right
    simp only [HolzerOffset]
    omega

/-- The origin is cell one, not the left marker; initialize by loading
the header with a zero counter (Holzer, Theorem 24). -/
def dagInit : HeadProg 2 Unit := headSeq rewindC loadField

/-- Restore the scan head to the first record without changing the counter. -/
def dagReset : HeadProg 2 Unit := headSeq rewindH (headSeq dagRight skipField)

/-- Consume the key terminator after successful search, reaching the body tag. -/
def dagSeek : HeadProg 2 Unit := headSeq searchRecord skipField

/-- Initialization has globally deterministic syntax. -/
theorem dagInit_det : HeadDet dagInit := headSeq_det rewindC_det loadField_det

/-- The header reset has globally deterministic syntax. -/
theorem dagReset_det : HeadDet dagReset :=
  headSeq_det rewindH_det (headSeq_det (HeadDet.act _) skipField_det)

/-- The record-body search has globally deterministic syntax. -/
theorem dagSeek_det : HeadDet dagSeek := headSeq_det searchRecord_det skipField_det

/-- The initial program loads the start node and reaches the first record. -/
theorem dag_init_exists {n : ℕ} (B : HolzerDagProgram n) (w : List Bool) :
    ∃ q, HeadExec (adviceDagCode B++w) dagInit
      (headOrigin 2 (adviceDagCode B++w).length) () q ∧ DagAccessReady B w B.start q := by
  let z := adviceDagCode B++w
  let p := headOrigin 2 z.length
  obtain ⟨u,hu,hh,hc⟩ := dag_rewind_counter z p
  change dagScanCell u=1 at hh
  have ht : AdviceTokensAt z (dagScanCell u) (adviceDagField B.start.val) := by
    rw [hh]
    exact (dag_header_records B w).1
  obtain ⟨q,hq,hqh,hqc⟩ := dag_load_exists z _ u ht hc
  refine ⟨q,HeadExec.bind hu hq,?_,hqc⟩
  change dagScanCell q=1+4*(B.start.val+1)
  rw [hqh,hh]

/-- The reset has an actual execution with exact restored scan coordinate. -/
theorem dag_reset_exists {n : ℕ} (B : HolzerDagProgram n) (w : List Bool)
    (p : HeadPos 2 (adviceDagCode B++w).length) :
    ∃ q, HeadExec (adviceDagCode B++w) dagReset p () q ∧
      DagAccessAt (adviceDagCode B++w) q (dagFirstRecord B) (CV (adviceDagCode B++w) p) := by
  let z := adviceDagCode B++w
  obtain ⟨u,hu,hh,hc⟩ := dag_rewind_scan z p
  obtain ⟨v,hv,hvh,hvc⟩ := dag_right_from_left z u hh
  have ht : AdviceTokensAt z (dagScanCell v) (adviceDagField B.start.val) := by
    rw [hvh]
    exact (dag_header_records B w).1
  obtain ⟨q,hq,hqh,hqc⟩ := dag_skip_exists z _ v ht
  refine ⟨q,HeadExec.bind hu (HeadExec.bind hv hq),?_,hqc.trans (hvc.trans hc)⟩
  change dagScanCell q=1+4*(B.start.val+1)
  rw [hqh,hvh]

private theorem dag_first_key (rs : List AdviceDagRecord) (k : ℕ)
    (h : ∃ r∈rs, r.key=k) :
    ∃ pre r suf, rs=pre++r::suf ∧ r.key=k ∧ ∀ s∈pre, s.key≠k := by
  induction rs with
  | nil => obtain ⟨r,hr,_⟩ := h; simp at hr
  | cons r rs ih =>
      by_cases he : r.key=k
      · exact ⟨[],r,rs,rfl,he,by simp⟩
      · have ht : ∃ s∈rs, s.key=k := by
          obtain ⟨s,hs,hk⟩ := h
          rcases List.mem_cons.mp hs with hsr | hs
          · rw [hsr] at hk
            exact (he hk).elim
          · exact ⟨s,hs,hk⟩
        obtain ⟨pre,s,suf,hl,hk,hn⟩ := ih ht
        refine ⟨r::pre,s,suf,congrArg (List.cons r) hl,hk,?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact he
        · exact hn t ht

private theorem dag_record_mem {n : ℕ} (B : HolzerDagProgram n) (v : Fin B.size) :
    adviceDagRecordAt B v ∈ adviceDagRecords B := by
  unfold adviceDagRecords
  exact List.mem_ofFn.mpr ⟨v,rfl⟩

/-- Successful lookup consumes the delimiter, reaches the body tag and
clears the counter. The witness is independent of future branching. -/
theorem dag_seek_exists {n : ℕ} (B : HolzerDagProgram n) (w : List Bool)
    (v : Fin B.size) (p : HeadPos 2 (adviceDagCode B++w).length) (hp : DagAccessReady B w v p) :
    ∃ q, HeadExec (adviceDagCode B++w) dagSeek p () q ∧
      AdviceTokensAt (adviceDagCode B++w) (dagScanCell q)
        (adviceDagBodyTokens (adviceDagNodeBody (B.nodes v))) ∧ CV (adviceDagCode B++w) q=0 := by
  let z := adviceDagCode B++w
  obtain ⟨hph,hpc⟩ := hp
  change CV z p=v.val at hpc
  have hm := dag_record_mem B v
  have hu := adviceDagRecords_keys_unique B
  obtain ⟨pre,r,suf,hl,hk,hn⟩ :=
    dag_first_key (adviceDagRecords B) v.val ⟨adviceDagRecordAt B v,hm,rfl⟩
  have hrm : r ∈ adviceDagRecords B := by rw [hl]; simp
  have hre : r=adviceDagRecordAt B v := hu hrm hm hk
  subst r
  have ht := (dag_header_records B w).2
  have hsplit : AdviceTokensAt z (dagFirstRecord B)
      (pre.flatMap adviceDagRecordTokens ++
        (adviceDagRecordTokens (adviceDagRecordAt B v)++
          (suf.flatMap adviceDagRecordTokens++[.endMark]))) := by
    unfold AdviceRecordsAt at ht
    rw [hl] at ht
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using ht
  obtain ⟨_,htail⟩ := (dag_tokens_append z (dagFirstRecord B) _ _).mp hsplit
  let a := dagFirstRecord B+4*(pre.flatMap adviceDagRecordTokens).length
  obtain ⟨hr,_⟩ := (dag_tokens_append z a _ _).mp htail
  change AdviceTokensAt z a (.record::(adviceDagField v.val++
    adviceDagBodyTokens (adviceDagNodeBody (B.nodes v)))) at hr
  have hf := ((adviceTokensAt_cons_iff z a .record _).mp hr).2
  rw [adviceDagField,List.append_assoc] at hf
  have hb := ((dag_tokens_append z (a+4) (List.replicate v.val .u)
    (.f::adviceDagBodyTokens (adviceDagNodeBody (B.nodes v)))).mp hf).2
  rw [List.length_replicate] at hb
  obtain ⟨hF,hbody⟩ := (adviceTokensAt_cons_iff z _ .f _).mp hb
  have hbound := dag_token_bound hF
  obtain ⟨u,huh,huc⟩ := dag_access_exists z (a+4+4*v.val) 0 (by omega) (by omega)
  have hsearch : HeadExec z searchRecord p () u := by
    apply (searchRecord_iff z (dagFirstRecord B) (adviceDagRecords B) p u
      (dag_header_records B w).2 hu hph).mpr
    refine ⟨pre,adviceDagRecordAt B v,suf,hl,hpc.symm,?_,huh,huc⟩
    intro s hs
    rw [hpc]
    exact hn s hs
  have hfield : AdviceTokensAt z (dagScanCell u) (adviceDagField 0) := by
    rw [huh]
    exact .cons hF (.nil _)
  obtain ⟨q,hq,hqh,hqc⟩ := dag_skip_exists z 0 u hfield
  refine ⟨q,HeadExec.bind hsearch hq,?_,hqc.trans huc⟩
  rw [hqh,huh]
  exact hbody

/-- A right-distance query observes the corresponding unmodified input bit. -/
theorem dag_query_symbol (w : List Bool) (B : HolzerDagProgram w.length)
    (i : Fin w.length) (p : HeadPos 2 (adviceDagCode B++w).length)
    (hc : CV (adviceDagCode B++w) p=w.length-i.val) :
    headMarkInput (HolzerRead (adviceDagCode B++w) (p adviceC))=.bit (HolzerBPInput w i) := by
  have hb := dag_counter_balance (adviceDagCode B++w) p
  have hi := i.isLt
  have hlen := List.length_append (as := adviceDagCode B) (bs := w)
  have he : (p adviceC).val=(adviceDagCode B).length+i.val+1 := by omega
  have hp : p adviceC=⟨(adviceDagCode B).length+i.val+1,by rw [List.length_append]; omega⟩ :=
    Fin.ext he
  rw [hp]
  exact congrArg headMarkInput (adviceDag_suffix_read (adviceDagCode B) w i)

end Agafonov.Holzer

