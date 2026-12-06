module
public import Agafonov.Holzer.AdviceDagAccess
public import Agafonov.Holzer.HeadProgramNumbering
public import Mathlib.Data.Fintype.Option
@[expose] public section

/-! # The two-head interpreter
Holzer (2002), Theorem 24. Each iteration implements exactly one
DAG edge, or accepts on an accept tag. The finite program has no
dependence on the size of the encoded program. -/
namespace Agafonov.Holzer
open Logspace Relation
local notation "CV" => adviceCounterValue

def dagSelect (b : Bool) : HeadProg 2 Unit :=
  if b then headSeq skipField loadField else loadField

private theorem dagSelect_det (b : Bool) : HeadDet (dagSelect b) := by
  cases b
  · exact loadField_det
  · exact headSeq_det skipField_det loadField_det

private theorem dag_select_exists (z : List Bool) (p : HeadPos 2 z.length)
    (l r : ℕ) (b : Bool)
    (ht : AdviceTokensAt z (dagScanCell p) (adviceDagField l++adviceDagField r))
    (hc : CV z p=0) :
    ∃ q, HeadExec z (dagSelect b) p () q ∧ CV z q=(if b then r else l) := by
  obtain ⟨hl,hr⟩ := (dag_tokens_append z (dagScanCell p) _ _).mp ht
  cases b with
  | false =>
      obtain ⟨q,hq,_,hv⟩ := dag_load_exists z l p hl hc
      exact ⟨q,hq,hv⟩
  | true =>
      obtain ⟨u,hu,huh,huc⟩ := dag_skip_exists z l p hl
      rw [adviceDagField_length,← huh] at hr
      obtain ⟨q,hq,_,hv⟩ := dag_load_exists z r u hr (huc.trans hc)
      exact ⟨q,HeadExec.bind hu hq,hv⟩

def dagQuery : HeadProg 2 Unit :=
  headSeq loadField (headBind (.read adviceC) fun s =>
    match s with
    | .bit b => headSeq rewindC (dagSelect b)
    | _ => .fail)

private theorem dagQuery_det : HeadDet dagQuery := by
  unfold dagQuery
  apply headSeq_det loadField_det
  apply HeadDet.bind (HeadDet.read adviceC)
  intro s
  cases s with
  | bit b => exact headSeq_det rewindC_det (dagSelect_det b)
  | _ => exact HeadDet.fail

private theorem dag_query_exists (w : List Bool) (B : HolzerDagProgram w.length)
    (i : Fin w.length) (l r : ℕ) (p : HeadPos 2 (adviceDagCode B++w).length)
    (ht : AdviceTokensAt (adviceDagCode B++w) (dagScanCell p)
      (adviceDagField (w.length-i.val)++(adviceDagField l++adviceDagField r)))
    (hc : CV (adviceDagCode B++w) p=0) :
    ∃ q, HeadExec (adviceDagCode B++w) dagQuery p () q ∧
      CV (adviceDagCode B++w) q=(if HolzerBPInput w i then r else l) := by
  let z := adviceDagCode B++w
  obtain ⟨hf,htail⟩ := (dag_tokens_append z (dagScanCell p) _ _).mp ht
  obtain ⟨u,hu,huh,huc⟩ := dag_load_exists z _ p hf hc
  rw [adviceDagField_length,← huh] at htail
  have hread : HeadExec z (.read adviceC) u (.bit (HolzerBPInput w i)) u :=
    (headExec_read_iff z adviceC u u _).mpr ⟨(dag_query_symbol w B i u huc).symm,rfl⟩
  obtain ⟨t,ht',hth,htc⟩ := dag_rewind_counter z u
  have hfields : AdviceTokensAt z (dagScanCell t) (adviceDagField l++adviceDagField r) := by
    rw [hth]
    exact htail
  obtain ⟨q,hq,hv⟩ := dag_select_exists z t l r (HolzerBPInput w i) hfields htc
  exact ⟨q,HeadExec.bind hu (HeadExec.bind hread (HeadExec.bind ht' hq)),hv⟩

private theorem dag_counter_result {z : List Bool} {P : HeadProg 2 Unit}
    {p : HeadPos 2 z.length} {k : ℕ} (hdet : HeadDet P)
    (hex : ∃ q, HeadExec z P p () q ∧ CV z q=k) (d : ℕ) :
    (∃ q, HeadExec z P p () q ∧ CV z q=d) ↔ k=d := by
  obtain ⟨u,hu,hv⟩ := hex
  constructor
  · rintro ⟨q,hq,hd⟩
    have he := (headExec_det_unique hq hdet () u hu).2
    rw [he] at hd
    exact hv.symm.trans hd
  · intro he
    exact ⟨u,hu,hv.trans he⟩

private theorem dag_pick_iff {ρ : Type} (z : List Bool) (S : Finset ρ)
    (p q : HeadPos 2 z.length) (r : ρ) :
    HeadExec z (.pick S) p r q ↔ r∈S ∧ q=p := by
  constructor
  · intro h
    cases h
    exact ⟨by assumption,rfl⟩
  · rintro ⟨hm,rfl⟩
    exact HeadExec.pick _ hm

private theorem dag_fail_noexec {ρ : Type} {z : List Bool}
    {p q : HeadPos 2 z.length} {r : ρ}
    (h : HeadExec z (.fail : HeadProg 2 ρ) p r q) : False := by
  cases h

def dagSplit : HeadProg 2 Unit :=
  headBind (.pick (Finset.univ : Finset Bool)) dagSelect

private theorem dag_split_result (z : List Bool) (p : HeadPos 2 z.length)
    (l r d : ℕ)
    (ht : AdviceTokensAt z (dagScanCell p) (adviceDagField l++adviceDagField r))
    (hc : CV z p=0) :
    (∃ q, HeadExec z dagSplit p () q ∧ CV z q=d) ↔ l=d ∨ r=d := by
  constructor
  · rintro ⟨q,hq,hv⟩
    obtain ⟨b,u,hb,hu⟩ := (headExec_bind_iff z _ dagSelect p q ()).mp hq
    have he := ((dag_pick_iff z Finset.univ p u b).mp hb).2
    subst u
    have hh := (dag_counter_result (dagSelect_det b) (dag_select_exists z p l r b ht hc) d).mp ⟨q,hu,hv⟩
    cases b
    · exact Or.inl hh
    · exact Or.inr hh
  · rintro (hl | hr)
    · obtain ⟨q,hq,hv⟩ := dag_select_exists z p l r false ht hc
      exact ⟨q,HeadExec.bind (HeadExec.pick p (Finset.mem_univ false)) hq,hv.trans hl⟩
    · obtain ⟨q,hq,hv⟩ := dag_select_exists z p l r true ht hc
      exact ⟨q,HeadExec.bind (HeadExec.pick p (Finset.mem_univ true)) hq,hv.trans hr⟩

def dagNext (det : Bool) : Option AdviceDagToken → HeadProg 2 Unit
  | some .query => dagQuery
  | some .relay => loadField
  | some .split => if det then .fail else dagSplit
  | _ => .fail

private theorem dagNext_det (t : Option AdviceDagToken) : HeadDet (dagNext true t) := by
  cases t with
  | none => exact HeadDet.fail
  | some t =>
      cases t with
      | query => exact dagQuery_det
      | relay => exact loadField_det
      | _ => exact HeadDet.fail

private theorem dag_value_eq {b : ℕ} (v : Fin b) (d : ℕ) :
    (∃ u : Fin b, u=v ∧ u.val=d) ↔ v.val=d := by
  constructor
  · rintro ⟨u,rfl,h⟩
    exact h
  · intro h
    exact ⟨v,rfl,h⟩

private theorem dag_next_iff (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (v : Fin B.size) (p : HeadPos 2 (adviceDagCode B++w).length) (d : ℕ)
    (hd : det=true → HolzerDagDeterministic B)
    (ht : AdviceTokensAt (adviceDagCode B++w) (dagScanCell p)
      (adviceDagFields (adviceDagBodyFields (adviceDagNodeBody (B.nodes v)))))
    (hc : CV (adviceDagCode B++w) p=0) :
    (∃ q, HeadExec (adviceDagCode B++w)
      (dagNext det (some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v))))) p () q ∧
      CV (adviceDagCode B++w) q=d) ↔
      ∃ u, HolzerDagStep B (HolzerBPInput w) v u ∧ u.val=d := by
  let z := adviceDagCode B++w
  generalize hn : B.nodes v = node at ht ⊢
  cases node with
  | query i l r =>
      change AdviceTokensAt z (dagScanCell p)
        (adviceDagField (w.length-i.val)++(adviceDagField l.val++(adviceDagField r.val++[]))) at ht
      rw [List.append_nil] at ht
      change (∃ q, HeadExec z dagQuery p () q ∧ CV z q=d) ↔ _
      rw [dag_counter_result dagQuery_det (dag_query_exists w B i l.val r.val p ht hc) d]
      simp only [HolzerDagStep,hn,dag_value_eq]
      cases HolzerBPInput w i <;> rfl
  | relay a =>
      change AdviceTokensAt z (dagScanCell p) (adviceDagField a.val++[]) at ht
      rw [List.append_nil] at ht
      obtain ⟨q,hq,_,hv⟩ := dag_load_exists z a.val p ht hc
      change (∃ q, HeadExec z loadField p () q ∧ CV z q=d) ↔ _
      rw [dag_counter_result loadField_det ⟨q,hq,hv⟩ d]
      simp only [HolzerDagStep,hn,dag_value_eq]
  | split l r =>
      cases det with
      | true =>
          have hf := hd rfl v
          simp only [hn] at hf
      | false =>
          change AdviceTokensAt z (dagScanCell p) (adviceDagField l.val++(adviceDagField r.val++[])) at ht
          rw [List.append_nil] at ht
          change (∃ q, HeadExec z dagSplit p () q ∧ CV z q=d) ↔ _
          rw [dag_split_result z p l.val r.val d ht hc]
          simp only [HolzerDagStep,hn]
          constructor
          · rintro (hl | hr)
            · exact ⟨l,Or.inl rfl,hl⟩
            · exact ⟨r,Or.inr rfl,hr⟩
          · rintro ⟨u,hu,hv⟩
            rcases hu with rfl | rfl
            · exact Or.inl hv
            · exact Or.inr hv
  | accept =>
      change (∃ q, HeadExec z (.fail : HeadProg 2 Unit) p () q ∧ CV z q=d) ↔ _
      constructor
      · rintro ⟨q,hq,_⟩
        exact (dag_fail_noexec hq).elim
      · rintro ⟨u,hu,_⟩
        simp only [HolzerDagStep,hn] at hu
  | reject =>
      change (∃ q, HeadExec z (.fail : HeadProg 2 Unit) p () q ∧ CV z q=d) ↔ _
      constructor
      · rintro ⟨q,hq,_⟩
        exact (dag_fail_noexec hq).elim
      · rintro ⟨u,hu,_⟩
        simp only [HolzerDagStep,hn] at hu

def dagEnter : HeadProg 2 (Option AdviceDagToken) := headSeq dagSeek readToken

private theorem dagEnter_det : HeadDet dagEnter := headSeq_det dagSeek_det readToken_det

private theorem dag_enter_exists (w : List Bool) (B : HolzerDagProgram w.length)
    (v : Fin B.size) (p : HeadPos 2 (adviceDagCode B++w).length)
    (hp : DagAccessReady B w v p) :
    ∃ q, HeadExec (adviceDagCode B++w) dagEnter p
      (some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v)))) q ∧
      AdviceTokensAt (adviceDagCode B++w) (dagScanCell q)
        (adviceDagFields (adviceDagBodyFields (adviceDagNodeBody (B.nodes v)))) ∧
      CV (adviceDagCode B++w) q=0 := by
  let z := adviceDagCode B++w
  obtain ⟨u,hu,ht,hc⟩ := dag_seek_exists B w v p hp
  obtain ⟨htag,hfields⟩ := (adviceTokensAt_cons_iff z (dagScanCell u) _ _).mp ht
  obtain ⟨q,hq,hqh,hqc⟩ := dag_read_exists z u _ htag
  refine ⟨q,HeadExec.bind hu hq,?_,hqc.trans hc⟩
  rw [hqh]
  exact hfields

def dagDispatch (det : Bool) (t : Option AdviceDagToken) :
    HeadProg 2 (Unit⊕Bool) :=
  if t=some .accept then .ret (.inr true)
  else headSeq (dagNext det t) (headSeq dagReset (.ret (.inl ())))

/-- One interpreter iteration (Holzer, Theorem 24). -/
def dagRound (det : Bool) (_ : Unit) : HeadProg 2 (Unit⊕Bool) :=
  headBind dagEnter (dagDispatch det)

/-- The deterministic interpreter has deterministic round syntax on all tapes. -/
theorem dagRound_det : HeadDet (dagRound true ()) := by
  unfold dagRound
  apply HeadDet.bind dagEnter_det
  intro t
  unfold dagDispatch
  by_cases ht : t=some .accept
  · rw [ite_eq_left ht]
    exact HeadDet.ret _
  · rw [ite_eq_right ht]
    exact headSeq_det (dagNext_det t) (headSeq_det dagReset_det (HeadDet.ret _))

private theorem dag_accept_tag {n b : ℕ} (node : HolzerDagNode n b) :
    adviceDagBodyTag (adviceDagNodeBody node)=.accept ↔ node=.accept := by
  cases node <;> simp [adviceDagNodeBody,adviceDagBodyTag]

private theorem dag_round_sound (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (hd : det=true → HolzerDagDeterministic B) (v : Fin B.size)
    (p q : HeadPos 2 (adviceDagCode B++w).length) (hp : DagAccessReady B w v p)
    (s : Unit⊕Bool) (h : HeadExec (adviceDagCode B++w) (dagRound det ()) p s q) :
    (s=.inl () ∧ ∃ u, HolzerDagStep B (HolzerBPInput w) v u ∧ DagAccessReady B w u q) ∨
      (s=.inr true ∧ B.nodes v=.accept) := by
  let z := adviceDagCode B++w
  obtain ⟨u,hu,ht,hc⟩ := dag_enter_exists w B v p hp
  obtain ⟨tag,t,hh,hx⟩ := (headExec_bind_iff z dagEnter (dagDispatch det) p q s).mp h
  obtain ⟨he,htp⟩ := headExec_det_unique hh dagEnter_det _ u hu
  rw [he,htp] at hx
  by_cases ha : B.nodes v=.accept
  · have htag : some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v)))=some .accept :=
      congrArg some ((dag_accept_tag _).mpr ha)
    rw [dagDispatch,ite_eq_left htag] at hx
    exact Or.inr ⟨((headExec_ret_iff z _ s u q).mp hx).1,ha⟩
  · have htag : some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v)))≠some .accept :=
      fun e => ha ((dag_accept_tag _).mp (Option.some.inj e))
    rw [dagDispatch,ite_eq_right htag] at hx
    obtain ⟨y,hy,hf⟩ := (headExec_seq_iff z _ _ u q s).mp hx
    obtain ⟨a,hr,hr'⟩ := (headExec_seq_iff z dagReset _ y q s).mp hf
    obtain ⟨hs,hqa⟩ := (headExec_ret_iff z _ s a q).mp hr'
    obtain ⟨v',hv',hval⟩ := (dag_next_iff det w B v u (CV z y) hd ht hc).mp ⟨y,hy,rfl⟩
    obtain ⟨q',hq',hqh,hqc⟩ := dag_reset_exists B w y
    have heq := (headExec_det_unique hr dagReset_det () q' hq').2
    refine Or.inl ⟨hs,v',hv',?_⟩
    rw [hqa,heq]
    exact ⟨hqh,hqc.trans hval.symm⟩

private theorem dag_round_step (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (hd : det=true → HolzerDagDeterministic B) (v v' : Fin B.size)
    (p : HeadPos 2 (adviceDagCode B++w).length) (hp : DagAccessReady B w v p)
    (hs : HolzerDagStep B (HolzerBPInput w) v v') :
    ∃ q, HeadExec (adviceDagCode B++w) (dagRound det ()) p (.inl ()) q ∧
      DagAccessReady B w v' q := by
  let z := adviceDagCode B++w
  obtain ⟨u,hu,ht,hc⟩ := dag_enter_exists w B v p hp
  obtain ⟨y,hy,hval⟩ := (dag_next_iff det w B v u v'.val hd ht hc).mpr ⟨v',hs,rfl⟩
  have ha : B.nodes v≠.accept := by
    intro h
    simp only [HolzerDagStep,h] at hs
  have htag : some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v)))≠some .accept :=
    fun e => ha ((dag_accept_tag _).mp (Option.some.inj e))
  obtain ⟨q,hq,hqh,hqc⟩ := dag_reset_exists B w y
  have hr : HeadExec z (dagDispatch det (some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v)))))
      u (.inl ()) q := by
    rw [dagDispatch,ite_eq_right htag]
    exact HeadExec.bind hy (HeadExec.bind hq (HeadExec.ret _ q))
  exact ⟨q,HeadExec.bind hu hr,hqh,hqc.trans hval⟩

/-- Exact continuation contract at a ready configuration (Theorem 24). -/
theorem dagRound_continue_iff (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (hd : det=true → HolzerDagDeterministic B) (v : Fin B.size)
    (p q : HeadPos 2 (adviceDagCode B++w).length) (hp : DagAccessReady B w v p) :
    HeadExec (adviceDagCode B++w) (dagRound det ()) p (.inl ()) q ↔
      ∃ u, HolzerDagStep B (HolzerBPInput w) v u ∧ DagAccessReady B w u q := by
  constructor
  · intro h
    rcases dag_round_sound det w B hd v p q hp _ h with ⟨_,hu⟩ | ⟨he,_⟩
    · exact hu
    · cases he
  · rintro ⟨u,hu,hq⟩
    obtain ⟨t,ht,htp⟩ := dag_round_step det w B hd v u p hp hu
    have he : t=q := dag_access_ext (htp.1.trans hq.1.symm) (htp.2.trans hq.2.symm)
    rw [← he]
    exact ht

/-- An accepting return exists exactly at an accepting node (Theorem 24).
The final scan coordinate is determined by the actual tag read. -/
theorem dagRound_accept_iff (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (hd : det=true → HolzerDagDeterministic B) (v : Fin B.size)
    (p : HeadPos 2 (adviceDagCode B++w).length) (hp : DagAccessReady B w v p) :
    (∃ q, HeadExec (adviceDagCode B++w) (dagRound det ()) p (.inr true) q) ↔ B.nodes v=.accept := by
  constructor
  · rintro ⟨q,hq⟩
    rcases dag_round_sound det w B hd v p q hp _ hq with ⟨he,_⟩ | ⟨_,ha⟩
    · cases he
    · exact ha
  · intro ha
    obtain ⟨u,hu,_,_⟩ := dag_enter_exists w B v p hp
    have htag : some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v)))=some .accept :=
      congrArg some ((dag_accept_tag _).mpr ha)
    have hr : HeadExec (adviceDagCode B++w)
        (dagDispatch det (some (adviceDagBodyTag (adviceDagNodeBody (B.nodes v)))))
        u (.inr true) u := by
      rw [dagDispatch,ite_eq_left htag]
      exact HeadExec.ret _ u
    exact ⟨u,HeadExec.bind hu hr⟩

def dagLoop (det : Bool) : HeadProg 2 Bool :=
  .loop (inferInstance : Fintype Unit) (dagRound det) ()

private theorem dagLoop_det : HeadDet (dagLoop true) := by
  unfold dagLoop
  apply HeadDet.loop
  intro _
  exact dagRound_det

/-- A loop invariant is proved by induction on the finite evaluation,
with arbitrary result type to avoid dependent elimination. -/
private def dagExecFacts (z : List Bool) {ρ : Type} (P : HeadProg 2 ρ)
    (p q : HeadPos 2 z.length) : ρ → Prop :=
  match P with
  | .loop _ body s => fun r =>
      ∀ (I : _ → HeadPos 2 z.length → Prop) (J : _ → HeadPos 2 z.length → Prop),
        (∀ a b u v, I a u → HeadExec z (body a) u (.inl b) v → I b v) →
        (∀ a b u v, I a u → HeadExec z (body a) u (.inr b) v → J b v) →
        I s p → J r q
  | _ => fun _ => True

private theorem dag_exec_facts {z : List Bool} {ρ : Type} {P : HeadProg 2 ρ}
    {p q : HeadPos 2 z.length} {r : ρ} (h : HeadExec z P p r q) :
    dagExecFacts z P p q r := by
  induction h with
  | loopDone hb _ih =>
      simp only [dagExecFacts]
      intro I J _hstep hstop hu
      exact hstop _ _ _ _ hu hb
  | loopAgain hb _hr _ihb ih =>
      simp only [dagExecFacts] at ih ⊢
      intro I J hstep hstop hu
      exact ih I J hstep hstop (hstep _ _ _ _ hu hb)
  | _ => trivial

private theorem dag_loop_sound (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (hd : det=true → HolzerDagDeterministic B) (v : Fin B.size)
    (p q : HeadPos 2 (adviceDagCode B++w).length) (hp : DagAccessReady B w v p)
    (h : HeadExec (adviceDagCode B++w) (dagLoop det) p true q) :
    ∃ u, ReflTransGen (HolzerDagStep B (HolzerBPInput w)) v u ∧ B.nodes u=.accept := by
  let z := adviceDagCode B++w
  let I : Unit → HeadPos 2 z.length → Prop := fun _ t =>
    ∃ u, ReflTransGen (HolzerDagStep B (HolzerBPInput w)) v u ∧ DagAccessReady B w u t
  let J : Bool → HeadPos 2 z.length → Prop := fun _ _ =>
    ∃ u, ReflTransGen (HolzerDagStep B (HolzerBPInput w)) v u ∧ B.nodes u=.accept
  have hf := dag_exec_facts h
  have hstep : ∀ a b t t', I a t → HeadExec z (dagRound det a) t (.inl b) t' → I b t' := by
    intro a b t t' hi hs
    cases a
    cases b
    obtain ⟨u,hr,hu⟩ := hi
    obtain ⟨u',he,hu'⟩ := (dagRound_continue_iff det w B hd u t t' hu).mp hs
    exact ⟨u',hr.tail he,hu'⟩
  have hstop : ∀ a b t t', I a t → HeadExec z (dagRound det a) t (.inr b) t' → J b t' := by
    intro a b t t' hi hs
    cases a
    obtain ⟨u,hr,hu⟩ := hi
    rcases dag_round_sound det w B hd u t t' hu _ hs with ⟨he,_⟩ | ⟨_,ha⟩
    · cases he
    · exact ⟨u,hr,ha⟩
  exact hf I J hstep hstop ⟨v,.refl,hp⟩

private theorem dag_loop_prefix (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (hd : det=true → HolzerDagDeterministic B) {v u : Fin B.size}
    (p : HeadPos 2 (adviceDagCode B++w).length) (hp : DagAccessReady B w v p)
    (hr : ReflTransGen (HolzerDagStep B (HolzerBPInput w)) v u) :
    ∃ q, DagAccessReady B w u q ∧ ∀ t,
      HeadExec (adviceDagCode B++w) (dagLoop det) q true t →
      HeadExec (adviceDagCode B++w) (dagLoop det) p true t := by
  induction hr with
  | refl => exact ⟨p,hp,fun _ h => h⟩
  | tail _ hs ih =>
      obtain ⟨u,hu,hpre⟩ := ih
      obtain ⟨q,hq,hready⟩ := dag_round_step det w B hd _ _ u hu hs
      exact ⟨q,hready,fun t h => hpre t (HeadExec.loopAgain hq h)⟩

/-- The entire fixed two-head program (Theorem 24). -/
def dagInterpreter (det : Bool) : HeadProg 2 Bool := headSeq dagInit (dagLoop det)

/-- Syntactic determinism of the deterministic interpreter, even on malformed advice. -/
theorem dagInterpreter_det : HeadDet (dagInterpreter true) := headSeq_det dagInit_det dagLoop_det

/-- Successful true evaluation is precisely DAG reachability to acceptance.
Acyclicity is not needed for this relational equivalence. -/
theorem dagInterpreter_exec_iff (det : Bool) (w : List Bool) (B : HolzerDagProgram w.length)
    (hd : det=true → HolzerDagDeterministic B) :
    (∃ q, HeadExec (adviceDagCode B++w) (dagInterpreter det)
      (headOrigin 2 (adviceDagCode B++w).length) true q) ↔
      HolzerDagAccepts B (HolzerBPInput w) := by
  let z := adviceDagCode B++w
  let p := headOrigin 2 z.length
  obtain ⟨u,hu,hready⟩ := dag_init_exists B w
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨t,ht,hr⟩ := (headExec_seq_iff z dagInit (dagLoop det) p q true).mp hq
    have he := (headExec_det_unique ht dagInit_det () u hu).2
    rw [he] at hr
    exact dag_loop_sound det w B hd B.start u q hready hr
  · rintro ⟨v,hv,ha⟩
    obtain ⟨t,ht,hpre⟩ := dag_loop_prefix det w B hd u hready hv
    obtain ⟨q,hq⟩ := (dagRound_accept_iff det w B hd v t ht).mpr ha
    exact ⟨q,HeadExec.bind hu (hpre q (HeadExec.loopDone hq))⟩

/-- Compilation of the fixed interpreter proves the supplier for either flag. -/
theorem holzerDagInterpreter_holds (det : Bool) : HolzerDagInterpreterStatement det := by
  obtain ⟨C,hC⟩ := headCompile_holds 2 Bool (dagInterpreter det)
  refine ⟨C.states,headAcceptMachine C,?_,?_⟩
  · intro he
    subst det
    exact hC.2.2.1 dagInterpreter_det
  · intro n B _horder hd w hw
    subst n
    exact (headCompiledAccept_holds 2 (dagInterpreter det) C hC (adviceDagCode B++w)).trans
      (dagInterpreter_exec_iff det w B hd)

/-- Deterministic form of the interpreter supplier (Theorem 24). -/
theorem holzerDagInterpreter_det_holds : HolzerDagInterpreterStatement true :=
  holzerDagInterpreter_holds true

/-- Nondeterministic form of the interpreter supplier (Theorem 24). -/
theorem holzerDagInterpreter_nondet_holds : HolzerDagInterpreterStatement false :=
  holzerDagInterpreter_holds false

end Agafonov.Holzer

