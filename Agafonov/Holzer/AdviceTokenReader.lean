module
public import Agafonov.Holzer.AdviceDagEncoding
public import Agafonov.Holzer.HeadDigitSweep
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FinCases
@[expose] public section
/-! # Two-head token primitives for Holzer (2002), Theorem 24.
Coordinates are physical cells; alignment is relative to the supplied start. -/
namespace Agafonov.Holzer
open Logspace
abbrev adviceH : Fin 2 := 0
abbrev adviceC : Fin 2 := 1
/-- Counter value is right-marker distance (Theorem 24). -/
def adviceCounterValue (z : List Bool) (p : HeadPos 2 z.length) : ℕ :=
  z.length+1-(p adviceC).val
/-- An ordinary bit at a physical cell (Theorem 24). -/
def AdviceBitAt (z : List Bool) (a : ℕ) (b : Bool) : Prop :=
  ∃ ha : a<z.length+2, headMarkInput (HolzerRead z ⟨a,ha⟩)=.bit b
/-- Consecutive ordinary input cells spell the given bits (Theorem 24). -/
def AdviceBitsAt (z : List Bool) : ℕ → List Bool → Prop
  | _, [] => True
  | a,b::bs => AdviceBitAt z a b ∧ AdviceBitsAt z (a+1) bs
/-- A token occupies four consecutive ordinary cells (Theorem 24). -/
def AdviceTokenAt (z : List Bool) (a : ℕ) (t : AdviceDagToken) : Prop :=
  AdviceBitsAt z a (adviceDagTokenCode t)
/-- Aligned tokens at consecutive four-cell boundaries (Theorem 24). -/
inductive AdviceTokensAt (z : List Bool) : ℕ → List AdviceDagToken → Prop
  | nil (a : ℕ) : AdviceTokensAt z a []
  | cons {a : ℕ} {t : AdviceDagToken} {ts : List AdviceDagToken} :
      AdviceTokenAt z a t → AdviceTokensAt z (a+4) ts → AdviceTokensAt z a (t::ts)
private theorem bitAt_read_iff (z : List Bool) (a : Fin (z.length+2)) (b : Bool) :
    AdviceBitAt z a.val b ↔ headMarkInput (HolzerRead z a)=.bit b := by
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨a.isLt,h⟩⟩
private theorem bitAt_bounds {z : List Bool} {a : ℕ} {b : Bool}
    (h : AdviceBitAt z a b) : 0<a ∧ a≤z.length := by
  obtain ⟨ha,hh⟩ := h
  have hl : a≠0 := by
    intro he
    have hm := (headMark_left_iff z ⟨a,ha⟩).mpr he
    rw [hh] at hm
    cases hm
  have hr : a≠z.length+1 := by
    intro he
    have hm := (headMark_right_iff z ⟨a,ha⟩).mpr he
    rw [hh] at hm
    cases hm
  omega
/-- Ordinary-cell observation is precisely list indexing (Theorem 24). -/
theorem adviceBitAt_index_iff (z : List Bool) (a : ℕ) (b : Bool) :
    AdviceBitAt z a b ↔ ∃ _hl : 0<a, ∃ hi : a-1<z.length, z[a-1]'hi=b := by
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := bitAt_bounds h
    obtain ⟨ha,he⟩ := h
    have hz : a≠0 := by omega
    have hn : a≠z.length+1 := by omega
    exact ⟨hl,by omega,by simpa [HolzerRead,hz,hn,headMarkInput] using he⟩
  · rintro ⟨hl,hi,he⟩
    have ha : a<z.length+2 := by omega
    have hz : a≠0 := by omega
    have hn : a≠z.length+1 := by omega
    exact ⟨ha,by simpa [HolzerRead,hz,hn,headMarkInput] using he⟩
private theorem bitsAt_append (z : List Bool) (a : ℕ) (xs ys : List Bool) :
    AdviceBitsAt z a (xs++ys) ↔ AdviceBitsAt z a xs ∧ AdviceBitsAt z (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [AdviceBitsAt]
  | cons b bs ih =>
      change (AdviceBitAt z a b ∧ AdviceBitsAt z (a+1) (bs++ys)) ↔ (AdviceBitAt z a b ∧ AdviceBitsAt z (a+1) bs) ∧ AdviceBitsAt z (a+(b::bs).length) ys
      rw [ih]
      have he : a+1+bs.length=a+(b::bs).length := by simp only [List.length_cons]; omega
      rw [he]
      exact and_assoc.symm
/-- Inversion at the first aligned token (Theorem 24). -/
theorem adviceTokensAt_cons_iff (z : List Bool) (a : ℕ) (t : AdviceDagToken) (ts : List AdviceDagToken) :
    AdviceTokensAt z a (t::ts) ↔ AdviceTokenAt z a t ∧ AdviceTokensAt z (a+4) ts := by
  constructor
  · intro h
    cases h with
    | cons ht hs => exact ⟨ht,hs⟩
  · rintro ⟨ht,hs⟩
    exact .cons ht hs
/-- The inductive token predicate spells exactly the frozen encoding (Theorem 24). -/
theorem adviceTokensAt_encode_iff (z : List Bool) (a : ℕ) (ts : List AdviceDagToken) :
    AdviceTokensAt z a ts ↔ AdviceBitsAt z a (adviceDagEncode ts) := by
  induction ts generalizing a with
  | nil => exact ⟨fun _ => trivial,fun _ => .nil a⟩
  | cons t ts ih =>
      rw [adviceTokensAt_cons_iff,adviceDagEncode_cons,bitsAt_append,adviceDagTokenCode_length]
      change (AdviceTokenAt z a t ∧ AdviceTokensAt z (a+4) ts) ↔ (AdviceTokenAt z a t ∧ AdviceBitsAt z (a+4) (adviceDagEncode ts))
      rw [ih]
private theorem bitsAt_unique (z : List Bool) (a : ℕ) (xs ys : List Bool)
    (hx : AdviceBitsAt z a xs) (hy : AdviceBitsAt z a ys) (hlen : xs.length=ys.length) : xs=ys := by
  induction xs generalizing a ys with
  | nil => cases ys <;> simp_all
  | cons b bs ih =>
      cases ys with
      | nil => simp at hlen
      | cons c cs =>
          obtain ⟨⟨ha,hb⟩,ht⟩ := hx
          obtain ⟨⟨_ha,hc⟩,hu⟩ := hy
          have he : b=c := by
            have hcc : headMarkInput (HolzerRead z ⟨a,ha⟩)=.bit c := hc
            rw [hb] at hcc
            exact InputSymbol.bit.inj hcc
          have hlen' : bs.length=cs.length := by simp only [List.length_cons] at hlen; omega
          rw [he,ih (a+1) cs ht hu hlen']
private theorem bitsAt_bounds (z : List Bool) (a : ℕ) (bs : List Bool)
    (h : AdviceBitsAt z a bs) (hn : 0<bs.length) : 0<a ∧ a+bs.length≤z.length+1 := by
  induction bs generalizing a with
  | nil => simp at hn
  | cons b bs ih =>
      obtain ⟨hb,ht⟩ := h
      obtain ⟨hl,hr⟩ := bitAt_bounds hb
      cases bs with
      | nil => simp only [List.length_cons,List.length_nil]; omega
      | cons c cs =>
          have htail := ih (a+1) ht (by simp)
          simp only [List.length_cons] at htail ⊢
          omega
private theorem bitsAt_exists (z : List Bool) (n a : ℕ) (ha : 0<a)
    (hb : a+n≤z.length+1) : ∃ bs : List Bool, bs.length=n ∧ AdviceBitsAt z a bs := by
  induction n generalizing a with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
      have hlt : a<z.length+2 := by omega
      let x : Fin (z.length+2) := ⟨a,hlt⟩
      cases hs : headMarkInput (HolzerRead z x) with
      | leftEnd =>
          have he := (headMark_left_iff z x).mp hs
          change a=0 at he
          omega
      | rightEnd =>
          have he := (headMark_right_iff z x).mp hs
          change a=z.length+1 at he
          omega
      | bit b =>
          obtain ⟨bs,hlen,ht⟩ := ih (a+1) (by omega) (by omega)
          exact ⟨b::bs,by simp [hlen],⟨⟨hlt,hs⟩,ht⟩⟩
private theorem heads_cases (j : Fin 2) : j=adviceH ∨ j=adviceC := by
  fin_cases j <;> decide
private theorem positions_ext {n : ℕ} {p q : HeadPos 2 n}
    (hh : p adviceH=q adviceH) (hc : p adviceC=q adviceC) : p=q := by
  funext j
  rcases heads_cases j with rfl | rfl
  · exact hh
  · exact hc
private theorem frameH_iff {n : ℕ} (p q : HeadPos 2 n) : HeadFrame {adviceH} p q ↔ q adviceC=p adviceC := by
  constructor
  · intro h; exact h adviceC (by rw [Set.mem_singleton_iff]; decide)
  · intro h j hj
    rcases heads_cases j with rfl | rfl
    · exact (hj (by simp)).elim
    · exact h
private theorem frameC_iff {n : ℕ} (p q : HeadPos 2 n) : HeadFrame {adviceC} p q ↔ q adviceH=p adviceH := by
  constructor
  · intro h; exact h adviceH (by rw [Set.mem_singleton_iff]; decide)
  · intro h j hj
    rcases heads_cases j with rfl | rfl
    · exact h
    · exact (hj (by simp)).elim
/-- Scan coordinate postconditions are exactly one-head updates (Theorem 24). -/
theorem adviceScan_update_iff {n : ℕ} (p q : HeadPos 2 n) (a : ℕ) :
    ((q adviceH).val=a ∧ q adviceC=p adviceC) ↔ ∃ x : Fin (n+2), x.val=a ∧ q=headSetPos p adviceH x := by
  constructor
  · rintro ⟨hh,hc⟩
    refine ⟨q adviceH,hh,positions_ext ?_ ?_⟩
    · rw [headSetPos_self]
    · rw [headSetPos_other p adviceH adviceC _ (by decide)]; exact hc
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by rw [headSetPos_self]; exact hx,headSetPos_other p adviceH adviceC x (by decide)⟩
private theorem moveH_right_iff {z : List Bool} {p q : HeadPos 2 z.length} :
    HeadExec z (.act (headMoveAt adviceH .right)) p () q ↔ (q adviceH).val=(p adviceH).val+1 ∧ q adviceC=p adviceC := by
  rw [headExec_moveAt_iff,frameH_iff]
  constructor
  · rintro ⟨hc,hh⟩; exact ⟨by simp only [HolzerOffset] at hh; omega,hc⟩
  · rintro ⟨hh,hc⟩; exact ⟨hc,by simp only [HolzerOffset]; omega⟩
private theorem moveH_left_iff {z : List Bool} {p q : HeadPos 2 z.length} :
    HeadExec z (.act (headMoveAt adviceH .left)) p () q ↔ (q adviceH).val+1=(p adviceH).val ∧ q adviceC=p adviceC := by
  rw [headExec_moveAt_iff,frameH_iff]
  constructor
  · rintro ⟨hc,hh⟩; exact ⟨by simp only [HolzerOffset] at hh; omega,hc⟩
  · rintro ⟨hh,hc⟩; exact ⟨hc,by simp only [HolzerOffset]; omega⟩
private theorem fail_noExec {ρ : Type} {z : List Bool} {p q : HeadPos 2 z.length} {r : ρ}
    (h : HeadExec z (.fail : HeadProg 2 ρ) p r q) : False := by cases h
def readAdviceBit : HeadProg 2 Bool :=
  headBind (.read adviceH) fun s =>
    match s with
    | .bit b => headSeq (.act (headMoveAt adviceH .right)) (.ret b)
    | _ => .fail
private theorem readAdviceBit_det : HeadDet readAdviceBit := by
  unfold readAdviceBit
  apply HeadDet.bind (HeadDet.read adviceH)
  intro s
  cases s with
  | leftEnd => exact HeadDet.fail
  | rightEnd => exact HeadDet.fail
  | bit b => exact headSeq_det (HeadDet.act _) (HeadDet.ret b)
private theorem readAdviceBit_iff {z : List Bool} {p q : HeadPos 2 z.length} {b : Bool} :
    HeadExec z readAdviceBit p b q ↔ AdviceBitAt z (p adviceH).val b ∧ (q adviceH).val=(p adviceH).val+1 ∧ q adviceC=p adviceC := by
  unfold readAdviceBit
  rw [headExec_bind_iff]
  constructor
  · rintro ⟨s,u,hs,hx⟩
    obtain ⟨he,hu⟩ := (headExec_read_iff z adviceH p u s).mp hs
    subst u
    cases s with
    | leftEnd => exact (fail_noExec hx).elim
    | rightEnd => exact (fail_noExec hx).elim
    | bit c =>
        change HeadExec z (headSeq (.act (headMoveAt adviceH .right)) (.ret c)) p b q at hx
        rw [headExec_seq_iff] at hx
        obtain ⟨v,hm,hr⟩ := hx
        obtain ⟨hb,hq⟩ := (headExec_ret_iff z c b v q).mp hr
        subst b; subst q
        exact ⟨(bitAt_read_iff z (p adviceH) c).mpr he.symm,moveH_right_iff.mp hm⟩
  · rintro ⟨hb,hm⟩
    refine ⟨.bit b,p,(headExec_read_iff z adviceH p p _).mpr
      ⟨((bitAt_read_iff z (p adviceH) b).mp hb).symm,rfl⟩,?_⟩
    change HeadExec z (headSeq (.act (headMoveAt adviceH .right)) (.ret b)) p b q
    rw [headExec_seq_iff]
    exact ⟨q,moveH_right_iff.mpr hm,HeadExec.ret b q⟩
-- Fixed syntax generation, not an unbounded machine register.
def readAdviceBlock : ℕ → List Bool → HeadProg 2 (Option AdviceDagToken)
  | 0,acc => .ret (adviceDagDecodeToken acc)
  | n+1,acc => headBind readAdviceBit fun b => readAdviceBlock n (acc++[b])
private theorem readAdviceBlock_det (n : ℕ) (acc : List Bool) : HeadDet (readAdviceBlock n acc) := by
  induction n generalizing acc with
  | zero => exact HeadDet.ret _
  | succ n ih => rw [readAdviceBlock]; exact HeadDet.bind readAdviceBit_det (fun b => ih (acc++[b]))
private theorem readAdviceBlock_iff (z : List Bool) (n : ℕ) (acc : List Bool)
    (p q : HeadPos 2 z.length) (r : Option AdviceDagToken) :
    HeadExec z (readAdviceBlock n acc) p r q ↔ ∃ bs : List Bool, bs.length=n ∧ AdviceBitsAt z (p adviceH).val bs ∧ r=adviceDagDecodeToken (acc++bs) ∧ (q adviceH).val=(p adviceH).val+n ∧ q adviceC=p adviceC := by
  induction n generalizing acc p q r with
  | zero =>
      rw [readAdviceBlock,headExec_ret_iff]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨[],rfl,trivial,by simp,rfl,rfl⟩
      · rintro ⟨bs,hlen,_ht,hr,hh,hc⟩
        cases bs with
        | nil => exact ⟨by simpa only [List.append_nil] using hr,positions_ext (Fin.ext hh) hc⟩
        | cons b bs => simp at hlen
  | succ n ih =>
      rw [readAdviceBlock,headExec_bind_iff]
      constructor
      · rintro ⟨b,u,hb,ht⟩
        obtain ⟨hbit,hh,hc⟩ := readAdviceBit_iff.mp hb
        obtain ⟨bs,hlen,hat,hr,hq,hqc⟩ := (ih (acc++[b]) u q r).mp ht
        refine ⟨b::bs,by simp [hlen],⟨hbit,?_⟩,?_,by omega,hqc.trans hc⟩
        · rw [← hh]; exact hat
        · rw [List.append_assoc] at hr; exact hr
      · rintro ⟨bs,hlen,hat,hr,hq,hqc⟩
        cases bs with
        | nil => simp at hlen
        | cons b bs =>
            obtain ⟨hbit,htail⟩ := hat
            have hbound := bitAt_bounds hbit
            let u := headSetPos p adviceH ⟨(p adviceH).val+1,by omega⟩
            have huH : (u adviceH).val=(p adviceH).val+1 := by simp only [u,headSetPos_self]
            have huC : u adviceC=p adviceC := headSetPos_other p adviceH adviceC _ (by decide)
            refine ⟨b,u,readAdviceBit_iff.mpr ⟨hbit,huH,huC⟩,(ih (acc++[b]) u q r).mpr ?_⟩
            refine ⟨bs,?_,?_,?_,by omega,hqc.trans huC.symm⟩
            · simp only [List.length_cons] at hlen; omega
            · rw [huH]; exact htail
            · rw [List.append_assoc]; exact hr
/-- Four ordinary reads and advances; invalid block returns none, marker blocks (Theorem 24). -/
def readToken : HeadProg 2 (Option AdviceDagToken) := readAdviceBlock 4 []
/-- Global syntactic determinism (Theorem 24). -/
theorem readToken_det : HeadDet readToken := readAdviceBlock_det 4 []
/-- Exact block result and four-cell scan displacement (Theorem 24). -/
theorem readToken_iff (z : List Bool) (p q : HeadPos 2 z.length) (r : Option AdviceDagToken) :
    HeadExec z readToken p r q ↔ ∃ bs : List Bool, bs.length=4 ∧ AdviceBitsAt z (p adviceH).val bs ∧ r=adviceDagDecodeToken bs ∧ (q adviceH).val=(p adviceH).val+4 ∧ q adviceC=p adviceC := by
  simpa only [readToken,List.nil_append] using readAdviceBlock_iff z 4 [] p q r
/-- Execution exists iff all four cells are ordinary, even for invalid codes (Theorem 24). -/
theorem readToken_available_iff (z : List Bool) (p : HeadPos 2 z.length) :
    (∃ r q, HeadExec z readToken p r q) ↔ 0<(p adviceH).val ∧ (p adviceH).val+4≤z.length+1 := by
  constructor
  · rintro ⟨r,q,h⟩
    obtain ⟨bs,hlen,ht,_hr,_hh,_hc⟩ := (readToken_iff z p q r).mp h
    have hb := bitsAt_bounds z _ bs ht (by omega)
    omega
  · rintro ⟨hl,hr⟩
    obtain ⟨bs,hlen,ht⟩ := bitsAt_exists z 4 (p adviceH).val hl hr
    let q := headSetPos p adviceH ⟨(p adviceH).val+4,by omega⟩
    exact ⟨adviceDagDecodeToken bs,q,(readToken_iff z p q _).mpr
      ⟨bs,hlen,ht,rfl,by simp only [q,headSetPos_self],headSetPos_other p adviceH adviceC _ (by decide)⟩⟩
/-- Known token: return some t and advance only H by four (Theorem 24). -/
theorem readToken_on_token_iff (z : List Bool) (p q : HeadPos 2 z.length)
    (t : AdviceDagToken) (r : Option AdviceDagToken) (ht : AdviceTokenAt z (p adviceH).val t) :
    HeadExec z readToken p r q ↔ r=some t ∧ (q adviceH).val=(p adviceH).val+4 ∧ q adviceC=p adviceC := by
  have hcode : (adviceDagTokenCode t).length=4 := adviceDagTokenCode_length t
  rw [readToken_iff]
  constructor
  · rintro ⟨bs,hlen,hbs,hr,hh,hc⟩
    have he := bitsAt_unique z _ bs (adviceDagTokenCode t) hbs ht (hlen.trans hcode.symm)
    rw [he,adviceDagDecodeToken_code] at hr
    exact ⟨hr,hh,hc⟩
  · rintro ⟨hr,hh,hc⟩
    exact ⟨_,hcode,ht,hr.trans (adviceDagDecodeToken_code t).symm,hh,hc⟩
def backSteps : ℕ → HeadProg 2 Unit
  | 0 => .ret ()
  | n+1 => headSeq (.act (headMoveAt adviceH .left)) (backSteps n)
private theorem backSteps_det (n : ℕ) : HeadDet (backSteps n) := by
  induction n with
  | zero => exact HeadDet.ret ()
  | succ n ih => rw [backSteps]; exact headSeq_det (HeadDet.act _) ih
private theorem backSteps_iff (z : List Bool) (n : ℕ) (p q : HeadPos 2 z.length) :
    HeadExec z (backSteps n) p () q ↔ (q adviceH).val+n=(p adviceH).val ∧ q adviceC=p adviceC := by
  induction n generalizing p q with
  | zero =>
      rw [backSteps,headExec_ret_iff]
      exact ⟨fun ⟨_,h⟩ => by subst q; exact ⟨rfl,rfl⟩, fun ⟨hh,hc⟩ => ⟨rfl,positions_ext (Fin.ext hh) hc⟩⟩
  | succ n ih =>
      rw [backSteps,headExec_seq_iff]
      constructor
      · rintro ⟨u,hm,ht⟩
        obtain ⟨hu,huc⟩ := moveH_left_iff.mp hm
        obtain ⟨hv,hvc⟩ := (ih u q).mp ht
        exact ⟨by omega,hvc.trans huc⟩
      · rintro ⟨hh,hc⟩
        have hp := (p adviceH).isLt
        let u := headSetPos p adviceH ⟨(p adviceH).val-1,by omega⟩
        have hu : (u adviceH).val=(p adviceH).val-1 := by simp only [u,headSetPos_self]
        have huc : u adviceC=p adviceC := headSetPos_other p adviceH adviceC _ (by decide)
        exact ⟨u,moveH_left_iff.mpr ⟨by omega,huc⟩,(ih u q).mpr ⟨by omega,hc.trans huc.symm⟩⟩
/-- Four left moves guarded by HolzerLegal, never clipped (Theorem 24). -/
def backToken : HeadProg 2 Unit := backSteps 4
/-- Global determinism of backwards motion (Theorem 24). -/
theorem backToken_det : HeadDet backToken := backSteps_det 4
/-- Exact backwards displacement, impossible below cell four (Theorem 24). -/
theorem backToken_iff (z : List Bool) (p q : HeadPos 2 z.length) :
    HeadExec z backToken p () q ↔ (q adviceH).val+4=(p adviceH).val ∧ q adviceC=p adviceC :=
  backSteps_iff z 4 p q
/-- Read a token and restore the scan head (Theorem 24). -/
def peekToken : HeadProg 2 (Option AdviceDagToken) := headBind readToken (fun r => headSeq backToken (.ret r))
/-- Peeking is globally deterministic (Theorem 24). -/
theorem peekToken_det : HeadDet peekToken :=
  HeadDet.bind readToken_det (fun r => headSeq_det backToken_det (HeadDet.ret r))
/-- Exact decoder result with both heads restored (Theorem 24). -/
theorem peekToken_iff (z : List Bool) (p q : HeadPos 2 z.length) (r : Option AdviceDagToken) :
    HeadExec z peekToken p r q ↔ ∃ bs : List Bool, bs.length=4 ∧ AdviceBitsAt z (p adviceH).val bs ∧ r=adviceDagDecodeToken bs ∧ q=p := by
  unfold peekToken
  constructor
  · intro h
    obtain ⟨s,u,hs,hx⟩ :=
      (headExec_bind_iff z readToken (fun s => headSeq backToken (.ret s)) p q r).mp h
    obtain ⟨bs,hlen,ht,hr,hh,hc⟩ := (readToken_iff z p u s).mp hs
    rw [headExec_seq_iff] at hx
    obtain ⟨v,hv,hr'⟩ := hx
    obtain ⟨hvH,hvC⟩ := (backToken_iff z u v).mp hv
    obtain ⟨he,hq⟩ := (headExec_ret_iff z s r v q).mp hr'
    subst r; subst q
    exact ⟨bs,hlen,ht,hr,positions_ext (Fin.ext (by omega)) (hvC.trans hc)⟩
  · rintro ⟨bs,hlen,ht,hr,hqp⟩
    subst q
    have hb := bitsAt_bounds z _ bs ht (by omega)
    let u := headSetPos p adviceH ⟨(p adviceH).val+4,by omega⟩
    have huH : (u adviceH).val=(p adviceH).val+4 := by simp only [u,headSetPos_self]
    have huC : u adviceC=p adviceC := headSetPos_other p adviceH adviceC _ (by decide)
    have hread : HeadExec z readToken p r u :=
      (readToken_iff z p u r).mpr ⟨bs,hlen,ht,hr,huH,huC⟩
    have hback : HeadExec z (headSeq backToken (.ret r)) u r p := by
      rw [headExec_seq_iff]
      exact ⟨p,(backToken_iff z u p).mpr ⟨huH.symm,huC.symm⟩,HeadExec.ret r p⟩
    exact (headExec_bind_iff z readToken (fun s => headSeq backToken (.ret s)) p p r).mpr
      ⟨r,u,hread,hback⟩
def tally (load : Bool) : HeadProg 2 Unit :=
  if load then .act (headMoveAt adviceC .left) else .ret ()
private theorem tally_det (load : Bool) : HeadDet (tally load) := by
  cases load
  · exact HeadDet.ret ()
  · exact HeadDet.act _
private theorem tally_iff (load : Bool) (z : List Bool) (p q : HeadPos 2 z.length) :
    HeadExec z (tally load) p () q ↔ q adviceH=p adviceH ∧ (q adviceC).val+(if load then 1 else 0)=(p adviceC).val := by
  cases load with
  | false =>
      change HeadExec z (.ret ()) p () q ↔ q adviceH=p adviceH ∧ (q adviceC).val+0=(p adviceC).val
      rw [headExec_ret_iff]
      exact ⟨fun ⟨_,h⟩ => by subst q; exact ⟨rfl,rfl⟩, fun ⟨hh,hc⟩ => ⟨rfl,positions_ext hh (Fin.ext hc)⟩⟩
  | true =>
      change HeadExec z (.act (headMoveAt adviceC .left)) p () q ↔
        q adviceH=p adviceH ∧ (q adviceC).val+1=(p adviceC).val
      constructor
      · intro h
        obtain ⟨hf,hm⟩ := (headExec_moveAt_iff z adviceC .left p q).mp h
        have hh : q adviceH=p adviceH := (frameC_iff p q).mp hf
        have hm' : ((q adviceC).val : ℤ) = ((p adviceC).val : ℤ)-1 := by
          have h2 := hm
          simp [HolzerOffset] at h2
          omega
        exact ⟨hh,by omega⟩
      · rintro ⟨hh,hc⟩
        apply (headExec_moveAt_iff z adviceC .left p q).mpr
        refine ⟨(frameC_iff p q).mpr hh,?_⟩
        simp [HolzerOffset]
        omega
def fieldBody (load : Bool) (_ : Unit) : HeadProg 2 (Unit ⊕ Unit) :=
  headBind readToken fun t =>
    match t with
    | some .u => headSeq (tally load) (.ret (.inl ()))
    | some .f => .ret (.inr ())
    | _ => .fail
def fieldReader (load : Bool) : HeadProg 2 Unit :=
  .loop (inferInstance : Fintype Unit) (fieldBody load) ()
private theorem fieldReader_det (load : Bool) : HeadDet (fieldReader load) := by
  unfold fieldReader
  apply HeadDet.loop
  intro _
  unfold fieldBody
  apply HeadDet.bind readToken_det
  intro t
  cases t with
  | none => exact HeadDet.fail
  | some t =>
      cases t <;> first | exact HeadDet.fail | exact HeadDet.ret _ |
        exact headSeq_det (tally_det load) (HeadDet.ret _)
private theorem fieldBody_f_iff (load : Bool) (z : List Bool) (p q : HeadPos 2 z.length)
    (r : Unit ⊕ Unit) (ht : AdviceTokenAt z (p adviceH).val .f) :
    HeadExec z (fieldBody load ()) p r q ↔ r=Sum.inr () ∧ (q adviceH).val=(p adviceH).val+4 ∧ q adviceC=p adviceC := by
  unfold fieldBody
  rw [headExec_bind_iff]
  constructor
  · rintro ⟨t,u,he,hx⟩
    obtain ⟨rfl,hh,hc⟩ := (readToken_on_token_iff z p u .f t ht).mp he
    obtain ⟨hr,hq⟩ := (headExec_ret_iff z (Sum.inr ()) r u q).mp hx
    subst q
    exact ⟨hr,hh,hc⟩
  · rintro ⟨rfl,hh,hc⟩
    exact ⟨some .f,q,(readToken_on_token_iff z p q .f _ ht).mpr ⟨rfl,hh,hc⟩,HeadExec.ret (Sum.inr ()) q⟩
private theorem fieldBody_u_iff (load : Bool) (z : List Bool) (p q : HeadPos 2 z.length)
    (r : Unit ⊕ Unit) (ht : AdviceTokenAt z (p adviceH).val .u) :
    HeadExec z (fieldBody load ()) p r q ↔ r=Sum.inl () ∧ (q adviceH).val=(p adviceH).val+4 ∧ (q adviceC).val+(if load then 1 else 0)=(p adviceC).val := by
  unfold fieldBody
  rw [headExec_bind_iff]
  constructor
  · rintro ⟨t,u,he,hx⟩
    obtain ⟨rfl,hh,hc⟩ := (readToken_on_token_iff z p u .u t ht).mp he
    change HeadExec z (headSeq (tally load) (.ret (Sum.inl ()))) u r q at hx
    rw [headExec_seq_iff] at hx
    obtain ⟨v,hv,hr⟩ := hx
    obtain ⟨hvH,hvC⟩ := (tally_iff load z u v).mp hv
    obtain ⟨hr',hq⟩ := (headExec_ret_iff z (Sum.inl ()) r v q).mp hr
    subst q
    exact ⟨hr',by rw [hvH,hh],by rw [hvC,hc]⟩
  · rintro ⟨rfl,hh,hc⟩
    have hq := (q adviceH).isLt
    let u := headSetPos p adviceH ⟨(p adviceH).val+4,by omega⟩
    have huH : (u adviceH).val=(p adviceH).val+4 := by simp only [u,headSetPos_self]
    have huC : u adviceC=p adviceC := headSetPos_other p adviceH adviceC _ (by decide)
    refine ⟨some .u,u,(readToken_on_token_iff z p u .u _ ht).mpr ⟨rfl,huH,huC⟩,?_⟩
    change HeadExec z (headSeq (tally load) (.ret (Sum.inl ()))) u (Sum.inl ()) q
    rw [headExec_seq_iff]
    exact ⟨q,(tally_iff load z u q).mpr ⟨Fin.ext (hh.trans huH.symm),by rw [huC]; exact hc⟩,HeadExec.ret (Sum.inl ()) q⟩
private theorem adviceLoop_iff {σ ρ : Type} (F : Fintype σ)
    (body : σ → HeadProg 2 (σ ⊕ ρ)) (s : σ) (z : List Bool) (p q : HeadPos 2 z.length) (r : ρ) :
    HeadExec z (.loop F body s) p r q ↔ HeadExec z (body s) p (.inr r) q ∨ ∃ t u, HeadExec z (body s) p (.inl t) u ∧ HeadExec z (.loop F body t) u r q := by
  constructor
  · intro h
    cases h with
    | loopDone hb => exact Or.inl hb
    | loopAgain hb hr => exact Or.inr ⟨_,_,hb,hr⟩
  · rintro (h | ⟨t,u,hb,hr⟩)
    · exact HeadExec.loopDone h
    · exact HeadExec.loopAgain hb hr
private theorem fieldReader_iff (load : Bool) (z : List Bool) (k : ℕ) (p q : HeadPos 2 z.length)
    (ha : AdviceTokensAt z (p adviceH).val (adviceDagField k)) :
    HeadExec z (fieldReader load) p () q ↔ (q adviceH).val=(p adviceH).val+4*(k+1) ∧ (q adviceC).val+(if load then k else 0)=(p adviceC).val := by
  induction k generalizing p q with
  | zero =>
      change AdviceTokensAt z (p adviceH).val [.f] at ha
      have hf := ((adviceTokensAt_cons_iff z _ .f []).mp ha).1
      unfold fieldReader
      rw [adviceLoop_iff]
      constructor
      · rintro (h | ⟨s,v,h,_hr⟩)
        · obtain ⟨_,hh,hc⟩ := (fieldBody_f_iff load z p q _ hf).mp h
          exact ⟨by omega,by simp [hc]⟩
        · have he := ((fieldBody_f_iff load z p v (.inl s) hf).mp h).1
          cases he
      · rintro ⟨hh,hc⟩
        have hc' : (q adviceC).val=(p adviceC).val := by simpa using hc
        exact Or.inl ((fieldBody_f_iff load z p q _ hf).mpr ⟨rfl,by omega,Fin.ext hc'⟩)
  | succ k ih =>
      rw [adviceDagField_succ] at ha
      obtain ⟨hu,ht⟩ := (adviceTokensAt_cons_iff z _ .u _).mp ha
      unfold fieldReader
      rw [adviceLoop_iff]
      constructor
      · rintro (h | ⟨s,v,hs,hr⟩)
        · have he := ((fieldBody_u_iff load z p q (.inr ()) hu).mp h).1
          cases he
        · cases s
          obtain ⟨_,hvH,hvC⟩ := (fieldBody_u_iff load z p v _ hu).mp hs
          have htail : AdviceTokensAt z (v adviceH).val (adviceDagField k) := by rw [hvH]; exact ht
          have hr' : HeadExec z (fieldReader load) v () q := hr
          obtain ⟨hqH,hqC⟩ := (ih v q htail).mp hr'
          refine ⟨by omega,?_⟩
          cases load <;> simp at hvC hqC ⊢
          all_goals omega
      · rintro ⟨hqH,hqC⟩
        have hcost : (if load then 1 else 0)≤(p adviceC).val := by
          cases load <;> simp at hqC ⊢
          omega
        have hq := (q adviceH).isLt
        have hp := (p adviceC).isLt
        let v := headSetPos (headSetPos p adviceH ⟨(p adviceH).val+4,by omega⟩)
          adviceC ⟨(p adviceC).val-(if load then 1 else 0),by omega⟩
        have hvH : (v adviceH).val=(p adviceH).val+4 := by
          change (headSetPos (headSetPos p adviceH _) adviceC _ adviceH).val=_
          rw [headSetPos_other _ adviceC adviceH _ (by decide),headSetPos_self]
        have hvC : (v adviceC).val+(if load then 1 else 0)=(p adviceC).val := by
          have he : (v adviceC).val=(p adviceC).val-(if load then 1 else 0) := by simp only [v,headSetPos_self]
          omega
        have htail : AdviceTokensAt z (v adviceH).val (adviceDagField k) := by rw [hvH]; exact ht
        have hrest : (q adviceC).val+(if load then k else 0)=(v adviceC).val := by
          cases load <;> simp at hqC hvC ⊢
          all_goals omega
        have hr : HeadExec z (fieldReader load) v () q := (ih v q htail).mpr ⟨by omega,hrest⟩
        exact Or.inr ⟨(),v,(fieldBody_u_iff load z p v _ hu).mpr ⟨rfl,hvH,hvC⟩,hr⟩
/-- Consume U*F without changing C (Theorem 24). -/
def skipField : HeadProg 2 Unit := fieldReader false
/-- Consume U*F, incrementing C once per U, with no clipping (Theorem 24). -/
def loadField : HeadProg 2 Unit := fieldReader true
/-- Determinism of skipping (Theorem 24). -/
theorem skipField_det : HeadDet skipField := fieldReader_det false
/-- Determinism of loading (Theorem 24). -/
theorem loadField_det : HeadDet loadField := fieldReader_det true
/-- On U^k F, H ends after F, C unchanged (Theorem 24). -/
theorem skipField_iff (z : List Bool) (k : ℕ) (p q : HeadPos 2 z.length)
    (ha : AdviceTokensAt z (p adviceH).val (adviceDagField k)) :
    HeadExec z skipField p () q ↔ (q adviceH).val=(p adviceH).val+4*(k+1) ∧ q adviceC=p adviceC := by
  rw [skipField,fieldReader_iff false z k p q ha]
  exact ⟨fun ⟨hh,hc⟩ => ⟨hh,Fin.ext hc⟩,fun ⟨hh,hc⟩ => ⟨hh,congrArg Fin.val hc⟩⟩
/-- On U^k F, H ends after F and C gains k in right-distance iff it has room (Theorem 24). -/
theorem loadField_iff (z : List Bool) (k : ℕ) (p q : HeadPos 2 z.length)
    (ha : AdviceTokensAt z (p adviceH).val (adviceDagField k)) :
    HeadExec z loadField p () q ↔ (q adviceH).val=(p adviceH).val+4*(k+1) ∧ k≤(p adviceC).val ∧ adviceCounterValue z q=adviceCounterValue z p+k := by
  rw [loadField,fieldReader_iff true z k p q ha]
  unfold adviceCounterValue
  have hp := (p adviceC).isLt
  have hq := (q adviceC).isLt
  constructor
  · rintro ⟨hh,hc⟩
    change (q adviceC).val+k=(p adviceC).val at hc
    exact ⟨hh,by omega,by omega⟩
  · rintro ⟨hh,_hcap,hv⟩
    refine ⟨hh,?_⟩
    change (q adviceC).val+k=(p adviceC).val
    omega
/-- Move C right until Right, leaving H fixed (Theorem 24). -/
def rewindC : HeadProg 2 Unit := headDigitSeek true adviceC
/-- Move H left until Left, leaving C fixed (Theorem 24). -/
def rewindH : HeadProg 2 Unit := headDigitSeek false adviceH
/-- Determinism of counter rewind (Theorem 24). -/
theorem rewindC_det : HeadDet rewindC := headDigitSeek_det true adviceC
/-- Determinism of scan rewind (Theorem 24). -/
theorem rewindH_det : HeadDet rewindH := headDigitSeek_det false adviceH
/-- Counter rewind returns exactly at right-distance zero (Theorem 24). -/
theorem rewindC_iff (z : List Bool) (p q : HeadPos 2 z.length) :
    HeadExec z rewindC p () q ↔ q adviceH=p adviceH ∧ adviceCounterValue z q=0 := by
  rw [rewindC,((headDigitSeek_spec true adviceC).2 z p trivial).2 () q]
  change (HeadFrame {adviceC} p q ∧ (q adviceC).val+1=z.length+2) ↔ _
  rw [frameC_iff]
  unfold adviceCounterValue
  have hq := (q adviceC).isLt
  constructor <;> rintro ⟨hh,hc⟩ <;> exact ⟨hh,by omega⟩
/-- Scan rewind returns exactly at physical cell zero (Theorem 24). -/
theorem rewindH_iff (z : List Bool) (p q : HeadPos 2 z.length) :
    HeadExec z rewindH p () q ↔ (q adviceH).val=0 ∧ q adviceC=p adviceC := by
  rw [rewindH,((headDigitSeek_spec false adviceH).2 z p trivial).2 () q]
  change (HeadFrame {adviceH} p q ∧ z.length+2-1-(q adviceH).val+1=z.length+2) ↔ _
  rw [frameH_iff]
  have hq := (q adviceH).isLt
  constructor
  · rintro ⟨hc,hh⟩; exact ⟨by omega,hc⟩
  · rintro ⟨hh,hc⟩; exact ⟨hc,by omega⟩
end Agafonov.Holzer

