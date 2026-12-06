module
public import Agafonov.Holzer.HeadRegisterTransfer
@[expose] public section

/-!
# Base-g stack programs on head registers

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), reverse half.
Push uses scaled transfer followed by ordinary transfer and a
bounded addition. Pop consumes the source one unit at a time;
a finite residue counts these units modulo g and increments the
temporary quotient upon each wrap. The temporary register is
cleared again by ordinary transfer.
-/

namespace Agafonov.Holzer

private theorem stack_frame_swap {k n : ℕ} {A B : Set (Fin k)}
    {p u : HeadPos k n} (hf : HeadFrame (A ∪ B) p u) :
    HeadFrame (B ∪ A) p u := by
  intro i hi
  apply hf i
  intro h
  rcases h with h | h
  · exact hi (Or.inr h)
  · exact hi (Or.inl h)

/-- Theorem 6: multiply by the constant radix, restore the
temporary register to zero, and append one digit. -/
def stackPush {k g : ℕ}
    (incA decA zeroA incT decT zeroT : HeadProg k Bool)
    (a : Fin g) : HeadProg k Unit :=
  headSeq (transferScaled zeroA decA incT g)
    (headSeq (transferScaled zeroT decT incA 1)
      (transferAdd incA a.val))

private theorem stack_push_det {k g : ℕ}
    (incA decA zeroA incT decT zeroT : HeadProg k Bool)
    (hiR : HeadDet incA) (hdR : HeadDet decA) (hzR : HeadDet zeroA)
    (hiT : HeadDet incT) (hdT : HeadDet decT) (hzT : HeadDet zeroT)
    (a : Fin g) : HeadDet (stackPush incA decA zeroA incT decT zeroT a) := by
  unfold stackPush headSeq
  exact transfer_det_bind (transfer_scaled_det zeroA decA incT hzR hdR hiT g)
    (fun _ => transfer_det_bind (transfer_scaled_det zeroT decT incA hzT hdT hiR 1)
      (fun _ => transfer_add_det incA hiR a.val))

private theorem stack_push_returns {k d g : ℕ} {R T : HeadReg k d}
    (ha : HeadRegApart R T)
    {incA decA zeroA incT decT zeroT : HeadProg k Bool}
    (hiR : HeadIncSpec R incA) (hdR : HeadDecSpec R decA)
    (hzR : HeadZeroSpec R zeroA) (hiT : HeadIncSpec T incT)
    (hdT : HeadDecSpec T decT) (hzT : HeadZeroSpec T zeroT)
    (a : Fin g) (w : List Bool) (p : HeadPos k w.length)
    (hp : headRegValue T p = 0)
    (hc : g*headRegValue R p+a.val < headCap w.length d) :
    TransferReturns w (stackPush incA decA zeroA incT decT zeroT a) p
      (fun _ v => HeadFrame (headRegHeads R ∪ headRegHeads T) p v ∧
        headRegValue R v = g*headRegValue R p+a.val ∧ headRegValue T v = 0) := by
  have hfit : g*headRegValue R p+headRegValue T p < headCap w.length d := by
    rw [hp]
    omega
  unfold stackPush headSeq
  refine transfer_returns_bind (transfer_scaled_returns ha hzR hdR hiT g w p hfit) ?_
  intro _ u hu
  have ht : headRegValue T u = g*headRegValue R p := by
    have h := hu.2.2
    rw [hp,Nat.add_zero] at h
    exact h
  have hback : 1*headRegValue T u+headRegValue R u < headCap w.length d := by
    rw [Nat.one_mul,ht,hu.2.1,Nat.add_zero]
    omega
  refine transfer_returns_bind
    (transfer_scaled_returns (transfer_apart_symm ha) hzT hdT hiR 1 w u hback) ?_
  intro _ v hv
  have hr : headRegValue R v = g*headRegValue R p := by
    have h := hv.2.2
    rw [Nat.one_mul,ht,hu.2.1,Nat.add_zero] at h
    exact h
  have hroom : headRegValue R v+a.val < headCap w.length d := by
    rw [hr]
    exact hc
  refine transfer_returns_weaken (transfer_add_returns hiR w a.val v hroom) ?_
  intro _ z hz
  have htemp := transfer_other_value ha hz.1
  refine ⟨transfer_frame_trans (transfer_frame_trans hu.1 (stack_frame_swap hv.1))
    (transfer_frame_left hz.1),?_,?_⟩
  · rw [hz.2,hr]
  · exact htemp.trans hv.2.1

/-- Theorem 6: a complete push contract follows from the digit
contracts, with no capacity assumption on the input alphabet. -/
theorem stack_push_spec {k d g : ℕ} {R T : HeadReg k d}
    (hg : 2 ≤ g) (ha : HeadRegApart R T)
    {incA decA zeroA incT decT zeroT : HeadProg k Bool}
    (hiR : HeadIncSpec R incA) (hdR : HeadDecSpec R decA)
    (hzR : HeadZeroSpec R zeroA) (hiT : HeadIncSpec T incT)
    (hdT : HeadDecSpec T decT) (hzT : HeadZeroSpec T zeroT)
    (a : Fin g) :
    HeadPushSpec R T a (stackPush incA decA zeroA incT decT zeroT a) := by
  refine ⟨ha,hg,stack_push_det incA decA zeroA incT decT zeroT
    hiR.1 hdR.1 hzR.1 hiT.1 hdT.1 hzT.1 a,?_⟩
  intro w p hp
  apply transfer_returns_exact
    (stack_push_returns ha hiR hdR hzR hiT hdT hzT a w p hp.1 hp.2)
  intro b u c v hu hv
  exact ⟨Subsingleton.elim b c,transfer_pair_unique R T hu.1 hv.1
    (hu.2.1.trans hv.2.1.symm) (hu.2.2.trans hv.2.2.symm)⟩

/-- Theorem 6: one finite-control division iteration. Every g
successful decrements increase the temporary quotient by one.
The remainder is a finite control value, never an extra head. -/
def stackDivideBody {k g : ℕ} (hg : 0 < g)
    (zero dec inc : HeadProg k Bool) (r : Fin g) :
    HeadProg k (Fin g ⊕ Fin g) :=
  headBind zero (fun z =>
    if z then .ret (.inr r)
    else headBind dec (fun borrow =>
      if borrow then .ret (.inr r)
      else if h : r.val+1 < g then .ret (.inl ⟨r.val+1,h⟩)
      else headBind inc (fun carry =>
        if carry then .ret (.inr r) else .ret (.inl ⟨0,hg⟩))))

/-- Theorem 6: divide into a temporary register and return the
residue. The initial residue is zero. -/
def stackDivide {k g : ℕ} (hg : 0 < g)
    (zero dec inc : HeadProg k Bool) : HeadProg k (Fin g) :=
  .loop (inferInstance : Fintype (Fin g)) (stackDivideBody hg zero dec inc) ⟨0,hg⟩

private theorem stack_divide_body_det {k g : ℕ} (hg : 0 < g)
    (zero dec inc : HeadProg k Bool)
    (hz : HeadDet zero) (hd : HeadDet dec) (hi : HeadDet inc) (r : Fin g) :
    HeadDet (stackDivideBody hg zero dec inc r) := by
  unfold stackDivideBody
  apply transfer_det_bind hz
  intro z
  cases z
  · apply transfer_det_bind hd
    intro borrow
    cases borrow
    · by_cases h : r.val+1 < g
      · rw [dite_eq_left h]
        exact HeadDet.ret _
      · rw [dite_eq_right h]
        apply transfer_det_bind hi
        intro carry
        cases carry
        · exact HeadDet.ret _
        · exact HeadDet.ret _
    · exact HeadDet.ret _
  · exact HeadDet.ret _

private theorem stack_divide_det {k g : ℕ} (hg : 0 < g)
    (zero dec inc : HeadProg k Bool)
    (hz : HeadDet zero) (hd : HeadDet dec) (hi : HeadDet inc) :
    HeadDet (stackDivide hg zero dec inc) := by
  unfold stackDivide
  exact HeadDet.loop ⟨0,hg⟩ (stack_divide_body_det hg zero dec inc hz hd hi)

private def stackDivisionInv {k d g n : ℕ} (R T : HeadReg k d)
    (p : HeadPos k n) (r : Fin g) (u : HeadPos k n) : Prop :=
  HeadFrame (headRegHeads R ∪ headRegHeads T) p u ∧
    headRegValue R u+g*headRegValue T u+r.val = headRegValue R p

private def stackDivisionPost {k d g n : ℕ} (R T : HeadReg k d)
    (p : HeadPos k n) (r : Fin g) (u : HeadPos k n) : Prop :=
  HeadFrame (headRegHeads R ∪ headRegHeads T) p u ∧
    headRegValue R u = 0 ∧ headRegValue T u = headRegValue R p/g ∧
      r.val = headRegValue R p%g

private theorem stack_divide_body_returns {k d g : ℕ}
    (hg : 0 < g) {R T : HeadReg k d} (ha : HeadRegApart R T)
    {zero dec inc : HeadProg k Bool}
    (hz : HeadZeroSpec R zero) (hd : HeadDecSpec R dec) (hi : HeadIncSpec T inc)
    (w : List Bool) (p u : HeadPos k w.length) (r : Fin g)
    (hI : stackDivisionInv R T p r u) :
    TransferReturns w (stackDivideBody hg zero dec inc r) u
      (fun o v => match o with
        | .inl s => stackDivisionInv R T p s v ∧ headRegValue R v < headRegValue R u
        | .inr s => stackDivisionPost R T p s v) := by
  obtain ⟨hframe,hbalance⟩ := hI
  have hrange := r.isLt
  have hcap := transfer_value_bound R p
  unfold stackDivideBody
  refine transfer_returns_bind (transfer_returns_contract hz w u True.intro) ?_
  intro z v hv
  obtain ⟨hp,hflag⟩ := hv
  subst v
  by_cases hzero : headRegValue R u = 0
  · have ht : z = true := by simp [hflag,hzero]
    subst ht
    rw [ite_eq_left rfl]
    apply transfer_returns_ret
    refine ⟨hframe,hzero,?_,?_⟩
    · have he : headRegValue R p = g*headRegValue T u+r.val := by omega
      rw [he,Nat.mul_add_div hg,Nat.div_eq_of_lt hrange,Nat.add_zero]
    · have he : headRegValue R p = g*headRegValue T u+r.val := by omega
      rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt hrange]
  · have hpos : 0 < headRegValue R u := Nat.pos_of_ne_zero hzero
    have ht : z = false := by simp [hflag,hzero]
    subst ht
    rw [ite_eq_right Bool.false_ne_true]
    refine transfer_returns_bind (transfer_dec_returns hd w u hpos) ?_
    intro borrow v hv
    obtain ⟨hfv,hborrow,hval⟩ := hv
    subst borrow
    have hT := transfer_other_value ha hfv
    have hfv' : HeadFrame (headRegHeads R ∪ headRegHeads T) p v :=
      transfer_frame_trans hframe (transfer_frame_left hfv)
    have hb : headRegValue R v+g*headRegValue T v+(r.val+1) =
        headRegValue R p := by
      rw [hval,hT]
      omega
    have hlt : headRegValue R v < headRegValue R u := by omega
    rw [ite_eq_right Bool.false_ne_true]
    by_cases h : r.val+1 < g
    · rw [dite_eq_left h]
      apply transfer_returns_ret
      exact ⟨⟨hfv',hb⟩,hlt⟩
    · rw [dite_eq_right h]
      have he : r.val+1 = g := by omega
      have hb' : headRegValue R v+g*(headRegValue T v+1) =
          headRegValue R p := by
        rw [Nat.mul_succ]
        omega
      have hm : headRegValue T v+1 ≤ g*(headRegValue T v+1) := by
        have hh := Nat.mul_le_mul_right (headRegValue T v+1) (show 1 ≤ g by omega)
        rw [Nat.one_mul] at hh
        exact hh
      have hroom : headRegValue T v+1 < headCap w.length d := by omega
      refine transfer_returns_bind (transfer_inc_returns hi w v hroom) ?_
      intro carry a ha'
      obtain ⟨hfa,hcarry,haT⟩ := ha'
      subst carry
      apply transfer_returns_ret
      have hR := transfer_other_value (transfer_apart_symm ha) hfa
      refine ⟨⟨transfer_frame_trans hfv' (transfer_frame_right hfa),?_⟩,?_⟩
      · change headRegValue R a+g*headRegValue T a+0 = headRegValue R p
        rw [hR,haT,Nat.add_zero]
        exact hb'
      · rw [hR]
        exact hlt

/-- Theorem 6: the quotient/remainder loop is total on a zero
temporary register, and returns the mathematical Euclidean division. -/
theorem stack_divide_returns {k d g : ℕ} (hg : 0 < g)
    {R T : HeadReg k d} (ha : HeadRegApart R T)
    {zero dec inc : HeadProg k Bool}
    (hz : HeadZeroSpec R zero) (hd : HeadDecSpec R dec) (hi : HeadIncSpec T inc)
    (w : List Bool) (p : HeadPos k w.length) (hp : headRegValue T p = 0) :
    TransferReturns w (stackDivide hg zero dec inc) p (fun r v =>
      HeadFrame (headRegHeads R ∪ headRegHeads T) p v ∧
      headRegValue R v = 0 ∧ headRegValue T v = headRegValue R p/g ∧
        r.val = headRegValue R p%g) := by
  unfold stackDivide
  apply transfer_returns_loop (stackDivideBody hg zero dec inc)
    (stackDivisionInv R T p) (fun _ v => headRegValue R v)
  · intro r u hI
    refine transfer_returns_weaken
      (stack_divide_body_returns hg ha hz hd hi w p u r hI) ?_
    intro o v h
    cases o <;> exact h
  · refine ⟨transfer_frame_refl _ _,?_⟩
    change headRegValue R p+g*headRegValue T p+0 = headRegValue R p
    simp only [hp,Nat.mul_zero,Nat.add_zero]

/-- Theorem 6: a pop divides the stack, transfers the quotient back,
and returns the residue already held in finite control. -/
def stackPop {k g : ℕ} (hg : 0 < g)
    (incA decA zeroA incT decT zeroT : HeadProg k Bool) : HeadProg k (Fin g) :=
  headBind (stackDivide hg zeroA decA incT) (fun r =>
    headSeq (transferScaled zeroT decT incA 1) (.ret r))

private theorem stack_pop_det {k g : ℕ} (hg : 0 < g)
    (incA decA zeroA incT decT zeroT : HeadProg k Bool)
    (hiR : HeadDet incA) (hdR : HeadDet decA) (hzR : HeadDet zeroA)
    (hiT : HeadDet incT) (hdT : HeadDet decT) (hzT : HeadDet zeroT) :
    HeadDet (stackPop hg incA decA zeroA incT decT zeroT) := by
  unfold stackPop headSeq
  exact transfer_det_bind (stack_divide_det hg zeroA decA incT hzR hdR hiT)
    (fun r => transfer_det_bind (transfer_scaled_det zeroT decT incA hzT hdT hiR 1)
      (fun _ => HeadDet.ret r))

private theorem stack_pop_returns {k d g : ℕ} (hg : 0 < g)
    {R T : HeadReg k d} (ha : HeadRegApart R T)
    {incA decA zeroA incT decT zeroT : HeadProg k Bool}
    (hiR : HeadIncSpec R incA) (hdR : HeadDecSpec R decA)
    (hzR : HeadZeroSpec R zeroA) (hiT : HeadIncSpec T incT)
    (hdT : HeadDecSpec T decT) (hzT : HeadZeroSpec T zeroT)
    (w : List Bool) (p : HeadPos k w.length) (hp : headRegValue T p = 0) :
    TransferReturns w (stackPop hg incA decA zeroA incT decT zeroT) p
      (fun r v => HeadFrame (headRegHeads R ∪ headRegHeads T) p v ∧
        headRegValue R v = headRegValue R p/g ∧
        r.val = headRegValue R p%g ∧ headRegValue T v = 0) := by
  unfold stackPop headSeq
  refine transfer_returns_bind (stack_divide_returns hg ha hzR hdR hiT w p hp) ?_
  intro r u hu
  have hfit : 1*headRegValue T u+headRegValue R u < headCap w.length d := by
    rw [Nat.one_mul,hu.2.1,Nat.add_zero]
    exact transfer_value_bound T u
  refine transfer_returns_bind
    (transfer_scaled_returns (transfer_apart_symm ha) hzT hdT hiR 1 w u hfit) ?_
  intro _ v hv
  apply transfer_returns_ret
  refine ⟨transfer_frame_trans hu.1 (stack_frame_swap hv.1),?_,hu.2.2.2,hv.2.1⟩
  rw [hv.2.2,Nat.one_mul,hu.2.1,Nat.add_zero]
  exact hu.2.2.1

/-- Theorem 6: exact pop with a zero temporary register, including
the unique returned residue and the frame of untouched heads. -/
theorem stack_pop_spec {k d g : ℕ} {R T : HeadReg k d}
    (hg : 2 ≤ g) (ha : HeadRegApart R T)
    {incA decA zeroA incT decT zeroT : HeadProg k Bool}
    (hiR : HeadIncSpec R incA) (hdR : HeadDecSpec R decA)
    (hzR : HeadZeroSpec R zeroA) (hiT : HeadIncSpec T incT)
    (hdT : HeadDecSpec T decT) (hzT : HeadZeroSpec T zeroT) :
    HeadPopSpec (g := g) R T
      (stackPop (show 0 < g by omega) incA decA zeroA incT decT zeroT) := by
  have hpos : 0 < g := by omega
  refine ⟨ha,hg,stack_pop_det hpos incA decA zeroA incT decT zeroT
    hiR.1 hdR.1 hzR.1 hiT.1 hdT.1 hzT.1,?_⟩
  intro w p hp
  apply transfer_returns_exact
    (stack_pop_returns hpos ha hiR hdR hzR hiT hdT hzT w p hp)
  intro r u s v hu hv
  exact ⟨Fin.ext (hu.2.2.1.trans hv.2.2.1.symm),
    transfer_pair_unique R T hu.1 hv.1
      (hu.2.1.trans hv.2.1.symm) (hu.2.2.2.trans hv.2.2.2.symm)⟩

/-- Holzer, Theorem 6, reverse half: all base-g stack operations
follow from the assumed digit operations, with a single syntax
chosen before the input word and initial positions. -/
theorem headStackOps_of_digitOps : HeadDigitOpsStatement → HeadStackOpsStatement := by
  intro h k d g R T hg ha
  obtain ⟨incA,decA,zeroA,_fullA,_clearA,hiR,hdR,hzR,_hfR,_hcR⟩ := h k d R
  obtain ⟨incT,decT,zeroT,_fullT,_clearT,hiT,hdT,hzT,_hfT,_hcT⟩ := h k d T
  have hpos : 0 < g := by omega
  refine ⟨stackPush incA decA zeroA incT decT zeroT,
    stackPop hpos incA decA zeroA incT decT zeroT,?_,?_⟩
  · intro a
    exact stack_push_spec hg ha hiR hdR hzR hiT hdT hzT a
  · exact stack_pop_spec hg ha hiR hdR hzR hiT hdT hzT

end Agafonov.Holzer
