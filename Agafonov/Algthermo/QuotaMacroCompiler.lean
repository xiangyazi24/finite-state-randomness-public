module
public import Agafonov.Algthermo.QuotaClockLayout
public import Agafonov.Algthermo.QuotaObservedBlocks
public import Agafonov.Algthermo.UniformTransducerNormality
@[expose] public section

/-!
# Finite autonomous quota macros

Every positive slope has one fresh stream. Leader streams use
predictable quota selection, and other streams may pass through
unchanged. Dependence of a leader on fresh streams is triangular
in the increasing order of physical slopes.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private def quotaMacroCell {b C D : ℕ} (blank : Fin b)
    (old : Fin C → Fin b) (fresh : Fin D → Fin b) (u : ℕ) : Fin b :=
  if hu : u < C+D then affineCycleWindow old fresh ⟨u,hu⟩ else blank

private def quotaMacroRead {b p k N : ℕ} (blank : Fin b)
    (stride : Fin p → ℕ) (L : ℕ) (D : Fin k → ℕ)
    (off : ℕ → Fin k → ℕ) (stationary : Fin k → Fin b)
    (scale : ℕ) (j : Fin p)
    (old : Fin p → Fin N → Fin b)
    (fresh : (i : Fin p) → Fin (stride i) → Fin b)
    (u : ℕ) (seen : List (Fin b)) (cur : Fin b) (i : Fin k) : Fin b :=
  if D i=0 then stationary i
  else if D i=L then
    if h : off u i < N then old j ⟨off u i,h⟩
    else ((seen++[cur])[off u i-N]?).getD blank
  else if h : ∃ l : Fin p,l.val < j.val ∧ stride l=scale*D i then
    let l := Classical.choose h
    quotaMacroCell blank (old l) (fresh l) (off u i)
  else blank

/-- The side-reader table for one copy uses no fresh word of its own
slope or of a greater slope. Its own reads use the consumed letters. -/
private theorem quotaMacroRead_congr {b p k N : ℕ} (blank : Fin b)
    (stride : Fin p → ℕ) (L : ℕ) (D : Fin k → ℕ)
    (off : ℕ → Fin k → ℕ) (stationary : Fin k → Fin b)
    (scale : ℕ) (j : Fin p) (old : Fin p → Fin N → Fin b)
    (v w : (i : Fin p) → Fin (stride i) → Fin b)
    (h : ∀ l : Fin p,l.val < j.val → v l=w l) :
    quotaMacroRead blank stride L D off stationary scale j old v =
      quotaMacroRead blank stride L D off stationary scale j old w := by
  funext u seen cur i
  unfold quotaMacroRead
  by_cases hz : D i=0
  · simp only [ite_eq_left hz]
  · simp only [ite_eq_right hz]
    by_cases he : D i=L
    · simp only [ite_eq_left he]
    · simp only [ite_eq_right he]
      by_cases ht : ∃ l : Fin p,l.val < j.val ∧ stride l=scale*D i
      · simp only [dite_eq_left ht]
        rw [h (Classical.choose ht) (Classical.choose_spec ht).1]
      · simp only [dite_eq_right ht]

/-- Every requested read of a leader macro is the actual tape read,
using the common alignment geometry and the old/fresh stream split. -/
private theorem quotaMacroRead_realization {b p k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b)
    (blank : Fin b) (stride : Fin p → ℕ) (N L : ℕ) (D : Fin k → ℕ)
    (hD : ∀ i,D i ≤ L) (hlag : ∀ i,D i < L → (R.run x N).2 i < N)
    (hgeom : ∀ (v u : ℕ) (i : Fin k),
      (R.run x (N+v*L+u)).2 i=(R.run x (N+u)).2 i+v*D i)
    (a : ℕ) (j : Fin p) (hlead : stride j=a*L)
    (htracks : ∀ i : Fin k,0 < D i → D i < L →
      ∃ l : Fin p,l.val < j.val ∧ stride l=a*D i)
    (t u : ℕ) (hu : u < stride j) (i : Fin k) :
    let n := stride j*t+N
    quotaMacroRead (N:=N) blank stride L D
      (fun v i => (R.run x (N+v)).2 i)
      (fun i => x ((R.run x N).2 i)) a j
      (fun l v => x (stride l*t+v.val))
      (fun l v => x (stride l*t+N+v.val))
      u (prefixList (fun v => x (n+v)) u) (x (n+u)) i =
      x ((R.run x (n+u)).2 i) := by
  let n := stride j*t+N
  let q := (R.run x (N+u)).2 i
  have hraw : n+u=N+(a*t)*L+u := by dsimp only [n]; rw [hlead]; ring
  have hpos : (R.run x (n+u)).2 i=q+(a*D i)*t := by
    rw [hraw,hgeom (a*t) u i]
    dsimp only [q]
    ring
  have hbnd := quotaLayout_macroOffset R x N L D hD hlag hgeom a u
    (by rw [← hlead]; exact hu) i
  change q < N+a*D i ∧ (D i=0 → q=(R.run x N).2 i) at hbnd
  change quotaMacroRead (N:=N) blank stride L D
    (fun v i => (R.run x (N+v)).2 i)
    (fun i => x ((R.run x N).2 i)) a j
    (fun l v => x (stride l*t+v.val))
    (fun l v => x (stride l*t+N+v.val))
    u (prefixList (fun v => x (n+v)) u) (x (n+u)) i =
      x ((R.run x (n+u)).2 i)
  rw [hpos]
  unfold quotaMacroRead
  by_cases hz : D i=0
  · rw [ite_eq_left hz,hz,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,hbnd.2 hz]
  · rw [ite_eq_right hz]
    by_cases he : D i=L
    · rw [ite_eq_left he,he,← hlead]
      by_cases hq : q < N
      · rw [dite_eq_left hq]
        exact congrArg x (Nat.add_comm _ _)
      · rw [dite_eq_right hq]
        have hsmall : q ≤ N+u := quotaLayout_position_le R x i (N+u)
        have hlist : prefixList (fun v => x (n+v)) u++[x (n+u)] =
            prefixList (fun v => x (n+v)) (u+1) :=
          (AdaptiveMultiheadGambler.prefixList_snoc' _ u).symm
        rw [hlist]
        have hj : q-N < (prefixList (fun v => x (n+v)) (u+1)).length := by
          rw [prefix_length]
          omega
        rw [List.getElem?_eq_getElem hj]
        simp only [prefixList,List.getElem_ofFn,Option.getD_some]
        change x (n+(q-N))=x (q+stride j*t)
        apply congrArg x
        dsimp only [n]
        omega
    · rw [ite_eq_right he]
      have hlt : D i < L := lt_of_le_of_ne (hD i) he
      have ht := htracks i (Nat.pos_of_ne_zero hz) hlt
      rw [dite_eq_left ht]
      let l := Classical.choose ht
      have hl : stride l=a*D i := (Classical.choose_spec ht).2
      have hq : q < N+stride l := by rw [hl]; exact hbnd.1
      unfold quotaMacroCell
      rw [dite_eq_left hq]
      have H := affineCycleWindow_tape (C:=N) (D:=stride l) x (stride l*t)
        ⟨q,hq⟩
      rw [H]
      change x (stride l*t+q)=x (q+a*D i*t)
      rw [hl]
      exact congrArg x (Nat.add_comm _ _)

private def quotaCoordinateEquiv {b p : ℕ} (d : Fin p → ℕ) :
    ((i : Fin p) → Fin (d i) → Fin b) ≃ ((Σ i : Fin p,Fin (d i)) → Fin b) where
  toFun u z := u z.1 z.2
  invFun u i j := u ⟨i,j⟩
  left_inv _ := rfl
  right_inv u := by funext z; cases z; rfl

private abbrev QuotaMacroControl (b p N : ℕ) (Q : Type) :=
  (Fin p → Q) × (Fin p → Fin N → Fin b)

/-- The autonomous quota macro outputs include one coordinate block
of the required selected length for every prescribed leader slope.
Other positive streams are permitted in the macro alphabet. -/
theorem quotaClocked_macroNormal {b h s k : ℕ} (hb : 2 ≤ b)
    {Q : Type} [Fintype Q] (R : SelectionRule b k Q) (x : ℕ → Fin b)
    (hc : R.clocked) (hq : HasQuota (fun n => R.accepts (R.run x n).1 = true))
    (hx : JointNormal h x) (a : Fin s → ℕ) (ha : ∀ i,0 < a i)
    (hstrict : StrictMono a) (hs : 0 < s) (hheads : s*(k+1) ≤ h) :
    ∃ K base : ℕ,0 < K ∧
      ∃ (I : Type) (_ : Fintype I)
        (e : (I → Fin b) ≃ Fin (b^Fintype.card I))
        (slot : (Σ i : Fin s,Fin (a i*K)) → I),
        Function.Injective slot ∧
        ∃ C : ℕ → I → Fin b,
          IsNormal (fun t => e (C t)) ∧
          ∀ t (i : Fin s) (j : Fin (a i*K)),
            C t (slot ⟨i,j⟩) =
              output x (fun n => R.accepts (R.run x n).1 = true)
                (base+(a i*K)*t+j.val) := by
  classical
  obtain ⟨N,L,K,D,hK,hL,hKL,hquota,hD,hlag,hgeom⟩ :=
    clockedQuota_layout R x hc hq
  let P : ℕ → Prop := fun n => R.accepts (R.run x n).1 = true
  let blank : Fin b := ⟨0,by omega⟩
  let V := quotaLayoutSlopes a L D
  let p := V.card
  let iso : Fin p ≃o ↥V := V.orderIsoOfFin rfl
  let stride : Fin p → ℕ := fun j => (iso j).val
  have hstride (j : Fin p) : 0 < stride j :=
    quotaLayoutSlope_positive a L D (iso j).property
  have hstr : StrictMono stride := fun i j h => iso.strictMono h
  let lead : Fin s → Fin p := fun i =>
    iso.symm ⟨a i*L,quotaLayoutSlope_mem a L D i none (Nat.mul_pos (ha i) hL)⟩
  have hlead (i : Fin s) : stride (lead i)=a i*L := by
    change (iso (iso.symm _)).val=_
    rw [iso.apply_symm_apply]
  have hinj : Function.Injective lead := by
    intro i j H
    apply hstrict.injective
    have E := congrArg stride H
    rw [hlead i,hlead j] at E
    rcases lt_trichotomy (a i) (a j) with hlt | he | hgt
    · exact (ne_of_lt (Nat.mul_lt_mul_of_pos_right hlt hL) E).elim
    · exact he
    · exact (ne_of_gt (Nat.mul_lt_mul_of_pos_right hgt hL) E).elim
  let isLead (j : Fin p) := ∃ i : Fin s,lead i=j
  let scale (j : Fin p) : ℕ := if h : isLead j then a (Classical.choose h) else 0
  let width (j : Fin p) : ℕ := if isLead j then scale j*K else stride j
  have hscale (i : Fin s) : scale (lead i)=a i := by
    have H : isLead (lead i) := ⟨i,rfl⟩
    unfold scale
    rw [dite_eq_left H]
    exact congrArg a (hinj (Classical.choose_spec H))
  have hwidth (i : Fin s) : width (lead i)=a i*K := by
    have H : isLead (lead i) := ⟨i,rfl⟩
    simp only [width,ite_eq_left H,hscale]
  have hwle (j : Fin p) : width j ≤ stride j := by
    by_cases H : isLead j
    · obtain ⟨i,hi⟩ := H
      rw [← hi,hwidth,hlead]
      exact Nat.mul_le_mul_left _ hKL
    · simp only [width,ite_eq_right H,le_rfl]
  have htracks (i : Fin s) (d : Fin k) (hp : 0 < D d) (hlt : D d < L) :
      ∃ l : Fin p,l.val < (lead i).val ∧ stride l=a i*D d := by
    let l : Fin p := iso.symm ⟨a i*D d,
      quotaLayoutSlope_mem a L D i (some d) (Nat.mul_pos (ha i) hp)⟩
    have he : stride l=a i*D d := by
      change (iso (iso.symm _)).val=_
      rw [iso.apply_symm_apply]
    refine ⟨l,?_,he⟩
    have hslt : stride l < stride (lead i) := by
      rw [he,hlead]
      exact Nat.mul_lt_mul_of_pos_left hlt (ha i)
    exact (hstr.lt_iff_lt.mp hslt)
  let X (j : Fin p) := Fin (stride j) → Fin b
  let Y (j : Fin p) := Fin (width j) → Fin b
  let : ∀ j,Fintype (X j) := fun j => inferInstanceAs (Fintype (Fin (stride j) → Fin b))
  let : ∀ j,Fintype (Y j) := fun j => inferInstanceAs (Fintype (Fin (width j) → Fin b))
  let U := (j : Fin p) → X j
  let W := (j : Fin p) → Y j
  let T := QuotaMacroControl b p N Q
  let off : ℕ → Fin k → ℕ := fun u d => (R.run x (N+u)).2 d
  let stationary : Fin k → Fin b := fun d => x ((R.run x N).2 d)
  let M (st : T) (z : U) (j : Fin p) :=
    quotaObservedSelector R (st.1 j)
      (quotaMacroRead blank stride L D off stationary (scale j) j st.2 z)
  let emit (st : T) (z : U) : W := fun j =>
    quotaBlockTuple (M st z j) (hwle j) (M st z j).start (z j)
  let advance (st : T) (z : U) : T :=
    (fun j => if isLead j then
        ((M st z j).run (M st z j).start (List.ofFn (z j))).1
      else st.1 j,
     fun j => affineCycleShift (st.2 j) (z j))
  have hM (st : T) (j : Fin p) (v w : U)
      (H : ∀ l : Fin p,l.val < j.val → v l=w l) : M st v j=M st w j := by
    unfold M
    rw [quotaMacroRead_congr blank stride L D off stationary (scale j) j st.2 v w H]
  let weight (j : Fin p) : ℝ := (b : ℝ)^(stride j-width j)
  have hdep (st : T) (j : Fin p) (v w : U)
      (H : ∀ l : Fin p,l.val ≤ j.val → v l=w l) : emit st v j=emit st w j := by
    unfold emit
    rw [hM st j v w (fun l hl => H l hl.le),H j le_rfl]
  have hrow (st : T) (j : Fin p) (z : U) (f : Y j → ℝ) :
      (∑ v : X j,f (emit st (Function.update z j v) j))=weight j*∑ w : Y j,f w := by
    have he (v : X j) : M st (Function.update z j v) j=M st z j := by
      apply hM
      intro l hl
      apply Function.update_of_ne
      intro H
      subst l
      exact (Nat.lt_irrefl _ hl)
    change (∑ v : X j,f (quotaBlockTuple (M st (Function.update z j v) j)
      (hwle j) (M st (Function.update z j v) j).start
      (Function.update z j v j)))=_
    simp only [he,Function.update_self]
    exact quotaBlockTuple_sum (M st z j) (hwle j) (M st z j).start blank f
  have hLaw (st : T) (f : W → ℝ) :
      (∑ z : U,f (emit st z))=(∏ j,weight j)*∑ w : W,f w :=
    orderedQuotaLaw_sum p X Y (fun _ _ => blank) weight (emit st) (hdep st) (hrow st) f
  let Iin := Σ j : Fin p,Fin (stride j)
  let Iout := Σ j : Fin p,Fin (width j)
  let A := b^Fintype.card Iin
  let B := b^Fintype.card Iout
  let ei : (Iin → Fin b) ≃ Fin A :=
    (Fintype.equivFin (Iin → Fin b)).trans (finCongr (by simp [A]))
  let eo : (Iout → Fin b) ≃ Fin B :=
    (Fintype.equivFin (Iout → Fin b)).trans (finCongr (by simp [B]))
  let eX : U ≃ Fin A := (quotaCoordinateEquiv stride).trans ei
  let eY : W ≃ Fin B := (quotaCoordinateEquiv width).trans eo
  let i₀ : Fin s := ⟨0,hs⟩
  have hA : 2 ≤ A := by
    have H := Fintype.card_le_of_injective
      (fun v : Fin b => eX (fun _ _ => v)) (by
        intro v w he
        have hv := congrFun (congrFun (eX.injective he) (lead i₀))
          (⟨0,hstride (lead i₀)⟩ : Fin (stride (lead i₀)))
        exact hv)
    have H' : b ≤ A := by simpa only [Fintype.card_fin] using H
    exact hb.trans H'
  have hB : 2 ≤ B := by
    have Hpos : 0 < width (lead i₀) := by rw [hwidth]; exact Nat.mul_pos (ha i₀) hK
    have H := Fintype.card_le_of_injective
      (fun v : Fin b => eY (fun _ _ => v)) (by
        intro v w he
        exact congrFun (congrFun (eY.injective he) (lead i₀))
          (⟨0,Hpos⟩ : Fin (width (lead i₀))))
    have H' : b ≤ B := by simpa only [Fintype.card_fin] using H
    exact hb.trans H'
  have hfair (st : T) (f : Fin B → ℝ) :
      (∑ u : Fin A,f (eY (emit st (eX.symm u)))) =
        ((A : ℝ)/(B : ℝ))*∑ w : Fin B,f w := by
    have H := hLaw st (fun _ => (1 : ℝ))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at H
    have hcX : Fintype.card U=A := by
      have H := Fintype.card_congr eX
      rwa [Fintype.card_fin] at H
    have hcY : Fintype.card W=B := by
      have H := Fintype.card_congr eY
      rwa [Fintype.card_fin] at H
    rw [hcX,hcY] at H
    have hBne : (B : ℝ)≠0 := by exact_mod_cast (show B≠0 by omega)
    have he : (∏ j,weight j)=(A : ℝ)/(B : ℝ) := (eq_div_iff hBne).mpr H.symm
    calc
      _ = ∑ z : U,f (eY (emit st z)) := by
        rw [← eX.sum_comp (fun u => f (eY (emit st (eX.symm u))))]
        simp only [Equiv.symm_apply_apply]
      _ = (∏ j,weight j)*∑ w : W,f (eY w) :=
        hLaw st (fun w : W => f (eY w))
      _ = _ := by rw [he,eY.sum_comp f]
  let fresh (t : ℕ) : U := fun j v => x (stride j*t+N+v.val)
  let stateAt (t : ℕ) : T :=
    (fun j => if isLead j then (R.run x (stride j*t+N)).1 else R.start,
      fun j v => x (stride j*t+v.val))
  have hpos : 0 < p := Nat.zero_lt_of_lt (lead i₀).isLt
  have hn : IsNormal (fun t => eX (fresh t)) := by
    have H := grouped_affine_macro_normal (b:=b) (by omega) x hx hpos
      ((quotaLayoutSlopes_card a L D).trans hheads) stride (fun _ => N)
      hstride hstr ei
    have E : (fun t => eX (fresh t)) =
        (fun t => ei (fun z : Iin => x (stride z.1*t+(N+z.2.val)))) := by
      funext t
      change ei (fun z : Iin => x (stride z.1*t+N+z.2.val))=_
      congr 1
      funext z
      exact congrArg x (Nat.add_assoc _ _ _)
    rw [E]
    exact H
  have hactual (t : ℕ) (i : Fin s) :
      ((M (stateAt t) (fresh t) (lead i)).run
        (M (stateAt t) (fresh t) (lead i)).start
        (List.ofFn (fresh t (lead i)))).1 =
          (R.run x (stride (lead i)*(t+1)+N)).1 ∧
      ∀ v : Fin (width (lead i)),
        emit (stateAt t) (fresh t) (lead i) v =
          output x P (retained P N+(a i*K)*t+v.val) := by
    let j := lead i
    let n := stride j*t+N
    let side := quotaMacroRead blank stride L D off stationary (scale j) j
      (stateAt t).2 (fresh t)
    have hside : ∀ u < stride j, ∀ d,
        side u (prefixList (fun v => x (n+v)) u) (x (n+u)) d =
          x ((R.run x (n+u)).2 d) := by
      intro u hu d
      change quotaMacroRead (N:=N) blank stride L D off stationary (scale j) j
        (fun l v => x (stride l*t+v.val))
        (fun l v => x (stride l*t+N+v.val))
        u (prefixList (fun v => x (n+v)) u) (x (n+u)) d=_
      rw [show scale j=a i from hscale i]
      exact quotaMacroRead_realization R x blank stride N L D hD hlag hgeom
        (a i) j (hlead i) (htracks i) t u hu d
    let M' := quotaObservedSelector R (R.run x n).1 side
    have he : M (stateAt t) (fresh t) j=M' := by
      have H : isLead j := ⟨i,rfl⟩
      unfold M M'
      change quotaObservedSelector R (if isLead j then (R.run x n).1 else R.start) side=_
      rw [ite_eq_left H]
    have hword : List.ofFn (fresh t j)=prefixList (fun v => x (n+v)) (stride j) := rfl
    have H := (quotaObservedSelector_realization R x n (stride j) side hside
      (stride j) le_rfl).1
    have Hcount : retained P (n+stride j)=retained P n+width j := by
      have E : n=N+(a i*t)*L := by dsimp only [n]; rw [hlead i]; ring
      have E' : n+stride j=N+(a i*t+a i)*L := by rw [E,hlead i]; ring
      rw [E',E,quotaBoundaryCount P N L K hquota,quotaBoundaryCount P N L K hquota,
        hwidth i]
      ring
    have Hrank : retained P n=retained P N+(a i*K)*t := by
      have E : n=N+(a i*t)*L := by dsimp only [n]; rw [hlead i]; ring
      rw [E,quotaBoundaryCount P N L K hquota]
      ring
    constructor
    · change ((M (stateAt t) (fresh t) j).run
        (M (stateAt t) (fresh t) j).start (List.ofFn (fresh t j))).1=_
      rw [he,hword]
      have H' : (M'.run M'.start (prefixList (fun v => x (n+v)) (stride j))).1 =
          (R.run x (n+stride j)).1 := congrArg Prod.fst H
      rw [H']
      apply congrArg (fun v => (R.run x v).1)
      dsimp only [n]
      ring
    · intro v
      change quotaBlockTuple (M (stateAt t) (fresh t) j) (hwle j)
        (M (stateAt t) (fresh t) j).start (fresh t j) v=_
      rw [he]
      have T := quotaObservedTuple_realization R x n (stride j) (width j) (hwle j)
        side hside Hcount
      change quotaBlockTuple M' (hwle j) M'.start (fresh t j)=
        (fun v : Fin (width j) => output x P (retained P n+v.val)) at T
      rw [T,Hrank]
  have hstep (t : ℕ) : stateAt (t+1)=advance (stateAt t) (fresh t) := by
    apply Prod.ext
    · funext j
      by_cases H : isLead j
      · obtain ⟨i,hi⟩ := H
        subst j
        have H : isLead (lead i) := ⟨i,rfl⟩
        change (if isLead (lead i) then (R.run x (stride (lead i)*(t+1)+N)).1 else R.start) =
          (if isLead (lead i) then
            ((M (stateAt t) (fresh t) (lead i)).run
              (M (stateAt t) (fresh t) (lead i)).start (List.ofFn (fresh t (lead i)))).1
            else (stateAt t).1 (lead i))
        simp only [ite_eq_left H]
        exact (hactual t i).1.symm
      · change (if isLead j then (R.run x (stride j*(t+1)+N)).1 else R.start) =
          (if isLead j then
            ((M (stateAt t) (fresh t) j).run
              (M (stateAt t) (fresh t) j).start (List.ofFn (fresh t j))).1
            else if isLead j then (R.run x (stride j*t+N)).1 else R.start)
        simp only [ite_eq_right H]
    · funext j v
      change x (stride j*(t+1)+v.val) =
        affineCycleShift (fun u => x (stride j*t+u.val))
          (fun u => x (stride j*t+N+u.val)) v
      rw [affineCycleShift_tape]
      exact congrArg x (by ring)
  have hOut := uniformTransducer_normal hA hB
    (fun st u => advance st (eX.symm u))
    (fun st u => eY (emit st (eX.symm u))) hfair
    (fun t => eX (fresh t)) hn stateAt
    (fun t => by
      rw [eX.symm_apply_apply]
      exact hstep t)
  let C (t : ℕ) : Iout → Fin b := fun z => emit (stateAt t) (fresh t) z.1 z.2
  have hC : IsNormal (fun t => eo (C t)) := by
    have hNormal : IsNormal (fun t => eY (emit (stateAt t) (fresh t))) := by
      simpa only [Equiv.symm_apply_apply] using hOut
    have hencode : (fun t => eY (emit (stateAt t) (fresh t))) =
        (fun t => eo (C t)) := by
      funext t
      rfl
    rw [← hencode]
    exact hNormal
  let slot (z : Σ i : Fin s,Fin (a i*K)) : Iout :=
    ⟨lead z.1,Fin.cast (hwidth z.1).symm z.2⟩
  have hslot : Function.Injective slot := by
    rintro ⟨i,u⟩ ⟨j,v⟩ H
    have hi : i=j := hinj (congrArg Sigma.fst H)
    subst j
    have he : u=v := Fin.ext (congrArg (fun z : Iout => z.2.val) H)
    subst v
    rfl
  refine ⟨K,retained P N,hK,Iout,inferInstance,eo,slot,hslot,C,hC,?_⟩
  intro t i j
  exact (hactual t i).2 (Fin.cast (hwidth i).symm j)

end
end Agafonov.Algthermo
