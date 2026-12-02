import Agafonov.Holzer.UniformStatement
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Scheduled slots for the advice upper inclusion

Holzer (2002), Theorem 26 (Petersen).  Typed finite layers and their
numbering follow the finite-layer argument in CollapseForward.
A schedule is selected using only the defined-time positional
predicate.  Marker symbols do not consume bits in the buffer.
-/

namespace Agafonov.Holzer

/-- The advice upper inclusion of Holzer, Theorem 26. -/
def HolzerAdviceDiUpperStatement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ mode : HolzerTrajectory,
    HolzerAdvicePoly (HolzerUniformDiClass Bool k true false mode) ⊆
      HolzerConstantWidthBPClass true

/-- The upper inclusion of the advice union in nonuniform NC¹
(Holzer, Theorem 26). -/
def HolzerAdviceDiUnionStatement : Prop :=
  ∀ mode : HolzerTrajectory,
    {A | ∃ k, 0 < k ∧
      A ∈ HolzerAdvicePoly (HolzerUniformDiClass Bool k true false mode)} ⊆
        HolzerNCOneClass

noncomputable section

inductive AdviceNode (n : ℕ) (S : Type) where
  | query (i : Fin n) (l r : S)
  | split (l r : S)
  | relay (r : S)

def adviceStep {n : ℕ} {S : Type} (x : Fin n → Bool)
    (v : AdviceNode n S) (r : S) : Prop :=
  match v with
  | .query i l u => r = (if x i then u else l)
  | .split l u => r = l ∨ r = u
  | .relay u => r = u

def adviceDet {n : ℕ} {S : Type} (v : AdviceNode n S) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

abbrev AdviceLayer (n : ℕ) (S : Type) := S → AdviceNode n S

def advicePath {n : ℕ} {S : Type} (x : Fin n → Bool) :
    List (AdviceLayer n S) → S → S → Prop
  | [], s, r => r = s
  | f :: fs, s, r => ∃ u, adviceStep x (f s) u ∧ advicePath x fs u r

/-- One typed layer consumes exactly one program transition. (Holzer, Theorem 26). -/
theorem advice_path_one {n : ℕ} {S : Type} (x : Fin n → Bool)
    (f : AdviceLayer n S) (s r : S) :
    advicePath x [f] s r ↔ adviceStep x (f s) r := by
  constructor
  · rintro ⟨u,hu,he⟩
    change r = u at he
    subst u
    exact hu
  · intro h
    exact ⟨r,h,rfl⟩

/-- A path across concatenated layers factors at the shared slot. (Holzer, Theorem 26). -/
theorem advice_path_append {n : ℕ} {S : Type} (x : Fin n → Bool)
    (fs gs : List (AdviceLayer n S)) (s r : S) :
    advicePath x (fs ++ gs) s r ↔
      ∃ u, advicePath x fs s u ∧ advicePath x gs u r := by
  induction fs generalizing s with
  | nil =>
      constructor
      · intro h
        exact ⟨s,rfl,h⟩
      · rintro ⟨u,hu,h⟩
        change u = s at hu
        subst u
        exact h
  | cons f fs ih =>
      constructor
      · rintro ⟨v,hv,h⟩
        obtain ⟨u,hu,hg⟩ := (ih v).mp h
        exact ⟨u,⟨v,hv,hu⟩,hg⟩
      · rintro ⟨u,⟨v,hv,hu⟩,hg⟩
        exact ⟨v,hv,(ih v).mpr ⟨u,hu,hg⟩⟩

private def adviceNumberNode {n : ℕ} {S : Type} [Fintype S]
    (v : AdviceNode n S) : HolzerBranchNode n (Fintype.card S) :=
  match v with
  | .query i l r => .query i (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .split l r => .split (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .relay r => .relay (Fintype.equivFin S r)

private theorem advice_number_step {n : ℕ} {S : Type} [Fintype S]
    (x : Fin n → Bool) (v : AdviceNode n S) (r : S) :
    HolzerBranchStep x (adviceNumberNode v) (Fintype.equivFin S r) ↔
      adviceStep x v r := by
  cases v with
  | query i l u =>
      cases h : x i <;> simp [adviceNumberNode,HolzerBranchStep,adviceStep,h]
  | split l u => simp [adviceNumberNode,HolzerBranchStep,adviceStep]
  | relay u => simp [adviceNumberNode,HolzerBranchStep,adviceStep]

def adviceNumberProgram {n : ℕ} {S : Type} [Fintype S]
    (fs : List (AdviceLayer n S)) (s : S) (F : S → Prop) : HolzerLayeredProgram n := by
  classical
  exact ⟨Fintype.card S,fs.length,Fintype.equivFin S s,
    Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)),
    fun i j => adviceNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j))⟩

private theorem advice_number_reach {n : ℕ} {S : Type} [Fintype S]
    (fs : List (AdviceLayer n S)) (s : S) (F : S → Prop) (x : Fin n → Bool)
    (t : ℕ) (ht : t ≤ fs.length) (r : S) :
    HolzerBPReach (adviceNumberProgram fs s F) x t (Fintype.equivFin S r) ↔
      advicePath x (fs.take t) s r := by
  induction t generalizing r with
  | zero =>
      change Fintype.equivFin S r = Fintype.equivFin S s ↔ r = s
      exact (Fintype.equivFin S).injective.eq_iff
  | succ t ih =>
      have hlt : t < fs.length := by omega
      rw [List.take_succ_eq_append_getElem hlt,advice_path_append]
      constructor
      · rintro ⟨h,u,hu,he⟩
        let v := (Fintype.equivFin S).symm u
        have hv : Fintype.equivFin S v = u := Equiv.apply_symm_apply _ _
        refine ⟨v,(ih (by omega) v).mp ?_,(advice_path_one x _ _ _).mpr ?_⟩
        · rw [hv]
          exact hu
        · apply (advice_number_step x _ r).mp
          exact he
      · rintro ⟨v,hv,he⟩
        refine ⟨hlt,Fintype.equivFin S v,(ih (by omega) v).mpr hv,?_⟩
        have hh := (advice_number_step x ((fs[t]'hlt) v) r).mpr
          ((advice_path_one x _ _ _).mp he)
        change HolzerBranchStep x
          (adviceNumberNode ((fs[t]'hlt) ((Fintype.equivFin S).symm (Fintype.equivFin S v))))
          (Fintype.equivFin S r)
        rw [Equiv.symm_apply_apply]
        exact hh

/-- Finite slot numbering preserves exhaustion acceptance. (Holzer, Theorem 26). -/
theorem advice_number_accepts {n : ℕ} {S : Type} [Fintype S]
    (fs : List (AdviceLayer n S)) (s : S) (F : S → Prop) (x : Fin n → Bool) :
    HolzerBPAccepts (adviceNumberProgram fs s F) x ↔
      ∃ r, advicePath x fs s r ∧ F r := by
  classical
  constructor
  · rintro ⟨u,hu,hF⟩
    let r := (Fintype.equivFin S).symm u
    have he : Fintype.equivFin S r = u := Equiv.apply_symm_apply _ _
    have hr : HolzerBPReach (adviceNumberProgram fs s F) x fs.length
        (Fintype.equivFin S r) := by
      rw [he]
      exact hu
    have hp := (advice_number_reach fs s F x fs.length le_rfl r).mp hr
    rw [List.take_length] at hp
    refine ⟨r,hp,?_⟩
    change u ∈ Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)) at hF
    exact (Finset.mem_filter.mp hF).2
  · rintro ⟨r,hr,hF⟩
    refine ⟨Fintype.equivFin S r,?_ ,?_⟩
    · apply (advice_number_reach fs s F x fs.length le_rfl r).mpr
      rw [List.take_length]
      exact hr
    · change Fintype.equivFin S r ∈
        Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Equiv.symm_apply_apply]
      exact hF

/-- Numbering preserves the absence of split nodes on every layer. (Holzer, Theorem 26). -/
theorem advice_number_det {n : ℕ} {S : Type} [Fintype S]
    (fs : List (AdviceLayer n S)) (s : S) (F : S → Prop)
    (h : ∀ f ∈ fs, ∀ r, adviceDet (f r)) :
    HolzerBPDeterministic (adviceNumberProgram fs s F) := by
  intro i j
  have hv : adviceDet ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) :=
    h _ (List.getElem_mem i.isLt) _
  have hn : (adviceNumberProgram fs s F).nodes i j =
      adviceNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) := rfl
  rw [hn]
  generalize (fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j) = v at hv ⊢
  cases v with
  | query i l r => trivial
  | split l r => exact hv
  | relay r => trivial

private theorem advice_schedule_exists {k q : ℕ}
    (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n t : ℕ) :
    ∃ p : Fin k → Fin (n+2),
      ∀ (w : List Bool) (c : HolzerConfig k q w.length),
        w.length = n → HolzerRun (HolzerUniformExecution M) w t c →
        ∀ i, (p i).val = (c.pos i).val := by
  classical
  by_cases h : ∃ (u : List Bool) (d : HolzerConfig k q u.length),
      u.length = n ∧ HolzerRun (HolzerUniformExecution M) u t d
  · obtain ⟨u,d,hu,hd⟩ := h
    refine ⟨fun i => ⟨(d.pos i).val,by have hb := (d.pos i).isLt; omega⟩,?_⟩
    intro w c hw hc i
    exact congrFun (hP u w (hu.trans hw.symm) t d c hd hc) i
  · refine ⟨fun _ => ⟨0,by omega⟩,?_⟩
    intro w c hw hc
    exact (h ⟨w,c,hw,hc⟩).elim

/-- Choose positions only at common defined times; unrealized times
have an arbitrary bounded tuple (Holzer, Theorem 26). -/
def adviceSchedule {k q : ℕ}
    (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n t : ℕ) :
    Fin k → Fin (n+2) :=
  Classical.choose (advice_schedule_exists M hP n t)

/-- A selected schedule agrees with every actual prefix at that time
(Holzer, Theorem 26). -/
theorem advice_schedule_actual {k q : ℕ}
    (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M))
    (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length)
    (hc : HolzerRun (HolzerUniformExecution M) w t c) :
    adviceSchedule M hP w.length t = c.pos := by
  funext i
  apply Fin.ext
  exact Classical.choose_spec (advice_schedule_exists M hP w.length t)
    w c rfl hc i

/-- Only the defined-time consequence of each mode is needed
(Holzer, Theorem 26). -/
theorem advice_mode_P {k q : ℕ} (M : HolzerMachine Bool k q)
    (mode : HolzerTrajectory) (h : HolzerUniformDI mode M) :
    HolzerP (HolzerUniformExecution M) := by
  cases mode with
  | definedTime => exact h
  | full => exact HolzerF_implies_P h
  | synchronized => exact h.1

abbrev AdviceBits (k : ℕ) := Fin k → Bool

/-- Left summand is live; right summand is a latched verdict. -/
abbrev AdviceStatus (q : ℕ) := Fin q ⊕ Bool

abbrev AdviceWork (k q : ℕ) := AdviceStatus q × AdviceBits k

abbrev AdviceAddress (k n : ℕ) := Fin k → Fin (n+2)

def adviceClear (k : ℕ) : AdviceBits k := fun _ => false

def adviceReady {k q : ℕ} (s : AdviceStatus q) : AdviceWork k q :=
  (s,adviceClear k)

/-- Exactly two extra control values suffice for the outcomes
(Holzer, Theorem 26). -/
theorem adviceWork_card (k q : ℕ) :
    Fintype.card (AdviceWork k q) = (q+2)*2^k := by
  change Fintype.card ((Fin q ⊕ Bool) × (Fin k → Bool)) = _
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_pi_const,Fintype.card_bool]

private def advicePut {k : ℕ} (v : AdviceBits k) (i : Fin k) (b : Bool) :
    AdviceBits k := fun j => if j = i then b else v j

def adviceBit {k n : ℕ} (x : Fin n → Bool)
    (p : AdviceAddress k n) (i : Fin k) : Bool :=
  if h : 0 < (p i).val ∧ (p i).val < n+1 then
    x ⟨(p i).val-1,by omega⟩
  else false

private def adviceReadLayer {k q n : ℕ} (p : AdviceAddress k n)
    (i : Fin k) (z : AdviceWork k q) : AdviceNode n (AdviceWork k q) :=
  if h : 0 < (p i).val ∧ (p i).val < n+1 then
    .query ⟨(p i).val-1,by omega⟩
      (z.1,advicePut z.2 i false) (z.1,advicePut z.2 i true)
  else .relay (z.1,advicePut z.2 i false)

private theorem advice_read_step {k q n : ℕ} (x : Fin n → Bool)
    (p : AdviceAddress k n) (i : Fin k) (s : AdviceStatus q)
    (v : AdviceBits k) (z : AdviceWork k q) :
    adviceStep x (adviceReadLayer p i (s,v)) z ↔
      z = (s,advicePut v i (adviceBit x p i)) := by
  by_cases h : 0 < (p i).val ∧ (p i).val < n+1
  · let j : Fin n := ⟨(p i).val-1,by omega⟩
    have hb : adviceBit x p i = x j := by
      unfold adviceBit
      rw [dif_pos h]
    rw [hb]
    have he : adviceReadLayer p i (s,v) =
        AdviceNode.query j (s,advicePut v i false)
          (s,advicePut v i true) := by
      exact dif_pos h
    rw [he]
    cases hx : x j <;> simp [adviceStep,hx]
  · simp only [adviceReadLayer,adviceBit,dif_neg h,adviceStep]

private def adviceReadMany {k n : ℕ} (x : Fin n → Bool)
    (p : AdviceAddress k n) : List (Fin k) → AdviceBits k → AdviceBits k
  | [],v => v
  | i::is,v => adviceReadMany x p is (advicePut v i (adviceBit x p i))

private theorem advice_read_many {k q n : ℕ} (x : Fin n → Bool)
    (p : AdviceAddress k n) (is : List (Fin k)) (s : AdviceStatus q)
    (v : AdviceBits k) (z : AdviceWork k q) :
    advicePath x (is.map (adviceReadLayer p)) (s,v) z ↔
      z = (s,adviceReadMany x p is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      constructor
      · rintro ⟨u,hu,hp⟩
        have he := (advice_read_step x p i s v u).mp hu
        subst u
        exact (ih _).mp hp
      · intro h
        exact ⟨_,(advice_read_step x p i s v _).mpr rfl,(ih _).mpr h⟩

private theorem advice_read_value {k n : ℕ} (x : Fin n → Bool)
    (p : AdviceAddress k n) (is : List (Fin k)) (v : AdviceBits k) (j : Fin k) :
    adviceReadMany x p is v j = if j ∈ is then adviceBit x p j else v j := by
  induction is generalizing v with
  | nil => simp [adviceReadMany]
  | cons i is ih =>
      rw [adviceReadMany,ih]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases he : j = i <;> simp [advicePut,hj,he]

private def adviceHeadList (k : ℕ) : List (Fin k) := List.ofFn id

def adviceReads {k q n : ℕ} (p : AdviceAddress k n) :
    List (AdviceLayer n (AdviceWork k q)) :=
  (adviceHeadList k).map (adviceReadLayer p)

/-- Reading every scheduled cell overwrites the buffer, preserving
the live or latched status (Holzer, Theorem 26). -/
theorem advice_reads_path {k q n : ℕ} (x : Fin n → Bool)
    (p : AdviceAddress k n) (s : AdviceStatus q) (v : AdviceBits k)
    (z : AdviceWork k q) :
    advicePath x (adviceReads p) (s,v) z ↔
      z = (s,adviceBit x p) := by
  have he : adviceReadMany x p (adviceHeadList k) v = adviceBit x p := by
    funext j
    rw [advice_read_value]
    have hj : j ∈ adviceHeadList k := List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [if_pos hj]
  unfold adviceReads
  rw [advice_read_many,he]

/-- Exactly one layer per scheduled head (Holzer, Theorem 26). -/
theorem advice_reads_length {k q n : ℕ} (p : AdviceAddress k n) :
    (adviceReads (q := q) p).length = k := by
  simp [adviceReads,adviceHeadList]

/-- Every read slot, including unreachable ones, is deterministic
(Holzer, Theorem 26). -/
theorem advice_reads_det {k q n : ℕ} (p : AdviceAddress k n) :
    ∀ f ∈ adviceReads (q := q) p, ∀ z, adviceDet (f z) := by
  intro f hf z
  change f ∈ (adviceHeadList k).map (adviceReadLayer p) at hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  by_cases h : 0 < (p i).val ∧ (p i).val < n+1
  · simp only [adviceReadLayer,dif_pos h,adviceDet]
  · simp only [adviceReadLayer,dif_neg h,adviceDet]

def adviceView {k n : ℕ} (p : AdviceAddress k n)
    (v : AdviceBits k) : HolzerView Bool k :=
  fun i => if (p i).val = 0 then .left
    else if (p i).val = n+1 then .right else .letter (v i)

/-- The markers are recovered from the schedule, and the buffer
contains exactly the ordinary letters (Holzer, Theorem 26). -/
theorem advice_view_actual {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) :
    adviceView c.pos (adviceBit (HolzerBPInput w) c.pos) =
      HolzerObserve w c := by
  funext i
  by_cases hl : (c.pos i).val = 0
  · simp [adviceView,HolzerObserve,HolzerRead,hl]
  · by_cases hr : (c.pos i).val = w.length+1
    · simp [adviceView,HolzerObserve,HolzerRead,hr]
    · have hp : 0 < (c.pos i).val ∧ (c.pos i).val < w.length+1 := by
        have hb := (c.pos i).isLt
        omega
      simp [adviceView,adviceBit,HolzerBPInput,HolzerObserve,HolzerRead,hl,hr,hp]

end

end Agafonov.Holzer

#print axioms Agafonov.Holzer.advice_path_one
#print axioms Agafonov.Holzer.advice_path_append
#print axioms Agafonov.Holzer.advice_number_accepts
#print axioms Agafonov.Holzer.advice_number_det
#print axioms Agafonov.Holzer.advice_schedule_actual
#print axioms Agafonov.Holzer.advice_mode_P
#print axioms Agafonov.Holzer.adviceWork_card
#print axioms Agafonov.Holzer.advice_reads_path
#print axioms Agafonov.Holzer.advice_reads_length
#print axioms Agafonov.Holzer.advice_reads_det
#print axioms Agafonov.Holzer.advice_view_actual
