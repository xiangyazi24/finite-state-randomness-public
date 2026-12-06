module
public import Agafonov.Holzer.LayerGapTokenScan
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
@[expose] public section

/-!
# A one-way scout/target walk

Holzer (2002), Lemma 7.  The scout validates whole layers, including
unselected rows.  The selected-target head is stationary while the
old source becomes the next scout.  The final scout must reach Right
after End before the selected terminal tag can be accepted.
-/

namespace Agafonov.Holzer

open Relation

noncomputable section

/-- Finite control at token boundaries (Lemma 7). In select, seek and
skip, the Boolean head parameter names the old source. In validate
and terminalValidate it names the scout. -/
inductive LayerGapPhase where
  | initFirst
  | initSecond
  | validate (scout seen dirty : Bool) (count : Fin 3)
  | select (source terminal : Bool)
  | skip (source terminal : Bool)
  | seek (source terminal : Bool)
  | terminalValidate (scout seen : Bool)
  | endCheck (scout : Bool)
  | terminalTarget (target : Bool)
  | done
  deriving DecidableEq, Fintype

/-- Store at most two bits of a token during a three-bit read. -/
inductive LayerGapControl where
  | first (p : LayerGapPhase)
  | second (p : LayerGapPhase) (a : Bool)
  | third (p : LayerGapPhase) (a b : Bool)
  deriving DecidableEq, Fintype

def layerGapCountNext (det : Bool) (c : Fin 3) : Option (Fin 3) :=
  if h : c.val < layerGapDegreeCap det then
    some ⟨c.val + 1, by
      have hc : layerGapDegreeCap det ≤ 2 := by cases det <;> decide
      omega⟩
  else none

/-- Deterministic token-boundary transition, except that the same
validator also serves the degree-two mode. Absence means rejection. -/
def layerGapNextSingle (det : Bool) :
    LayerGapPhase → LayerGapToken → Option LayerGapPhase
  | .initFirst, .layer => some .initSecond
  | .initSecond, .layer => some (.validate true false false 0)
  | .validate h seen _ c, .zero => some (.validate h seen true c)
  | .validate h seen _ c, .one =>
      (layerGapCountNext det c).map (fun d => .validate h seen true d)
  | .validate h _ _ _, .row => some (.validate h true false 0)
  | .validate h seen dirty _, .layer =>
      if seen && !dirty then some (.select (!h) false) else none
  | .validate h seen dirty _, .last =>
      if seen && !dirty then some (.select (!h) true) else none
  | .select h terminal, .zero => some (.skip h terminal)
  | .select h terminal, .one => some (.seek h terminal)
  | .skip h false, .zero => some (.skip h false)
  | .skip h false, .one => some (.skip h false)
  | .skip h false, .row => some (.select h false)
  | .skip h true, .accept => some (.select h true)
  | .skip h true, .reject => some (.select h true)
  | .seek h terminal, .zero => some (.seek h terminal)
  | .seek h terminal, .one => some (.seek h terminal)
  | .seek h terminal, .row => some (.seek h terminal)
  | .seek h false, .layer => some (.validate h false false 0)
  | .seek h true, .last => some (.terminalValidate h false)
  | .terminalValidate h _, .accept => some (.terminalValidate h true)
  | .terminalValidate h _, .reject => some (.terminalValidate h true)
  | .terminalValidate h true, .endMark => some (.endCheck h)
  | .terminalTarget _, .accept => some .done
  | _, _ => none

/-- Only a true indicator in degree-two mode admits a choice. -/
def layerGapTokenNext (det : Bool) (p : LayerGapPhase)
    (t : LayerGapToken) : List LayerGapPhase :=
  if det then (layerGapNextSingle det p t).toList
  else
    match p,t with
    | .select h terminal, .one => [.seek h terminal,.skip h terminal]
    | _,_ => (layerGapNextSingle det p t).toList

def layerGapReadHead : LayerGapPhase → Option Bool
  | .initFirst => some false
  | .initSecond => some true
  | .validate h _ _ _ => some h
  | .select h _ => some h
  | .skip h _ => some (!h)
  | .seek h _ => some h
  | .terminalValidate h _ => some h
  | .terminalTarget h => some h
  | .endCheck _ => none
  | .done => none

def layerGapCheckHead : LayerGapPhase → Option Bool
  | .endCheck h => some h
  | _ => none

/-- Read an ordinary bit and move just that head. Both markers block
the attempted read. No branch reads a head at a numerical address. -/
def layerGapReadBy {σ : Type} (v : Bool → HolzerTapeSym Bool)
    (i : Option Bool) (f : Bool → List σ) : List (σ × Option Bool) :=
  match i with
  | none => []
  | some h =>
      match v h with
      | .letter b => (f b).map (fun s => (s,some h))
      | _ => []

/-- The finite bit table. The sole final label has an empty row
for every observation, including unreachable observations. -/
def layerGapActions (det : Bool) : LayerGapBitTable LayerGapControl
  | .first p, v =>
      match layerGapCheckHead p with
      | some h =>
          if v h = .right then [(.first (.terminalTarget (!h)),none)]
          else []
      | none =>
          layerGapReadBy v (layerGapReadHead p) (fun a => [.second p a])
  | .second p a, v =>
      layerGapReadBy v (layerGapReadHead p) (fun b => [.third p a b])
  | .third p a b, v =>
      layerGapReadBy v (layerGapReadHead p) (fun c =>
        (layerGapTokenNext det p (layerGapDecode a b c)).map LayerGapControl.first)

private theorem layerGap_unique_nil {α : Type} :
    LayerGapUnique ([] : List α) := by
  intro a ha
  exact (List.not_mem_nil ha).elim

private theorem layerGap_unique_single {α : Type} (x : α) :
    LayerGapUnique [x] := by
  intro a ha b hb
  exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

private theorem layerGap_unique_option {α : Type} (o : Option α) :
    LayerGapUnique o.toList := by
  cases o with
  | none => exact layerGap_unique_nil
  | some x => exact layerGap_unique_single x

private theorem layerGap_unique_map {α β : Type} (f : α → β)
    {xs : List α} (h : LayerGapUnique xs) :
    LayerGapUnique (xs.map f) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  rw [h x hx y hy]

private theorem layerGap_readBy_unique {σ : Type}
    (v : Bool → HolzerTapeSym Bool) (i : Option Bool)
    (f : Bool → List σ) (h : ∀ b, LayerGapUnique (f b)) :
    LayerGapUnique (layerGapReadBy v i f) := by
  cases i with
  | none => exact layerGap_unique_nil
  | some j =>
      cases hv : v j with
      | left =>
          rw [layerGapReadBy,hv]
          exact layerGap_unique_nil
      | right =>
          rw [layerGapReadBy,hv]
          exact layerGap_unique_nil
      | letter b =>
          rw [layerGapReadBy,hv]
          exact layerGap_unique_map _ (h b)

/-- Global raw functionality in degree-one mode, not only on reachable
states or well-formed inputs (Lemma 7). -/
theorem layerGap_actions_det :
    ∀ s v, LayerGapUnique (layerGapActions true s v) := by
  intro s v
  cases s with
  | first p =>
      cases h : layerGapCheckHead p with
      | none =>
          simp only [layerGapActions,h]
          exact layerGap_readBy_unique _ _ _ (fun _ => layerGap_unique_single _)
      | some i =>
          simp only [layerGapActions,h]
          by_cases hr : v i = .right
          · rw [ite_eq_left hr]
            exact layerGap_unique_single _
          · rw [ite_eq_right hr]
            exact layerGap_unique_nil
  | second p a =>
      rw [layerGapActions]
      exact layerGap_readBy_unique _ _ _ (fun _ => layerGap_unique_single _)
  | third p a b =>
      rw [layerGapActions]
      apply layerGap_readBy_unique
      intro c
      apply layerGap_unique_map
      exact layerGap_unique_option (layerGapNextSingle true p (layerGapDecode a b c))

theorem layerGap_actions_done (det : Bool) (v : Bool → HolzerTapeSym Bool) :
    layerGapActions det (.first .done) v = [] := rfl

/-- Orient the residual pair by the currently designated head. -/
def layerGapPair (i : Bool) (xs other : List Bool) : LayerGapTape :=
  fun j => if j = i then xs else other

theorem layerGap_pair_swap (i : Bool) (xs other : List Bool) :
    layerGapPair (!i) other xs = layerGapPair i xs other := by
  funext j
  cases i <;> cases j <;> rfl

theorem layerGap_pair_apply (i b : Bool) (xs other : List Bool) :
    layerGapApply (some i) (layerGapPair i (b :: xs) other) =
      layerGapPair i xs other := by
  funext j
  by_cases h : j = i
  · subst j
    simp [layerGapApply,layerGapPair]
  · simp [layerGapApply,layerGapPair,h]

private theorem layerGap_read_step_iff {σ : Type}
    (δ : LayerGapBitTable σ) (s : σ) (i : Bool)
    (xs other : List Bool) (f : Bool → List σ)
    (he : δ s (layerGapView (layerGapPair i xs other)) =
      layerGapReadBy (layerGapView (layerGapPair i xs other)) (some i) f)
    (z : LayerGapStreamConfig σ) :
    LayerGapStreamStep δ (s,layerGapPair i xs other) z ↔
      ∃ b rest, xs = b :: rest ∧ z.1 ∈ f b ∧
        z.2 = layerGapPair i rest other := by
  cases xs with
  | nil =>
      have hn : δ s (layerGapView (layerGapPair i [] other)) = [] := by
        rw [he]
        simp [layerGapReadBy,layerGapView,layerGapPair]
      constructor
      · rintro ⟨o,ho,_,_⟩
        change (z.1,o) ∈ δ s (layerGapView (layerGapPair i [] other)) at ho
        rw [hn] at ho
        exact (List.not_mem_nil ho).elim
      · rintro ⟨_,_,h,_,_⟩
        cases h
  | cons b rest =>
      have hn : δ s (layerGapView (layerGapPair i (b :: rest) other)) =
          (f b).map (fun t => (t,some i)) := by
        rw [he]
        simp [layerGapReadBy,layerGapView,layerGapPair]
      constructor
      · rintro ⟨o,ho,_,hz⟩
        change (z.1,o) ∈ δ s (layerGapView (layerGapPair i (b :: rest) other)) at ho
        rw [hn] at ho
        obtain ⟨r,hr,hh⟩ := List.mem_map.mp ho
        have hs : r = z.1 := congrArg Prod.fst hh
        have hm : some i = o := congrArg Prod.snd hh
        rw [hs] at hr
        refine ⟨b,rest,rfl,hr,?_⟩
        change z.2 = layerGapApply o (layerGapPair i (b :: rest) other) at hz
        rw [hz,← hm,layerGap_pair_apply]
      · rintro ⟨c,tail,hc,ht,hz⟩
        have hcb : c = b := (List.cons.inj hc).1.symm
        have htr : tail = rest := (List.cons.inj hc).2.symm
        subst c
        subst tail
        refine ⟨some i,?_,?_,?_⟩
        · change (z.1,some i) ∈
            δ s (layerGapView (layerGapPair i (b :: rest) other))
          rw [hn]
          exact List.mem_map.mpr ⟨z.1,ht,rfl⟩
        · intro j hj
          have hji := Option.some.inj hj
          subst j
          simp [layerGapPair]
        · change z.2 = layerGapApply (some i) (layerGapPair i (b :: rest) other)
          rw [hz,layerGap_pair_apply]

def LayerGapThreeSteps {σ : Type} (δ : LayerGapBitTable σ)
    (x y : LayerGapStreamConfig σ) : Prop :=
  ∃ z u, LayerGapStreamStep δ x z ∧ LayerGapStreamStep δ z u ∧
    LayerGapStreamStep δ u y

/-- Exact token-read contract in both directions. A short residual
cannot complete a token, even if its existing bits match a prefix.
The other head is untouched (Lemma 7). -/
theorem layerGap_token_macro_iff (det : Bool) (p : LayerGapPhase)
    (i : Bool) (xs other : List Bool) (z : LayerGapStreamConfig LayerGapControl)
    (hr : layerGapReadHead p = some i) (hc : layerGapCheckHead p = none) :
    LayerGapThreeSteps (layerGapActions det)
      (.first p,layerGapPair i xs other) z ↔
      ∃ a b c rest next, xs = a :: b :: c :: rest ∧
        next ∈ layerGapTokenNext det p (layerGapDecode a b c) ∧
        z = (.first next,layerGapPair i rest other) := by
  have hf (ws : List Bool) :
      layerGapActions det (.first p) (layerGapView (layerGapPair i ws other)) =
      layerGapReadBy (layerGapView (layerGapPair i ws other)) (some i)
        (fun a => [.second p a]) := by
    simp only [layerGapActions,hc,hr]
  have hs (a : Bool) (ws : List Bool) :
      layerGapActions det (.second p a) (layerGapView (layerGapPair i ws other)) =
      layerGapReadBy (layerGapView (layerGapPair i ws other)) (some i)
        (fun b => [.third p a b]) := by
    simp only [layerGapActions,hr]
  have ht (a b : Bool) (ws : List Bool) :
      layerGapActions det (.third p a b) (layerGapView (layerGapPair i ws other)) =
      layerGapReadBy (layerGapView (layerGapPair i ws other)) (some i)
        (fun c => (layerGapTokenNext det p (layerGapDecode a b c)).map
          LayerGapControl.first) := by
    simp only [layerGapActions,hr]
  constructor
  · rintro ⟨u,v,hu,hv,hz⟩
    obtain ⟨a,as,ha,hsa,hpa⟩ :=
      (layerGap_read_step_iff (layerGapActions det) (.first p) i xs other
        _ (hf xs) u).mp hu
    have heu : u = (.second p a,layerGapPair i as other) :=
      Prod.ext (List.mem_singleton.mp hsa) hpa
    subst u
    obtain ⟨b,bs,hb,hsb,hpb⟩ :=
      (layerGap_read_step_iff (layerGapActions det) (.second p a) i as other
        _ (hs a as) v).mp hv
    have hev : v = (.third p a b,layerGapPair i bs other) :=
      Prod.ext (List.mem_singleton.mp hsb) hpb
    subst v
    obtain ⟨c,rest,hc',hsc,hpc⟩ :=
      (layerGap_read_step_iff (layerGapActions det) (.third p a b) i bs other
        _ (ht a b bs) z).mp hz
    obtain ⟨next,hn,he⟩ := List.mem_map.mp hsc
    exact ⟨a,b,c,rest,next,by rw [ha,hb,hc'],hn,Prod.ext he.symm hpc⟩
  · rintro ⟨a,b,c,rest,next,rfl,hn,rfl⟩
    refine ⟨(.second p a,layerGapPair i (b :: c :: rest) other),
      (.third p a b,layerGapPair i (c :: rest) other),?_,?_,?_⟩
    · apply (layerGap_read_step_iff (layerGapActions det) (.first p) i
        (a :: b :: c :: rest) other _ (hf (a :: b :: c :: rest)) _).mpr
      exact ⟨a,b :: c :: rest,rfl,List.mem_singleton_self _,rfl⟩
    · apply (layerGap_read_step_iff (layerGapActions det) (.second p a) i
        (b :: c :: rest) other _ (hs a (b :: c :: rest)) _).mpr
      exact ⟨b,c :: rest,rfl,List.mem_singleton_self _,rfl⟩
    · apply (layerGap_read_step_iff (layerGapActions det) (.third p a b) i
        (c :: rest) other _ (ht a b (c :: rest)) _).mpr
      exact ⟨c,rest,rfl,List.mem_map.mpr ⟨next,hn,rfl⟩,rfl⟩

/-- The terminal right-marker guard rejects every nonempty residual,
not only complete extra tokens (Lemma 7). -/
theorem layerGap_end_check_iff (det i : Bool) (xs other : List Bool)
    (z : LayerGapStreamConfig LayerGapControl) :
    LayerGapStreamStep (layerGapActions det)
      (.first (.endCheck i),layerGapPair i xs other) z ↔
      xs = [] ∧ z = (.first (.terminalTarget (!i)),layerGapPair i xs other) := by
  cases xs with
  | nil =>
      have ha : layerGapActions det (.first (.endCheck i))
          (layerGapView (layerGapPair i [] other)) =
          [(.first (.terminalTarget (!i)),none)] := by
        simp [layerGapActions,layerGapCheckHead,layerGapView,layerGapPair]
      constructor
      · rintro ⟨o,ho,_,hz⟩
        change (z.1,o) ∈ layerGapActions det (.first (.endCheck i))
          (layerGapView (layerGapPair i [] other)) at ho
        rw [ha] at ho
        have he := List.mem_singleton.mp ho
        have hs : z.1 = LayerGapControl.first (.terminalTarget (!i)) :=
          (Prod.mk.inj he).1
        have hm : o = none := (Prod.mk.inj he).2
        subst hm
        exact ⟨rfl,Prod.ext hs hz⟩
      · rintro ⟨_,rfl⟩
        refine ⟨none,?_,?_,rfl⟩
        · change (.first (.terminalTarget (!i)),none) ∈
            layerGapActions det (.first (.endCheck i))
              (layerGapView (layerGapPair i [] other))
          rw [ha]
          exact List.mem_singleton_self _
        · intro b h
          cases h
  | cons b rest =>
      have ha : layerGapActions det (.first (.endCheck i))
          (layerGapView (layerGapPair i (b :: rest) other)) = [] := by
        simp [layerGapActions,layerGapCheckHead,layerGapView,layerGapPair]
      constructor
      · rintro ⟨o,ho,_,_⟩
        change (z.1,o) ∈ layerGapActions det (.first (.endCheck i))
          (layerGapView (layerGapPair i (b :: rest) other)) at ho
        rw [ha] at ho
        exact (List.not_mem_nil ho).elim
      · rintro ⟨h,_⟩
        cases h

/-- Finite-control operational suffix language, kept separate from
the declarative graph language until their equivalence is established. -/
def layerGapOperationalLanguage (det : Bool) : Set (List Bool) :=
  layerGapStreamLanguage (layerGapActions det) (.first .initFirst) (.first .done)

def layerGapWalkMachine (det : Bool) :
    HolzerMachine Bool 2 (Fintype.card LayerGapControl) :=
  layerGapMachine (layerGapActions det) (.first .initFirst) (.first .done)

/-- Both path directions through the actual numbered machine (Lemma 7). -/
theorem layerGap_walk_accepts (det : Bool) (w : List Bool) :
    HolzerUniformAccepts (layerGapWalkMachine det) w ↔
      w ∈ layerGapOperationalLanguage det :=
  layerGap_accepts_stream (layerGapActions det) _ _ (layerGap_actions_done det) w

/-- The operational walk is a member of the required uniform class
for both determinism flags (Lemma 7). -/
theorem layerGap_operational_oneWay (det : Bool) :
    layerGapOperationalLanguage det ∈ HolzerUniformClass Bool 2 det true := by
  unfold layerGapOperationalLanguage
  apply layerGap_stream_oneWay
  · intro h
    subst det
    exact layerGap_actions_det
  · exact layerGap_actions_done det


end

end Agafonov.Holzer
