import Agafonov.Holzer.LayerGapEncoding
import Agafonov.Holzer.HeadProgramNumbering
import Agafonov.Holzer.UniformStatement

/-!
# Right-moving finite controllers on two unread suffixes

Holzer (2002), Lemma 7.  A suffix controller sees only the first bit or
Right, and can consume one bit of one stream or remain stationary.
The simulation below uses the frozen signed-displacement and blocked
acceptance semantics, with no sensing of positions.
-/

namespace Agafonov.Holzer

open Relation

noncomputable section

abbrev LayerGapTape := Bool → List Bool
abbrev LayerGapBitTable (σ : Type) :=
  σ → (Bool → HolzerTapeSym Bool) → List (σ × Option Bool)
abbrev LayerGapStreamConfig (σ : Type) := σ × LayerGapTape

def layerGapHead : Bool → Fin 2
  | false => 0
  | true => 1

theorem layerGap_head_injective : Function.Injective layerGapHead := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have hh := congrArg Fin.val h
    change (0 : ℕ) = 1 at hh
    omega
  · have hh := congrArg Fin.val h
    change (1 : ℕ) = 0 at hh
    omega
  · rfl

def layerGapView (u : LayerGapTape) (b : Bool) : HolzerTapeSym Bool :=
  match u b with
  | [] => .right
  | x :: _ => .letter x

def layerGapApply : Option Bool → LayerGapTape → LayerGapTape
  | none, u => u
  | some b, u => fun j => if j = b then (u b).tail else u j

def layerGapMotion : Option Bool → BpMotion 2
  | none => bpStay 2
  | some b => fun i => if i = layerGapHead b then .right else .stay

theorem layerGap_motion_right (o : Option Bool) (i : Fin 2) :
    layerGapMotion o i ≠ .left := by
  cases o with
  | none => simp [layerGapMotion,bpStay]
  | some b =>
      by_cases h : i = layerGapHead b
      · simp [layerGapMotion,h]
      · simp [layerGapMotion,h]

/-- Interpret an unread suffix without allowing position zero (Lemma 7). -/
def LayerGapAt (w : List Bool) (p : HeadPos 2 w.length)
    (u : LayerGapTape) : Prop :=
  ∀ b, ∃ pre : List Bool, w = pre ++ u b ∧
    (p (layerGapHead b)).val = pre.length + 1

theorem layerGap_at_origin (w : List Bool) :
    LayerGapAt w (headOrigin 2 w.length) (fun _ => w) := by
  intro b
  exact ⟨[],rfl,rfl⟩

/-- The abstract and physical observations agree at a represented suffix. -/
theorem layerGap_at_view (w : List Bool) (p : HeadPos 2 w.length)
    (u : LayerGapTape) (h : LayerGapAt w p u) (b : Bool) :
    HolzerRead w (p (layerGapHead b)) = layerGapView u b := by
  obtain ⟨pre,he,hp⟩ := h b
  cases hx : u b with
  | nil =>
      simp only [layerGapView,hx]
      apply (bp_read_right w _).mpr
      have hw : w.length = pre.length := by rw [he,hx]; simp
      omega
  | cons x xs =>
      simp only [layerGapView,hx]
      have he' : w = pre ++ x :: xs := by rw [← hx]; exact he
      have hw := congrArg List.length he'
      simp only [List.length_append,List.length_cons] at hw
      have hz : (p (layerGapHead b)).val ≠ 0 := by omega
      have hr : (p (layerGapHead b)).val ≠ w.length + 1 := by omega
      have hb : w[(p (layerGapHead b)).val - 1]'(by omega) = x :=
        List.getElem_of_append he' (by omega)
      simp [HolzerRead,hz,hr,hb]

/-- Any bounded right/stay displacement implements the indicated suffix
operation, and a consuming displacement has a nonempty source suffix. -/
theorem layerGap_motion_sound (w : List Bool) (p q : HeadPos 2 w.length)
    (u : LayerGapTape) (o : Option Bool) (ha : LayerGapAt w p u)
    (hd : ∀ i, ((q i).val : ℤ) =
      ((p i).val : ℤ) + HolzerOffset (layerGapMotion o i)) :
    (∀ b, o = some b → u b ≠ []) ∧
      LayerGapAt w q (layerGapApply o u) := by
  cases o with
  | none =>
      refine ⟨?_,?_⟩
      · intro b h
        cases h
      · intro j
        obtain ⟨pre,he,hp⟩ := ha j
        have hm := hd (layerGapHead j)
        simp only [layerGapMotion,bpStay,HolzerOffset,add_zero] at hm
        exact ⟨pre,he,by omega⟩
  | some b =>
      have hn : u b ≠ [] := by
        intro hx
        obtain ⟨pre,he,hp⟩ := ha b
        have hw : w.length = pre.length := by rw [he,hx]; simp
        have hm := hd (layerGapHead b)
        have hq := (q (layerGapHead b)).isLt
        simp only [layerGapMotion,↓reduceIte,HolzerOffset] at hm
        omega
      refine ⟨?_,?_⟩
      · intro j hj
        have he := Option.some.inj hj
        subst j
        exact hn
      · intro j
        obtain ⟨pre,he,hp⟩ := ha j
        have hm := hd (layerGapHead j)
        by_cases hj : j = b
        · subst j
          cases hx : u b with
          | nil => exact (hn hx).elim
          | cons x xs =>
              refine ⟨pre ++ [x],?_,?_⟩
              · calc
                  w = pre ++ u b := he
                  _ = (pre ++ [x]) ++ layerGapApply (some b) u b := by
                    simp [layerGapApply,hx,List.append_assoc]
              · simp only [layerGapMotion,↓reduceIte,HolzerOffset] at hm
                simp only [List.length_append,List.length_singleton]
                omega
        · have hh : layerGapHead j ≠ layerGapHead b :=
            fun h => hj (layerGap_head_injective h)
          refine ⟨pre,?_,?_⟩
          · simpa [layerGapApply,hj] using he
          · simp only [layerGapMotion,if_neg hh,HolzerOffset,add_zero] at hm
            omega

/-- A permitted suffix operation has a bounded physical realization. -/
theorem layerGap_motion_complete (w : List Bool) (p : HeadPos 2 w.length)
    (u : LayerGapTape) (o : Option Bool) (ha : LayerGapAt w p u)
    (hn : ∀ b, o = some b → u b ≠ []) :
    ∃ q : HeadPos 2 w.length,
      (∀ i, ((q i).val : ℤ) =
        ((p i).val : ℤ) + HolzerOffset (layerGapMotion o i)) ∧
      LayerGapAt w q (layerGapApply o u) := by
  cases o with
  | none =>
      refine ⟨p,?_,ha⟩
      intro i
      simp [layerGapMotion,bpStay,HolzerOffset]
  | some b =>
      have hb : (p (layerGapHead b)).val + 1 < w.length + 2 := by
        obtain ⟨pre,he,hp⟩ := ha b
        cases hx : u b with
        | nil => exact (hn b rfl hx).elim
        | cons x xs =>
            have hw := congrArg List.length he
            simp only [hx,List.length_append,List.length_cons] at hw
            omega
      let q : HeadPos 2 w.length := fun i =>
        if i = layerGapHead b then ⟨(p (layerGapHead b)).val + 1,hb⟩
        else p i
      have hm (i : Fin 2) : ((q i).val : ℤ) =
          ((p i).val : ℤ) + HolzerOffset (layerGapMotion (some b) i) := by
        by_cases hi : i = layerGapHead b
        · subst i
          simp [q,layerGapMotion,HolzerOffset]
        · simp [q,layerGapMotion,hi,HolzerOffset]
      exact ⟨q,hm,(layerGap_motion_sound w p q u (some b) ha hm).2⟩

/-- A finite suffix transition. Consuming an empty suffix is forbidden. -/
def LayerGapStreamStep {σ : Type} (δ : LayerGapBitTable σ)
    (x y : LayerGapStreamConfig σ) : Prop :=
  ∃ o : Option Bool, (y.1,o) ∈ δ x.1 (layerGapView x.2) ∧
    (∀ b, o = some b → x.2 b ≠ []) ∧
    y.2 = layerGapApply o x.2

/-- Numbering is postponed; the table is independent of the input length. -/
def layerGapTable {σ : Type} (δ : LayerGapBitTable σ) : BpTable σ 2 :=
  fun s v => (δ s (fun b => v (layerGapHead b))).map
    (fun a => (a.1,layerGapMotion a.2))

def LayerGapUnique {α : Type} (xs : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a = b

theorem layerGap_table_functional {σ : Type} (δ : LayerGapBitTable σ)
    (h : ∀ s v, LayerGapUnique (δ s v)) :
    BpFunctional (layerGapTable δ) := by
  intro s v a b ha hb
  change a ∈ (δ s (fun j => v (layerGapHead j))).map
    (fun c => (c.1,layerGapMotion c.2)) at ha
  change b ∈ (δ s (fun j => v (layerGapHead j))).map
    (fun c => (c.1,layerGapMotion c.2)) at hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  rw [h s _ x hx y hy]

theorem layerGap_table_oneWay {σ : Type} [Fintype σ]
    (δ : LayerGapBitTable σ) :
    HolzerOneWay (bpInstruction (layerGapTable δ)) := by
  intro s v a ha i
  let x := (bpCode σ).symm s
  let y := (bpCode σ).symm a.1
  have hm : (y,a.2) ∈ layerGapTable δ x v :=
    (bpInstruction_mem (layerGapTable δ) x v (y,a.2)).mp (by
      simpa [x,y] using ha.1)
  change (y,a.2) ∈ (δ x (fun b => v (layerGapHead b))).map
    (fun c => (c.1,layerGapMotion c.2)) at hm
  obtain ⟨c,_,he⟩ := List.mem_map.mp hm
  have hh : layerGapMotion c.2 = a.2 := congrArg Prod.snd he
  rw [← hh]
  exact layerGap_motion_right c.2 i

/-- Reflect one physical step to a suffix transition (Lemma 7). -/
theorem layerGap_step_sound {σ : Type} (δ : LayerGapBitTable σ)
    (w : List Bool) {a b : BpConfiguration σ 2 w.length}
    {u : LayerGapTape} (ha : LayerGapAt w a.2 u)
    (hs : BpStep w (layerGapTable δ) a b) :
    ∃ v, LayerGapAt w b.2 v ∧
      LayerGapStreamStep δ (a.1,u) (b.1,v) := by
  obtain ⟨m,hm,hd⟩ := hs
  change (b.1,m) ∈ (δ a.1
    (fun j => HolzerRead w (a.2 (layerGapHead j)))).map
      (fun c => (c.1,layerGapMotion c.2)) at hm
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
  have hst : c.1 = b.1 := congrArg Prod.fst he
  have hmo : layerGapMotion c.2 = m := congrArg Prod.snd he
  have hv : (fun j => HolzerRead w (a.2 (layerGapHead j))) =
      layerGapView u := funext (layerGap_at_view w a.2 u ha)
  rw [hv] at hc
  have hc' : (b.1,c.2) ∈ δ a.1 (layerGapView u) := by
    rw [← hst]
    exact hc
  rw [← hmo] at hd
  have hh := layerGap_motion_sound w a.2 b.2 u c.2 ha hd
  exact ⟨layerGapApply c.2 u,hh.2,c.2,hc',hh.1,rfl⟩

/-- Lift one suffix transition to a real step (Lemma 7). -/
theorem layerGap_step_complete {σ : Type} (δ : LayerGapBitTable σ)
    (w : List Bool) {a b : LayerGapStreamConfig σ}
    {p : HeadPos 2 w.length} (ha : LayerGapAt w p a.2)
    (hs : LayerGapStreamStep δ a b) :
    ∃ q : HeadPos 2 w.length,
      BpStep w (layerGapTable δ) (a.1,p) (b.1,q) ∧
      LayerGapAt w q b.2 := by
  obtain ⟨o,ho,hn,he⟩ := hs
  obtain ⟨q,hm,hq⟩ := layerGap_motion_complete w p a.2 o ha hn
  have hv : (fun j => HolzerRead w (p (layerGapHead j))) =
      layerGapView a.2 := funext (layerGap_at_view w p a.2 ha)
  refine ⟨q,⟨layerGapMotion o,?_,hm⟩,?_⟩
  · change (b.1,layerGapMotion o) ∈ (δ a.1
      (fun j => HolzerRead w (p (layerGapHead j)))).map
        (fun c => (c.1,layerGapMotion c.2))
    rw [hv]
    exact List.mem_map.mpr ⟨(b.1,o),ho,rfl⟩
  · rw [he]
    exact hq

/-- Reflect arbitrary finite physical paths, including malformed inputs. -/
theorem layerGap_path_sound {σ : Type} (δ : LayerGapBitTable σ)
    (w : List Bool) {a b : BpConfiguration σ 2 w.length}
    {u : LayerGapTape} (ha : LayerGapAt w a.2 u)
    (hp : ReflTransGen (BpStep w (layerGapTable δ)) a b) :
    ∃ v, LayerGapAt w b.2 v ∧
      ReflTransGen (LayerGapStreamStep δ) (a.1,u) (b.1,v) := by
  induction hp with
  | refl => exact ⟨u,ha,.refl⟩
  | tail _ hs ih =>
      obtain ⟨v,hv,hp⟩ := ih
      obtain ⟨z,hz,ht⟩ := layerGap_step_sound δ w hv hs
      exact ⟨z,hz,hp.tail ht⟩

/-- Lift arbitrary finite suffix paths (Lemma 7). -/
theorem layerGap_path_complete {σ : Type} (δ : LayerGapBitTable σ)
    (w : List Bool) {a b : LayerGapStreamConfig σ}
    {p : HeadPos 2 w.length} (ha : LayerGapAt w p a.2)
    (hp : ReflTransGen (LayerGapStreamStep δ) a b) :
    ∃ q : HeadPos 2 w.length,
      ReflTransGen (BpStep w (layerGapTable δ)) (a.1,p) (b.1,q) ∧
      LayerGapAt w q b.2 := by
  induction hp with
  | refl => exact ⟨p,.refl,ha⟩
  | tail _ hs ih =>
      obtain ⟨q,hp,hq⟩ := ih
      obtain ⟨r,hr,ht⟩ := layerGap_step_complete δ w hq hs
      exact ⟨r,hp.tail hr,ht⟩

def layerGapMachine {σ : Type} [Fintype σ] (δ : LayerGapBitTable σ)
    (start final : σ) : HolzerMachine Bool 2 (Fintype.card σ) :=
  ⟨bpCode σ start,{bpCode σ final},bpInstruction (layerGapTable δ)⟩

def layerGapStreamLanguage {σ : Type} (δ : LayerGapBitTable σ)
    (start final : σ) : Set (List Bool) :=
  {w | ∃ u, ReflTransGen (LayerGapStreamStep δ)
    (start,fun _ => w) (final,u)}

/-- Numbered blocked-final acceptance is exactly finite suffix acceptance. -/
theorem layerGap_accepts_stream {σ : Type} [Fintype σ]
    (δ : LayerGapBitTable σ) (start final : σ)
    (hf : ∀ v, δ final v = []) (w : List Bool) :
    HolzerUniformAccepts (layerGapMachine δ start final) w ↔
      w ∈ layerGapStreamLanguage δ start final := by
  let M := layerGapMachine δ start final
  change HolzerUniformAccepts M w ↔ _
  constructor
  · rintro ⟨t,c,⟨hr,_⟩,hc⟩
    have hs : c.state = bpCode σ final := Finset.mem_singleton.mp hc
    have he : bpConfig (final,c.pos) = c := by
      cases c
      cases hs
      rfl
    have hp : ReflTransGen (HeadLocal M.instruction w)
        (bpConfig (start,headOrigin 2 w.length)) (bpConfig (final,c.pos)) := by
      rw [he]
      exact (headUniformPath_holds 2 _ M w c).mp ⟨t,hr⟩
    have hreal := (headNumber_path w (layerGapTable δ)
      (start,headOrigin 2 w.length) (final,c.pos)).mpr hp
    obtain ⟨u,_,hu⟩ := layerGap_path_sound δ w (layerGap_at_origin w) hreal
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨q,hp,_⟩ := layerGap_path_complete δ w (layerGap_at_origin w) hu
    let c : HolzerConfig 2 (Fintype.card σ) w.length := bpConfig (final,q)
    have hreal : ReflTransGen (HeadLocal M.instruction w)
        (HolzerInitial M.start) c :=
      (headNumber_path w (layerGapTable δ)
        (start,headOrigin 2 w.length) (final,q)).mp hp
    obtain ⟨t,ht⟩ := (headUniformPath_holds 2 _ M w c).mpr hreal
    refine ⟨t,c,⟨ht,?_⟩,?_⟩
    · intro d hd
      obtain ⟨a,ha⟩ := (headUniform_step M w t c d).mp hd
      have hm := ha.1.1
      change a ∈ bpInstruction (layerGapTable δ) (bpCode σ final)
        (HolzerObserve w c) at hm
      have hn : layerGapTable δ final (HolzerObserve w c) = [] := by
        simp [layerGapTable,hf]
      have he : bpInstruction (layerGapTable δ) (bpCode σ final)
          (HolzerObserve w c) = ∅ := by
        classical
        simp [bpInstruction,hn]
      rw [he] at hm
      exact Finset.notMem_empty _ hm
    · exact Finset.mem_singleton_self _

/-- General two-head one-way realization of a finite suffix controller. -/
theorem layerGap_stream_oneWay {σ : Type} [Fintype σ]
    (δ : LayerGapBitTable σ) (start final : σ) (det : Bool)
    (hd : det = true → ∀ s v, LayerGapUnique (δ s v))
    (hf : ∀ v, δ final v = []) :
    layerGapStreamLanguage δ start final ∈
      HolzerUniformClass Bool 2 det true := by
  refine ⟨inferInstance,inferInstance,by decide,Fintype.card σ,
    layerGapMachine δ start final,?_,?_,?_⟩
  · intro h
    exact bpInstruction_det _ (layerGap_table_functional δ (hd h))
  · intro _
    exact layerGap_table_oneWay δ
  · ext w
    exact layerGap_accepts_stream δ start final hf w

#print axioms layerGap_head_injective
#print axioms layerGap_motion_right
#print axioms layerGap_at_origin
#print axioms layerGap_at_view
#print axioms layerGap_motion_sound
#print axioms layerGap_motion_complete
#print axioms layerGap_table_functional
#print axioms layerGap_table_oneWay
#print axioms layerGap_step_sound
#print axioms layerGap_step_complete
#print axioms layerGap_path_sound
#print axioms layerGap_path_complete
#print axioms layerGap_accepts_stream
#print axioms layerGap_stream_oneWay

end

end Agafonov.Holzer
