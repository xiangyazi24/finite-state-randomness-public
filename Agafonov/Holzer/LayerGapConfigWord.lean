module
public import Agafonov.Holzer.LayerGapConfigPaths
public import Mathlib.Tactic.FinCases
@[expose] public section
/-!
# Rectangular configuration words
Holzer (2002), Lemma 7. The grammar is uniquely decodable, even
without a promise of rectangular rows. Rectangularity of the
particular reduction then permits an arithmetic literal selector.
-/
namespace Agafonov.Holzer
noncomputable section
/-- The rectangular graph with its initial relay and terminal tags. -/
def layerGapConfigInstance {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) : LayerGapInstance where
  layers := (layerGapConfigPhases k q w.length).map
    (layerGapConfigLayer M det (HolzerBPInput w))
  terminal := layerGapConfigTerminal k q w.length
def layerGapConfigTokens {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) : List LayerGapToken :=
  (layerGapConfigInstance M det w).tokens
/-- The binary reduction word uses the frozen three-bit encoding. -/
def layerGapConfigWord {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) : List Bool :=
  (layerGapConfigInstance M det w).word
private theorem gapEncode_inj (ts us : List LayerGapToken)
    (h : layerGapEncode ts = layerGapEncode us) : ts = us := by
  induction ts generalizing us with
  | nil =>
      cases us with
      | nil => rfl
      | cons u us =>
          rw [layerGap_encode_cons] at h
          have hl : 0 = (layerGapCode u ++ layerGapEncode us).length :=
            congrArg List.length h
          rw [List.length_append,layerGap_code_length] at hl
          omega
  | cons t ts ih =>
      cases us with
      | nil =>
          rw [layerGap_encode_cons] at h
          have hl : (layerGapCode t ++ layerGapEncode ts).length = 0 :=
            congrArg List.length h
          rw [List.length_append,layerGap_code_length] at hl
          omega
      | cons u us =>
          rw [layerGap_encode_cons,layerGap_encode_cons] at h
          obtain ⟨he,hr⟩ := layerGap_code_prefix h
          subst u
          exact congrArg (List.cons t) (ih us hr)
private theorem gapRow_prefix (r s : LayerGapRow) (xs ys : List LayerGapToken)
    (h : layerGapRowTokens r ++ xs = layerGapRowTokens s ++ ys) :
    r = s ∧ xs = ys := by
  induction r generalizing s with
  | nil =>
      cases s with
      | nil => exact ⟨rfl,(List.cons.inj h).2⟩
      | cons b s => cases b <;> cases (List.cons.inj h).1
  | cons a r ih =>
      cases s with
      | nil => cases a <;> cases (List.cons.inj h).1
      | cons b s =>
          have hh : layerGapIndicator a = layerGapIndicator b ∧
              layerGapRowTokens r ++ xs = layerGapRowTokens s ++ ys :=
            List.cons.inj h
          have hab : a = b := by cases a <;> cases b <;> cases hh.1 <;> rfl
          subst b
          obtain ⟨rfl,rfl⟩ := ih s hh.2
          exact ⟨rfl,rfl⟩
private def gapTail (ls : List LayerGapLayer) (tags : List Bool) :
    List LayerGapToken :=
  ls.flatMap layerGapLayerTokens ++ layerGapTerminalTokens tags
private theorem gapTail_cons (rs : LayerGapLayer) (ls : List LayerGapLayer)
    (tags : List Bool) :
    gapTail (rs :: ls) tags = .layer :: (layerGapRowsTokens rs ++ gapTail ls tags) := by
  simp [gapTail,layerGapLayerTokens,List.append_assoc]
private theorem gapRows_cons (r : LayerGapRow) (rs : LayerGapLayer) :
    layerGapRowsTokens (r :: rs) = layerGapRowTokens r ++ layerGapRowsTokens rs := rfl
private theorem gapRow_not_header (r : LayerGapRow) (xs ys : List LayerGapToken)
    (t : LayerGapToken) (ht : t = .layer ∨ t = .last) :
    layerGapRowTokens r ++ xs ≠ t :: ys := by
  rcases ht with rfl | rfl <;> cases r with
  | nil =>
      intro h
      cases (List.cons.inj h).1
  | cons a r =>
      cases a <;> intro h <;> cases (List.cons.inj h).1
private theorem gapRows_not_tail (r : LayerGapRow) (rs : LayerGapLayer)
    (ls ms : List LayerGapLayer) (ts us : List Bool) :
    layerGapRowsTokens (r :: rs) ++ gapTail ls ts ≠ gapTail ms us := by
  rw [gapRows_cons,List.append_assoc]
  cases ms with
  | nil =>
      change layerGapRowTokens r ++ (layerGapRowsTokens rs ++ gapTail ls ts) ≠
        .last :: (us.map layerGapTag ++ [.endMark])
      exact gapRow_not_header r _ _ .last (Or.inr rfl)
  | cons s ms =>
      rw [gapTail_cons]
      exact gapRow_not_header r _ _ .layer (Or.inl rfl)
private theorem gapRows_prefix (rs ss : LayerGapLayer) (ls ms : List LayerGapLayer)
    (ts us : List Bool)
    (h : layerGapRowsTokens rs ++ gapTail ls ts =
      layerGapRowsTokens ss ++ gapTail ms us) :
    rs = ss ∧ gapTail ls ts = gapTail ms us := by
  induction rs generalizing ss with
  | nil =>
      cases ss with
      | nil => exact ⟨rfl,h⟩
      | cons s ss => exact (gapRows_not_tail s ss ms ls us ts h.symm).elim
  | cons r rs ih =>
      cases ss with
      | nil => exact (gapRows_not_tail r rs ls ms ts us h).elim
      | cons s ss =>
          rw [gapRows_cons,gapRows_cons,List.append_assoc,List.append_assoc] at h
          obtain ⟨rfl,hh⟩ := gapRow_prefix r s _ _ h
          obtain ⟨rfl,he⟩ := ih ss hh
          exact ⟨rfl,he⟩
private def gapTagsBody (ts : List Bool) : List LayerGapToken :=
  ts.map layerGapTag ++ [.endMark]
private theorem gapTags_inj (ts us : List Bool) (h : gapTagsBody ts = gapTagsBody us) :
    ts = us := by
  induction ts generalizing us with
  | nil =>
      cases us with
      | nil => rfl
      | cons b us => cases b <;> cases (List.cons.inj h).1
  | cons a ts ih =>
      cases us with
      | nil => cases a <;> cases (List.cons.inj h).1
      | cons b us =>
          have hh : layerGapTag a = layerGapTag b ∧ gapTagsBody ts = gapTagsBody us :=
            List.cons.inj h
          have hab : a = b := by cases a <;> cases b <;> cases hh.1 <;> rfl
          subst b
          exact congrArg (List.cons a) (ih us hh.2)
private theorem gapTail_inj (ls ms : List LayerGapLayer) (ts us : List Bool)
    (h : gapTail ls ts = gapTail ms us) : ls = ms ∧ ts = us := by
  induction ls generalizing ms with
  | nil =>
      cases ms with
      | nil => exact ⟨rfl,gapTags_inj ts us (List.cons.inj h).2⟩
      | cons s ms =>
          rw [gapTail_cons] at h
          cases (List.cons.inj h).1
  | cons r ls ih =>
      cases ms with
      | nil =>
          rw [gapTail_cons] at h
          cases (List.cons.inj h).1
      | cons s ms =>
          rw [gapTail_cons,gapTail_cons] at h
          obtain ⟨rfl,hh⟩ := gapRows_prefix r s ls ms ts us (List.cons.inj h).2
          obtain ⟨rfl,he⟩ := ih ms hh
          exact ⟨rfl,he⟩
/-- No other graph can witness membership for the same serialized
word, including when rows have unequal lengths (Lemma 7). -/
theorem layerGapInstance_word_injective :
    Function.Injective LayerGapInstance.word := by
  intro I J h
  rcases I with ⟨ls,ts⟩
  rcases J with ⟨ms,us⟩
  change layerGapEncode (gapTail ls ts) = layerGapEncode (gapTail ms us) at h
  obtain ⟨rfl,rfl⟩ := gapTail_inj ls ms ts us (gapEncode_inj _ _ h)
  rfl
private theorem gapOfFn_lookup {α : Type} {b : ℕ} (f : Fin b → α) (i : Fin b) :
    (List.ofFn f)[i.val]? = some (f i) := by
  rw [List.getElem?_ofFn,dite_eq_left i.isLt]
/-- Every layer and the terminal body are nonempty and all rows obey
the syntactic degree cap, including unreachable rows (Lemma 7). -/
theorem layerGapConfig_valid {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) : (layerGapConfigInstance M det w).Valid det := by
  refine ⟨?_,?_,?_⟩
  · change (layerGapConfigPhases k q w.length).map
      (layerGapConfigLayer M det (HolzerBPInput w)) ≠ []
    simp [layerGapConfigPhases]
  · intro h
    have hl := congrArg List.length h
    change (layerGapConfigTerminal k q w.length).length = 0 at hl
    rw [layerGapConfigTerminal,List.length_ofFn] at hl
    unfold layerGapConfigWidth at hl
    omega
  · intro rs hrs
    change rs ∈ (layerGapConfigPhases k q w.length).map
      (layerGapConfigLayer M det (HolzerBPInput w)) at hrs
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hrs
    refine ⟨?_,?_⟩
    · intro h
      have hl := congrArg List.length h
      change (layerGapConfigLayer M det (HolzerBPInput w) p).length = 0 at hl
      rw [layerGapConfigLayer,List.length_ofFn] at hl
      unfold layerGapConfigWidth at hl
      omega
    · intro r hr
      change r ∈ List.ofFn (layerGapConfigRow M det (HolzerBPInput w) p) at hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact layerGapConfigRow_degree M det (HolzerBPInput w) p i
/-- Declarative graph accessibility is exactly the slot-path
relation. An out-of-range target cannot be created by a lookup. -/
theorem layerGapConfigReach_iff {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (ps : List (LayerGapConfigPhase k q))
    (i : Fin (layerGapConfigWidth k q w.length)) :
    LayerGapReach (ps.map (layerGapConfigLayer M det (HolzerBPInput w)))
        (layerGapConfigTerminal k q w.length) i.val ↔
      LayerGapSlotPath M det (HolzerBPInput w) ps
        ((layerGapSlotEquiv k q w.length).symm i) layerGapAcceptSlot := by
  classical
  let e := layerGapSlotEquiv k q w.length
  let x := HolzerBPInput w
  induction ps generalizing i with
  | nil =>
      change (layerGapConfigTerminal k q w.length)[i.val]? = some true ↔
        layerGapAcceptSlot = e.symm i
      rw [layerGapConfigTerminal,gapOfFn_lookup,Option.some.injEq,decide_eq_true_iff]
      exact ⟨Eq.symm,Eq.symm⟩
  | cons p ps ih =>
      constructor
      · rintro ⟨r,j,hr,hj,ht⟩
        have hi : (layerGapConfigLayer M det x p)[i.val]? =
            some (layerGapConfigRow M det x p i) := gapOfFn_lookup _ i
        have he := Option.some.inj (hr.symm.trans hi)
        subst r
        have hjb : j < layerGapConfigWidth k q w.length := by
          obtain ⟨hj',_⟩ := List.getElem?_eq_some_iff.mp hj
          simpa [layerGapConfigRow] using hj'
        let jf : Fin (layerGapConfigWidth k q w.length) := ⟨j,hjb⟩
        have hl : (layerGapConfigRow M det x p i)[jf.val]? =
            some ((layerGapConfigEdgeLiteral M det p i jf).eval x) :=
          gapOfFn_lookup _ jf
        have hv := Option.some.inj (hl.symm.trans hj)
        exact ⟨e.symm jf,(layerGapConfigEdgeLiteral_present M det x p i jf).mp hv,
          (ih jf).mp ht⟩
      · rintro ⟨s,hs,ht⟩
        let j := e s
        have he : e.symm j = s := e.symm_apply_apply s
        have hv : (layerGapConfigEdgeLiteral M det p i j).eval x = true :=
          (layerGapConfigEdgeLiteral_present M det x p i j).mpr (by
            change e.symm j ∈ layerGapActualSuccessors M det x p (e.symm i)
            rw [he]
            exact hs)
        refine ⟨layerGapConfigRow M det x p i,j.val,gapOfFn_lookup _ i,?_,?_⟩
        · change (List.ofFn (fun a => (layerGapConfigEdgeLiteral M det p i a).eval x))[j.val]? =
            some true
          rw [gapOfFn_lookup,hv]
        · apply (ih j).mpr
          change LayerGapSlotPath M det x ps (e.symm j) layerGapAcceptSlot
          rw [he]
          exact ht
/-- Macro correctness of the configuration-graph reduction
(Holzer, Lemma 7). Both degree caps use the same frozen grammar. -/
theorem layerGapConfig_correct {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool)
    (hdet : det = true → HolzerDeterministic M.instruction) :
    layerGapConfigWord M det w ∈ HolzerLayerGap det ↔ HolzerUniformAccepts M w := by
  have hr := layerGapConfigReach_iff M det w (layerGapConfigPhases k q w.length)
    (layerGapZeroIndex k q w.length)
  rw [layerGapSlot_zero] at hr
  have he := hr.trans (layerGapConfigPath_accept M det w hdet)
  constructor
  · rintro ⟨I,_,hw,hreach⟩
    have hI : I = layerGapConfigInstance M det w := layerGapInstance_word_injective hw
    subst I
    exact he.mp hreach
  · intro h
    exact layerGap_encode_mem det (layerGapConfigInstance M det w)
      (layerGapConfig_valid M det w) (he.mpr h)
private theorem gapFlat_length {α β : Type} (f : α → List β)
    (xs : List α) (d : ℕ) (h : ∀ a ∈ xs, (f a).length = d) :
    (xs.flatMap f).length = xs.length * d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      change (f a ++ xs.flatMap f).length = (xs.length+1)*d
      rw [List.length_append,h a (by simp),
        ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb))),Nat.succ_mul]
      omega
private theorem gapFlat_lookup {α β : Type} (f : α → List β) (xs : List α) (d : ℕ) :
    ∀ (i j : ℕ) (a : α), (∀ v ∈ xs, (f v).length = d) →
      xs[i]? = some a → j < d →
      (xs.flatMap f)[i*d+j]? = (f a)[j]? := by
  induction xs with
  | nil =>
      intro _ _ _ _ h _
      simp at h
  | cons x xs ih =>
      intro i j a h ha hj
      have hx := h x (by simp)
      cases i with
      | zero =>
          have he : x = a := Option.some.inj ha
          subst a
          have hb : j < (f x).length := by omega
          change (f x ++ xs.flatMap f)[0*d+j]? = (f x)[j]?
          rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left hb]
      | succ i =>
          have hb : (f x).length ≤ (i+1)*d+j := by rw [hx,Nat.succ_mul]; omega
          have hc : (i+1)*d+j-(f x).length = i*d+j := by rw [hx,Nat.succ_mul]; omega
          change (f x ++ xs.flatMap f)[(i+1)*d+j]? = (f a)[j]?
          rw [List.getElem?_append_right hb,hc]
          exact ih i j a (fun v hv => h v (List.mem_cons.mpr (Or.inr hv))) ha hj
private theorem gapIndex_lt {i d j L : ℕ} (hi : i < d) (hj : j < L) :
    i*L+j < d*L := by
  have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hh
  omega
private theorem gapRow_length {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q)
    (i : Fin (layerGapConfigWidth k q n)) :
    (layerGapRowTokens (layerGapConfigRow M det x p i)).length =
      layerGapConfigWidth k q n+1 := by
  simp [layerGapRowTokens,layerGapConfigRow]
/-- A rectangular layer has b rows of b indicators and one closing
delimiter each, preceded by a layer token (Lemma 7). -/
theorem layerGapConfigLayerTokens_length {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q) :
    (layerGapLayerTokens (layerGapConfigLayer M det x p)).length =
      layerGapLayerSize (layerGapConfigWidth k q n) := by
  change ((layerGapConfigLayer M det x p).flatMap layerGapRowTokens).length+1 = _
  have h : ∀ r ∈ layerGapConfigLayer M det x p,
      (layerGapRowTokens r).length = layerGapConfigWidth k q n+1 := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact gapRow_length M det x p i
  rw [gapFlat_length _ _ _ h]
  simp [layerGapConfigLayer,layerGapLayerSize,Nat.add_comm]
private theorem gapLayer_mem_length {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (rs : LayerGapLayer)
    (h : rs ∈ (layerGapConfigInstance M det w).layers) :
    (layerGapLayerTokens rs).length = layerGapLayerSize (layerGapConfigWidth k q w.length) := by
  change rs ∈ (layerGapConfigPhases k q w.length).map
    (layerGapConfigLayer M det (HolzerBPInput w)) at h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact layerGapConfigLayerTokens_length M det (HolzerBPInput w) p
private theorem gapPrefix_length {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) :
    ((layerGapConfigInstance M det w).layers.flatMap layerGapLayerTokens).length =
      layerGapConfigDepth k q w.length * layerGapLayerSize (layerGapConfigWidth k q w.length) := by
  rw [gapFlat_length _ _ _ (gapLayer_mem_length M det w)]
  simp [layerGapConfigInstance,layerGapConfigPhases_length]
/-- Exact token count, including the terminal header and end token. -/
theorem layerGapConfigTokens_length {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) :
    (layerGapConfigTokens M det w).length = layerGapConfigTokenCount k q w.length := by
  change (((layerGapConfigInstance M det w).layers.flatMap layerGapLayerTokens) ++
    layerGapTerminalTokens (layerGapConfigTerminal k q w.length)).length = _
  rw [List.length_append,gapPrefix_length]
  simp [layerGapTerminalTokens,layerGapConfigTerminal,layerGapConfigTokenCount]
/-- Each token contributes exactly three output bits (Lemma 7). -/
theorem layerGapConfigWord_length {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) :
    (layerGapConfigWord M det w).length = 3*layerGapConfigTokenCount k q w.length := by
  change ((layerGapConfigTokens M det w).flatMap layerGapCode).length = _
  rw [gapFlat_length _ _ 3 (fun t _ => layerGap_code_length t),layerGapConfigTokens_length]
  omega
private theorem gapLayer_lookup {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (l : Fin (layerGapConfigDepth k q w.length))
    (j : ℕ) (hj : j < layerGapLayerSize (layerGapConfigWidth k q w.length)) :
    (layerGapConfigTokens M det w)[l.val*layerGapLayerSize (layerGapConfigWidth k q w.length)+j]? =
      (layerGapLayerTokens (layerGapConfigLayer M det (HolzerBPInput w)
        (layerGapConfigPhaseAt k q w.length l)))[j]? := by
  have hl : l.val < (layerGapConfigPhases k q w.length).length := by
    rw [layerGapConfigPhases_length]
    exact l.isLt
  have ha : (layerGapConfigInstance M det w).layers[l.val]? =
      some (layerGapConfigLayer M det (HolzerBPInput w)
        (layerGapConfigPhaseAt k q w.length l)) := by
    change ((layerGapConfigPhases k q w.length).map
      (layerGapConfigLayer M det (HolzerBPInput w)))[l.val]? = _
    rw [List.getElem?_map,List.getElem?_eq_getElem hl]
    rfl
  have hb : l.val*layerGapLayerSize (layerGapConfigWidth k q w.length)+j <
      ((layerGapConfigInstance M det w).layers.flatMap layerGapLayerTokens).length := by
    rw [gapPrefix_length]
    exact gapIndex_lt l.isLt hj
  change (((layerGapConfigInstance M det w).layers.flatMap layerGapLayerTokens) ++
    layerGapTerminalTokens (layerGapConfigTerminal k q w.length))[l.val*layerGapLayerSize (layerGapConfigWidth k q w.length)+j]? = _
  rw [List.getElem?_append_left hb]
  exact gapFlat_lookup _ _ _ l.val j _ (gapLayer_mem_length M det w) ha hj
private theorem gapRow_lookup {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q)
    (r : Fin (layerGapConfigWidth k q n)) (j : ℕ) (hj : j < layerGapConfigWidth k q n+1) :
    (layerGapLayerTokens (layerGapConfigLayer M det x p))[1+r.val*(layerGapConfigWidth k q n+1)+j]? =
      (layerGapRowTokens (layerGapConfigRow M det x p r))[j]? := by
  have he : 1+r.val*(layerGapConfigWidth k q n+1)+j =
      r.val*(layerGapConfigWidth k q n+1)+j+1 := by omega
  rw [he]
  change (LayerGapToken.layer :: (layerGapConfigLayer M det x p).flatMap layerGapRowTokens)[r.val*(layerGapConfigWidth k q n+1)+j+1]? = _
  rw [List.getElem?_cons_succ]
  apply gapFlat_lookup _ _ _ r.val j _ _ (gapOfFn_lookup _ r) hj
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact gapRow_length M det x p i
private theorem gapRowToken_cell {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q)
    (r j : Fin (layerGapConfigWidth k q n)) :
    (layerGapRowTokens (layerGapConfigRow M det x p r))[j.val]? =
      some (layerGapIndicator ((layerGapConfigEdgeLiteral M det p r j).eval x)) := by
  have hj : j.val < ((layerGapConfigRow M det x p r).map layerGapIndicator).length := by
    simp [layerGapConfigRow]
  rw [layerGapRowTokens,List.getElem?_append_left hj,List.getElem?_map,
    layerGapConfigRow,gapOfFn_lookup]
  rfl
private theorem gapRowToken_close {k q n : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (x : Fin n → Bool) (p : LayerGapConfigPhase k q)
    (r : Fin (layerGapConfigWidth k q n)) :
    (layerGapRowTokens (layerGapConfigRow M det x p r))[layerGapConfigWidth k q n]? =
      some .row := by
  have he : ((layerGapConfigRow M det x p r).map layerGapIndicator).length =
      layerGapConfigWidth k q n := by simp [layerGapConfigRow]
  have hl : ((layerGapConfigRow M det x p r).map layerGapIndicator).length ≤
      layerGapConfigWidth k q n := he.le
  rw [layerGapRowTokens,List.getElem?_append_right hl,he,Nat.sub_self]
  rfl
private theorem gapOffset_lt {b r j : ℕ} (hr : r < b) (hj : j < b+1) :
    1+r*(b+1)+j < layerGapLayerSize b := by
  have he := gapIndex_lt hr hj
  unfold layerGapLayerSize
  omega
/-- Header position in a rectangular nonterminal layer (Lemma 7). -/
theorem layerGapConfigToken_header {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (l : Fin (layerGapConfigDepth k q w.length)) :
    (layerGapConfigTokens M det w)[l.val*layerGapLayerSize (layerGapConfigWidth k q w.length)]? =
      some .layer := by
  have hp : 0 < layerGapLayerSize (layerGapConfigWidth k q w.length) := by
    unfold layerGapLayerSize
    omega
  simpa [layerGapLayerTokens] using gapLayer_lookup M det w l 0 hp
/-- An edge indicator is at its exact rectangular offset (Lemma 7). -/
theorem layerGapConfigToken_cell {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (l : Fin (layerGapConfigDepth k q w.length))
    (r j : Fin (layerGapConfigWidth k q w.length)) :
    (layerGapConfigTokens M det w)[l.val*layerGapLayerSize (layerGapConfigWidth k q w.length)+
      (1+r.val*(layerGapConfigWidth k q w.length+1)+j.val)]? =
      some (layerGapIndicator ((layerGapConfigEdgeLiteral M det
        (layerGapConfigPhaseAt k q w.length l) r j).eval (HolzerBPInput w))) := by
  have hj : j.val < layerGapConfigWidth k q w.length+1 := Nat.lt_succ_of_lt j.isLt
  rw [gapLayer_lookup M det w l _ (gapOffset_lt r.isLt hj),
    gapRow_lookup M det (HolzerBPInput w) _ r j.val hj,gapRowToken_cell]
/-- A closing row delimiter immediately follows its b indicators. -/
theorem layerGapConfigToken_close {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (l : Fin (layerGapConfigDepth k q w.length))
    (r : Fin (layerGapConfigWidth k q w.length)) :
    (layerGapConfigTokens M det w)[l.val*layerGapLayerSize (layerGapConfigWidth k q w.length)+
      (1+r.val*(layerGapConfigWidth k q w.length+1)+layerGapConfigWidth k q w.length)]? =
      some .row := by
  have hb := Nat.lt_succ_self (layerGapConfigWidth k q w.length)
  rw [gapLayer_lookup M det w l _ (gapOffset_lt r.isLt hb),
    gapRow_lookup M det (HolzerBPInput w) _ r _ hb,gapRowToken_close]
private theorem gapTerminal_lookup {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (j : ℕ) :
    (layerGapConfigTokens M det w)[layerGapConfigDepth k q w.length*
      layerGapLayerSize (layerGapConfigWidth k q w.length)+j]? =
      (layerGapTerminalTokens (layerGapConfigTerminal k q w.length))[j]? := by
  have hl : ((layerGapConfigInstance M det w).layers.flatMap layerGapLayerTokens).length ≤
      layerGapConfigDepth k q w.length*layerGapLayerSize (layerGapConfigWidth k q w.length)+j := by
    rw [gapPrefix_length]
    omega
  change (((layerGapConfigInstance M det w).layers.flatMap layerGapLayerTokens) ++
    layerGapTerminalTokens (layerGapConfigTerminal k q w.length))[_+j]? = _
  rw [List.getElem?_append_right hl,gapPrefix_length,Nat.add_sub_cancel_left]
theorem layerGapConfigToken_last {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) :
    (layerGapConfigTokens M det w)[layerGapConfigDepth k q w.length*
      layerGapLayerSize (layerGapConfigWidth k q w.length)]? = some .last := by
  simpa [layerGapTerminalTokens] using gapTerminal_lookup M det w 0
theorem layerGapConfigToken_tag {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (r : Fin (layerGapConfigWidth k q w.length)) :
    (layerGapConfigTokens M det w)[layerGapConfigDepth k q w.length*
      layerGapLayerSize (layerGapConfigWidth k q w.length)+(1+r.val)]? =
      some (layerGapConfigTag k q w.length r) := by
  rw [gapTerminal_lookup]
  have hl : r.val < ((layerGapConfigTerminal k q w.length).map layerGapTag).length := by
    simp [layerGapConfigTerminal]
  rw [show 1+r.val=r.val+1 by omega,layerGapTerminalTokens,List.getElem?_cons_succ,
    List.getElem?_append_left hl,List.getElem?_map,layerGapConfigTerminal,gapOfFn_lookup]
  rfl
theorem layerGapConfigToken_end {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) :
    (layerGapConfigTokens M det w)[layerGapConfigDepth k q w.length*
      layerGapLayerSize (layerGapConfigWidth k q w.length)+(1+layerGapConfigWidth k q w.length)]? =
      some .endMark := by
  rw [gapTerminal_lookup]
  have he : ((layerGapConfigTerminal k q w.length).map layerGapTag).length =
      layerGapConfigWidth k q w.length := by simp [layerGapConfigTerminal]
  rw [show 1+layerGapConfigWidth k q w.length=layerGapConfigWidth k q w.length+1 by omega,
    layerGapTerminalTokens,List.getElem?_cons_succ,List.getElem?_append_right he.le,
    he,Nat.sub_self]
  rfl
/-- Binary lookup within any token block (Lemma 7). -/
theorem layerGapConfigWord_bit_of_token {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (i : ℕ) (t : LayerGapToken) (u : Fin 3)
    (ht : (layerGapConfigTokens M det w)[i]? = some t) :
    (layerGapConfigWord M det w)[3*i+u.val]? = (layerGapCode t)[u.val]? := by
  change ((layerGapConfigTokens M det w).flatMap layerGapCode)[3*i+u.val]? = _
  rw [Nat.mul_comm 3 i]
  exact gapFlat_lookup _ _ 3 i u.val t (fun a _ => layerGap_code_length a) ht u.isLt
theorem layerGapConfigWord_constant {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (i : ℕ) (t : LayerGapToken) (u : Fin 3)
    (ht : (layerGapConfigTokens M det w)[i]? = some t) :
    (layerGapConfigWord M det w)[3*i+u.val]? =
      some ((layerGapConstantBitLiteral w.length t u).eval (HolzerBPInput w)) := by
  rw [layerGapConfigWord_bit_of_token M det w i t u ht]
  cases t <;> fin_cases u <;> rfl
theorem layerGapConfigWord_cell_literal {k q : ℕ} (M : HolzerMachine Bool k q)
    (det : Bool) (w : List Bool) (l : Fin (layerGapConfigDepth k q w.length))
    (r j : Fin (layerGapConfigWidth k q w.length)) (u : Fin 3) :
    (layerGapConfigWord M det w)[3*(l.val*layerGapLayerSize (layerGapConfigWidth k q w.length)+
      (1+r.val*(layerGapConfigWidth k q w.length+1)+j.val))+u.val]? =
      some ((layerGapIndicatorBitLiteral (layerGapConfigEdgeLiteral M det
        (layerGapConfigPhaseAt k q w.length l) r j) u).eval (HolzerBPInput w)) := by
  rw [layerGapConfigWord_bit_of_token M det w _ _ u (layerGapConfigToken_cell M det w l r j),
    layerGap_indicator_code]
  fin_cases u <;> rfl
/-- Total literal selector: div/mod by three, then by layer and row
strides. Invalid output indices have constant-false default. -/
def layerGapConfigLiteral {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (n i : ℕ) : HolzerGapLiteral n :=
  if i < 3*layerGapConfigTokenCount k q n then
    layerGapConfigKindLiteral M det n ⟨i%3,Nat.mod_lt _ (by decide)⟩
      (layerGapConfigKind (layerGapConfigDepth k q n) (layerGapConfigWidth k q n) (i/3))
  else .const false
/-- Every valid binary position evaluates a literal computed without
inspecting the input word (Holzer, Lemma 7). -/
theorem layerGapConfigWord_literal {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w : List Bool) (i : ℕ) (hi : i < 3*layerGapConfigTokenCount k q w.length) :
    (layerGapConfigWord M det w)[i]? =
      some ((layerGapConfigLiteral M det w.length i).eval (HolzerBPInput w)) := by
  let z := i/3
  let u : Fin 3 := ⟨i%3,Nat.mod_lt _ (by decide)⟩
  let b := layerGapConfigWidth k q w.length
  let d := layerGapConfigDepth k q w.length
  have hz : z < d*layerGapLayerSize b+(b+2) := by
    change i/3 < layerGapConfigTokenCount k q w.length
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr
    omega
  have he : 3*z+u.val=i := Nat.div_add_mod i 3
  have ho := layerGapConfigIndexStatement d b z hz
  rw [layerGapConfigLiteral,ite_eq_left hi]
  change (layerGapConfigWord M det w)[i]? =
    some ((layerGapConfigKindLiteral M det w.length u (layerGapConfigKind d b z)).eval
      (HolzerBPInput w))
  rw [← he]
  generalize hk : layerGapConfigKind d b z = kind at ho ⊢
  cases kind with
  | header l =>
      change l.val*layerGapLayerSize b=z at ho
      rw [← ho]
      exact layerGapConfigWord_constant M det w _ .layer u (layerGapConfigToken_header M det w l)
  | cell l r j =>
      change l.val*layerGapLayerSize b+(1+r.val*(b+1)+j.val)=z at ho
      rw [← ho]
      exact layerGapConfigWord_cell_literal M det w l r j u
  | close l r =>
      change l.val*layerGapLayerSize b+(1+r.val*(b+1)+b)=z at ho
      rw [← ho]
      exact layerGapConfigWord_constant M det w _ .row u (layerGapConfigToken_close M det w l r)
  | last =>
      change d*layerGapLayerSize b=z at ho
      rw [← ho]
      exact layerGapConfigWord_constant M det w _ .last u (layerGapConfigToken_last M det w)
  | tag r =>
      change d*layerGapLayerSize b+(1+r.val)=z at ho
      rw [← ho]
      exact layerGapConfigWord_constant M det w _ _ u (layerGapConfigToken_tag M det w r)
  | endMark =>
      change d*layerGapLayerSize b+(1+b)=z at ho
      rw [← ho]
      exact layerGapConfigWord_constant M det w _ .endMark u (layerGapConfigToken_end M det w)
  | outside =>
      change d*layerGapLayerSize b+(b+2)=z at ho
      omega
/-- The required default on all out-of-range binary indices. -/
theorem layerGapConfigLiteral_outside {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (n i : ℕ) (hi : 3*layerGapConfigTokenCount k q n ≤ i) :
    layerGapConfigLiteral M det n i = .const false := by
  rw [layerGapConfigLiteral,ite_eq_right (Nat.not_lt.mpr hi)]
end
end Agafonov.Holzer
