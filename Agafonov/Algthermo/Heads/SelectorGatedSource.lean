module
public import Agafonov.Algthermo.Heads.SelectorCorridorGate
public import Agafonov.Algthermo.Heads.SelectorSparseGambler
public import Agafonov.Algthermo.Heads.StoppedSelectionWitness
public import Agafonov.Algthermo.SelectorMotionCases
public import Agafonov.Algthermo.NullKernelGroupLaw
@[expose] public section

/-!
# The causal rank-copy tape with geometric corridor gates

The divergent case of *Selection-based multi-head Kamae–Weiss*
(§3.14.7–16) opens a stage only when the actual trailer has
two linear gaps. Its first half uses fresh letters. In the
second half an odd retained letter may copy the sparse
predictor's even letter from the fresh first half of the stage.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

/-- The retained prefix depends only on the actual physical
prefix, even when the tape is completed in different ways. -/
theorem selectedWord_congr_physical_prefix {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ i < n, y i = x i) :
    selectedWord y (adaptiveFlag R y) n = selectedWord x (adaptiveFlag R x) n := by
  induction n with
  | zero => simp [selectedWord]
  | succ n ih =>
      have he := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hr := selectionRun_congr_prefix R x y n (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hk : adaptiveFlag R y n ↔ adaptiveFlag R x n := by unfold adaptiveFlag; rw [hr]
      simp only [selectedWord_succ,he,hk,h n (Nat.lt_succ_self n)]

def corridorCopyStage (K n : ℕ) : Prop :=
  ∃ j, corridorStageStart K j+corridorStageWidth K j/2 ≤ n ∧
    n < corridorStageStart K j+corridorStageWidth K j

/-- Extend a finite physical prefix with zero outside its domain. -/
def corridorPhysicalPrefix (w : List (Fin 2)) (i : ℕ) : Fin 2 := w[i]?.getD 0

/-- Extending a finite prefix preserves every letter inside it. -/
theorem corridorPhysicalPrefix_get (x : ℕ → Fin 2) {n i : ℕ} (hi : i < n) :
    corridorPhysicalPrefix (prefixList x n) i = x i := by
  simp only [corridorPhysicalPrefix,prefixList,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some]

private theorem corridorActive_unique (K : ℕ) (hK : 2 ≤ K) {j l n : ℕ}
    (h : corridorStageStart K j ≤ n ∧ n < corridorStageStart K j+corridorStageWidth K j)
    (h' : corridorStageStart K l ≤ n ∧ n < corridorStageStart K l+corridorStageWidth K l) : j = l := by
  have hpow : Monotone (fun t : ℕ => K^t) :=
    (pow_right_strictMono₀ (by omega : 1 < K)).monotone
  have hnext (t : ℕ) : corridorStageStart K t+corridorStageWidth K t ≤ corridorStageStart K (t+1) := by
    unfold corridorStageStart corridorStageWidth
    have h₀ : K^t ≤ K^(t+1) := hpow (Nat.le_succ t)
    have h₁ := Nat.mul_le_mul_right (K^(t+1)) hK
    rw [show K^((t+1)+1) = K*K^(t+1) from pow_succ' _ _]
    omega
  rcases lt_trichotomy j l with hl|he|hr
  · have H := (hnext j).trans (hpow (Nat.succ_le_succ hl))
    exact (not_lt_of_ge (H.trans h'.1) h.2).elim
  · exact he
  · have H := (hnext l).trans (hpow (Nat.succ_le_succ hr))
    exact (not_lt_of_ge (H.trans h.1) h'.2).elim

/-- Tested prediction from a prior physical word. The next
physical cell contributes a wager only if it is retained and
has a tested odd rank. -/
def selectorSparseNext {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (P : ℕ)
    (w : List (Fin 2)) : Option (Fin 2) :=
  let x := corridorPhysicalPrefix w
  let v := selectedWord x (adaptiveFlag R x) w.length
  let r := v.length
  if adaptiveFlag R x w.length ∧ r%2 = 1 ∧ (r/2)%P = 0 then
    v[2*sparseSelectorSource P (corridorPhysicalPrefix v) (r/2)]?
  else none

/-- Select the source of a guarded copy using only the prior
physical word. The `none` case leaves the next bit fully fresh. -/
def selectorGatedCopy {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (w : List (Fin 2)) : Option (Fin 2) :=
  if h : corridorCopyStage K w.length then
    let j := Nat.find h
    let a := corridorStageStart K j
    let mid := a+corridorStageWidth K j/2
    let x := corridorPhysicalPrefix w
    let v := selectedWord x (adaptiveFlag R x) w.length
    let r := v.length
    let c := sparseSelectorSource P (corridorPhysicalPrefix v) (r/2)
    if corridorStageGate K M j ((R.run x a).2 0) ∧ adaptiveFlag R x w.length ∧ r%2 = 1 ∧
      retained (adaptiveFlag R x) a ≤ 2*c ∧ 2*c < retained (adaptiveFlag R x) mid then v[2*c]? else none
  else none

/-- At an eligible odd retained rank in the open second half,
the causal source copies exactly the predictor's prior even bit. -/
theorem selectorGatedCopy_at_stage {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hK : 2 ≤ K) (w : List (Fin 2))
    (ht : corridorStageStart K j+corridorStageWidth K j/2 ≤ w.length)
    (he : w.length < corridorStageStart K j+corridorStageWidth K j) :
    let x := corridorPhysicalPrefix w
    let a := corridorStageStart K j
    let v := selectedWord x (adaptiveFlag R x) w.length
    let r := v.length
    let c := sparseSelectorSource P (corridorPhysicalPrefix v) (r/2)
    corridorStageGate K M j ((R.run x a).2 0) → adaptiveFlag R x w.length → r%2 = 1 →
    retained (adaptiveFlag R x) a ≤ 2*c →
    2*c < retained (adaptiveFlag R x) (a+corridorStageWidth K j/2) →
    selectorGatedCopy R K M P w = some (corridorPhysicalPrefix v (2*c)) := by
  intro x a v r c hgate hk hr hnew hmid
  have hh : corridorCopyStage K w.length := ⟨j,ht,he⟩
  have hf := Nat.find_spec hh
  have hj : Nat.find hh = j := corridorActive_unique K hK
    ⟨(Nat.le_add_right _ _).trans hf.1,hf.2⟩ ⟨(Nat.le_add_right _ _).trans ht,he⟩
  unfold selectorGatedCopy
  rw [dite_eq_left hh,hj]
  change (if corridorStageGate K M j ((R.run x a).2 0) ∧ adaptiveFlag R x w.length ∧ r%2 = 1 ∧
    retained (adaptiveFlag R x) a ≤ 2*c ∧ 2*c < retained (adaptiveFlag R x) (a+corridorStageWidth K j/2)
    then v[2*c]? else none) = _
  rw [ite_eq_left ⟨hgate,hk,hr,hnew,hmid⟩]
  have hle : c ≤ r/2 := Nat.sub_le _ _
  have hi : 2*c < v.length := by change 2*c < r; omega
  simp only [corridorPhysicalPrefix,List.getElem?_eq_getElem hi,Option.getD_some]

/-- Outside the active second halves the gated source writes
only fresh bits. -/
theorem selectorGatedCopy_eq_none {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (w : List (Fin 2)) (h : ∀ j, w.length < corridorStageStart K j+corridorStageWidth K j/2 ∨
      corridorStageStart K j+corridorStageWidth K j ≤ w.length) : selectorGatedCopy R K M P w = none := by
  have H : ¬ corridorCopyStage K w.length := by
    rintro ⟨j,ha,hb⟩
    exact (h j).elim (fun he => (not_lt_of_ge ha) he) (fun he => (not_lt_of_ge he) hb)
  rw [selectorGatedCopy,dite_eq_right H]

/-- Whenever a selected-rank test and a gated copy occur at
the same physical step, their chosen source letters agree. -/
theorem selectorSparseNext_eq_copy {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (w : List (Fin 2)) {a b : Fin 2}
    (ha : selectorSparseNext R P w = some a) (hb : selectorGatedCopy R K M P w = some b) : a = b := by
  unfold selectorSparseNext at ha
  dsimp only at ha
  split at ha
  next =>
    unfold selectorGatedCopy at hb
    split at hb
    next =>
      dsimp only at hb
      split at hb
      next => exact Option.some.inj (ha.symm.trans hb)
      next => contradiction
    next => contradiction
  next => contradiction

/-- The source after a prescribed access word. At each step
consult the prior physical word and use a new fair root whenever
there is no eligible odd copy. -/
def selectorGatedWord {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (fresh : ℕ → Fin 2) : ℕ → List (Fin 2)
  | 0 => u
  | n+1 =>
      let w := selectorGatedWord R K M P u fresh n
      w++[(selectorGatedCopy R K M P w).getD (fresh (u.length+n))]

/-- The geometric source extends the entire prescribed access
word and writes one physical cell per later step. -/
theorem selectorGatedWord_extends {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (fresh : ℕ → Fin 2) (n : ℕ) :
    ∃ w, selectorGatedWord R K M P u fresh n = u++w ∧ w.length = n := by
  induction n with
  | zero => exact ⟨[],(List.append_nil u).symm,rfl⟩
  | succ n ih =>
      obtain ⟨w,he,hlen⟩ := ih
      let b := (selectorGatedCopy R K M P (u++w)).getD (fresh (u.length+n))
      refine ⟨w++[b],?_,by simp only [List.length_append,List.length_singleton,hlen]⟩
      rw [selectorGatedWord,he,List.append_assoc]

/-- Fresh letters beyond the current physical cutoff do not
affect the gated word, even if the causal copy decisions vary. -/
theorem selectorGatedWord_congr_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ i < u.length+n, x i = y i) :
    selectorGatedWord R K M P u x n = selectorGatedWord R K M P u y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectorGatedWord,selectorGatedWord,ih (fun t ht => h t (by omega)),h (u.length+n) (by omega)]

/-- Infinite tape with the prescribed access prefix and one
causal continuation from its end. -/
def selectorGatedTape {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (fresh : ℕ → Fin 2) (i : ℕ) : Fin 2 :=
  if i < u.length then corridorPhysicalPrefix u i else
    (selectorGatedCopy R K M P (selectorGatedWord R K M P u fresh (i-u.length))).getD (fresh i)

/-- Reading the actual gated tape up to an extension cutoff
gives the same finite word as the causal recursion. -/
theorem selectorGatedTape_prefix {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (fresh : ℕ → Fin 2) (n : ℕ) :
    prefixList (selectorGatedTape R K M P u fresh) (u.length+n) =
      selectorGatedWord R K M P u fresh n := by
  induction n with
  | zero =>
      rw [Nat.add_zero,selectorGatedWord]
      apply List.ext_getElem (prefix_length _ _)
      intro i _ hi
      simp only [prefixList,List.getElem_ofFn,selectorGatedTape,ite_eq_left hi,corridorPhysicalPrefix,
        List.getElem?_eq_getElem hi,Option.getD_some]
  | succ n ih =>
      rw [Nat.add_succ,AdaptiveMultiheadGambler.prefixList_snoc',ih,selectorGatedWord]
      have hlt : ¬ u.length+n < u.length := not_lt_of_ge (Nat.le_add_right _ _)
      simp only [selectorGatedTape,ite_eq_right hlt,Nat.add_sub_cancel_left]

/-- Gated prefix replay only consults raw coordinates after the
prescribed access word. -/
theorem selectorGatedWord_congr_suffix {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (x y : ℕ → Fin 2) (n : ℕ)
    (h : ∀ i, u.length ≤ i → i < u.length+n → x i = y i) :
    selectorGatedWord R K M P u x n = selectorGatedWord R K M P u y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [selectorGatedWord,selectorGatedWord,ih (fun i hi hj => h i hi (by omega)),
        h (u.length+n) (Nat.le_add_right _ _) (by omega)]

/-- The physical prefix through a continuation step determines
which new letter is written at that step. -/
theorem selectorGatedTape_next {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (fresh : ℕ → Fin 2) (i : ℕ) (hi : u.length ≤ i) :
    let x := selectorGatedTape R K M P u fresh
    x i = (selectorGatedCopy R K M P (prefixList x i)).getD (fresh i) := by
  intro x
  have hw := selectorGatedTape_prefix R K M P u fresh (i-u.length)
  rw [Nat.add_sub_of_le hi] at hw
  change (if i < u.length then _ else _) = _
  rw [ite_eq_right (not_lt_of_ge hi),hw]

/-- Every continuation cell outside a candidate active
second half is its raw fresh letter. -/
theorem selectorGatedTape_eq_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (fresh : ℕ → Fin 2) (i : ℕ) (hi : u.length ≤ i)
    (h : ∀ j, i < corridorStageStart K j+corridorStageWidth K j/2 ∨
      corridorStageStart K j+corridorStageWidth K j ≤ i) :
    selectorGatedTape R K M P u fresh i = fresh i := by
  rw [selectorGatedTape,ite_eq_right (not_lt_of_ge hi)]
  obtain ⟨w,hw,hlen⟩ := selectorGatedWord_extends R K M P u fresh (i-u.length)
  have H : (u++w).length = i := by rw [List.length_append,hlen,Nat.add_sub_of_le hi]
  rw [hw,selectorGatedCopy_eq_none R K M P (u++w) (by rwa [H])]
  rfl

/-- At an open stage entrance the whole accessible side
corridor is in the raw tape between active stages. -/
theorem selectorGatedTape_corridor_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j p : ℕ) (hM : 0 < M) (hK : 4*M ≤ K)
    (u : List (Fin 2)) (fresh : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (hgate : corridorStageGate K M (j+1) p) :
    ∀ i ≤ corridorStageWidth K (j+1), selectorGatedTape R K M P u fresh (p+i) = fresh (p+i) := by
  intro i hi
  have H := (corridorStageGate_quiet K M j p hM hK hgate).2.2 i hi
  have hpow : StrictMono (fun i : ℕ => K^i) := pow_right_strictMono₀ (by omega : 1 < K)
  apply selectorGatedTape_eq_fresh R K M P u fresh (p+i) (hu.trans H.1.le)
  intro l
  rcases le_or_gt l j with hl|hl
  · exact Or.inr ((Nat.add_le_add (hpow.monotone (Nat.succ_le_succ hl)) (hpow.monotone hl)).trans H.1.le)
  · have hstart : corridorStageStart K (j+1) ≤ corridorStageStart K l :=
      hpow.monotone (Nat.add_le_add_right hl 1)
    exact Or.inl (H.2.trans_le (hstart.trans (Nat.le_add_right _ _)))

/-- An eligible odd retained position in an open stage writes
exactly its cached even letter from the fresh first half. -/
theorem selectorGatedTape_selected_copy {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j i : ℕ) (hK : 2 ≤ K) (u : List (Fin 2)) (fresh : ℕ → Fin 2)
    (hu : u.length ≤ i) (ht : corridorStageStart K j+corridorStageWidth K j/2 ≤ i)
    (he : i < corridorStageStart K j+corridorStageWidth K j) :
    let x := selectorGatedTape R K M P u fresh
    let a := corridorStageStart K j
    let r := retained (adaptiveFlag R x) i
    let y := output x (adaptiveFlag R x)
    corridorStageGate K M j ((R.run x a).2 0) → adaptiveFlag R x i → r%2 = 1 →
      retained (adaptiveFlag R x) a ≤ 2*sparseSelectorSource P y (r/2) →
      2*sparseSelectorSource P y (r/2) < retained (adaptiveFlag R x) (a+corridorStageWidth K j/2) →
      selectorGatedCopy R K M P (prefixList x i) = some (y (2*sparseSelectorSource P y (r/2))) ∧
        y r = y (2*sparseSelectorSource P y (r/2)) := by
  intro x a r y hgate hflag hodd hstart hbefore
  let w := prefixList x i
  let z := corridorPhysicalPrefix w
  have hw : w.length = i := prefix_length x i
  have hz (t : ℕ) (ht : t < i) : z t = x t := corridorPhysicalPrefix_get x ht
  have hrun (t : ℕ) (ht : t ≤ i) : R.run z t = R.run x t :=
    selectionRun_congr_prefix R x z t (fun s hs => hz s (hs.trans_le ht))
  have hf (t : ℕ) (ht : t ≤ i) : adaptiveFlag R z t ↔ adaptiveFlag R x t := by
    unfold adaptiveFlag
    rw [hrun t ht]
  have ha : a ≤ i := (Nat.le_add_right _ _).trans ht
  have hcount (cut : ℕ) (hcut : cut ≤ i) : retained (adaptiveFlag R z) cut = retained (adaptiveFlag R x) cut := by
    unfold retained
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (fun h => hf t (h.le.trans hcut))
  let v := selectedWord z (adaptiveFlag R z) i
  have hv : v = prefixList y r := (selectedWord_congr_physical_prefix R x z i hz).trans
    (selectedWord_eq_output x (adaptiveFlag R x) i)
  have hlen : v.length = r := (congrArg List.length hv).trans (prefix_length y r)
  have hsource : sparseSelectorSource P (corridorPhysicalPrefix v) (r/2) = sparseSelectorSource P y (r/2) := by
    unfold sparseSelectorSource
    rw [sparseSelectorMisses_prefix_eq P (corridorPhysicalPrefix v) y (r/2) (fun t ht => by
      rw [hv]
      exact corridorPhysicalPrefix_get y (by omega))]
  have hnew : retained (adaptiveFlag R z) a ≤ 2*sparseSelectorSource P y (r/2) := by
    rw [hcount a ha]
    exact hstart
  have hCopy := selectorGatedCopy_at_stage R K M P j hK w (by rwa [hw]) (by rwa [hw])
  have hpred : selectorGatedCopy R K M P w = some (y (2*sparseSelectorSource P y (r/2))) := by
    change (corridorStageGate K M j ((R.run z a).2 0) → adaptiveFlag R z w.length →
      (selectedWord z (adaptiveFlag R z) w.length).length%2 = 1 →
      retained (adaptiveFlag R z) a ≤ 2*sparseSelectorSource P
        (corridorPhysicalPrefix (selectedWord z (adaptiveFlag R z) w.length))
        ((selectedWord z (adaptiveFlag R z) w.length).length/2) →
      2*sparseSelectorSource P (corridorPhysicalPrefix (selectedWord z (adaptiveFlag R z) w.length))
        ((selectedWord z (adaptiveFlag R z) w.length).length/2) <
        retained (adaptiveFlag R z) (a+corridorStageWidth K j/2) →
      selectorGatedCopy R K M P w = some (corridorPhysicalPrefix (selectedWord z (adaptiveFlag R z) w.length)
        (2*sparseSelectorSource P (corridorPhysicalPrefix (selectedWord z (adaptiveFlag R z) w.length))
          ((selectedWord z (adaptiveFlag R z) w.length).length/2)))) at hCopy
    rw [hw,← show v = selectedWord z (adaptiveFlag R z) i from rfl,hlen,hsource] at hCopy
    have hmid : 2*sparseSelectorSource P y (r/2) < retained (adaptiveFlag R z) (a+corridorStageWidth K j/2) := by
      rwa [hcount _ ht]
    rw [hCopy (by rwa [hrun a ha]) ((hf i le_rfl).2 hflag) hodd hnew hmid,hv]
    congr 1
    exact corridorPhysicalPrefix_get y (by unfold sparseSelectorSource; omega)
  have hword : selectorGatedWord R K M P u fresh (i-u.length) = w := by
    have H := selectorGatedTape_prefix R K M P u fresh (i-u.length)
    rw [Nat.add_sub_of_le hu] at H
    exact H.symm
  refine ⟨hpred,?_⟩
  rw [show y r = x i from output_at_selected x (adaptiveFlag R x) i hflag]
  change (if i < u.length then _ else _) = _
  simp only [ite_eq_right (not_lt_of_ge hu),hword,hpred,Option.getD_some]

/-- In the second half of a fixed stage the actual tape writes the
copy exactly under its rank and gate conditions, and otherwise writes
its raw physical letter. -/
theorem selectorGatedTape_stage_formula {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j i : ℕ) (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ i) (ht : corridorStageStart K j+corridorStageWidth K j/2 ≤ i)
    (he : i < corridorStageStart K j+corridorStageWidth K j) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let y := output x F
    let a := corridorStageStart K j
    let r := retained F i
    let c := 2*sparseSelectorSource P y (r/2)
    x i = if corridorStageGate K M j ((R.run x a).2 0) ∧ F i ∧ r%2 = 1 ∧
      retained F a ≤ c ∧ c < retained F (a+corridorStageWidth K j/2) then y c else raw i := by
  intro x F y a r c
  let w := prefixList x i
  let z := corridorPhysicalPrefix w
  have hw : w.length = i := prefix_length x i
  have hz (t : ℕ) (ht : t < i) : z t = x t := corridorPhysicalPrefix_get x ht
  have hrun (t : ℕ) (ht : t ≤ i) : R.run z t = R.run x t :=
    selectionRun_congr_prefix R x z t (fun s hs => hz s (hs.trans_le ht))
  have hf (t : ℕ) (ht : t ≤ i) : adaptiveFlag R z t ↔ F t := by
    change R.accepts (R.run z t).1 = true ↔ R.accepts (R.run x t).1 = true
    rw [hrun t ht]
  have ha : a ≤ i := (Nat.le_add_right _ _).trans ht
  have hcount (cut : ℕ) (hcut : cut ≤ i) : retained (adaptiveFlag R z) cut = retained F cut := by
    unfold retained
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (fun h => hf t (h.le.trans hcut))
  let v := selectedWord z (adaptiveFlag R z) i
  have hv : v = prefixList y r := (selectedWord_congr_physical_prefix R x z i hz).trans
    (selectedWord_eq_output x F i)
  have hlen : v.length = r := (congrArg List.length hv).trans (prefix_length y r)
  have hsource : sparseSelectorSource P (corridorPhysicalPrefix v) (r/2) = sparseSelectorSource P y (r/2) := by
    unfold sparseSelectorSource
    rw [sparseSelectorMisses_prefix_eq P (corridorPhysicalPrefix v) y (r/2) (fun t ht => by
      rw [hv]
      exact corridorPhysicalPrefix_get y (by omega))]
  have hex : corridorCopyStage K w.length := ⟨j,by rwa [hw],by rwa [hw]⟩
  have hfind : Nat.find hex = j := corridorActive_unique K hK
    ⟨(Nat.le_add_right _ _).trans (Nat.find_spec hex).1,(Nat.find_spec hex).2⟩
    ⟨by rw [hw]; exact ha,by rwa [hw]⟩
  have hnext := selectorGatedTape_next R K M P u raw i hu
  change x i = (selectorGatedCopy R K M P w).getD (raw i) at hnext
  rw [hnext]
  unfold selectorGatedCopy
  rw [dite_eq_left hex,hfind]
  change (if corridorStageGate K M j ((R.run z a).2 0) ∧ adaptiveFlag R z w.length ∧
    (selectedWord z (adaptiveFlag R z) w.length).length%2 = 1 ∧
    retained (adaptiveFlag R z) a ≤ 2*sparseSelectorSource P
      (corridorPhysicalPrefix (selectedWord z (adaptiveFlag R z) w.length))
      ((selectedWord z (adaptiveFlag R z) w.length).length/2) ∧
    2*sparseSelectorSource P (corridorPhysicalPrefix (selectedWord z (adaptiveFlag R z) w.length))
      ((selectedWord z (adaptiveFlag R z) w.length).length/2) <
      retained (adaptiveFlag R z) (a+corridorStageWidth K j/2) then
    (selectedWord z (adaptiveFlag R z) w.length)[2*sparseSelectorSource P
      (corridorPhysicalPrefix (selectedWord z (adaptiveFlag R z) w.length))
      ((selectedWord z (adaptiveFlag R z) w.length).length/2)]? else none).getD (raw i) = _
  rw [hw,← show v = selectedWord z (adaptiveFlag R z) i from rfl,hlen,hsource,hrun a ha,
    hf i le_rfl,hcount a ha,hcount _ ht]
  change (if corridorStageGate K M j ((R.run x a).2 0) ∧ F i ∧ r%2 = 1 ∧
      retained F a ≤ c ∧ c < retained F (a+corridorStageWidth K j/2)
    then v[c]? else none).getD (raw i) = _
  split
  next h =>
    rw [hv]
    have hc : c < r := by
      dsimp [c]
      have H := h.2.2.1
      unfold sparseSelectorSource
      omega
    simp only [prefixList,List.getElem?_ofFn,dite_eq_left hc,Option.getD_some]
  next _ => rfl

/-- The finite pre-read prediction implements the signed
sparse reward at its selected rank and is absent at a discarded
physical time. -/
theorem selectorSparseNext_reward {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (P : ℕ)
    (x : ℕ → Fin 2) (i : ℕ) :
    let w := prefixList x i
    let r := retained (adaptiveFlag R x) i
    let y := output x (adaptiveFlag R x)
    ((selectorSparseNext R P w).map (fun a => kernelLetterSign a*kernelLetterSign (x i))).getD 0 =
      if adaptiveFlag R x i then sparseSelectorReward P y r else 0 := by
  intro w r y
  let z := corridorPhysicalPrefix w
  let v := selectedWord z (adaptiveFlag R z) i
  have hw : w.length = i := prefix_length x i
  have hz (t : ℕ) (ht : t < i) : z t = x t := corridorPhysicalPrefix_get x ht
  have hr := selectionRun_congr_prefix R x z i hz
  have hf : adaptiveFlag R z i ↔ adaptiveFlag R x i := by unfold adaptiveFlag; rw [hr]
  have hv : v = prefixList y r := (selectedWord_congr_physical_prefix R x z i hz).trans
    (selectedWord_eq_output x (adaptiveFlag R x) i)
  have hlen : v.length = r := (congrArg List.length hv).trans (prefix_length y r)
  have hsource : sparseSelectorSource P (corridorPhysicalPrefix v) (r/2) = sparseSelectorSource P y (r/2) := by
    unfold sparseSelectorSource
    rw [sparseSelectorMisses_prefix_eq P (corridorPhysicalPrefix v) y (r/2) (fun t ht => by
      rw [hv]
      exact corridorPhysicalPrefix_get y (by omega))]
  unfold selectorSparseNext
  change ((if adaptiveFlag R z w.length ∧ (selectedWord z (adaptiveFlag R z) w.length).length%2 = 1 ∧ _
    then (selectedWord z (adaptiveFlag R z) w.length)[_]? else none).map _).getD _ = _
  rw [hw,← show v = selectedWord z (adaptiveFlag R z) i from rfl,hlen,hsource]
  by_cases hflag : adaptiveFlag R x i
  · rw [ite_eq_left hflag]
    by_cases htest : r%2 = 1 ∧ (r/2)%P = 0
    · rw [ite_eq_left ⟨hf.mpr hflag,htest⟩,sparseSelectorReward,ite_eq_left htest]
      have hi : 2*sparseSelectorSource P y (r/2) < v.length := by
        rw [hlen]
        unfold sparseSelectorSource
        have H := htest.1
        omega
      simp only [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
      have he : v[2*sparseSelectorSource P y (r/2)] = y (2*sparseSelectorSource P y (r/2)) := by
        have H : corridorPhysicalPrefix v (2*sparseSelectorSource P y (r/2)) = y (2*sparseSelectorSource P y (r/2)) := by
          rw [hv]
          exact corridorPhysicalPrefix_get y (by simpa only [hlen] using hi)
        simpa only [corridorPhysicalPrefix,List.getElem?_eq_getElem hi,Option.getD_some] using H
      rw [he,show y r = x i from output_at_selected x (adaptiveFlag R x) i hflag]
      generalize x i = a
      generalize y (2*sparseSelectorSource P y (r/2)) = b
      fin_cases a <;> fin_cases b <;> norm_num [kernelLetterSign]
    · have hn : ¬(adaptiveFlag R z i ∧ r%2 = 1 ∧ (r/2)%P = 0) := fun h => htest h.2
      simp only [ite_eq_right hn,Option.map_none,Option.getD_none,sparseSelectorReward,ite_eq_right htest]
  · have hn : ¬(adaptiveFlag R z i ∧ r%2 = 1 ∧ (r/2)%P = 0) := fun h => hflag (hf.mp h.1)
    simp only [ite_eq_right hflag,ite_eq_right hn,Option.map_none,Option.getD_none]

/-- The full selected score is the sum of the corresponding
physically timed causal tests. -/
theorem selectorSparseNext_sum {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (P : ℕ)
    (x : ℕ → Fin 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((selectorSparseNext R P (prefixList x i)).map
      (fun a => kernelLetterSign a*kernelLetterSign (x i))).getD 0) =
      ∑ r ∈ Finset.range (retained (adaptiveFlag R x) n), sparseSelectorReward P (output x (adaptiveFlag R x)) r := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,selectorSparseNext_reward,retained_succ]
    by_cases h : adaptiveFlag R x n
    · rw [ite_eq_left h,ite_eq_left h,Finset.sum_range_succ]
    · rw [ite_eq_right h,ite_eq_right h,add_zero,add_zero]

end
end Agafonov.Algthermo.Heads
