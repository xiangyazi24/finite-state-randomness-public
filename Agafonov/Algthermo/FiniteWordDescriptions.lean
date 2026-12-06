module
public import Agafonov.Algthermo.FiniteWordSliceWeights
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-! Finite subprobability descriptions of stack slices and their concatenations. -/

namespace Agafonov.Algthermo.Storage.FiniteWordPieces

open scoped BigOperators Classical

noncomputable section

def initialSliceFields (G : PushdownGambler) : ℕ :=
  (G.start.tail.length+2)^2

def localSliceFields (G : PushdownGambler) : ℕ :=
  G.states * G.symbols * (replacementBound G.toPushdown+2)^2

def sliceDescriptionOverhead (G : PushdownGambler) : ℝ :=
  3 + logBits ((initialSliceFields G + localSliceFields G : ℕ) : ℝ)

abbrev LocalSliceDescription (G : PushdownGambler) (k T : ℕ) :=
  Fin G.states × Fin G.symbols ×
    Fin (replacementBound G.toPushdown+2) ×
    Fin (replacementBound G.toPushdown+2) ×
    (Σ m : Fin (k+1), Fin (T+1) × (Fin m.val → Bit))

abbrev SliceDescription (G : PushdownGambler) (k T : ℕ) :=
  (Fin (G.start.tail.length+2) × Fin (G.start.tail.length+2)) ⊕
    LocalSliceDescription G k T

def sliceDescriptionWeight (G : PushdownGambler) (k T : ℕ) :
    SliceDescription G k T → ℝ
  | .inl _ =>
      1/(2*(initialSliceFields G : ℝ))
  | .inr (q,z,_,_,⟨_,t,x⟩) =>
      firstFairInputMass G q z (List.ofFn x) * intervalPrior t.val /
        (2*(localSliceFields G : ℝ)*((k : ℝ)+1))

def sliceDescriptionDecode (G : PushdownGambler) (k T : ℕ) :
    SliceDescription G k T → Option (List (Fin G.symbols))
  | .inl (a,b) =>
      some ((((G.start.top :: G.start.tail).reverse).take b.val).drop a.val)
  | .inr (q,z,a,b,⟨_,t,x⟩) =>
      ((localControl G.toPushdown q z).trace (List.ofFn x) t.val).map
        (fun cr =>
          (((cr.1.top :: cr.1.tail).reverse).take
            (cr.1.tail.length+1-b.val)).drop a.val)

theorem sliceFieldCards_pos (G : PushdownGambler) :
    0 < initialSliceFields G ∧ 0 < localSliceFields G := by
  constructor
  · unfold initialSliceFields
    positivity
  · unfold localSliceFields
    exact mul_pos
      (mul_pos (Nat.zero_lt_of_lt G.start.state.isLt)
        (Nat.zero_lt_of_lt G.start.top.isLt))
      (pow_pos (by omega) 2)

theorem sliceDescriptionOverhead_nonneg (G : PushdownGambler) :
    0 ≤ sliceDescriptionOverhead G := by
  have hnat : 1 ≤ initialSliceFields G + localSliceFields G := by
    have h := (sliceFieldCards_pos G).1
    omega
  have hreal : (1 : ℝ) ≤
      ((initialSliceFields G + localSliceFields G : ℕ) : ℝ) := by
    exact_mod_cast hnat
  unfold sliceDescriptionOverhead logBits
  exact add_nonneg (by norm_num)
    (div_nonneg (Real.log_nonneg hreal) (Real.log_nonneg (by norm_num)))

theorem sliceDescriptionWeight_subprob
    (G : PushdownGambler) (k T : ℕ) :
    (∀ d, 0 ≤ sliceDescriptionWeight G k T d) ∧
      (∑ d : SliceDescription G k T,
        sliceDescriptionWeight G k T d) ≤ 1 := by
  have hIpos : (0 : ℝ) < initialSliceFields G :=
    Nat.cast_pos.mpr (sliceFieldCards_pos G).1
  have hLpos : (0 : ℝ) < localSliceFields G :=
    Nat.cast_pos.mpr (sliceFieldCards_pos G).2
  let den : ℝ := 2 * (localSliceFields G : ℝ) * ((k : ℝ) + 1)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden : 0 < den := mul_pos (mul_pos (by norm_num) hLpos) hkpos
  have hprior (t : ℕ) : 0 < intervalPrior t :=
    (intervalPrior_cost t).1
  have htSum : (∑ t : Fin (T+1), intervalPrior t.val) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range, intervalPrior_sum]
    have hp : 0 ≤ 1 / ((T : ℝ) + 2) := by positivity
    linarith
  have hrow (q : Fin G.states) (z : Fin G.symbols)
      (m : Fin (k+1)) (t : Fin (T+1)) :
      (∑ x : Fin m.val → Bit,
        firstFairInputMass G q z (List.ofFn x) * intervalPrior t.val / den) =
        intervalPrior t.val / den := by
    rw [← Finset.sum_div, ← Finset.sum_mul, firstFairInputMass_sum, one_mul]
  have hrows (q : Fin G.states) (z : Fin G.symbols) (m : Fin (k+1)) :
      (∑ t : Fin (T+1), ∑ x : Fin m.val → Bit,
        firstFairInputMass G q z (List.ofFn x) * intervalPrior t.val / den) ≤
        1 / den := by
    simp_rw [hrow]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right htSum hden.le
  have hI :
      (∑ d : Fin (G.start.tail.length+2) × Fin (G.start.tail.length+2),
        sliceDescriptionWeight G k T (.inl d)) = (1/2 : ℝ) := by
    change (∑ _d : Fin (G.start.tail.length+2) × Fin (G.start.tail.length+2),
      1 / (2 * (initialSliceFields G : ℝ))) = (1/2 : ℝ)
    have hcard : Fintype.card
        (Fin (G.start.tail.length+2) × Fin (G.start.tail.length+2)) =
        initialSliceFields G := by
      simp [initialSliceFields, pow_two]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    field_simp [hIpos.ne']
  have hL : (∑ d : LocalSliceDescription G k T,
      sliceDescriptionWeight G k T (.inr d)) ≤ (1/2 : ℝ) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma, sliceDescriptionWeight]
    calc
      _ ≤ ∑ _q : Fin G.states, ∑ _z : Fin G.symbols,
          ∑ _a : Fin (replacementBound G.toPushdown+2),
          ∑ _b : Fin (replacementBound G.toPushdown+2),
          ∑ _m : Fin (k+1), (1 : ℝ) / den := by
        apply Finset.sum_le_sum
        intro q _
        apply Finset.sum_le_sum
        intro z _
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro m _
        exact hrows q z m
      _ = (1/2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hq : (0 : ℝ) < G.states :=
          Nat.cast_pos.mpr (Nat.zero_lt_of_lt G.start.state.isLt)
        have hz : (0 : ℝ) < G.symbols :=
          Nat.cast_pos.mpr (Nat.zero_lt_of_lt G.start.top.isLt)
        have hB : (0 : ℝ) < (replacementBound G.toPushdown : ℝ) + 2 := by
          positivity
        dsimp only [den, localSliceFields]
        push_cast
        field_simp [hq.ne', hz.ne', hB.ne', hkpos.ne']
  constructor
  · intro d
    rcases d with d | d
    · change 0 ≤ 1 / (2 * (initialSliceFields G : ℝ))
      positivity
    · rcases d with ⟨q,z,_a,_b,⟨_m,t,x⟩⟩
      change 0 ≤ firstFairInputMass G q z (List.ofFn x) * intervalPrior t.val / den
      exact div_nonneg
        (mul_nonneg (firstFairInputMass_nonneg G q z (List.ofFn x))
          (hprior t.val).le) hden.le
  · rw [Fintype.sum_sum_type, hI]
    linarith

private theorem description_log_nonneg {x : ℝ} (h : 1 ≤ x) :
    0 ≤ logBits x :=
  div_nonneg (Real.log_nonneg h) (Real.log_nonneg (by norm_num))

private theorem description_log_mono {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : logBits x ≤ logBits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_nonneg (by norm_num))

private theorem description_log_mul {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) : logBits (x*y) = logBits x + logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem description_log_two : logBits 2 = 1 := by
  unfold logBits
  exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private theorem description_range_get {A : Type*} (xs : List A) (a n : ℕ) :
    ((List.range' a n).filterMap fun p => xs[p]?) =
      (xs.drop a).take n := by
  induction a generalizing xs n with
  | zero =>
      induction n generalizing xs with
      | zero => simp
      | succ n ih =>
          cases xs with
          | nil => simp
          | cons x xs =>
              rw [List.range'_succ, List.filterMap_cons_some (by rfl),
                List.range'_succ_left, List.filterMap_map]
              change x :: ((List.range' 0 n).filterMap fun p => xs[p]?) =
                x :: xs.take n
              exact congrArg (List.cons x) (ih xs)
  | succ a ih =>
      cases xs with
      | nil => simp
      | cons x xs =>
          rw [List.range'_succ_left, List.filterMap_map]
          exact ih xs n

private theorem description_field_log_le (G : PushdownGambler) :
    logBits (initialSliceFields G : ℝ) ≤
      logBits ((initialSliceFields G + localSliceFields G : ℕ) : ℝ) ∧
    logBits (localSliceFields G : ℝ) ≤
      logBits ((initialSliceFields G + localSliceFields G : ℕ) : ℝ) := by
  constructor
  · apply description_log_mono (Nat.cast_pos.mpr (sliceFieldCards_pos G).1)
    exact_mod_cast Nat.le_add_right (initialSliceFields G) (localSliceFields G)
  · apply description_log_mono (Nat.cast_pos.mpr (sliceFieldCards_pos G).2)
    exact_mod_cast Nat.le_add_left (localSliceFields G) (initialSliceFields G)

theorem initial_slice_description
    (G : PushdownGambler) (w : Word) (k T i : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length)
    (hne : slicePositions G w k i 0 ≠ []) :
    ∃ d : SliceDescription G k T,
      sliceDescriptionDecode G k T d =
        some (sliceContent G w k i 0) ∧
      0 < sliceDescriptionWeight G k T d ∧
      logBits (1/sliceDescriptionWeight G k T d) ≤
        sliceDescriptionOverhead G := by
  let ps := slicePositions G w k i 0
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  let xs := (G.start.top :: G.start.tail).reverse
  have ha : a ∈ ps := by
    change ps.head?.getD 0 ∈ ps
    rw [List.head?_eq_some_head hne]
    exact List.head_mem hne
  have hb : b ∈ ps := by
    change ps.getLast?.getD 0 ∈ ps
    rw [List.getLast?_eq_some_getLast hne]
    exact List.getLast_mem hne
  have ha' := (owner_initial_cells G w k i a hd hblock ha).1
  have hb' := (owner_initial_cells G w k i b hd hblock hb).2.1
  have hrange := slicePositions_eq_range G w k i 0 hne
  change a ≤ b ∧ ps = List.range' a (b+1-a) at hrange
  have hsame (l : List ℕ) (hl : ∀ p ∈ l, p ∈ ps) :
      (l.filterMap fun p =>
        (stackAt G w (snapshotClock G w (i*k)))[p-1]?) =
      (l.filterMap fun p => xs[p-1]?) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
        have hp := (owner_initial_cells G w k i p hd hblock
          (hl p (by simp))).2.2
        change (stackAt G w (snapshotClock G w (i*k)))[p-1]? =
          xs[p-1]? at hp
        have ht := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [List.filterMap, hp, ht]
  have hshift : List.range' a (b+1-a) =
      (List.range' (a-1) (b+1-a)).map (·+1) := by
    rw [← List.range'_succ_left, show a-1+1 = a by omega]
  have hslice : sliceContent G w k i 0 = (xs.take b).drop (a-1) := by
    change (ps.filterMap fun p =>
      (stackAt G w (snapshotClock G w (i*k)))[p-1]?) = _
    rw [hsame ps (fun _ hp => hp), hrange.2, hshift, List.filterMap_map]
    change ((List.range' (a-1) (b+1-a)).filterMap fun p => xs[p]?) = _
    rw [description_range_get, List.take_drop,
      show a-1+(b+1-a) = b by omega]
  let d : SliceDescription G k T :=
    .inl (⟨a-1, by omega⟩, ⟨b, by omega⟩)
  have hI : (0 : ℝ) < initialSliceFields G :=
    Nat.cast_pos.mpr (sliceFieldCards_pos G).1
  have hW : 0 < sliceDescriptionWeight G k T d := by
    change 0 < 1/(2*(initialSliceFields G : ℝ))
    positivity
  refine ⟨d, congrArg some hslice.symm, hW, ?_⟩
  change logBits (1/(1/(2*(initialSliceFields G : ℝ)))) ≤ _
  rw [one_div_one_div, description_log_mul (by norm_num : (0:ℝ)<2) hI,
    description_log_two]
  unfold sliceDescriptionOverhead
  linarith only [(description_field_log_le G).1]

private theorem description_firstFair_cost (G : PushdownGambler)
    (q : Fin G.states) (z : Fin G.symbols) (x : Word)
    (h : 0 < causalWagerMass (sliceHistoryWager G q z)
      (x.take 1) (x.drop 1)) :
    0 < firstFairInputMass G q z x ∧
      logBits (1/firstFairInputMass G q z x) ≤
        logBits (1/causalWagerMass (sliceHistoryWager G q z)
          (x.take 1) (x.drop 1))+1 := by
  cases x with
  | nil => simp [firstFairInputMass, causalWagerMass, logBits]
  | cons b v =>
      let P := causalWagerMass (sliceHistoryWager G q z) [b] v
      change 0 < P at h
      change 0 < (1/2 : ℝ)*P ∧
        logBits (1/((1/2 : ℝ)*P)) ≤ logBits (1/P)+1
      refine ⟨mul_pos (by norm_num) h, ?_⟩
      have he : 1/((1/2 : ℝ)*P) = 2*(1/P) := by
        field_simp [h.ne']
      rw [he, description_log_mul (by norm_num : (0:ℝ)<2)
        (one_div_pos.mpr h), description_log_two]
      linarith

private theorem description_local_log {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    logBits (1/(a*b/(2*c*d))) =
      logBits (1/a)+logBits (1/b)+1+logBits c+logBits d := by
  have he : 1/(a*b/(2*c*d)) = ((1/a)*(1/b))*((2*c)*d) := by
    field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
  rw [he, description_log_mul
    (mul_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
    (mul_pos (mul_pos (by norm_num) hc) hd),
    description_log_mul (one_div_pos.mpr ha) (one_div_pos.mpr hb),
    description_log_mul (mul_pos (by norm_num : (0:ℝ)<2) hc) hd,
    description_log_mul (by norm_num : (0:ℝ)<2) hc, description_log_two]
  ring

theorem positive_slice_description
    (G : PushdownGambler) (w : Word) (k T i j : ℕ)
    (hblock : (i+1)*k ≤ w.length)
    (hji : j < i)
    (hne : slicePositions G w k i (j+1) ≠ [])
    (hT : sliceDuration G w k i j ≤ T)
    (hm : 0 < G.wordMass w) :
    ∃ d : SliceDescription G k T,
      sliceDescriptionDecode G k T d =
        some (sliceContent G w k i (j+1)) ∧
      0 < sliceDescriptionWeight G k T d ∧
      logBits (1/sliceDescriptionWeight G k T d) ≤
        sliceCost G w k i j + sliceDescriptionOverhead G +
          logBits ((k : ℝ)+1) +
          2*logBits ((sliceDuration G w k i j : ℝ)+1) := by
  have hd := defined_of_wordMass_pos G w hm
  let ps := slicePositions G w k i (j+1)
  let s := sliceBegin G w k i j
  let e := sliceEnd G w k i j
  let c := traceConfig G w s
  let x := sliceInput G w k i j
  let t := sliceDuration G w k i j
  let off := ps.head?.getD 0 - (stackAt G w s).length
  let ups := (stackAt G w e).length - ps.getLast?.getD 0
  obtain ⟨_, _, _, _, hoff, _, hups, _, _, _, _, hx⟩ :=
    positive_slice_geometry G w k i j hd hblock hji hne
  change off < replacementBound G.toPushdown+2 at hoff
  change ups < replacementBound G.toPushdown+2 at hups
  change x.length ≤ k at hx
  obtain ⟨z, hz, hcontent⟩ := slice_reconstruct G w k i j hd hblock hji hne
  change (localControl G.toPushdown c.state c.top).trace x t =
    some (z,x.length) at hz
  change sliceContent G w k i (j+1) =
    (((z.top :: z.tail).reverse).take (z.tail.length+1-ups)).drop off at hcontent
  let f : Fin x.length → Bit := fun r => x[r.val]
  have hword : List.ofFn f = x := List.ofFn_getElem
  let d : SliceDescription G k T :=
    .inr (c.state,c.top,⟨off,hoff⟩,⟨ups,hups⟩,
      ⟨⟨x.length, Nat.lt_succ_of_le hx⟩,⟨t,Nat.lt_succ_of_le hT⟩,f⟩)
  have hdecode : sliceDescriptionDecode G k T d =
      some (sliceContent G w k i (j+1)) := by
    change ((localControl G.toPushdown c.state c.top).trace (List.ofFn f) t).map
      (fun cr => (((cr.1.top :: cr.1.tail).reverse).take
        (cr.1.tail.length+1-ups)).drop off) = _
    rw [hword, hz]
    exact congrArg some hcontent.symm
  have hp := slice_tail_mass_cost G w k i j hblock hji hne hm
  change 0 < causalWagerMass (sliceHistoryWager G c.state c.top)
      (x.take 1) (x.drop 1) ∧
    logBits (1/causalWagerMass (sliceHistoryWager G c.state c.top)
      (x.take 1) (x.drop 1)) = sliceCost G w k i j at hp
  have hf := description_firstFair_cost G c.state c.top x hp.1
  rw [hp.2] at hf
  have ht := intervalPrior_cost t
  have hL : (0 : ℝ) < localSliceFields G :=
    Nat.cast_pos.mpr (sliceFieldCards_pos G).2
  have hk : (0 : ℝ) < (k : ℝ)+1 := by positivity
  refine ⟨d, hdecode, ?_, ?_⟩
  · change 0 < firstFairInputMass G c.state c.top (List.ofFn f) * intervalPrior t /
      (2*(localSliceFields G : ℝ)*((k : ℝ)+1))
    rw [hword]
    exact div_pos (mul_pos hf.1 ht.1) (mul_pos (mul_pos (by norm_num) hL) hk)
  · change logBits (1/(firstFairInputMass G c.state c.top (List.ofFn f) *
      intervalPrior t / (2*(localSliceFields G : ℝ)*((k : ℝ)+1)))) ≤ _
    rw [hword, description_local_log hf.1 ht.1 hL hk]
    unfold sliceDescriptionOverhead
    change _ ≤ sliceCost G w k i j + (3 +
      logBits ((initialSliceFields G + localSliceFields G : ℕ) : ℝ)) +
      logBits ((k : ℝ)+1) + 2*logBits ((t : ℝ)+1)
    linarith only [hf.2, ht.2, (description_field_log_le G).2]

abbrev FiniteDescriptionList (D : Type*) (R : ℕ) :=
  Σ r : Fin (R+1), Fin r.val → D

def finiteDescriptionListWeight {D : Type*}
    (p : D → ℝ) {R : ℕ} (d : FiniteDescriptionList D R) : ℝ :=
  (1/2 : ℝ)^(d.1.val+1) * (∏ j : Fin d.1.val, p (d.2 j))

def decodeDescriptionList {A D : Type*}
    (decode : D → Option (List A)) {R : ℕ}
    (d : FiniteDescriptionList D R) : Option (List A) :=
  (List.ofFn d.2).foldr
    (fun e rest => do
      let x ← decode e
      let xs ← rest
      pure (x ++ xs))
    (some [])

private theorem finiteDescription_geom_le (n : ℕ) :
    (∑ r : Fin n, (1/2 : ℝ)^(r.val+1)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      change (1/2 : ℝ)^1 +
        (∑ r : Fin n, (1/2 : ℝ)^((r.val+1)+1)) ≤ 1
      have hshift : (∑ r : Fin n, (1/2 : ℝ)^((r.val+1)+1)) =
          (∑ r : Fin n, (1/2 : ℝ)^(r.val+1)) * (1/2 : ℝ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        exact pow_succ _ _
      rw [pow_one, hshift]
      linarith

theorem finiteDescriptionListWeight_subprob
    {D : Type*} [Fintype D]
    (p : D → ℝ) (hp : ∀ d, 0 ≤ p d)
    (hsum : ∑ d : D, p d ≤ 1) (R : ℕ) :
    (∀ d : FiniteDescriptionList D R,
      0 ≤ finiteDescriptionListWeight p d) ∧
    (∑ d : FiniteDescriptionList D R,
      finiteDescriptionListWeight p d) ≤ 1 := by
  have hpSum : 0 ≤ ∑ d : D, p d := Finset.sum_nonneg fun d _ => hp d
  have hpPow (n : ℕ) : (∑ d : D, p d)^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        calc
          _ ≤ 1 * (∑ d : D, p d) := mul_le_mul_of_nonneg_right ih hpSum
          _ ≤ 1 := by simpa only [one_mul] using hsum
  constructor
  · intro d
    unfold finiteDescriptionListWeight
    exact mul_nonneg (pow_nonneg (by norm_num) _)
      (Finset.prod_nonneg fun j _ => hp (d.2 j))
  · rw [Fintype.sum_sigma]
    calc
      _ = ∑ r : Fin (R+1),
          (1/2 : ℝ)^(r.val+1) * (∑ d : D, p d)^r.val := by
        apply Finset.sum_congr rfl
        intro r _
        change (∑ x : Fin r.val → D,
          (1/2 : ℝ)^(r.val+1) * (∏ j : Fin r.val, p (x j))) = _
        rw [← Finset.mul_sum, ← Fintype.sum_pow]
      _ ≤ ∑ r : Fin (R+1), (1/2 : ℝ)^(r.val+1) := by
        apply Finset.sum_le_sum
        intro r _
        calc
          _ ≤ (1/2 : ℝ)^(r.val+1) * 1 :=
            mul_le_mul_of_nonneg_left (hpPow r.val) (pow_nonneg (by norm_num) _)
          _ = _ := mul_one _
      _ ≤ 1 := finiteDescription_geom_le (R+1)

theorem finiteDescriptionListWeight_cost
    {D : Type*} (p : D → ℝ) {R : ℕ}
    (d : FiniteDescriptionList D R)
    (hp : ∀ j, 0 < p (d.2 j)) :
    0 < finiteDescriptionListWeight p d ∧
      logBits (1/finiteDescriptionListWeight p d) =
        (d.1.val : ℝ)+1+
          (∑ j : Fin d.1.val, logBits (1/p (d.2 j))) := by
  let P : ℝ := ∏ j : Fin d.1.val, p (d.2 j)
  have hP : 0 < P := Finset.prod_pos fun j _ => hp j
  have ha : 0 < (1/2 : ℝ)^(d.1.val+1) := pow_pos (by norm_num) _
  have hlog : Real.log P = ∑ j : Fin d.1.val, Real.log (p (d.2 j)) :=
    Real.log_prod fun j _ => (hp j).ne'
  have htwo : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hhalf : Real.log (1/2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, zero_sub]
  have hpLog (j : Fin d.1.val) : Real.log (1 / p (d.2 j)) =
      -Real.log (p (d.2 j)) := by
    rw [Real.log_div one_ne_zero (hp j).ne', Real.log_one, zero_sub]
  refine ⟨mul_pos ha hP, ?_⟩
  change logBits (1 / ((1/2 : ℝ)^(d.1.val+1) * P)) = _
  unfold logBits
  rw [Real.log_div one_ne_zero (mul_ne_zero ha.ne' hP.ne'),
    Real.log_mul ha.ne' hP.ne', Real.log_pow, hhalf, hlog]
  simp_rw [hpLog]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  simp only [Real.log_one, Nat.cast_add, Nat.cast_one]
  field_simp [htwo]
  ring

def sliceDescriptionCharge (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℝ :=
  (if j = 0 then 0 else sliceCost G w k i (j-1)) +
    sliceDescriptionOverhead G + logBits ((k : ℝ)+1) +
    2*(if j = 0 then 0 else
      logBits ((sliceDuration G w k i (j-1) : ℝ)+1))

def blockDescriptionCharge (G : PushdownGambler) (w : Word)
    (k i : ℕ) : ℝ :=
  ((blockSliceOwners G w k i).length : ℝ)+1+
    ((blockSliceOwners G w k i).map
      (sliceDescriptionCharge G w k i)).sum

private theorem description_decode_fold {A D : Type*}
    (decode : D → Option (List A)) (ds : List D) (ls : List (List A))
    (h : ds.map decode = ls.map some) :
    ds.foldr (fun e rest => do
      let x ← decode e
      let xs ← rest
      pure (x ++ xs)) (some []) = some ls.flatten := by
  induction ds generalizing ls with
  | nil =>
      cases ls with
      | nil => rfl
      | cons x xs => simp at h
  | cons e ds ih =>
      cases ls with
      | nil => simp at h
      | cons x xs =>
          simp only [List.map_cons, List.cons.injEq] at h
          change (decode e).bind (fun y =>
            (ds.foldr (fun u rest => do
              let v ← decode u
              let vs ← rest
              pure (v ++ vs)) (some [])).bind
              (fun ys => some (y ++ ys))) = some (x ++ xs.flatten)
          rw [h.1]
          exact congrArg (fun o : Option (List A) =>
            o.bind (fun ys => some (x ++ ys))) (ih xs h.2)

private theorem description_ofFn_map_get {A B : Type*} (l : List A)
    (g : A → B) :
    List.ofFn (fun r : Fin l.length => g (l.get r)) = l.map g := by
  calc
    _ = (List.ofFn (fun r : Fin l.length => l.get r)).map g :=
      (List.map_ofFn (f := fun r : Fin l.length => l.get r) (g := g)).symm
    _ = _ := congrArg (List.map g) List.ofFn_getElem

theorem segment_description
    (G : PushdownGambler) (w : Word) (k N i : ℕ)
    (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hlen : w.length = N*k) (hi : i < N)
    (hm : 0 < G.wordMass w) :
    let T := snapshotClock G w w.length
    ∃ d : FiniteDescriptionList (SliceDescription G k T) N,
      decodeDescriptionList (sliceDescriptionDecode G k T) d =
        some (consumedSegment G w k i) ∧
      0 < finiteDescriptionListWeight
        (sliceDescriptionWeight G k T) d ∧
      logBits (1/finiteDescriptionListWeight
        (sliceDescriptionWeight G k T) d) ≤
          blockDescriptionCharge G w k i := by
  dsimp only
  let T := snapshotClock G w w.length
  let L := blockSliceOwners G w k i
  let p := sliceDescriptionWeight G k T
  let dec := sliceDescriptionDecode G k T
  let charge := sliceDescriptionCharge G w k i
  have hd := defined_of_wordMass_pos G w hm
  have hblock : (i+1)*k ≤ w.length := by
    rw [hlen]
    exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)
  have hL : L.length ≤ N := by
    by_cases h : L.length ≤ 1
    · exact h.trans hN
    · exact (blockSliceOwners_length_le G w k i).trans (Nat.succ_le_of_lt hi)
  have hlog : 0 ≤ logBits ((k : ℝ)+1) := by
    apply description_log_nonneg
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdesc (j : ℕ) (hj : j ∈ L) :
      ∃ d : SliceDescription G k T,
        dec d = some (sliceContent G w k i j) ∧
        0 < p d ∧ logBits (1/p d) ≤ charge j := by
    have hj' : j ∈ (List.range (i+1)).filter
        (fun u => !(slicePositions G w k i u).isEmpty) := hj
    have hmem := List.mem_filter.mp hj'
    have hne : slicePositions G w k i j ≠ [] := by simpa using hmem.2
    have hjle : j ≤ i := by
      have H := List.mem_range.mp hmem.1
      omega
    cases j with
    | zero =>
        obtain ⟨d, hdec, hp, hc⟩ :=
          initial_slice_description G w k T i hd hblock hne
        refine ⟨d,hdec,hp,?_⟩
        change logBits (1/p d) ≤ sliceDescriptionCharge G w k i 0
        simpa [sliceDescriptionCharge] using
          (hc.trans (le_add_of_nonneg_right hlog))
    | succ j =>
        have hji : j < i := by omega
        have hg := positive_slice_geometry G w k i j hd hblock hji hne
        have he : sliceEnd G w k i j ≤ snapshotClock G w ((j+1)*k) :=
          hg.2.2.1
        have hjbound : (j+1)*k ≤ w.length :=
          (Nat.mul_le_mul_right k (Nat.le_of_lt (Nat.lt_succ_of_le hjle))).trans hblock
        have ht : sliceDuration G w k i j ≤ T :=
          (Nat.sub_le _ _).trans (he.trans
            (snapshotClock_mono_of_defined G w hd hjbound le_rfl))
        obtain ⟨d,hdec,hp,hc⟩ :=
          positive_slice_description G w k T i j hblock hji hne ht hm
        refine ⟨d,hdec,hp,?_⟩
        change logBits (1/p d) ≤ sliceDescriptionCharge G w k i (j+1)
        simpa [sliceDescriptionCharge] using hc
  let f (r : Fin L.length) : SliceDescription G k T :=
    Classical.choose (hdesc (L.get r) (L.get_mem r))
  have hf (r : Fin L.length) :
      dec (f r) = some (sliceContent G w k i (L.get r)) ∧
        0 < p (f r) ∧ logBits (1/p (f r)) ≤ charge (L.get r) :=
    Classical.choose_spec (hdesc (L.get r) (L.get_mem r))
  let d : FiniteDescriptionList (SliceDescription G k T) N :=
    ⟨⟨L.length, Nat.lt_succ_of_le hL⟩,f⟩
  have hmap : (List.ofFn f).map dec =
      (L.map (sliceContent G w k i)).map some := by
    rw [List.map_ofFn]
    calc
      _ = List.ofFn (fun r : Fin L.length =>
        some (sliceContent G w k i (L.get r))) :=
          congrArg List.ofFn (funext fun r => (hf r).1)
      _ = _ := by
        rw [List.map_map]
        exact description_ofFn_map_get L (fun j => some (sliceContent G w k i j))
  have hdecode := description_decode_fold dec (List.ofFn f)
    (L.map (sliceContent G w k i)) hmap
  have hpart : (L.map (sliceContent G w k i)).flatten =
      consumedSegment G w k i := slices_partition_consumedSegment G w k i hd hblock
  rw [hpart] at hdecode
  have hcost := finiteDescriptionListWeight_cost p d (fun r => (hf r).2.1)
  refine ⟨d,hdecode,hcost.1,?_⟩
  rw [hcost.2]
  change (L.length : ℝ)+1+
    (∑ r : Fin L.length, logBits (1/p (f r))) ≤
      (L.length : ℝ)+1+(L.map charge).sum
  refine add_le_add (le_refl _) ?_
  calc
    _ ≤ ∑ r : Fin L.length, charge (L.get r) :=
      Finset.sum_le_sum fun r _ => (hf r).2.2
    _ = _ := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (description_ofFn_map_get L charge)

private theorem description_filtered_sum (p : ℕ → Bool) (f : ℕ → ℝ)
    (n : ℕ) :
    (((List.range n).filter p).map f).sum =
      ∑ j ∈ Finset.range n, if p j then f j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, List.map_append,
        List.sum_append, ih, Finset.sum_range_succ]
      cases h : p n <;> simp [h]

private theorem description_filtered_succ_sum (p : ℕ → Bool) (f : ℕ → ℝ)
    (i : ℕ) :
    (((List.range (i+1)).filter p).map
      (fun j => if j = 0 then 0 else f (j-1))).sum =
      ∑ j ∈ Finset.range i, if p (j+1) then f j else 0 := by
  rw [description_filtered_sum, Finset.sum_range_succ']
  simp

private theorem description_affine_list_sum (l : List ℕ) (f g : ℕ → ℝ)
    (a b : ℝ) :
    (l.map (fun j => f j+a+b+2*g j)).sum =
      (l.map f).sum+(l.length : ℝ)*(a+b)+2*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]
      ring

private theorem description_empty_cost (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (h : slicePositions G w k i (j+1) = []) :
    sliceCost G w k i j = 0 := by
  simp [sliceCost, h]

private theorem description_cost_row (G : PushdownGambler) (w : Word)
    (k i : ℕ) :
    ((blockSliceOwners G w k i).map
      (fun j => if j = 0 then 0 else sliceCost G w k i (j-1))).sum =
      ∑ j ∈ Finset.range i, sliceCost G w k i j := by
  unfold blockSliceOwners
  rw [description_filtered_succ_sum
    (fun j => !(slicePositions G w k i j).isEmpty) (sliceCost G w k i) i]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : slicePositions G w k i (j+1) = []
  · simp [h, description_empty_cost G w k i j h]
  · have hhit : (!(slicePositions G w k i (j+1)).isEmpty) = true := by
      simpa using h
    rw [ite_eq_left hhit]

private theorem description_duration_row (G : PushdownGambler) (w : Word)
    (k i : ℕ) :
    ((blockSliceOwners G w k i).map
      (fun j => if j = 0 then 0 else
        logBits ((sliceDuration G w k i (j-1) : ℝ)+1))).sum =
      ∑ j ∈ Finset.range i, if slicePositions G w k i (j+1) ≠ [] then
        logBits ((sliceDuration G w k i j : ℝ)+1) else 0 := by
  unfold blockSliceOwners
  rw [description_filtered_succ_sum
    (fun j => !(slicePositions G w k i j).isEmpty)
    (fun j => logBits ((sliceDuration G w k i j : ℝ)+1)) i]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : slicePositions G w k i (j+1) = []
  · simp [h]
  · have hhit : (!(slicePositions G w k i (j+1)).isEmpty) = true := by
      simpa using h
    rw [ite_eq_left hhit, ite_eq_left h]

private theorem description_duration_total (G : PushdownGambler) (w : Word)
    (k N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i,
      if slicePositions G w k i (j+1) ≠ [] then
        logBits ((sliceDuration G w k i j : ℝ)+1) else 0) =
    ∑ x ∈ positiveSlices G w k N,
      logBits ((sliceDuration G w k x.1 x.2 : ℝ)+1) := by
  unfold positiveSlices
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  calc
    _ = ∑ j ∈ Finset.range i,
        if j < i ∧ slicePositions G w k i (j+1) ≠ [] then
          logBits ((sliceDuration G w k i j : ℝ)+1) else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hi).le)
      intro j _ hj
      have hj' : ¬ j < i := fun hh => hj (Finset.mem_range.mpr hh)
      simp [hj']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.mem_range.mp hj]

theorem blockDescriptionCharge_sum_le
    (G : PushdownGambler) (w : Word) (k N : ℕ) :
    (∑ i ∈ Finset.range N, blockDescriptionCharge G w k i) ≤
      pushCost G w k N +
        (2 : ℝ)*N*
          (sliceDescriptionOverhead G+1+logBits ((k : ℝ)+1)) +
        (N : ℝ) +
        2*(∑ x ∈ positiveSlices G w k N,
          logBits ((sliceDuration G w k x.1 x.2 : ℝ)+1)) := by
  let C := sliceDescriptionOverhead G+1+logBits ((k : ℝ)+1)
  let F (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, sliceCost G w k i j
  let H (i : ℕ) : ℝ := ∑ j ∈ Finset.range i,
    if slicePositions G w k i (j+1) ≠ [] then
      logBits ((sliceDuration G w k i j : ℝ)+1) else 0
  have hrow (i : ℕ) : blockDescriptionCharge G w k i =
      ((blockSliceOwners G w k i).length : ℝ)*C+1+F i+2*H i := by
    unfold blockDescriptionCharge sliceDescriptionCharge
    rw [description_affine_list_sum, description_cost_row,
      description_duration_row]
    dsimp only [C,F,H]
    ring
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk : 1 ≤ (k : ℝ)+1 := by linarith only [hk0]
    linarith only [sliceDescriptionOverhead_nonneg G, description_log_nonneg hk]
  have hn : (∑ i ∈ Finset.range N, (blockSliceOwners G w k i).length) ≤ 2*N :=
    slice_count_bound G w k N
  have hr : (∑ i ∈ Finset.range N, ((blockSliceOwners G w k i).length : ℝ)) ≤
      2*(N : ℝ) := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hr hC
  have hsum :
      (∑ i ∈ Finset.range N, blockDescriptionCharge G w k i) =
        (∑ i ∈ Finset.range N, ((blockSliceOwners G w k i).length : ℝ))*C +
        (N : ℝ) + pushCost G w k N +
        2*(∑ x ∈ positiveSlices G w k N,
          logBits ((sliceDuration G w k x.1 x.2 : ℝ)+1)) := by
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    change _ + _ + pushCost G w k N + 2*(∑ i ∈ Finset.range N, H i) = _
    rw [show (∑ i ∈ Finset.range N, H i) =
      ∑ x ∈ positiveSlices G w k N,
        logBits ((sliceDuration G w k x.1 x.2 : ℝ)+1) from
      description_duration_total G w k N]
    simp
  rw [hsum]
  change _ ≤ pushCost G w k N + 2*(N : ℝ)*C + (N : ℝ) +
    2*(∑ x ∈ positiveSlices G w k N,
      logBits ((sliceDuration G w k x.1 x.2 : ℝ)+1))
  linarith only [hm]

end
end Agafonov.Algthermo.Storage.FiniteWordPieces
