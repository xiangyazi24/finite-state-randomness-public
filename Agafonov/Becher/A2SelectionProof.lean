import Agafonov.Becher.A2Theorems
import Agafonov.Becher.A2Selection
import Agafonov.AgafonovTheorem
import Agafonov.NivenNormalization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Restricted selection, finite records and selection compression

Becher and Heiber, Normal numbers and finite automata, TCS 477
(2013), Section 4. Pre-read decisions permit causal reconstruction.
For the rate estimate, favorable selected-output cutoffs are lifted
to exact input cutoffs; the lower density bound applies eventually.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

private theorem prefix_take_eq {α : Type*} (x : ℕ → α)
    (m n : ℕ) (hm : m ≤ n) :
    (prefixList x n).take m = prefixList x m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hlt : m < (prefixList x n).length := by
        rw [prefix_length]
        omega
      have hget : (prefixList x n)[m]'hlt = x m := by
        simp [prefixList]
      have hsingle : prefixList (fun i => x (m+i)) 1 = [x m] := by
        simp [prefixList]
      calc
        _ = (prefixList x n).take m ++ [(prefixList x n)[m]'hlt] :=
          List.take_succ_eq_append_getElem hlt
        _ = prefixList x m ++ [x m] := by
          rw [ih (by omega), hget]
        _ = _ := by rw [prefix_add, hsingle]

private theorem skipped_at_empty_prefix {a q : ℕ}
    (S : Selector (Fin a) (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (N : ℕ)
    (hz : (S.select p (prefixList x N)).length = 0)
    (j : ℕ) (hj : j < N) :
    S.keep (S.run p (prefixList x j)) = false := by
  have hle := S.select_prefix_length_mono p x (show j+1 ≤ N by omega)
  have hlen : (S.select p (prefixList x (j+1))).length = 0 := by omega
  rw [prefix_add, Selector.select_append, List.length_append] at hlen
  have hsingle : prefixList (fun i => x (j+i)) 1 = [x j] := by
    simp [prefixList]
  rw [hsingle] at hlen
  cases hk : S.keep (S.run p (prefixList x j)) with
  | false => rfl
  | true =>
      simp [Selector.select, hk] at hlen

private theorem repeated_prefix_states {a q : ℕ}
    (S : Selector (Fin a) (Fin q)) (p : Fin q) (x : ℕ → Fin a) :
    ∃ i j : ℕ, i < j ∧ j ≤ q ∧
      S.run p (prefixList x i) = S.run p (prefixList x j) := by
  classical
  let f : Fin (q+1) → Fin q := fun i => S.run p (prefixList x i.val)
  have hnot : ¬ Function.Injective f := by
    intro h
    have hc := Fintype.card_le_of_injective f h
    simp only [Fintype.card_fin] at hc
    omega
  have hex : ∃ i j : Fin (q+1), i ≠ j ∧ f i = f j := by
    by_contra h
    apply hnot
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  obtain ⟨i,j,hne,he⟩ := hex
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hi : i.val ≤ q := by have h := i.isLt; omega
  have hj : j.val ≤ q := by have h := j.isLt; omega
  by_cases hlt : i.val < j.val
  · exact ⟨i.val, j.val, hlt, hj, he⟩
  · exact ⟨j.val, i.val, by omega, hi, he.symm⟩

/-- Lemma 2: from any state, every block of q letters contains
a selected letter. Include the endpoint state in pigeonholing. -/
private theorem restricted_block_keeps {a q : ℕ}
    (S : Selector (Fin a) (Fin q)) (hcycle : NoNonselectingCycle S)
    (p : Fin q) (x : ℕ → Fin a) :
    1 ≤ (S.select p (prefixList x q)).length := by
  by_contra h
  have hz : (S.select p (prefixList x q)).length = 0 := by omega
  obtain ⟨i,j,hij,hjq,he⟩ := repeated_prefix_states S p x
  let w := prefixList (fun k => x (i+k)) (j-i)
  have hwlen : w.length = j-i := prefix_length _ _
  have hsplit : prefixList x j = prefixList x i ++ w := by
    change prefixList x j =
      prefixList x i ++ prefixList (fun k => x (i+k)) (j-i)
    rw [← prefix_add, show i+(j-i)=j by omega]
  apply hcycle
  refine ⟨S.run p (prefixList x i), w, ?_, ?_, ?_⟩
  · apply List.length_pos_iff.mp
    rw [hwlen]
    omega
  · calc
      _ = S.run p (prefixList x i ++ w) :=
        (Selector.run_append S p (prefixList x i) w).symm
      _ = S.run p (prefixList x j) := congrArg (S.run p) hsplit.symm
      _ = _ := he.symm
  · intro k hk
    have hk' : k ≤ j-i := by omega
    have htake : w.take k = prefixList (fun l => x (i+l)) k :=
      prefix_take_eq _ k (j-i) hk'
    rw [htake, ← Selector.run_append, ← prefix_add]
    exact skipped_at_empty_prefix S p x q hz (i+k) (by omega)

private theorem restricted_blocks_count {a q : ℕ}
    (S : Selector (Fin a) (Fin q)) (hcycle : NoNonselectingCycle S)
    (x : ℕ → Fin a) (k : ℕ) :
    k ≤ (S.select S.start (prefixList x (k*q))).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      rw [Nat.succ_mul, prefix_add, Selector.select_append, List.length_append]
      have h := restricted_block_keeps S hcycle
        (S.run S.start (prefixList x (k*q))) (fun i => x (k*q+i))
      omega

/-- Lemma 2: the floor lower bound has limit reciprocal state count,
and the same finite bound yields unbounded output. -/
theorem restrictedSelectorDensityStatement_holds :
    restrictedSelectorDensityStatement := by
  intro a q _ha hq S hcycle x
  have hfloor (N : ℕ) :
      N/q ≤ (S.select S.start (prefixList x N)).length :=
    (restricted_blocks_count S hcycle x (N/q)).trans
      (S.select_prefix_length_mono S.start x (Nat.div_mul_le_self N q))
  refine ⟨hfloor, ?_, ?_⟩
  · intro k
    exact ⟨k*q, restricted_blocks_count S hcycle x k⟩
  · have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    have ht := ENNReal.tendsto_ofReal (nat_div_frequency_tendsto hq)
    rw [ENNReal.ofReal_div_of_pos hqR, ENNReal.ofReal_one,
      ENNReal.ofReal_natCast] at ht
    have ht' : Tendsto
        (fun n : ℕ => ((n/q : ℕ) : ℝ≥0∞)/(n : ℝ≥0∞))
        atTop (𝓝 ((1 : ℝ≥0∞)/(q : ℝ≥0∞))) := by
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hnR : 0 < (n : ℝ) := by
        exact_mod_cast (show 0 < n by omega)
      rw [ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    unfold selectorRate
    calc
      _ = liminf (fun n : ℕ => ((n/q : ℕ) : ℝ≥0∞)/(n : ℝ≥0∞)) atTop :=
        ht'.liminf_eq.symm
      _ ≤ _ := by
        refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        rw [selectorPrefixRate, if_neg (show n ≠ 0 by omega)]
        exact ENNReal.div_le_div_right (by exact_mod_cast hfloor n) _

private theorem single_length {a b q : ℕ} (C : SequentialTable a b 1 q)
    (u : List (Fin a)) :
    C.totalLength u = (C.output u 0).length := by
  unfold SequentialTable.totalLength
  exact Fin.sum_univ_one _

private theorem embedding_state {a b q : ℕ} (C : SequentialTable a b 1 q)
    (p : Fin q) (u : List (Fin a)) :
    (C.withEmptySecond.runFrom p u).1 = (C.runFrom p u).1 := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih => exact ih (C.step p x).1

private theorem embedding_output {a b q : ℕ} (C : SequentialTable a b 1 q)
    (p : Fin q) (u : List (Fin a)) :
    (C.withEmptySecond.runFrom p u).2 0 = (C.runFrom p u).2 0 := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      change (if (0 : Fin 2) = 0 then (C.step p x).2 0 else []) ++
        (C.withEmptySecond.runFrom (C.step p x).1 u).2 0 =
          (C.step p x).2 0 ++ (C.runFrom (C.step p x).1 u).2 0
      rw [if_pos rfl, ih]

private theorem embedding_length {a b q : ℕ} (C : SequentialTable a b 1 q)
    (u : List (Fin a)) :
    C.withEmptySecond.totalLength u = C.totalLength u := by
  rw [single_length]
  unfold SequentialTable.totalLength
  rw [Fin.sum_univ_two]
  change ((C.withEmptySecond.runFrom C.start u).2 0).length +
    ((C.withEmptySecond.runFrom C.start u).2 1).length =
      ((C.runFrom C.start u).2 0).length
  simp only [embedding_output, C.withEmptySecond_empty, List.length_nil, Nat.add_zero]

/-- Lemma 3: embedding a one-output IL table with an empty second
tape preserves every record length and its normalized rate. -/
theorem twoOutputEmbeddingStatement_holds : twoOutputEmbeddingStatement := by
  intro a b q ha hb C hC
  constructor
  · intro u v huv
    apply hC
    apply Prod.ext
    · have h := congrArg Prod.fst huv
      change (C.withEmptySecond.runFrom C.start u).1 =
        (C.withEmptySecond.runFrom C.start v).1 at h
      rw [embedding_state C C.start u, embedding_state C C.start v] at h
      exact h
    · funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      have h := congrArg (fun r : Fin q × (Fin 2 → List (Fin b)) => r.2 0) huv
      change (C.withEmptySecond.runFrom C.start u).2 0 =
        (C.withEmptySecond.runFrom C.start v).2 0 at h
      rw [embedding_output C C.start u, embedding_output C C.start v] at h
      exact h
  · intro x
    unfold SequentialTable.streamRate
    apply liminf_congr
    exact Eventually.of_forall (fun n => by
      simp [SequentialTable.prefixRatio, embedding_length])

/-- Lemma 3, conditional on its nontrivial tagged-frame compiler.
The factor tends to one as the payload size tends to infinity. -/
theorem twoOutputRatioStatement_of_lemmas
    (hcompiler : twoOutputCompilerStatement) : twoOutputRatioStatement := by
  intro a b ha hb x
  apply le_antisymm
  · unfold ilRatio
    refine le_iInf fun q => le_iInf fun C => le_iInf fun hC => ?_
    obtain ⟨hD, hr⟩ := twoOutputEmbeddingStatement_holds a b q ha hb C hC
    exact (ilRatio_le_table ha hb Nat.two_pos x C.withEmptySecond hD).trans_eq (hr x)
  · change ilRatio b 1 ha hb Nat.one_pos x ≤
      ⨅ (q : ℕ) (C : SequentialTable a b 2 q) (_ : C.FiniteLossless),
        C.streamRate ha hb x
    refine le_iInf fun q => le_iInf fun C => le_iInf fun hC => ?_
    by_cases htop : C.streamRate ha hb x = ⊤
    · rw [htop]
      exact le_top
    · have ht : Tendsto
          (fun m : ℕ => (1 + (1 : ℝ≥0∞)/(m : ℝ≥0∞)) * C.streamRate ha hb x)
          atTop (𝓝 (C.streamRate ha hb x)) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add
          ENNReal.tendsto_inv_nat_nhds_zero
        have hm := ENNReal.Tendsto.mul_const h (Or.inr htop)
        simpa only [one_div, add_zero, one_mul] using hm
      apply ge_of_tendsto ht
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      obtain ⟨_, D, hD, _, hr⟩ :=
        hcompiler a b q m ha hb (by omega) C hC
      exact (ilRatio_le_table ha hb Nat.one_pos x D hD).trans_eq (hr x)

private theorem complement_step_apply {α Q : Type*}
    (S : Selector α Q) (p : Q) (x : α) :
    (complement S).step p x = S.step p x := rfl

private theorem partition_lengths {α Q : Type*} (S : Selector α Q)
    (p : Q) (u : List α) :
    (S.select p u).length + ((complement S).select p u).length = u.length := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      have h := ih (S.step p x)
      cases hk : S.keep p with
      | false =>
          simp only [Selector.select, complement_keep, hk, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, complement_step_apply, List.length_cons]
          omega
      | true =>
          simp only [Selector.select, complement_keep, hk, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, complement_step_apply, List.length_cons]
          omega

/-- The two finite subsequences uniquely determine their original
interleaving when replay starts from the same state (Section 4). -/
private theorem partition_replay {α Q : Type*} (S : Selector α Q)
    (p : Q) (u v : List α)
    (hk : S.select p u = S.select p v)
    (hs : (complement S).select p u = (complement S).select p v) : u = v := by
  induction u generalizing p v with
  | nil =>
      have h := partition_lengths S p v
      rw [← hk, ← hs] at h
      have hlen : v.length = 0 := by simpa using h.symm
      exact (List.length_eq_zero_iff.mp hlen).symm
  | cons x u ih =>
      cases v with
      | nil =>
          have h := partition_lengths S p (x::u)
          rw [hk, hs] at h
          simp at h
      | cons y v =>
          cases hb : S.keep p with
          | false =>
              have he : x :: (complement S).select (S.step p x) u =
                  y :: (complement S).select (S.step p y) v := by
                simpa [Selector.select, complement_keep, complement_step_apply, hb] using hs
              obtain ⟨hxy, htail⟩ := List.cons.inj he
              subst y
              apply congrArg (List.cons x)
              apply ih (p := S.step p x) (v := v)
              · simpa [Selector.select, hb] using hk
              · exact htail
          | true =>
              have he : x :: S.select (S.step p x) u =
                  y :: S.select (S.step p y) v := by
                simpa [Selector.select, hb] using hk
              obtain ⟨hxy, htail⟩ := List.cons.inj he
              subst y
              apply congrArg (List.cons x)
              apply ih (p := S.step p x) (v := v)
              · exact htail
              · simpa [Selector.select, complement_keep, complement_step_apply, hb] using hs

private def pairIndex (q s : ℕ) : Fin q × Fin s ≃ Fin (q*s) :=
  finProdFinEquiv

/-- Section 4, selected letters advance the compressor; skipped
letters are copied to the second tape. -/
private def selectedMachine {a q s : ℕ} (C : SequentialTable a a 1 q)
    (S : Selector (Fin a) (Fin s)) : SequentialTable a a 2 (q*s) where
  start := pairIndex q s (C.start, S.start)
  step p x :=
    let z := (pairIndex q s).symm p
    if S.keep z.2 then
      (pairIndex q s ((C.step z.1 x).1, S.step z.2 x),
        fun i => if i = (0 : Fin 2) then (C.step z.1 x).2 0 else [])
    else
      (pairIndex q s (z.1, S.step z.2 x),
        fun i => if i = (0 : Fin 2) then [] else [x])

private theorem selected_run {a q s : ℕ} (C : SequentialTable a a 1 q)
    (S : Selector (Fin a) (Fin s)) (p : Fin q) (t : Fin s)
    (u : List (Fin a)) :
    (selectedMachine C S).runFrom (pairIndex q s (p,t)) u =
      (pairIndex q s ((C.runFrom p (S.select t u)).1, S.run t u),
        fun i => if i = (0 : Fin 2) then (C.runFrom p (S.select t u)).2 0
          else (complement S).select t u) := by
  induction u generalizing p t with
  | nil =>
      apply Prod.ext
      · rfl
      · funext i
        by_cases hi : i = (0 : Fin 2) <;> simp [hi, SequentialTable.runFrom]
  | cons x u ih =>
      cases hk : S.keep t with
      | false =>
          have he : (selectedMachine C S).step (pairIndex q s (p,t)) x =
              (pairIndex q s (p,S.step t x),
                fun i => if i = (0 : Fin 2) then [] else [x]) := by
            simp [selectedMachine, hk]
          rw [SequentialTable.runFrom, he, ih p (S.step t x)]
          apply Prod.ext
          · simp [Selector.select, Selector.run, hk]
          · funext i
            by_cases hi : i = (0 : Fin 2)
            · subst i
              simp [Selector.select, hk]
            · simp [hi, Selector.select, complement_keep, complement_step_apply, hk]
      | true =>
          have he : (selectedMachine C S).step (pairIndex q s (p,t)) x =
              (pairIndex q s ((C.step p x).1,S.step t x),
                fun i => if i = (0 : Fin 2) then (C.step p x).2 0 else []) := by
            simp [selectedMachine, hk]
          rw [SequentialTable.runFrom, he, ih (C.step p x).1 (S.step t x)]
          apply Prod.ext
          · simp [Selector.select, Selector.run, hk, SequentialTable.runFrom]
          · funext i
            by_cases hi : i = (0 : Fin 2)
            · subst i
              simp [Selector.select, hk, SequentialTable.runFrom]
            · simp [hi, Selector.select, complement_keep, complement_step_apply, hk]

private theorem selected_machine_records {a q s : ℕ}
    (C : SequentialTable a a 1 q) (S : Selector (Fin a) (Fin s))
    (hC : C.FiniteLossless) :
    (selectedMachine C S).FiniteLossless ∧
    ∀ u : List (Fin a),
      (pairIndex q s).symm ((selectedMachine C S).endState u) =
        (C.endState (S.select S.start u), S.run S.start u) ∧
      (selectedMachine C S).output u 0 = C.output (S.select S.start u) 0 ∧
      (selectedMachine C S).output u 1 = (complement S).select S.start u ∧
      (selectedMachine C S).totalLength u =
        (C.output (S.select S.start u) 0).length +
          (u.length - (S.select S.start u).length) := by
  let D := selectedMachine C S
  have hr (u : List (Fin a)) :
      D.record u =
        (pairIndex q s ((C.runFrom C.start (S.select S.start u)).1, S.run S.start u),
          fun i => if i = (0 : Fin 2) then (C.runFrom C.start (S.select S.start u)).2 0
            else (complement S).select S.start u) :=
    selected_run C S C.start S.start u
  have hstate (u : List (Fin a)) :
      (pairIndex q s).symm (D.endState u) =
        (C.endState (S.select S.start u), S.run S.start u) := by
    change (pairIndex q s).symm (D.record u).1 =
      ((C.runFrom C.start (S.select S.start u)).1, S.run S.start u)
    simp only [hr, Equiv.symm_apply_apply]
  have hleft (u : List (Fin a)) : D.output u 0 = C.output (S.select S.start u) 0 := by
    have he := congrArg
      (fun z : Fin (q*s) × (Fin 2 → List (Fin a)) => z.2 0) (hr u)
    change (D.record u).2 0 =
      (if (0 : Fin 2) = 0 then (C.runFrom C.start (S.select S.start u)).2 0
        else (complement S).select S.start u) at he
    rw [if_pos (rfl : (0 : Fin 2) = 0)] at he
    change (D.record u).2 0 = (C.runFrom C.start (S.select S.start u)).2 0
    exact he
  have hright (u : List (Fin a)) :
      D.output u 1 = (complement S).select S.start u := by
    have he := congrArg
      (fun z : Fin (q*s) × (Fin 2 → List (Fin a)) => z.2 1) (hr u)
    change (D.record u).2 1 =
      (if (1 : Fin 2) = 0 then (C.runFrom C.start (S.select S.start u)).2 0
        else (complement S).select S.start u) at he
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at he
    change (D.record u).2 1 = (complement S).select S.start u
    exact he
  constructor
  · change D.FiniteLossless
    intro u v huv
    have hstateEq := congrArg Prod.fst huv
    change D.endState u = D.endState v at hstateEq
    have hp := congrArg (fun z => ((pairIndex q s).symm z).1) hstateEq
    rw [hstate u, hstate v] at hp
    have hout := congrArg (fun r : Fin (q*s) × (Fin 2 → List (Fin a)) => r.2 0) huv
    change D.output u 0 = D.output v 0 at hout
    rw [hleft u, hleft v] at hout
    have hselected : S.select S.start u = S.select S.start v := by
      apply hC
      apply Prod.ext
      · exact hp
      · funext i
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        exact hout
    have hskip := congrArg (fun r : Fin (q*s) × (Fin 2 → List (Fin a)) => r.2 1) huv
    change D.output u 1 = D.output v 1 at hskip
    rw [hright u, hright v] at hskip
    exact partition_replay S S.start u v hselected hskip
  · intro u
    refine ⟨hstate u, hleft u, hright u, ?_⟩
    change D.totalLength u = _
    unfold SequentialTable.totalLength
    rw [Fin.sum_univ_two, hleft u, hright u]
    have h := partition_lengths S S.start u
    omega

private theorem unit_same {a : ℕ} (ha : 2 ≤ a) : informationUnit a a = 1 := by
  unfold informationUnit
  apply Real.logb_self_eq_one
  exact_mod_cast (show 1 < a by omega)

private theorem gain_at_prefix {a q r : ℕ}
    (ha : 2 ≤ a) (C : SequentialTable a a 1 q) (D : SequentialTable a a 2 r)
    (x y : ℕ → Fin a) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (hlen : D.totalLength (prefixList x n) =
      C.totalLength (prefixList y k) + (n-k))
    {δ t : ℝ≥0∞} (hδ : δ ≤ 1) (ht : t ≤ 1)
    (hdens : δ ≤ (k : ℝ≥0∞)/(n : ℝ≥0∞))
    (hcost : C.prefixRatio ha ha y k ≤ t) :
    D.prefixRatio ha ha x n ≤ 1 - δ*(1-t) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hkne : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hδfin := ne_top_of_le_ne_top ENNReal.one_ne_top hδ
  have htfin := ne_top_of_le_ne_top ENNReal.one_ne_top ht
  have hcost' : (C.totalLength (prefixList y k) : ℝ≥0∞)/(k : ℝ≥0∞) ≤ t := by
    simpa only [SequentialTable.prefixRatio, if_neg (Nat.ne_of_gt hk),
      unit_same ha, ENNReal.ofReal_one, mul_one] using hcost
  have hcostR : (C.totalLength (prefixList y k) : ℝ)/(k : ℝ) ≤ t.toReal := by
    have hfin := ENNReal.div_ne_top
      (ENNReal.natCast_ne_top (C.totalLength (prefixList y k))) hkne
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using
      (ENNReal.toReal_le_toReal hfin htfin).mpr hcost'
  have hdensR : δ.toReal ≤ (k : ℝ)/(n : ℝ) := by
    have hfin := ENNReal.div_ne_top (ENNReal.natCast_ne_top k) hnne
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using
      (ENNReal.toReal_le_toReal hδfin hfin).mpr hdens
  have htR : t.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal htfin ENNReal.one_ne_top).mpr ht
  have hc := (div_le_iff₀ hkR).mp hcostR
  have hd := (le_div_iff₀ hnR).mp hdensR
  have hp := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr htR)
  have hm : δ*(1-t) ≤ 1 := calc
    _ ≤ (1 : ℝ≥0∞)*1 := mul_le_mul' hδ tsub_le_self
    _ = _ := one_mul _
  have hright : (1-δ*(1-t)).toReal = 1-δ.toReal*(1-t.toReal) := by
    simp only [ENNReal.toReal_sub_of_le hm ENNReal.one_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le ht ENNReal.one_ne_top, ENNReal.toReal_one]
  simp only [SequentialTable.prefixRatio, if_neg (Nat.ne_of_gt hn),
    unit_same ha, ENNReal.ofReal_one, mul_one]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hnne)
    (ENNReal.sub_ne_top ENNReal.one_ne_top)).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hright, hlen, Nat.cast_add, Nat.cast_sub hkn]
  apply (div_le_iff₀ hnR).mpr
  nlinarith only [hc, hp]

private theorem gain_is_strict {δ R : ℝ≥0∞} (hδ : 0 < δ) (hR : R < 1) :
    1 - δ*(1-R) < 1 := by
  have hsub : 1-R ≠ 0 := fun h => (not_le_of_gt hR) (tsub_eq_zero_iff_le.mp h)
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ne_of_gt (ENNReal.mul_pos (ne_of_gt hδ) hsub))

private theorem selector_rate_le_one {a s : ℕ} (S : Selector (Fin a) (Fin s))
    (x : ℕ → Fin a) : selectorRate S x ≤ 1 := by
  unfold selectorRate
  calc
    _ ≤ liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop := by
      refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hnne : (n : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show n ≠ 0 by omega)
      rw [selectorPrefixRate, if_neg (show n ≠ 0 by omega),
        ENNReal.div_le_iff hnne (ENNReal.natCast_ne_top n), one_mul]
      have h := S.select_length_le S.start (prefixList x n)
      rw [prefix_length] at h
      exact_mod_cast h
    _ = _ := liminf_const _

/-- Section 4 gain bound with an eventual density lower bound.
Lift the favorable compressor cutoffs before comparing rates. -/
private theorem selection_gain_eventual {a q s r : ℕ} (ha : 2 ≤ a)
    (C : SequentialTable a a 1 q) (S : Selector (Fin a) (Fin s))
    (D : SequentialTable a a 2 r)
    (hLength : ∀ u : List (Fin a), D.totalLength u =
      (C.output (S.select S.start u) 0).length +
        (u.length - (S.select S.start u).length))
    (x y : ℕ → Fin a) (hI : S.InfiniteOutput x) (hy : S.Produces x y)
    (hR : C.streamRate ha ha y < 1)
    (δ : ℝ≥0∞) (hδ : 0 < δ) (hδle : δ ≤ 1)
    (hDens : ∀ᶠ n : ℕ in atTop, δ ≤ selectorPrefixRate S x n) :
    D.streamRate ha ha x ≤ 1-δ*(1-C.streamRate ha ha y) ∧
      D.streamRate ha ha x < 1 := by
  let R := C.streamRate ha ha y
  have hbound (t : ℝ≥0∞) (htR : R < t) (ht : t < 1) :
      D.streamRate ha ha x ≤ 1-δ*(1-t) := by
    unfold SequentialTable.streamRate
    apply liminf_le_of_frequently_le'
    apply frequently_atTop.mpr
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.mp hDens
    have htlim : liminf (C.prefixRatio ha ha y) atTop < t := htR
    have hf := frequently_lt_of_liminf_lt (by isBoundedDefault) htlim
    obtain ⟨k, hk, hkg⟩ := frequently_atTop.mp hf (max (max N M) 1)
    obtain ⟨n, hn⟩ := hI.exists_exact_length k
    have hkn := S.select_length_le S.start (prefixList x n)
    rw [prefix_length, hn] at hkn
    have hkpos : 0 < k :=
      lt_of_lt_of_le Nat.zero_lt_one ((le_max_right (max N M) 1).trans hk)
    have hnpos := hkpos.trans_le hkn
    have hNM : max N M ≤ n := (le_max_left (max N M) 1).trans (hk.trans hkn)
    have hδn := hM n ((le_max_right N M).trans hNM)
    rw [selectorPrefixRate, if_neg (Nat.ne_of_gt hnpos), hn] at hδn
    have hs := hy n
    rw [hn] at hs
    have hlen : D.totalLength (prefixList x n) =
        C.totalLength (prefixList y k) + (n-k) := by
      calc
        _ = (C.output (S.select S.start (prefixList x n)) 0).length +
            (n - (S.select S.start (prefixList x n)).length) := by
          simpa only [prefix_length] using hLength (prefixList x n)
        _ = (C.output (prefixList y k) 0).length + (n-k) := by rw [hn, hs]
        _ = _ := by rw [single_length]
    exact ⟨n, (le_max_left N M).trans hNM,
      gain_at_prefix ha C D x y n k hnpos hkpos hkn hlen hδle ht.le hδn hkg.le⟩
  have hδfin := ne_top_of_le_ne_top ENNReal.one_ne_top hδle
  have hcont : Continuous (fun t : ℝ≥0∞ => 1-δ*(1-t)) :=
    (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
      ((ENNReal.continuous_const_mul hδfin).comp
        (ENNReal.continuous_sub_left ENNReal.one_ne_top))
  have hRlt : R < 1 := hR
  letI : NeBot (𝓝[>] R) := nhdsGT_neBot_of_exists_gt ⟨1,hRlt⟩
  have hlim : Tendsto (fun t : ℝ≥0∞ => 1-δ*(1-t))
      (𝓝[>] R) (𝓝 (1-δ*(1-R))) :=
    (hcont.tendsto R).mono_left nhdsWithin_le_nhds
  have hle : D.streamRate ha ha x ≤ 1-δ*(1-R) := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hRlt] with t ht
    exact hbound t ht.1 ht.2
  exact ⟨hle, hle.trans_lt (gain_is_strict hδ hRlt)⟩

/-- Section 4: the causal product compressor, its complete finite
record contract, and both quantitative gain estimates. -/
theorem selectionCompressionStatement_holds : selectionCompressionStatement := by
  intro a q s ha C S hC
  obtain ⟨hD, hrec⟩ := selected_machine_records C S hC
  let D := selectedMachine C S
  refine ⟨q*s, D, (pairIndex q s).symm, hD, hrec, ?_⟩
  intro x y hI hy hR
  have hLength (u : List (Fin a)) := (hrec u).2.2.2
  have hg (δ : ℝ≥0∞) (hδ : 0 < δ) (hδle : δ ≤ 1)
      (hev : ∀ᶠ n : ℕ in atTop, δ ≤ selectorPrefixRate S x n) :=
    selection_gain_eventual ha C S D hLength x y hI hy hR δ hδ hδle hev
  refine ⟨hg, ?_⟩
  intro hσ
  let σ := selectorRate S x
  let R := C.streamRate ha ha y
  have hσpos : 0 < σ := hσ
  have hσle : σ ≤ 1 := selector_rate_le_one S x
  letI : NeBot (𝓝[<] σ) := nhdsLT_neBot_of_exists_lt ⟨0,hσpos⟩
  have hcont : Continuous (fun δ : ℝ≥0∞ => 1-δ*(1-R)) :=
    (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
      (ENNReal.continuous_mul_const (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hlim : Tendsto (fun δ : ℝ≥0∞ => 1-δ*(1-R))
      (𝓝[<] σ) (𝓝 (1-σ*(1-R))) :=
    (hcont.tendsto σ).mono_left nhdsWithin_le_nhds
  have hle : D.streamRate ha ha x ≤ 1-σ*(1-R) := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hσpos] with δ hδ
    have hlt : δ < liminf (selectorPrefixRate S x) atTop := hδ.2
    have hev : ∀ᶠ n : ℕ in atTop, δ ≤ selectorPrefixRate S x n :=
      (eventually_lt_of_lt_liminf hlt).mono (fun _ hn => hn.le)
    exact (hg δ hδ.1 (hδ.2.le.trans hσle) hev).1
  exact ⟨hle, hle.trans_lt (gain_is_strict hσpos hR)⟩

private theorem proper_density_bound {a q : ℕ} (S : Selector (Fin a) (Fin q))
    (x : ℕ → Fin a) (hp : ProperOutput S x) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, δ ≤ selectorPrefixRate S x n := by
  obtain ⟨c,hc,N,hN⟩ := hp
  have hcne : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc
  have hcone : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ c by omega)
  refine ⟨1/(c : ℝ≥0∞),
    ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top c), ?_, ?_⟩
  · rw [ENNReal.div_le_iff hcne (ENNReal.natCast_ne_top c), one_mul]
    exact hcone
  · filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hn hnpos
    have hnne : (n : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    rw [selectorPrefixRate, if_neg (show n ≠ 0 by omega)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl hnne)
      (Or.inl (ENNReal.natCast_ne_top n))).mpr
    calc
      _ = (n : ℝ≥0∞)/(c : ℝ≥0∞) := by
        simp [div_eq_mul_inv, mul_comm]
      _ ≤ ((S.select S.start (prefixList x n)).length : ℝ≥0∞) := by
        apply (ENNReal.div_le_iff hcne (ENNReal.natCast_ne_top c)).mpr
        have h : n ≤ (S.select S.start (prefixList x n)).length*c := by
          rw [Nat.mul_comm]
          exact hN n hn
        exact_mod_cast h

/-- Section 4: the compression consequence follows from the product
compiler, Lemma 3, and the strict-gain characterization in D5. -/
theorem selectedCompressibilityFromCompilersStatement_holds :
    selectedCompressibilityFromCompilersStatement := by
  intro hcomp hratio hinf a q ha S x y hI hy hp hcy
  obtain ⟨s,C,hC,hgain⟩ := hcy
  obtain ⟨_,D,_,hD,_,hr⟩ := hcomp a s q ha C S hC
  obtain ⟨δ,hδ,hδle,hev⟩ := proper_density_bound S x hp
  have hlt := ((hr x y hI hy hgain).1 δ hδ hδle hev).2
  apply (hinf a a ha ha x).1.mpr
  rw [← hratio a a ha ha x]
  exact (ilRatio_le_table ha ha Nat.two_pos x D hD).trans_lt hlt

/-- Section 4: selected compressibility, with the outstanding
tagged-frame compiler and the parallel D5 contract explicit. -/
theorem selectedCompressibilityStatement_of_lemmas
    (hcompiler : twoOutputCompilerStatement)
    (hinf : compressibilityInfimumStatement) :
    selectedCompressibilityStatement :=
  selectedCompressibilityFromCompilersStatement_holds
    selectionCompressionStatement_holds
    (twoOutputRatioStatement_of_lemmas hcompiler) hinf

/-- Section 4: the compression derivation of Agafonov's theorem.
Positive density is independent of the desired preservation result. -/
theorem agafonovViaCompressionStatement_holds :
    agafonovViaCompressionStatement := by
  intro hn hc hs a ha q S x y hx hI hy
  by_contra hny
  obtain ⟨r,C,hC,hlt⟩ :=
    hs a q ha S x y hI hy (S.normal_infinite_proper hx hI) (hc a a ha ha y hny)
  exact (not_lt_of_ge (hn a a ha ha x hx r C hC)) hlt

private def selectAllFin (a : ℕ) : Selector (Fin a) (Fin 1) where
  start := 0
  step := fun _ _ => 0
  keep := fun _ => true

private theorem selectAllFin_select (a : ℕ) (p : Fin 1) (u : List (Fin a)) :
    (selectAllFin a).select p u = u := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      change x :: (selectAllFin a).select 0 u = x :: u
      rw [ih]

private theorem selectAllFin_no_cycle (a : ℕ) :
    NoNonselectingCycle (selectAllFin a) := by
  rintro ⟨_,u,hne,_,hskip⟩
  have h := hskip 0 (List.length_pos_iff.mpr hne)
  change true = false at h
  cases h

/-- Section 4: the full and restricted selector characterizations.
The reverse direction uses the one-state select-all machine. -/
theorem selectorNormalCharacterizationStatement_holds :
    selectorNormalCharacterizationStatement := by
  intro a ha x
  have hI : (selectAllFin a).InfiniteOutput x := by
    intro k
    exact ⟨k, by rw [selectAllFin_select, prefix_length]⟩
  have hy : (selectAllFin a).Produces x x := by
    intro n
    rw [selectAllFin_select, prefix_length]
  constructor
  · constructor
    · intro hx q S y hi he
      exact agafonov a ha q S x y hx hi he
    · intro h
      exact h 1 (selectAllFin a) x hI hy
  · constructor
    · intro hx q S y _hcycle hi he
      exact agafonov a ha q S x y hx hi he
    · intro h
      exact h 1 (selectAllFin a) x (selectAllFin_no_cycle a) hI hy

end
end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.restrictedSelectorDensityStatement_holds
#print axioms Agafonov.Becher.A2.twoOutputEmbeddingStatement_holds
#print axioms Agafonov.Becher.A2.twoOutputRatioStatement_of_lemmas
#print axioms Agafonov.Becher.A2.selectionCompressionStatement_holds
#print axioms Agafonov.Becher.A2.selectedCompressibilityFromCompilersStatement_holds
#print axioms Agafonov.Becher.A2.selectedCompressibilityStatement_of_lemmas
#print axioms Agafonov.Becher.A2.agafonovViaCompressionStatement_holds
#print axioms Agafonov.Becher.A2.selectorNormalCharacterizationStatement_holds
