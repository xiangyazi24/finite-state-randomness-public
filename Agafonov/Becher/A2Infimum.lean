import Agafonov.Becher.A2Unary
import Agafonov.Becher.A2Rates
import Agafonov.Becher.A2Theorems
import Agafonov.Becher.A2PrefixCodes
import Agafonov.Becher.A2Grouping
import Mathlib.Data.List.Induction
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds and infima of finite information-lossless rates

Becher and Heiber, Normal numbers and finite automata,
Theoret. Comput. Sci. 477 (2013), Section 2.2, Definition 5
and the compression characterization.

A finite block encoder stores the entire incomplete block in its
state. Its record determines the list of completed blocks and the
incomplete block. Uniform prefix codes approximate the unit rate;
a distinguished constant block can be assigned one output symbol.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- Number of states needed to retain a proper prefix of a block. -/
abbrev BufferSize (a r : ℕ) := Fintype.card (ShortWords a r)

private def bufferEquiv (a r : ℕ) : ShortWords a r ≃ Fin (BufferSize a r) :=
  Fintype.equivFin _

private def bufferEncode {a r : ℕ} (w : List (Fin a)) (hw : w.length < r) :
    Fin (BufferSize a r) :=
  bufferEquiv a r (encodeShortOutput ⟨w, hw⟩)

private def bufferDecode (a r : ℕ) (p : Fin (BufferSize a r)) :
    List (Fin a) :=
  decodeShortOutput ((bufferEquiv a r).symm p)

private theorem bufferDecode_encode {a r : ℕ} (w : List (Fin a))
    (hw : w.length < r) :
    bufferDecode a r (bufferEncode w hw) = w := by
  unfold bufferDecode bufferEncode
  rw [Equiv.symm_apply_apply, decodeShortOutput_encodeShortOutput]

private theorem bufferDecode_lt (a r : ℕ) (p : Fin (BufferSize a r)) :
    (bufferDecode a r p).length < r := by
  unfold bufferDecode decodeShortOutput
  rw [List.length_ofFn]
  exact ((bufferEquiv a r).symm p).1.isLt

private def fullBlock {a r : ℕ} (w : List (Fin a)) (hw : w.length = r) :
    Fin r → Fin a :=
  fun i => w[i.val]'(by rw [hw]; exact i.isLt)

private theorem fullBlock_word {a r : ℕ} (w : List (Fin a))
    (hw : w.length = r) : List.ofFn (fullBlock w hw) = w := by
  subst r
  exact List.ofFn_getElem

private theorem extendBuffer_length {a r : ℕ} (p : Fin (BufferSize a r))
    (x : Fin a) (h : ¬ (bufferDecode a r p ++ [x]).length < r) :
    (bufferDecode a r p ++ [x]).length = r := by
  have hp := bufferDecode_lt a r p
  simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
  omega

/-- The state records the residual word of length strictly less than r. -/
def blockTable {a b r : ℕ} (hr : 0 < r)
    (code : (Fin r → Fin a) → List (Fin b)) :
    SequentialTable a b 1 (BufferSize a r) where
  start := bufferEncode [] hr
  step := fun p x =>
    let w := bufferDecode a r p ++ [x]
    if hw : w.length < r then
      (bufferEncode w hw, fun _ => [])
    else
      (bufferEncode [] hr, fun _ => code (fullBlock w (extendBuffer_length p x hw)))

private theorem blockTable_keep {a b r : ℕ} (hr : 0 < r)
    (code : (Fin r → Fin a) → List (Fin b))
    (p : Fin (BufferSize a r)) (x : Fin a)
    (hw : (bufferDecode a r p ++ [x]).length < r) :
    (blockTable hr code).step p x =
      (bufferEncode (bufferDecode a r p ++ [x]) hw, fun _ => []) := by
  simp only [blockTable, dif_pos hw]

private theorem blockTable_emit {a b r : ℕ} (hr : 0 < r)
    (code : (Fin r → Fin a) → List (Fin b))
    (p : Fin (BufferSize a r)) (x : Fin a)
    (hw : (bufferDecode a r p ++ [x]).length = r) :
    (blockTable hr code).step p x =
      (bufferEncode [] hr,
        fun _ => code (fullBlock (bufferDecode a r p ++ [x]) hw)) := by
  have hn : ¬ (bufferDecode a r p ++ [x]).length < r := by omega
  simp only [blockTable, dif_neg hn]

private theorem record_snoc {a b d q : ℕ} (C : SequentialTable a b d q)
    (u : List (Fin a)) (x : Fin a) :
    C.record (u ++ [x]) =
      ((C.step (C.endState u) x).1,
        fun i => C.output u i ++ (C.step (C.endState u) x).2 i) := by
  unfold SequentialTable.endState SequentialTable.output SequentialTable.record
  rw [C.runFrom_append]
  simp only [SequentialTable.runFrom, List.append_nil]

/-- A finite record has a completed-block factorization, including the
residual at arbitrary cutoffs, not just multiples of the block size. -/
private theorem block_record {a b r : ℕ} (hr : 0 < r)
    (code : (Fin r → Fin a) → List (Fin b)) (u : List (Fin a)) :
    ∃ bs : List (Fin r → Fin a),
      u = bs.flatMap List.ofFn ++ bufferDecode a r ((blockTable hr code).endState u) ∧
      (blockTable hr code).output u 0 = bs.flatMap code := by
  let C := blockTable hr code
  change ∃ bs : List (Fin r → Fin a),
    u = bs.flatMap List.ofFn ++ bufferDecode a r (C.endState u) ∧
    C.output u 0 = bs.flatMap code
  refine List.reverseRecOn u ?_ ?_
  · refine ⟨[], ?_, rfl⟩
    change [] = [] ++ bufferDecode a r (bufferEncode [] hr)
    rw [bufferDecode_encode, List.append_nil]
  · intro u x ih
    obtain ⟨bs, hin, hout⟩ := ih
    let p := C.endState u
    let w := bufferDecode a r p ++ [x]
    have he := record_snoc C u x
    have hs : C.endState (u ++ [x]) = (C.step p x).1 := by
      have hstate := congrArg
        (fun z : Fin (BufferSize a r) × (Fin 1 → List (Fin b)) => z.1) he
      exact hstate
    have ho : C.output (u ++ [x]) 0 = C.output u 0 ++ (C.step p x).2 0 :=
      congrArg (fun v : Fin (BufferSize a r) × (Fin 1 → List (Fin b)) => v.2 0) he
    have hwrd : u ++ [x] = bs.flatMap List.ofFn ++ w := by
      calc
        _ = (bs.flatMap List.ofFn ++ bufferDecode a r p) ++ [x] :=
          congrArg (fun v : List (Fin a) => v ++ [x]) hin
        _ = _ := List.append_assoc _ _ _
    by_cases hw : w.length < r
    · have hstep : C.step p x = (bufferEncode w hw, fun _ => []) :=
        blockTable_keep hr code p x hw
      rw [hstep] at hs ho
      refine ⟨bs, ?_, ?_⟩
      · rw [hs]
        change u ++ [x] = bs.flatMap List.ofFn ++ bufferDecode a r (bufferEncode w hw)
        rw [bufferDecode_encode]
        exact hwrd
      · rw [ho, hout]
        exact List.append_nil _
    · have hlen : w.length = r := extendBuffer_length p x hw
      let v := fullBlock w hlen
      have hv : List.ofFn v = w := fullBlock_word w hlen
      have hstep : C.step p x = (bufferEncode [] hr, fun _ => code v) :=
        blockTable_emit hr code p x hlen
      rw [hstep] at hs ho
      refine ⟨bs ++ [v], ?_, ?_⟩
      · rw [hs]
        change u ++ [x] =
          (bs ++ [v]).flatMap List.ofFn ++ bufferDecode a r (bufferEncode [] hr)
        rw [bufferDecode_encode, List.append_nil, List.flatMap_append,
          List.flatMap_singleton, hv]
        exact hwrd
      · rw [ho, hout, List.flatMap_append, List.flatMap_singleton]

/-- Prefix decoding recovers the completed blocks; the finite state
then recovers every remaining input letter. -/
theorem blockTable_lossless {a b r : ℕ} (hr : 0 < r)
    (code : (Fin r → Fin a) → List (Fin b))
    (hfree : PrefixFree code) (hne : ∀ u, code u ≠ []) :
    (blockTable hr code).FiniteLossless := by
  let C := blockTable hr code
  intro u v he
  have hs : C.endState u = C.endState v := congrArg Prod.fst he
  have ho : C.output u 0 = C.output v 0 :=
    congrArg (fun z : Fin (BufferSize a r) × (Fin 1 → List (Fin b)) => z.2 0) he
  obtain ⟨us, hu, huout⟩ := block_record hr code u
  obtain ⟨vs, hv, hvout⟩ := block_record hr code v
  have hc : us.flatMap code = vs.flatMap code := huout.symm.trans (ho.trans hvout)
  have hpre : us.IsPrefix vs := flatMap_cancel b code hfree hne us vs
    (by rw [hc])
  have hpre' : vs.IsPrefix us := flatMap_cancel b code hfree hne vs us
    (by rw [hc])
  have huv : us = vs := hpre.eq_of_length_le hpre'.length_le
  change u = us.flatMap List.ofFn ++ bufferDecode a r (C.endState u) at hu
  change v = vs.flatMap List.ofFn ++ bufferDecode a r (C.endState v) at hv
  rw [hu, hv, huv, hs]

private theorem flatten_length {a r : ℕ} (bs : List (Fin r → Fin a)) :
    (bs.flatMap List.ofFn).length = bs.length * r := by
  induction bs with
  | nil => simp
  | cons v bs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_ofFn, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- At every finite input length the block table emits the codes of the
completed blocks and retains a suffix shorter than a block. -/
theorem blockTable_decomposition {a b r : ℕ} (hr : 0 < r)
    (code : (Fin r → Fin a) → List (Fin b)) (w : List (Fin a)) :
    ∃ (bs : List (Fin r → Fin a)) (v : List (Fin a)),
      v.length < r ∧ w = bs.flatMap List.ofFn ++ v ∧
      (blockTable hr code).output w 0 = bs.flatMap code ∧
      w.length = bs.length * r + v.length := by
  obtain ⟨bs, hin, hout⟩ := block_record hr code w
  let v := bufferDecode a r ((blockTable hr code).endState w)
  refine ⟨bs, v, bufferDecode_lt _ _ _, hin, hout, ?_⟩
  have he := congrArg List.length hin
  rwa [List.length_append, flatten_length] at he

#print axioms blockTable_lossless
#print axioms blockTable_decomposition

private theorem flatMap_length_bound {ι β : Type*}
    (code : ι → List β) (bs : List ι) (L : ℝ)
    (hL : ∀ v ∈ bs, ((code v).length : ℝ) ≤ L) :
    ((bs.flatMap code).length : ℝ) ≤ (bs.length : ℝ) * L := by
  induction bs with
  | nil => simp
  | cons v bs ih =>
    have hv := hL v (List.mem_cons_self ..)
    have hrest := ih (fun z hz => hL z (List.mem_cons_of_mem v hz))
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ L + (bs.length : ℝ) * L := add_le_add hv hrest
      _ = _ := by ring

/-- A pointwise bound on the coded blocks gives a bound on the whole
prefix ratio. Partial input blocks emit nothing. -/
private theorem blockTable_rate_bound {a b r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : 0 < r) (code : (Fin r → Fin a) → List (Fin b))
    (x : ℕ → Fin a) (s : ℝ) (hs : 0 ≤ s)
    (hcode : ∀ (n : ℕ) (bs : List (Fin r → Fin a)) (v : List (Fin a)),
      prefixList x n = bs.flatMap List.ofFn ++ v →
        ∀ u ∈ bs, ((code u).length : ℝ) ≤
          (r : ℝ) * informationUnit a b * s) :
    (blockTable hr code).streamRate ha hb x ≤ ENNReal.ofReal s := by
  let C := blockTable hr code
  let I := informationUnit a b
  have hI : 0 < I := informationUnit_pos ha hb
  have hpoint (n : ℕ) : C.prefixRatio ha hb x n ≤ ENNReal.ofReal s := by
    by_cases hn : n = 0
    · rw [hn, SequentialTable.prefixRatio_zero]
      exact zero_le
    · obtain ⟨bs, he, ho⟩ := block_record hr code (prefixList x n)
      have hlen := congrArg List.length he
      rw [prefix_length, List.length_append, flatten_length] at hlen
      have hnblocks : bs.length * r ≤ n := by omega
      have hnblocksR : (bs.length : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hnblocks
      have hcost := flatMap_length_bound code bs ((r : ℝ) * I * s)
        (hcode n bs _ he)
      have htlen : C.totalLength (prefixList x n) = (bs.flatMap code).length := by
        have hh : C.output (prefixList x n) 0 = bs.flatMap code := ho
        unfold SequentialTable.totalLength
        rw [Fin.sum_univ_one, hh]
      have htotal : (C.totalLength (prefixList x n) : ℝ) ≤ (n : ℝ) * I * s := by
        rw [htlen]
        calc
          _ ≤ (bs.length : ℝ) * ((r : ℝ) * I * s) := hcost
          _ = ((bs.length : ℝ) * (r : ℝ)) * (I * s) := by ring
          _ ≤ (n : ℝ) * (I * s) :=
            mul_le_mul_of_nonneg_right hnblocksR (mul_nonneg hI.le hs)
          _ = _ := by ring
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hdiv : (C.totalLength (prefixList x n) : ℝ) / ((n : ℝ) * I) ≤ s := by
        apply (div_le_iff₀ (mul_pos hnR hI)).mpr
        rw [mul_comm s]
        exact htotal
      rw [SequentialTable.prefixRatio, if_neg hn]
      have hh : ENNReal.ofReal ((C.totalLength (prefixList x n) : ℝ) /
          ((n : ℝ) * I)) ≤ ENNReal.ofReal s :=
        ENNReal.ofReal_le_ofReal hdiv
      rw [ENNReal.ofReal_div_of_pos (mul_pos hnR hI),
        ENNReal.ofReal_mul hnR.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast] at hh
      exact hh
  change liminf (C.prefixRatio ha hb x) atTop ≤ ENNReal.ofReal s
  calc
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal s) atTop :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall hpoint)
    _ = _ := Filter.liminf_const _

/-- The uniform block law gives the usual logarithmic code-length
bound with an additive overhead less than one output symbol. -/
private theorem exists_uniform_block_code (a b r : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : 0 < r) :
    ∃ code : (Fin r → Fin a) → List (Fin b), PrefixFree code ∧
      (∀ u, code u ≠ []) ∧
      ∀ u, ((code u).length : ℝ) < (r : ℝ) * informationUnit a b + 1 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hpow : 0 < (a : ℝ)^r := pow_pos haR r
  have hcard : (Fintype.card (Fin r → Fin a) : ℝ) = (a : ℝ)^r := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  let p : (Fin r → Fin a) → ℝ := fun _ => ((a : ℝ)^r)⁻¹
  have hsum : (∑ u, p u) ≤ 1 := by
    change (∑ _ : Fin r → Fin a, ((a : ℝ)^r)⁻¹) ≤ 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      mul_inv_cancel₀ (ne_of_gt hpow)]
  obtain ⟨code, hfree, hne, hlen⟩ :=
    exists_prefix_code_of_weights b hb (groupedCard_ge_two a r ha hr) p
      (fun _ => inv_pos.mpr hpow) hsum
  refine ⟨code, hfree, hne, ?_⟩
  intro u
  have hh := hlen u
  change ((code u).length : ℝ) < 1 - Real.logb (b : ℝ) (((a : ℝ)^r)⁻¹) at hh
  rw [Real.logb_inv, Real.logb_pow] at hh
  change ((code u).length : ℝ) < 1 - -((r : ℝ) * informationUnit a b) at hh
  linarith

/-- A constant block receives one symbol. Other blocks use a disjoint
initial symbol followed by their original prefix code. -/
private theorem exists_distinguished_block_code (a b r : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : 0 < r) (z : Fin a) :
    ∃ code : (Fin r → Fin a) → List (Fin b), PrefixFree code ∧
      (∀ u, code u ≠ []) ∧ (code (fun _ => z)).length = 1 := by
  classical
  obtain ⟨code, hfree, _, _⟩ := exists_uniform_block_code a b r ha hb hr
  let c : Fin b := ⟨0, by omega⟩
  let d : Fin b := ⟨1, by omega⟩
  have hcd : c ≠ d := by
    intro he
    have hh := congrArg Fin.val he
    change 0 = 1 at hh
    omega
  let v : Fin r → Fin a := fun _ => z
  let f : (Fin r → Fin a) → List (Fin b) :=
    fun u => if u = v then [c] else d :: code u
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u w huw hprefix
    change (if u = v then [c] else d :: code u).IsPrefix
      (if w = v then [c] else d :: code w) at hprefix
    by_cases hu : u = v
    · by_cases hw : w = v
      · exact huw (hu.trans hw.symm)
      · rw [if_pos hu, if_neg hw] at hprefix
        exact hcd (List.cons_prefix_cons.mp hprefix).1
    · by_cases hw : w = v
      · rw [if_neg hu, if_pos hw] at hprefix
        exact hcd (List.cons_prefix_cons.mp hprefix).1.symm
      · rw [if_neg hu, if_neg hw] at hprefix
        exact hfree u w huw (List.cons_prefix_cons.mp hprefix).2
  · intro u
    change (if u = v then [c] else d :: code u) ≠ []
    split <;> exact List.cons_ne_nil _ _
  · change (if v = v then [c] else d :: code v).length = 1
    rw [if_pos rfl]
    rfl

private theorem constant_block_of_factorization {a r : ℕ}
    (z : Fin a) (n : ℕ) (bs : List (Fin r → Fin a)) (v : List (Fin a))
    (he : prefixList (fun _ => z) n = bs.flatMap List.ofFn ++ v)
    (u : Fin r → Fin a) (hu : u ∈ bs) :
    u = fun _ => z := by
  funext i
  have hi : u i ∈ bs.flatMap List.ofFn :=
    List.mem_flatMap.mpr ⟨u, hu, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  have hh : u i ∈ prefixList (fun _ => z) n := by
    rw [he]
    exact List.mem_append.mpr (Or.inl hi)
  change u i ∈ List.ofFn (fun _ : Fin n => z) at hh
  obtain ⟨_, hh⟩ := List.mem_ofFn.mp hh
  exact hh.symm

private theorem exists_large_block (I δ : ℝ) (hI : 0 < I) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ 1 < (r : ℝ) * I * δ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (I * δ))
  have hpos : (0 : ℝ) < r := (div_pos zero_lt_one (mul_pos hI hδ)).trans hr
  refine ⟨r, by exact_mod_cast hpos, ?_⟩
  have hh := (div_lt_iff₀ (mul_pos hI hδ)).mp hr
  rw [mul_assoc]
  exact hh

private theorem le_of_real_approximations {R : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, c < s → R ≤ ENNReal.ofReal s) : R ≤ ENNReal.ofReal c := by
  have hfin : R ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h (c + 1) (by linarith))
  have hreal : R.toReal ≤ c := by
    by_contra hn
    let s := (R.toReal + c) / 2
    have hcs : c < s := by dsimp [s]; linarith
    have hsr : s < R.toReal := by dsimp [s]; linarith
    have hlt : ENNReal.ofReal s < R :=
      (ENNReal.ofReal_lt_iff_lt_toReal (hc.trans hcs.le) hfin).mpr hsr
    exact (not_lt_of_ge (h s hcs)) hlt
  calc
    R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hreal

private theorem ilRatio_le_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x : ℕ → Fin a) : ilRatio b 1 ha hb Nat.one_pos x ≤ 1 := by
  have hI := informationUnit_pos ha hb
  have happrox (s : ℝ) (hs : 1 < s) :
      ilRatio b 1 ha hb Nat.one_pos x ≤ ENNReal.ofReal s := by
    obtain ⟨r, hr, hsmall⟩ := exists_large_block (informationUnit a b) (s - 1)
      hI (by linarith)
    obtain ⟨code, hfree, hne, hlen⟩ := exists_uniform_block_code a b r ha hb hr
    have hrate := blockTable_rate_bound ha hb hr code x s (by linarith)
      (fun _ _ _ _ u _ => by
        have hh := hlen u
        have he : (r : ℝ) * informationUnit a b * (s - 1) =
            (r : ℝ) * informationUnit a b * s -
              (r : ℝ) * informationUnit a b := by ring
        rw [he] at hsmall
        linarith)
    exact (ilRatio_le_table ha hb Nat.one_pos x (blockTable hr code)
      (blockTable_lossless hr code hfree hne)).trans hrate
  have h := le_of_real_approximations (c := 1) (by norm_num) happrox
  rwa [ENNReal.ofReal_one] at h

private theorem ilRatio_constant {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (z : Fin a) : ilRatio b 1 ha hb Nat.one_pos (fun _ => z) = 0 := by
  have hI := informationUnit_pos ha hb
  have happrox (s : ℝ) (hs : 0 < s) :
      ilRatio b 1 ha hb Nat.one_pos (fun _ => z) ≤ ENNReal.ofReal s := by
    obtain ⟨r, hr, hsmall⟩ := exists_large_block (informationUnit a b) s hI hs
    obtain ⟨code, hfree, hne, hlen⟩ := exists_distinguished_block_code a b r ha hb hr z
    have hrate := blockTable_rate_bound ha hb hr code (fun _ => z) s hs.le
      (fun n bs v he u hu => by
        rw [constant_block_of_factorization z n bs v he u hu, hlen, Nat.cast_one]
        exact hsmall.le)
    exact (ilRatio_le_table ha hb Nat.one_pos (fun _ => z) (blockTable hr code)
      (blockTable_lossless hr code hfree hne)).trans hrate
  have h := le_of_real_approximations (c := 0) le_rfl happrox
  rw [ENNReal.ofReal_zero] at h
  exact le_antisymm h zero_le

/-- The finite-record class is nonempty, the infimum is at most one,
and a constant stream has infimum zero (U2). -/
theorem ilRateBoundsStatement_holds : ilRateBoundsStatement := by
  intro a b ha hb
  obtain ⟨code, hfree, hne, _⟩ := exists_uniform_block_code a b 1 ha hb Nat.one_pos
  refine ⟨⟨BufferSize a 1, blockTable Nat.one_pos code,
    blockTable_lossless Nat.one_pos code hfree hne⟩, ?_, ?_⟩
  · intro x
    exact ⟨zero_le, ilRatio_le_one ha hb x⟩
  · intro z
    exact ilRatio_constant ha hb z

/-- Definition 5: both characterizations follow from the strict
infimum lemma and the unit bound; no minimizing table is required. -/
theorem compressibilityInfimumStatement_holds : compressibilityInfimumStatement := by
  intro a b ha hb x
  exact ⟨compressible_iff_infimum_lt ha hb x,
    incompressible_iff_infimum_eq_of_le ha hb x (ilRatio_le_one ha hb x)⟩

/-- D8 reduces to the two strict approximation properties. In each
direction the target machine is permitted to depend on the source
machine, the stream and the strict rate threshold. -/
theorem plainRatioCompatibility_of_rate_approximation
    (hto : ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (q : ℕ)
      (C : SequentialTable a b 1 q), C.FiniteLossless →
      ∀ (x : ℕ → Fin a) (s : ℝ≥0∞), C.streamRate ha hb x < s →
        ∃ M : Transducer a 1, OneToOne M ∧ M.Accepts (input1 x) ∧
          M.ratio Nat.one_pos (input1 x) < s)
    (hfrom : ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
      (M : Transducer a 1), OneToOne M →
      ∀ (x : ℕ → Fin a), M.Accepts (input1 x) →
        ∀ s : ℝ≥0∞, M.ratio Nat.one_pos (input1 x) < s →
          ∃ (q : ℕ) (C : SequentialTable a b 1 q),
            C.FiniteLossless ∧ C.streamRate ha hb x < s) :
    plainRatioCompatibilityStatement := by
  intro a b ha hb x
  apply le_antisymm
  · unfold ilRatio
    refine le_iInf (fun q => le_iInf (fun C => le_iInf (fun hC => ?_)))
    apply le_of_not_gt
    intro hlt
    obtain ⟨M, hM, hacc, hrate⟩ := hto a b ha hb q C hC x (rho x) hlt
    exact (not_lt_of_ge (rho_le_ratio M hM x hacc)) hrate
  · unfold rho
    refine le_iInf (fun M => le_iInf (fun hM => le_iInf (fun hacc => ?_)))
    apply le_of_not_gt
    intro hlt
    obtain ⟨q, C, hC, hrate⟩ :=
      hfrom a b ha hb M hM x hacc (ilRatio b 1 ha hb Nat.one_pos x) hlt
    exact (not_lt_of_ge (ilRatio_le_table ha hb Nat.one_pos x C hC)) hrate

end
end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.ilRateBoundsStatement_holds
#print axioms Agafonov.Becher.A2.compressibilityInfimumStatement_holds
#print axioms Agafonov.Becher.A2.plainRatioCompatibility_of_rate_approximation
