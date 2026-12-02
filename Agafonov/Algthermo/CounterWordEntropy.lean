import Agafonov.Algthermo.CounterBlockKernel
import Agafonov.Algthermo.FiniteKernelEntropy
import Mathlib.Algebra.BigOperators.Fin

/-!
# Entropy of bounded-counter blocks

The conditional probability tree has only the clipped initial
configuration as its external parameter. Its mass on each observed
block is the product of the original wagers in that block.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

/-- The actual pre-read wager on a finite word. -/
def counterReadWager {m : ℕ} (G : CounterGambler m)
    (w : Word) (r : ℕ) : Wager :=
  G.bet (counterReadState G w r).1 (signs (counterReadState G w r).2)

/-- Defined mass is the product of the actual pre-read wagers. -/
theorem counterMass_product {m : ℕ} (G : CounterGambler m)
    (x : Tape) (n : ℕ)
    (hd : G.toCounterMachine.control.Defined G.timing (prefixList x n)) :
    G.wordMass (prefixList x n) =
      ∏ r : Fin n, ((counterReadWager G (prefixList x n) r.val).weight (x r.val) : ℝ) := by
  let w := prefixList x n
  let f : ℕ → ℝ := fun r => ((counterReadWager G w r).weight (x r) : ℝ)
  change G.wordMass w = ∏ r : Fin n, f r.val
  unfold CounterGambler.wordMass mass
  rw [if_pos hd]
  calc
    _ = ∏ r : Fin w.length, f r.val := by
      apply Finset.prod_congr rfl
      intro r _
      have hs := (counterRead_data G w hd r.val r.isLt.le).1
      have ha : w.get r = x r.val := by simp [w,prefixList]
      calc
        _ = ((some (counterReadState G w r.val)).map
            (fun z => ((G.bet z.1 (signs z.2)).weight (w.get r) : ℝ))).getD 0 :=
          congrArg (fun o : Option (Fin G.states × (Fin m → ℕ)) =>
            (o.map (fun z => ((G.bet z.1 (signs z.2)).weight (w.get r) : ℝ))).getD 0) hs
        _ = f r.val := congrArg (fun b : Bit => ((counterReadWager G w r.val).weight b : ℝ)) ha
    _ = _ := congrArg (fun d : ℕ => ∏ r : Fin d, f r.val) (prefix_length x n)

/-- Restricting a defined word to an earlier cutoff does not
decrease its probability. -/
theorem counterMass_prefix_mono {m : ℕ} (G : CounterGambler m)
    (x : Tape) (a n : ℕ) (han : a ≤ n)
    (hd : G.toCounterMachine.control.Defined G.timing (prefixList x n)) :
    G.wordMass (prefixList x n) ≤ G.wordMass (prefixList x a) := by
  let M := G.toCounterMachine.control
  have hstate (r : ℕ) (hr : r ≤ a) :
      counterReadState G (prefixList x a) r =
        counterReadState G (prefixList x n) r := by
    unfold counterReadState
    rw [Control.snapshot_window_eq M G.timing x a n r hr (hr.trans han)]
  have ha : M.Defined G.timing (prefixList x a) := by
    intro r hr
    have hra : r ≤ a := by simpa only [prefix_length] using hr
    rw [Control.snapshot_window_eq M G.timing x a n r hra (hra.trans han)]
    exact hd r (by rw [prefix_length]; exact hra.trans han)
  let f : ℕ → ℝ := fun r =>
    ((counterReadWager G (prefixList x n) r).weight (x r) : ℝ)
  have hprod : G.wordMass (prefixList x a) = ∏ r : Fin a, f r.val := by
    rw [counterMass_product G x a ha]
    apply Finset.prod_congr rfl
    intro r _
    change ((counterReadWager G (prefixList x a) r.val).weight (x r.val) : ℝ) =
      ((counterReadWager G (prefixList x n) r.val).weight (x r.val) : ℝ)
    unfold counterReadWager
    rw [hstate r.val r.isLt.le]
  rw [counterMass_product G x n hd,hprod]
  change (∏ r : Fin n, f r.val) ≤ ∏ r : Fin a, f r.val
  rw [Fin.prod_univ_eq_prod_range f n, Fin.prod_univ_eq_prod_range f a]
  apply Finset.prod_le_prod_of_subset_of_le_one (Finset.range_mono han)
  · intro r _
    change (0 : ℝ) ≤ ((counterReadWager G (prefixList x n) r).weight (x r) : ℝ)
    exact_mod_cast (counterReadWager G (prefixList x n) r).nonneg (x r)
  · intro r _ _
    change ((counterReadWager G (prefixList x n) r).weight (x r) : ℝ) ≤ 1
    exact_mod_cast wager_weight_le_one (counterReadWager G (prefixList x n) r) (x r)

private theorem counterBlockLaw_prob (x : Tape) (k N : ℕ) (hN : 1 ≤ N)
    (a : Fin (Fintype.card (Fin k → Bit))) :
    kernelSampleLaw (Finset.range N)
      (fun i => (blockWordEquiv 2 k).symm (fun j : Fin k => x (i*k+j.val))) a =
      (empiricalBlockLaw x k (N-1)).prob a := by
  classical
  let e := blockWordEquiv 2 k
  let obs : ℕ → Fin (Fintype.card (Fin k → Bit)) :=
    fun i => e.symm (fun j : Fin k => x (i*k+j.val))
  have hinj : Function.Injective (fun u : Fin k → Bit => List.ofFn u) := by
    intro u v h
    exact List.ofFn_inj.mp h
  have hcount :
      stepBlockCount x (List.ofFn (e a)) k 0 N =
        ((Finset.range N).filter (fun i => obs i = a)).card := by
    unfold stepBlockCount
    calc
      _ = ∑ i ∈ Finset.range N, if obs i = a then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have he : prefixList (fun j => x (i*k+j)) k = List.ofFn (e a) ↔
            obs i = a := by
          change List.ofFn (fun j : Fin k => x (i*k+j.val)) = List.ofFn (e a) ↔
            e.symm (fun j : Fin k => x (i*k+j.val)) = a
          constructor
          · intro h
            rw [hinj h,Equiv.symm_apply_apply]
          · intro h
            exact congrArg List.ofFn ((e.apply_symm_apply _).symm.trans (congrArg e h))
        simp only [blockIndicator,Nat.zero_add,List.length_ofFn]
        by_cases h : obs i = a
        · simp [he.mpr h,h]
        · have hn : prefixList (fun j => x (i*k+j)) k ≠ List.ofFn (e a) :=
            fun h' => h (he.mp h')
          simp [hn,h]
      _ = _ := Finset.sum_boole _ _
  change kernelSampleLaw (Finset.range N) obs a =
    (empiricalBlockLaw x k (N-1)).prob a
  unfold kernelSampleLaw
  dsimp only [empiricalBlockLaw]
  rw [Finset.card_range]
  have hindex : N-1+1 = N := Nat.sub_add_cancel hN
  refine congrArg₂ (fun u v : ℝ => u / v) ?_ ?_
  · rw [hindex,hcount]
    congr
  · exact_mod_cast hindex.symm

/-- The exact coefficient-one entropy inequality for complete
blocks of a finite tape window. -/
theorem counterWindow_entropy {m : ℕ} (G : CounterGambler m)
    (c : ℕ) (hc : G.toCounterMachine.control.Bounded c)
    (x : Tape) (k N : ℕ) (hN : 1 ≤ N)
    (hmass : 0 < G.wordMass (prefixList x (N*k))) :
    (empiricalBlockLaw x k (N-1)).entropyBits ≤
      logBits (1/G.wordMass (prefixList x (N*k))) / N + logBits G.states +
        m * logBits (G.bound * (c+1) * (k+1) + 2) := by
  classical
  let w := prefixList x (N*k)
  let D := G.bound*((c+1)*(k+1))
  let C := Fin G.states × (Fin m → Fin (D+2))
  let e := blockWordEquiv 2 k
  let obs : ℕ → Fin (Fintype.card (Fin k → Bit)) :=
    fun i => e.symm (fun j : Fin k => x (i*k+j.val))
  let state : ℕ → C := fun i =>
    let z := counterReadState G w (i*k)
    (z.1,finiteCounterClip D z.2)
  let K : C → Fin (Fintype.card (Fin k → Bit)) → ℝ :=
    fun z a => causalWagerMass (counterBlockWager G z) [] (List.ofFn (e a))
  have hd := counterMass_defined G w hmass
  have hnonneg (z : C) (a : Fin (Fintype.card (Fin k → Bit))) : 0 ≤ K z a :=
    causalWagerMass_nonneg _ _ _
  have hsum (z : C) : ∑ a, K z a ≤ 1 := by
    apply le_of_eq
    exact (e.sum_comp (fun v : Fin k → Bit =>
      causalWagerMass (counterBlockWager G z) [] (List.ofFn v))).trans
        (causalWagerMass_sum (counterBlockWager G z) [] k)
  let f : ℕ → ℝ := fun r => ((counterReadWager G w r).weight (x r) : ℝ)
  have hblock (i : ℕ) (hi : i < N) :
      K (state i) (obs i) = ∏ j : Fin k, f (i*k+j.val) := by
    have hbound : i*k+k ≤ N*k := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)
    change causalWagerMass (counterBlockWager G (state i)) []
      (List.ofFn (e (e.symm (fun j : Fin k => x (i*k+j.val))))) = _
    rw [Equiv.apply_symm_apply]
    change causalWagerMass (counterBlockWager G (state i)) []
      (prefixList (fun j => x (i*k+j)) k) = _
    rw [causalWagerMass_prefix]
    apply Finset.prod_congr rfl
    intro j _
    have h := counterBlockWager_agrees G c hc x (N*k) (i*k) k j.val
      hbound j.isLt.le hd
    exact congrArg (fun W : Wager => (W.weight (x (i*k+j.val)) : ℝ)) h
  have hprod : G.wordMass w = ∏ i ∈ Finset.range N, K (state i) (obs i) := by
    rw [counterMass_product G x (N*k) hd]
    change (∏ r : Fin (N*k), f r.val) = _
    calc
      _ = ∏ p : Fin N × Fin k, f (finProdFinEquiv p).val :=
        (finProdFinEquiv.prod_comp (fun r : Fin (N*k) => f r.val)).symm
      _ = ∏ i : Fin N, K (state i.val) (obs i.val) := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro i _
        rw [hblock i.val i.isLt]
        apply Finset.prod_congr rfl
        intro j _
        apply congrArg f
        change j.val+k*i.val = i.val*k+j.val
        ring
      _ = _ := Fin.prod_univ_eq_prod_range (fun i => K (state i) (obs i)) N
  have hpos : ∀ i ∈ Finset.range N, 0 < K (state i) (obs i) := by
    intro i hi
    apply lt_of_le_of_ne (hnonneg _ _)
    intro he
    have hz : (∏ j ∈ Finset.range N, K (state j) (obs j)) = 0 :=
      Finset.prod_eq_zero (f := fun j => K (state j) (obs j)) hi he.symm
    have hm : G.wordMass w = 0 := hprod.trans hz
    exact hmass.ne' hm
  have hS : (Finset.range N).Nonempty :=
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have h := sampleKernel_entropy_bound (Finset.range N) hS obs state K hnonneg hsum hpos
  have hlaw (a : Fin (Fintype.card (Fin k → Bit))) :
      kernelSampleLaw (Finset.range N) obs a = (empiricalBlockLaw x k (N-1)).prob a :=
    counterBlockLaw_prob x k N hN a
  simp_rw [hlaw] at h
  rw [Finset.card_range,← Real.log_prod (fun i hi => (hpos i hi).ne'),← hprod] at h
  have hcost : -(Real.log (G.wordMass w))/(N : ℝ)/Real.log 2 =
      logBits (1/G.wordMass w)/(N : ℝ) := by
    unfold logBits
    rw [Real.log_div one_ne_zero hmass.ne',Real.log_one,zero_sub]
    ring
  rw [hcost] at h
  have hq : (0 : ℝ) < G.states := Nat.cast_pos.mpr (by
    have h := G.start.isLt
    omega)
  have hD : (0 : ℝ) < (D : ℝ)+2 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg D) (by norm_num)
  have hcard : logBits (Fintype.card C : ℝ) = logBits G.states +
      m * logBits (G.bound*(c+1)*(k+1)+2) := by
    change logBits (Fintype.card (Fin G.states × (Fin m → Fin (D+2))) : ℝ) = _
    rw [finiteCounterConfigurations_card]
    push_cast
    unfold logBits
    rw [Real.log_mul hq.ne' (pow_ne_zero _ hD.ne'),Real.log_pow]
    have he : (D : ℝ)+2 = (G.bound : ℝ)*((c : ℝ)+1)*((k : ℝ)+1)+2 := by
      dsimp only [D]
      push_cast
      ring
    rw [he]
    ring
  rw [hcard] at h
  change (empiricalBlockLaw x k (N-1)).entropyBits ≤ _
  exact h.trans_eq (add_assoc _ _ _).symm

/-- The finite-word clause of the bounded-counter comparison. -/
theorem counterFiniteWord_entropy (m : ℕ) (G : CounterGambler m)
    (c : ℕ) (hc : G.toCounterMachine.control.Bounded c)
    (k N : ℕ) (_hk : 1 ≤ k) (hN : 1 ≤ N) (w : Word)
    (hw : w.length = N*k) (hmass : 0 < G.wordMass w) :
    alignedEntropy w k N ≤ logBits (1/G.wordMass w) / N + logBits G.states +
      m * logBits (G.bound * (c+1) * (k+1) + 2) := by
  let x : Tape := fun i => (w[i]?).getD 0
  have he : prefixList x (N*k) = w := by
    apply List.ext_getElem
    · rw [prefix_length,hw]
    · intro i hi hj
      simp [prefixList,x]; rw [getElem?_pos w i hj]
      rfl
  have hp : 0 < G.wordMass (prefixList x (N*k)) := by
    rw [he]
    exact hmass
  have h := counterWindow_entropy G c hc x k N hN hp
  rw [he] at h
  exact h

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.counterMass_product
#print axioms Agafonov.Algthermo.Storage.counterMass_prefix_mono
#print axioms Agafonov.Algthermo.Storage.counterWindow_entropy
#print axioms Agafonov.Algthermo.Storage.counterFiniteWord_entropy
