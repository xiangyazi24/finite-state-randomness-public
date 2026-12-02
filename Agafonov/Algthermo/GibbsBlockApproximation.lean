import Agafonov.Algthermo.CyclicWordLaws
import Agafonov.Algthermo.EquilibriumApproximation
import Agafonov.Algthermo.NormalPressureEquilibria
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gibbs words and positive-temperature equilibrium existence

Finite Gibbs laws at increasing factorial lengths are made stationary
by cyclic phase averaging. Subadditivity bounds the finite boundary
loss in each fixed block energy, while entropy does not decrease.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical Fin.NatCast

noncomputable section

/-- The sum of sliding block energies controls the energy of the
original finite word, with only a bounded endpoint cost. -/
theorem slidingWordEnergy_bound {b : ℕ} (A : List (Fin b) → ℝ)
    (hA : IsWordEnergy A) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ w, |A w| ≤ C * (w.length : ℝ))
    (x : ℕ → Fin b) (L n : ℕ) (hnL : n ≤ L) :
    (n : ℝ) * A (prefixList x L) ≤
      (∑ t ∈ Finset.range L, A (prefixList (fun j => x (t+j)) n)) +
        3 * C * (n : ℝ) * (n : ℝ) := by
  let F : ℕ → ℝ := fun t => A (prefixList x (min t L))
  let W : ℕ → ℝ := fun t => A (prefixList (fun j => x (t+j)) n)
  let D := 2 * C * (n : ℝ)
  have hF (t : ℕ) (ht : L ≤ t) : F t = A (prefixList x L) := by
    simp only [F, min_eq_right ht]
  have hstep (t : ℕ) (ht : t + n ≤ L) : F (t+n) ≤ F t + W t := by
    simp only [F, W, min_eq_left ht, min_eq_left (show t ≤ L by omega)]
    rw [prefix_add x t n]
    exact hA.2.1 _ _
  have hW (t : ℕ) : -(C * (n : ℝ)) ≤ W t := by
    have h := (abs_le.mp (hC (prefixList (fun j => x (t+j)) n))).1
    rw [prefix_length] at h
    exact h
  have hlast (t : ℕ) (ht : t < n) :
      F (L-n+t+n) ≤ F (L-n+t) + W (L-n+t) + D := by
    let s := L-n+t
    have hs : s ≤ L := by dsimp [s]; omega
    have hsn : L ≤ s+n := by dsimp [s]; omega
    have hslen : L = s+(L-s) := by omega
    have hsize : L-s ≤ n := by dsimp [s]; omega
    have hcut : A (prefixList x L) ≤ F s + C * (n : ℝ) := by
      calc
        A (prefixList x L) =
            A (prefixList x s ++ prefixList (fun j => x (s+j)) (L-s)) := by
          exact congrArg A ((congrArg (prefixList x) hslen).trans
            (prefix_add x s (L-s)))
        _ ≤ A (prefixList x s) + A (prefixList (fun j => x (s+j)) (L-s)) :=
          hA.2.1 _ _
        _ ≤ F s + C * (n : ℝ) := by
          rw [show F s = A (prefixList x s) by simp only [F, min_eq_left hs]]
          apply add_le_add le_rfl
          have hu := (abs_le.mp (hC (prefixList (fun j => x (s+j)) (L-s)))).2
          rw [prefix_length] at hu
          exact hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) hC0)
    change F (s+n) ≤ F s + W s + D
    rw [hF _ hsn]
    calc
      _ ≤ F s + C * (n : ℝ) := hcut
      _ = F s + (-(C * (n : ℝ))) + D := by dsimp [D]; ring
      _ ≤ _ := add_le_add (add_le_add le_rfl (hW s)) le_rfl
  have hfirstSum :
      (∑ t ∈ Finset.range (L-n), F (t+n)) ≤
        ∑ t ∈ Finset.range (L-n), (F t+W t) := by
    exact Finset.sum_le_sum (fun t ht => hstep t (by
      have ht' := Finset.mem_range.mp ht
      omega))
  have hlastSum :
      (∑ t ∈ Finset.range n, F (L-n+t+n)) ≤
        (∑ t ∈ Finset.range n, (F (L-n+t)+W (L-n+t))) + (n : ℝ)*D := by
    calc
      _ ≤ ∑ t ∈ Finset.range n, (F (L-n+t)+W (L-n+t)+D) :=
        Finset.sum_le_sum (fun t ht => hlast t (Finset.mem_range.mp ht))
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htotal :
      (∑ t ∈ Finset.range L, F (t+n)) ≤
        (∑ t ∈ Finset.range L, F t) + (∑ t ∈ Finset.range L, W t) + (n : ℝ)*D := by
    have h := add_le_add hfirstSum hlastSum
    rw [← add_assoc,
      ← Finset.sum_range_add (fun t => F (t+n)) (L-n) n,
      ← Finset.sum_range_add (fun t => F t+W t) (L-n) n,
      Nat.sub_add_cancel hnL, Finset.sum_add_distrib] at h
    exact h
  have htail :
      (∑ t ∈ Finset.range n, F (L+t)) = (n : ℝ)*A (prefixList x L) := by
    calc
      _ = ∑ _t ∈ Finset.range n, A (prefixList x L) :=
        Finset.sum_congr rfl (fun t _ => hF _ (by omega))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htel :
      (∑ t ∈ Finset.range L, F (t+n)) + (∑ t ∈ Finset.range n, F t) =
        (∑ t ∈ Finset.range L, F t) + (n : ℝ)*A (prefixList x L) := by
    have he : (∑ t ∈ Finset.range L, F (t+n)) = ∑ t ∈ Finset.range L, F (n+t) :=
      Finset.sum_congr rfl (fun t _ => congrArg F (Nat.add_comm t n))
    rw [he, add_comm (∑ t ∈ Finset.range L, F (n+t)),
      ← Finset.sum_range_add F n L, Nat.add_comm n L,
      Finset.sum_range_add F L n, htail]
  have hinitial : (∑ t ∈ Finset.range n, F t) ≤ (n : ℝ)*(C*(n : ℝ)) := by
    calc
      _ ≤ ∑ _t ∈ Finset.range n, C*(n : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht' := Finset.mem_range.mp ht
        have h := (abs_le.mp (hC (prefixList x (min t L)))).2
        rw [prefix_length] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr ((min_le_left t L).trans ht'.le)) hC0)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcanc : (n : ℝ)*A (prefixList x L) ≤
      (∑ t ∈ Finset.range L, W t) + (n : ℝ)*D + (∑ t ∈ Finset.range n, F t) := by
    apply le_of_add_le_add_left (a := ∑ t ∈ Finset.range L, F t)
    calc
      _ = (∑ t ∈ Finset.range L, F (t+n)) + (∑ t ∈ Finset.range n, F t) := htel.symm
      _ ≤ ((∑ t ∈ Finset.range L, F t) + (∑ t ∈ Finset.range L, W t) +
        (n : ℝ)*D) + (∑ t ∈ Finset.range n, F t) := add_le_add htotal le_rfl
      _ = _ := by ring
  calc
    _ ≤ (∑ t ∈ Finset.range L, W t) + (n : ℝ)*D + (∑ t ∈ Finset.range n, F t) := hcanc
    _ ≤ (∑ t ∈ Finset.range L, W t) + (n : ℝ)*D + (n : ℝ)*(C*(n : ℝ)) :=
      add_le_add le_rfl hinitial
    _ = _ := by dsimp [D, W]; ring

/-- For a cyclically extended word the sliding bound is an inequality
between its ordinary energy and its cyclic windows. -/
theorem cyclicWordEnergy_bound {b L : ℕ} [NeZero L]
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (C : ℝ)
    (hC0 : 0 ≤ C) (hC : ∀ w, |A w| ≤ C * (w.length : ℝ))
    (w : Fin L → Fin b) (n : ℕ) (hnL : n ≤ L) :
    (n : ℝ)*A (List.ofFn w) ≤
      (∑ s : Fin L, A (List.ofFn (cyclicWordView w s n))) +
        3*C*(n : ℝ)*(n : ℝ) := by
  let x : ℕ → Fin b := fun t => w (t : Fin L)
  have hx : prefixList x L = List.ofFn w := by
    unfold prefixList
    congr 1
    funext i
    change w (i.val : Fin L) = w i
    rw [Fin.cast_val_eq_self]
  have hw (s : Fin L) : prefixList (fun j => x (s.val+j)) n =
      List.ofFn (cyclicWordView w s n) := by
    unfold prefixList
    congr 1
    funext i
    change w ((s.val+i.val : ℕ) : Fin L) = w (s+(i.val : Fin L))
    rw [Nat.cast_add, Fin.cast_val_eq_self]
  have hsum : (∑ s : Fin L, A (List.ofFn (cyclicWordView w s n))) =
      ∑ t ∈ Finset.range L, A (prefixList (fun j => x (t+j)) n) := by
    simp_rw [← hw]
    exact Fin.sum_univ_eq_sum_range
      (fun t : ℕ => A (prefixList (fun j => x (t+j)) n)) L
  rw [hsum, ← hx]
  exact slidingWordEnergy_bound A hA C hC0 hC x L n hnL

/-- The same energy estimate after averaging over an arbitrary
probability law on words. -/
theorem cyclicBlockFamily_meanEnergy_ge {b L : ℕ} [NeZero L]
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (C : ℝ)
    (hC0 : 0 ≤ C) (hC : ∀ w, |A w| ≤ C * (w.length : ℝ))
    (p : (Fin L → Fin b) → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    (n : ℕ) (hn : 0 < n) (hnL : n ≤ L) :
    (∑ w, p w * A (List.ofFn w)) / (L : ℝ) ≤
      blockMeanEnergy A (cyclicBlockFamily p hp hs) n +
        3*C*(n : ℝ)/(L : ℝ) := by
  let E := ∑ w, p w * A (List.ofFn w)
  let V := ∑ v, (cyclicBlockFamily p hp hs).law n v * A (List.ofFn v)
  let K := 3*C*(n : ℝ)*(n : ℝ)
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hweighted := Finset.sum_le_sum
    (s := (Finset.univ : Finset (Fin L → Fin b)))
    (fun w _ => mul_le_mul_of_nonneg_left
      (cyclicWordEnergy_bound A hA C hC0 hC w n hnL) (hp w))
  change (∑ w, p w * ((n : ℝ)*A (List.ofFn w))) ≤
    ∑ w, p w * ((∑ s : Fin L, A (List.ofFn (cyclicWordView w s n))) + K) at hweighted
  have hv : V = (∑ w, p w * ∑ s : Fin L,
      A (List.ofFn (cyclicWordView w s n))) / (L : ℝ) :=
    cyclicBlockFamily_expectation p hp hs n (fun v => A (List.ofFn v))
  have hscaled : (n : ℝ)*E ≤ V*(L : ℝ)+K := by
    calc
      _ = ∑ w, p w * ((n : ℝ)*A (List.ofFn w)) := by
        unfold E
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ ≤ ∑ w, p w * ((∑ s : Fin L, A (List.ofFn (cyclicWordView w s n))) + K) :=
        hweighted
      _ = V*(L : ℝ)+K := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul,
          (eq_div_iff hL.ne').mp hv]
  change E / (L : ℝ) ≤ V / (n : ℝ) + 3*C*(n : ℝ)/(L : ℝ)
  have hdiv := div_le_div_of_nonneg_right hscaled (mul_pos hnR hL).le
  have hleft : (n : ℝ)*E/((n : ℝ)*(L : ℝ)) = E/(L : ℝ) := by
    calc
      _ = E*(n : ℝ)/((L : ℝ)*(n : ℝ)) := by ring
      _ = _ := mul_div_mul_right E (L : ℝ) hnR.ne'
  have hright : (V*(L : ℝ)+K)/((n : ℝ)*(L : ℝ)) =
      V/(n : ℝ)+3*C*(n : ℝ)/(L : ℝ) := by
    rw [add_div, mul_div_mul_right V (n : ℝ) hL.ne']
    have hK : K/((n : ℝ)*(L : ℝ)) = 3*C*(n : ℝ)/(L : ℝ) := by
      calc
        _ = (3*C*(n : ℝ))*(n : ℝ)/((L : ℝ)*(n : ℝ)) := by
          dsimp only [K]
          ring
        _ = _ := mul_div_mul_right (3*C*(n : ℝ)) (L : ℝ) hnR.ne'
    rw [hK]
  rw [hleft, hright] at hdiv
  exact hdiv

/-- Subadditivity of block entropy bounds entropy on a multiple of a
specified block length. -/
theorem blockEntropy_multiple_bound {b : ℕ}
    (μ : BlockFamily (Fin b)) (n m : ℕ) :
    μ.blockEntropy (m*n) ≤ (m : ℝ)*μ.blockEntropy n := by
  induction m with
  | zero =>
      have h : μ.blockEntropy 0 = 0 := by
        have hw (w : Fin 0 → Fin b) : μ.law 0 w = 1 := by
          calc
            _ = ∑ v : Fin 0 → Fin b, μ.law 0 v := by
              symm
              apply Finset.sum_eq_single w
              · intro v _ hv
                exact (hv (Subsingleton.elim v w)).elim
              · intro hv
                exact (hv (Finset.mem_univ w)).elim
            _ = 1 := μ.normalized 0
        unfold BlockFamily.blockEntropy finiteLawEntropy
        apply Finset.sum_eq_zero
        intro w _
        simp only [hw, Real.negMulLog, Real.log_one, mul_zero]
      have hz : ((0 : ℕ) : ℝ) * μ.blockEntropy n = 0 :=
        (congrArg (fun z : ℝ => z * μ.blockEntropy n)
          (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)).trans (zero_mul _)
      exact le_of_eq ((congrArg μ.blockEntropy (Nat.zero_mul n)).trans
        (h.trans hz.symm))
  | succ m ih =>
      rw [Nat.succ_mul, Nat.cast_succ]
      calc
        _ ≤ μ.blockEntropy (m*n)+μ.blockEntropy n :=
          Kamae1973.blockEntropy_subadditive μ _ _
        _ ≤ (m : ℝ)*μ.blockEntropy n+μ.blockEntropy n := add_le_add ih le_rfl
        _ = _ := by ring

/-- When the original length is divisible by the target length, the
stationary short-block entropy ratio dominates the original finite law. -/
theorem cyclicBlockFamily_entropyRatio_ge {b L : ℕ} [NeZero L]
    (p : (Fin L → Fin b) → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    (n : ℕ) (hn : 0 < n) (hdvd : n ∣ L) :
    finiteLawEntropy p/(L : ℝ) ≤ (cyclicBlockFamily p hp hs).blockEntropy n/(n : ℝ) := by
  let μ := cyclicBlockFamily p hp hs
  obtain ⟨m, hm⟩ := hdvd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hb : finiteLawEntropy p ≤ (m : ℝ)*μ.blockEntropy n := by
    apply (cyclicBlockFamily_entropy_ge p hp hs).trans
    change μ.blockEntropy L ≤ _
    rw [hm, Nat.mul_comm n m]
    exact blockEntropy_multiple_bound μ n m
  apply (div_le_div_iff₀ hL hnR).mpr
  calc
    _ ≤ ((m : ℝ)*μ.blockEntropy n)*(n : ℝ) :=
      mul_le_mul_of_nonneg_right hb hnR.le
    _ = μ.blockEntropy n*(L : ℝ) := by rw [hm, Nat.cast_mul]; ring

/-- The finite Gibbs probability law at a word length. -/
def finiteWordGibbs {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ)
    (L : ℕ) (w : Fin L → Fin b) : ℝ :=
  (2 : ℝ)^(β*A (List.ofFn w))/wordPartition A β L

private theorem wordGibbs_partition_pos {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (L : ℕ) :
    0 < wordPartition A β L := by
  unfold wordPartition
  exact Finset.sum_pos (fun w _ => Real.rpow_pos_of_pos (by norm_num) _)
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩

theorem finiteWordGibbs_pos {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (L : ℕ) (w : Fin L → Fin b) :
    0 < finiteWordGibbs A β L w :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) (wordGibbs_partition_pos hb A β L)

theorem finiteWordGibbs_sum {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (L : ℕ) :
    ∑ w, finiteWordGibbs A β L w = 1 := by
  unfold finiteWordGibbs
  rw [← Finset.sum_div]
  exact div_self (wordGibbs_partition_pos hb A β L).ne'

/-- Exact equality in the finite Gibbs variational formula, in bits. -/
theorem finiteWordGibbs_freeEnergy {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (L : ℕ) :
    finiteLawEntropy (finiteWordGibbs A β L)/Real.log 2 +
      β*(∑ w, finiteWordGibbs A β L w * A (List.ofFn w)) =
      logBits (wordPartition A β L) := by
  let p := finiteWordGibbs A β L
  let Z := wordPartition A β L
  have hZ : 0 < Z := wordGibbs_partition_pos hb A β L
  have hs : ∑ w, p w = 1 := finiteWordGibbs_sum hb A β L
  have hlog (w : Fin L → Fin b) :
      Real.log (p w) = β*A (List.ofFn w)*Real.log 2-Real.log Z := by
    change Real.log ((2 : ℝ)^(β*A (List.ofFn w))/Z) = _
    rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).ne' hZ.ne',
      Real.log_rpow (by norm_num : (0 : ℝ)<2)]
  have hE : finiteLawEntropy p =
      Real.log Z-(β*(∑ w, p w*A (List.ofFn w)))*Real.log 2 := by
    unfold finiteLawEntropy
    simp only [Real.negMulLog, hlog]
    calc
      _ = ∑ w, (p w*Real.log Z-β*Real.log 2*(p w*A (List.ofFn w))) := by
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, one_mul]
        ring
  change finiteLawEntropy p/Real.log 2+β*(∑ w, p w*A (List.ofFn w)) =
    Real.log Z/Real.log 2
  rw [hE]
  have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [sub_div, mul_div_cancel_right₀ _ hl, sub_add_cancel]

/-- Factorial word lengths eventually contain every fixed block length
as a divisor. -/
def gibbsWordLength (k : ℕ) : ℕ := (k+1).factorial

theorem gibbsWordLength_pos (k : ℕ) : 0 < gibbsWordLength k := Nat.factorial_pos _

theorem gibbsWordLength_tendsto : Tendsto gibbsWordLength atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hk.trans ((Nat.le_succ k).trans (Nat.self_le_factorial (k+1)))

/-- The stationary cyclic average of a finite Gibbs word law. -/
def gibbsCyclicFamily {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (k : ℕ) : BlockFamily (Fin b) := by
  let L := gibbsWordLength k
  letI : NeZero L := ⟨(gibbsWordLength_pos k).ne'⟩
  exact cyclicBlockFamily (finiteWordGibbs A β L)
    (fun w => (finiteWordGibbs_pos hb A β L w).le) (finiteWordGibbs_sum hb A β L)

/-- Every fixed positive block free energy of these stationary
approximants is asymptotically at least the full pressure. -/
theorem gibbsCyclicFamily_approximation {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ) (hβ : 0 ≤ β) :
    ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, wordPressure A β-ε ≤ blockFreeEnergy A β (gibbsCyclicFamily hb A β k) n := by
  obtain ⟨C₀, hC₀⟩ := hA.2.2
  let C := max C₀ 0
  have hC : ∀ w, |A w| ≤ C*(w.length : ℝ) := fun w =>
    (hC₀ w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hC0 : 0 ≤ C := le_max_right _ _
  intro n hn ε hε
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hp := ((energyPressure b hb A hA).1 β).comp gibbsWordLength_tendsto
  have hnear := hp.eventually
    (Ioi_mem_nhds (sub_lt_self (wordPressure A β) (half_pos hε)))
  obtain ⟨m, hm⟩ := exists_nat_gt (β*(3*C*(n : ℝ))/(ε/2))
  have hlarge := gibbsWordLength_tendsto.eventually (eventually_ge_atTop m)
  filter_upwards [hnear, hlarge, eventually_ge_atTop n] with k hk hmk hnk
  let L := gibbsWordLength k
  have hL : 0 < L := gibbsWordLength_pos k
  letI : NeZero L := ⟨hL.ne'⟩
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnL : n ≤ L := hnk.trans ((Nat.le_succ k).trans (Nat.self_le_factorial (k+1)))
  have hdvd : n ∣ L := Nat.dvd_factorial hn (hnk.trans (Nat.le_succ k))
  let p := finiteWordGibbs A β L
  have hpn : ∀ w, 0 ≤ p w := fun w => (finiteWordGibbs_pos hb A β L w).le
  have hps : ∑ w, p w = 1 := finiteWordGibbs_sum hb A β L
  let μ := cyclicBlockFamily p hpn hps
  have hμ : gibbsCyclicFamily hb A β k = μ := rfl
  have hH := cyclicBlockFamily_entropyRatio_ge p hpn hps n hn hdvd
  have hE := cyclicBlockFamily_meanEnergy_ge A hA C hC0 hC p hpn hps n hn hnL
  have hpressure : pressureAtLength A β L =
      (finiteLawEntropy p/(L : ℝ))/Real.log 2+
      β*((∑ w, p w*A (List.ofFn w))/(L : ℝ)) := by
    unfold pressureAtLength
    rw [← finiteWordGibbs_freeEnergy hb A β L]
    change (finiteLawEntropy p / Real.log 2 + β * (∑ w, p w * A (List.ofFn w))) / (L : ℝ) = _
    ring
  have hupper : pressureAtLength A β L ≤ blockFreeEnergy A β μ n+
      β*(3*C*(n : ℝ))/(L : ℝ) := by
    rw [hpressure]
    unfold blockFreeEnergy
    calc
      _ ≤ (μ.blockEntropy n/(n : ℝ))/Real.log 2+
          β*(blockMeanEnergy A μ n+3*C*(n : ℝ)/(L : ℝ)) :=
        add_le_add (div_le_div_of_nonneg_right hH hlog.le)
          (mul_le_mul_of_nonneg_left hE hβ)
      _ = _ := by ring
  have hmL : (m : ℝ) ≤ L := by exact_mod_cast hmk
  have herror : β*(3*C*(n : ℝ))/(L : ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hLR).mpr
    calc
      _ ≤ (m : ℝ)*(ε/2) := ((div_lt_iff₀ (half_pos hε)).mp hm).le
      _ ≤ (L : ℝ)*(ε/2) := mul_le_mul_of_nonneg_right hmL (half_pos hε).le
      _ = _ := mul_comm _ _
  have hbound : wordPressure A β-ε/2 ≤ blockFreeEnergy A β μ n+ε/2 :=
    hk.le.trans (hupper.trans (add_le_add le_rfl herror))
  rw [hμ]
  calc
    _ = (wordPressure A β-ε/2)-ε/2 := by ring
    _ ≤ (blockFreeEnergy A β μ n+ε/2)-ε/2 :=
      sub_le_sub_right hbound (ε/2)
    _ = _ := add_sub_cancel_right _ _

/-- Every subadditive linearly bounded word energy has a maximizing
stationary cylinder law at every nonnegative temperature. -/
theorem positiveWordEnergy_equilibrium {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ μ, IsEnergyEquilibrium A β μ :=
  equilibrium_of_blockApproximation hb A hA β (gibbsCyclicFamily hb A β)
    (gibbsCyclicFamily_approximation hb A hA β hβ)

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.slidingWordEnergy_bound
#print axioms Agafonov.Algthermo.cyclicWordEnergy_bound
#print axioms Agafonov.Algthermo.cyclicBlockFamily_meanEnergy_ge
#print axioms Agafonov.Algthermo.blockEntropy_multiple_bound
#print axioms Agafonov.Algthermo.cyclicBlockFamily_entropyRatio_ge
#print axioms Agafonov.Algthermo.finiteWordGibbs_pos
#print axioms Agafonov.Algthermo.finiteWordGibbs_sum
#print axioms Agafonov.Algthermo.finiteWordGibbs_freeEnergy
#print axioms Agafonov.Algthermo.gibbsWordLength_pos
#print axioms Agafonov.Algthermo.gibbsWordLength_tendsto
#print axioms Agafonov.Algthermo.gibbsCyclicFamily_approximation
#print axioms Agafonov.Algthermo.positiveWordEnergy_equilibrium
