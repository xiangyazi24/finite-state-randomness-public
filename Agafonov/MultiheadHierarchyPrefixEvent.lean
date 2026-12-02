import Agafonov.MultiheadHierarchyBlockBets
import Agafonov.MultiheadRevealAverage

/-!
# Prefix events for the multi-head hierarchy

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
Theorem 5.1, items 3.1 and 3.2. The sequence transform is determined
by a finite source prefix, and the block's hidden source coordinates
are exactly the pivot coordinates of a finite reveal splice.
-/

namespace Agafonov.MultiheadHierarchyPrefixEvent

open scoped BigOperators
open Agafonov.MultiheadSequenceMap
open Agafonov.MultiheadHierarchyExpansion
open Agafonov.MultiheadHierarchyBlockBets
open Agafonov.MultiheadEventualAvoidance
open Agafonov.MultiheadRepairedMachine

private theorem freeIndex_le (p n : ℕ) :
    freeIndex p n ≤ n := by
  unfold freeIndex
  calc
    n / p * (p - 1) + n % p ≤ n / p * p + n % p :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left (n / p) (Nat.sub_le p 1)) _
    _ = n := Nat.div_add_mod' n p

private theorem choiceProduct_le_period_pow {h : ℕ}
    (A : Schedule h) (J : Finset (Fin h)) {e : ℕ}
    (w : Fin e → J) :
    choiceProduct A J w ≤ A.period ^ e := by
  unfold choiceProduct
  calc
    (∏ t : Fin e, A.rate (w t).val) ≤ ∏ _t : Fin e, A.period := by
      apply Finset.prod_le_prod'
      intro t ht
      exact (A.rate_lt (w t).val).le
    _ = A.period ^ e := by simp

/-- The transform below a prefix length only reads source coordinates
below that length; this is the prefix form of Definition 5.3. -/
theorem F_congr_prefix {h : ℕ} (P : PrimeSchedule h)
    (J : Finset (Fin h)) (R R' : ℕ → Bool) (N : ℕ)
    (agree : ∀ i < N, R i = R' i) :
    ∀ x < N, F P.schedule J R x = F P.schedule J R' x := by
  classical
  intro x hxN
  by_cases hx0 : x = 0
  · subst x
    rw [F_zero, F_zero]
    exact agree 0 (by omega)
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    obtain ⟨e, s, hnot, hdecomp⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd
        (Nat.ne_of_gt hxpos) P.schedule.period P.period_prime.ne_one
    have hs : 0 < s := Nat.pos_of_ne_zero (by
      intro hs0
      apply hx0
      rw [hdecomp, hs0]
      simp)
    have hdecomp' : x = s * P.schedule.period ^ e := by
      calc
        x = P.schedule.period ^ e * s := hdecomp
        _ = s * P.schedule.period ^ e := Nat.mul_comm _ _
    calc
      F P.schedule J R x =
          xorOver (fun w : Fin e → J =>
            R (freeIndex P.schedule.period
              (s * choiceProduct P.schedule J w))) := by
        rw [hdecomp']
        exact F_expansion P.schedule J P.period_prime R s e hs hnot
      _ = xorOver (fun w : Fin e → J =>
            R' (freeIndex P.schedule.period
              (s * choiceProduct P.schedule J w))) := by
        apply congrArg (fun f : (Fin e → J) → Bool => xorOver f)
        funext w
        have hidx :
            freeIndex P.schedule.period
              (s * choiceProduct P.schedule J w) < N := by
          calc
            freeIndex P.schedule.period
                (s * choiceProduct P.schedule J w) ≤
                s * choiceProduct P.schedule J w :=
              freeIndex_le _ _
            _ ≤ s * P.schedule.period ^ e :=
              Nat.mul_le_mul_left s
                (choiceProduct_le_period_pow P.schedule J w)
            _ = x := hdecomp'.symm
            _ < N := hxN
        exact agree _ hidx
      _ = F P.schedule J R' x := by
        rw [hdecomp']
        exact (F_expansion P.schedule J P.period_prime R' s e hs hnot).symm

/-- Every source index assigned to a block pivot is in the observed
prefix ending at the block's last time. -/
theorem pivotIndex_le_last {h : ℕ} (C : BlockData h)
    (i : Fin C.rank) : C.pivotIndex i ≤ C.n := by
  obtain ⟨_, _, hrep, _, hpivot⟩ :=
    C.representation (C.rowValue i) (C.row_mem i)
  have hpow :
      C.primes.schedule.rate C.direction.val ^
          C.exponent (C.rowValue i) ≤
        C.primes.schedule.period ^
          C.exponent (C.rowValue i) :=
    Nat.pow_le_pow_left
      (C.primes.schedule.rate_lt C.direction.val).le _
  have hpivot_le : C.pivot (C.rowValue i) ≤ C.rowValue i := by
    calc
      C.pivot (C.rowValue i) =
          C.cofactor (C.rowValue i) *
            C.primes.schedule.rate C.direction.val ^
              C.exponent (C.rowValue i) := hpivot
      _ ≤ C.cofactor (C.rowValue i) *
            C.primes.schedule.period ^
              C.exponent (C.rowValue i) :=
        Nat.mul_le_mul_left (C.cofactor (C.rowValue i)) hpow
      _ = C.rowValue i := hrep.symm
  calc
    C.pivotIndex i =
        freeIndex C.primes.schedule.period (C.pivot (C.rowValue i)) := rfl
    _ ≤ C.pivot (C.rowValue i) := freeIndex_le _ _
    _ ≤ C.rowValue i := hpivot_le
    _ ≤ C.n := (C.row_bounds i).2

/-- Extend a finite Boolean word by zeros after its last coordinate. -/
def extendPrefix {N : ℕ} (w : Fin N → Bool) : ℕ → Bool :=
  fun i => if hi : i < N then w ⟨i, hi⟩ else false

/-- Prefixes whose transformed block has a factor exceeding the
specified exponential threshold; compare Theorem 5.1, item 3.2. -/
noncomputable def badPrefix {h : ℕ} {T Q : Type*}
    [Fintype T] [Fintype Q] (C : BlockData h)
    (G : MultiheadGambler Bool T Q (h - 1)) (η : ℝ) :
    Finset (Fin (C.n + 1) → Bool) := by
  classical
  exact Finset.univ.filter (fun w =>
    (2 : ℝ) ^ (η * (C.length : ℝ)) <
      streamFactor G
        (F C.primes.schedule C.selected (extendPrefix w))
        C.b C.length)

private theorem streamFactor_congr_prefix
    {T Q : Type*} {k : ℕ} [Fintype T] [Fintype Q]
    (G : MultiheadGambler Bool T Q k)
    (x y : ℕ → Bool) (b L N : ℕ)
    (hwindow : b + L ≤ N)
    (hxy : ∀ m < N, x m = y m) :
    streamFactor G x b L = streamFactor G y b L := by
  rw [streamFactor_product G x b L, streamFactor_product G y b L]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  have hi : b + i.val < N := by omega
  have hstate :
      G.betState x (b + i.val) = G.betState y (b + i.val) :=
    G.betState_congr_prefix x y (b + i.val)
      (fun m hm => hxy m (by omega))
  rw [hstate, hxy (b + i.val) hi]

/-- Membership of the actual prefix is exactly the large-factor
condition on the original infinite transformed stream. -/
theorem mem_badPrefix_iff {h : ℕ} {T Q : Type*}
    [Fintype T] [Fintype Q] (C : BlockData h)
    (G : MultiheadGambler Bool T Q (h - 1)) (η : ℝ)
    (R : ℕ → Bool) :
    pfx R (C.n + 1) ∈ badPrefix C G η ↔
      (2 : ℝ) ^ (η * (C.length : ℝ)) <
        streamFactor G (F C.primes.schedule C.selected R)
          C.b C.length := by
  classical
  have hprefix :
      ∀ m < C.n + 1,
        extendPrefix (pfx R (C.n + 1)) m = R m := by
    intro m hm
    simp [extendPrefix, pfx, hm]
  have hwindow : C.b + C.length ≤ C.n + 1 := by
    have hb := C.b_le_n
    dsimp [BlockData.length]
    omega
  have hfactor :
      streamFactor G
          (F C.primes.schedule C.selected
            (extendPrefix (pfx R (C.n + 1))))
          C.b C.length =
        streamFactor G (F C.primes.schedule C.selected R)
          C.b C.length :=
    streamFactor_congr_prefix G
      (F C.primes.schedule C.selected
        (extendPrefix (pfx R (C.n + 1))))
      (F C.primes.schedule C.selected R)
      C.b C.length (C.n + 1) hwindow
      (fun m hm =>
        F_congr_prefix C.primes C.selected
          (extendPrefix (pfx R (C.n + 1))) R
          (C.n + 1) hprefix m hm)
  simp only [badPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfactor]

/-- Splicing the hidden pivot bits into the revealed source stream
recovers the complete source stream of the block. -/
theorem source_splice_eq {h : ℕ} (C : BlockData h)
    (u : ℕ → Bool) (bits : Fin C.rank → Bool) :
    MultiheadRevealAverage.spliceStream
      (fun i : Fin C.rank =>
        (⟨C.pivotIndex i,
          Nat.lt_succ_of_le (pivotIndex_le_last C i)⟩ : Fin (C.n + 1)))
      u bits = C.source u bits := by
  classical
  let piv : Fin C.rank → Fin (C.n + 1) :=
    fun i =>
      ⟨C.pivotIndex i, Nat.lt_succ_of_le (pivotIndex_le_last C i)⟩
  let x : ℕ → Bool := C.source u bits
  have hreveal :
      MultiheadRevealAverage.revealPart piv
          (pfx x (C.n + 1)) =
        (fun r : MultiheadRevealAverage.Revealed piv => u r.val) := by
    funext r
    change x r.val.val = u r.val.val
    apply C.source_revealed u bits r.val.val
    intro i hi
    exact r.property (Set.mem_range.mpr ⟨i, Fin.ext hi⟩)
  have hpivotPart :
      MultiheadRevealAverage.pivotPart piv
          (pfx x (C.n + 1)) = bits := by
    funext i
    change x (C.pivotIndex i) = bits i
    exact C.source_pivot u bits i
  have hsplit := MultiheadRevealAverage.combine_split piv
    (pfx x (C.n + 1))
  have hprefix :
      pfx x (C.n + 1) =
        MultiheadRevealAverage.combine piv
          (fun r : MultiheadRevealAverage.Revealed piv => u r.val)
          bits := by
    calc
      pfx x (C.n + 1) =
          MultiheadRevealAverage.combine piv
            (MultiheadRevealAverage.revealPart piv
              (pfx x (C.n + 1)))
            (MultiheadRevealAverage.pivotPart piv
              (pfx x (C.n + 1))) := hsplit.symm
      _ = _ := by rw [hreveal, hpivotPart]
  have hsplice :
      pfx (MultiheadRevealAverage.spliceStream piv u bits)
          (C.n + 1) =
        MultiheadRevealAverage.combine piv
          (fun r : MultiheadRevealAverage.Revealed piv => u r.val)
          bits :=
    MultiheadRevealAverage.pfx_spliceStream piv u bits
  change MultiheadRevealAverage.spliceStream piv u bits = x
  funext n
  by_cases hn : n < C.n + 1
  · have hleft := congrFun hprefix ⟨n, hn⟩
    have hright := congrFun hsplice ⟨n, hn⟩
    simp only [pfx] at hleft hright
    change MultiheadRevealAverage.spliceStream piv u bits n = x n
    rw [hright, ← hleft]
  · have hsource : x n = u n := by
      change C.source u bits n = u n
      apply C.source_revealed u bits n
      intro i hi
      have hbound := pivotIndex_le_last C i
      omega
    change MultiheadRevealAverage.spliceStream piv u bits n = x n
    simp [MultiheadRevealAverage.spliceStream, hn, hsource]

end Agafonov.MultiheadHierarchyPrefixEvent

#print axioms Agafonov.MultiheadHierarchyPrefixEvent.F_congr_prefix
#print axioms Agafonov.MultiheadHierarchyPrefixEvent.pivotIndex_le_last
#print axioms Agafonov.MultiheadHierarchyPrefixEvent.mem_badPrefix_iff
#print axioms Agafonov.MultiheadHierarchyPrefixEvent.source_splice_eq
