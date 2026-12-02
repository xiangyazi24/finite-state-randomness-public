-- Agafonov/Algthermo/TropicalConnectingMass.lean
import Agafonov.Algthermo.TropicalRunEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

namespace WeightedEdges

private theorem runWeight_cons {b d : ℕ} (M : WeightedEdges b d)
    (a : Fin b) (w : List (Fin b))
    (q : Fin ((a::w).length+1) → Fin d) :
    M.tropicalRunWeight (a::w) q =
      (M.weight (q 0) a (q (0 : Fin (w.length+1)).succ)).getD 0 +
        M.tropicalRunWeight w (fun i => q i.succ) := by
  unfold tropicalRunWeight
  exact Fin.sum_univ_succ _

/-- Prepend a state to a finite run with a constant state alphabet. -/
private def runCons {d n : ℕ} (p : Fin d) (q : Fin n → Fin d) :
    Fin (n+1) → Fin d :=
  Fin.cons (α := fun _ : Fin (n+1) => Fin d) p q

private theorem runCons_zero {d n : ℕ} (p : Fin d) (q : Fin n → Fin d) :
    runCons p q 0 = p :=
  Fin.cons_zero (α := fun _ : Fin (n+1) => Fin d) p q

private theorem runCons_succ {d n : ℕ} (p : Fin d) (q : Fin n → Fin d)
    (i : Fin n) :
    runCons p q i.succ = q i :=
  Fin.cons_succ (α := fun _ : Fin (n+1) => Fin d) p q i

private theorem cons_legal {b d : ℕ} (M : WeightedEdges b d)
    (a : Fin b) (w : List (Fin b)) (p : Fin d)
    (q : Fin (w.length+1) → Fin d)
    (ha : (M.weight p a (q 0)).isSome = true)
    (hq : M.Legal w q) :
    M.Legal (a::w) (runCons p q) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (M.weight (runCons p q 0) a
      (runCons p q (0 : Fin (w.length+1)).succ)).isSome = true
    rw [runCons_zero,runCons_succ]
    exact ha
  · change (M.weight (runCons p q j.castSucc.succ) (w.get j)
      (runCons p q j.succ.succ)).isSome = true
    rw [runCons_succ,runCons_succ]
    exact hq j

private theorem cons_runWeight {b d : ℕ} (M : WeightedEdges b d)
    (a : Fin b) (w : List (Fin b)) (p : Fin d)
    (q : Fin (w.length+1) → Fin d) :
    M.tropicalRunWeight (a::w) (runCons p q) =
      (M.weight p a (q 0)).getD 0+M.tropicalRunWeight w q := by
  have he : (fun i : Fin (w.length+1) => runCons p q i.succ)=q :=
    funext (fun i => runCons_succ p q i)
  rw [runWeight_cons,runCons_zero,runCons_succ,he]

/-- Legal runs with a common endpoint concatenate with exactly
additive weight, preserving both external endpoints. -/
theorem tropicalRun_join {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) :
    ∀ (p : Fin (u.length+1) → Fin d) (q : Fin (v.length+1) → Fin d),
      M.Legal u p → M.Legal v q → p (Fin.last u.length)=q 0 →
      ∃ z : Fin ((u++v).length+1) → Fin d,
        M.Legal (u++v) z ∧ z 0=p 0 ∧
        z (Fin.last (u++v).length)=q (Fin.last v.length) ∧
        M.tropicalRunWeight (u++v) z =
          M.tropicalRunWeight u p+M.tropicalRunWeight v q := by
  induction u with
  | nil =>
      intro p q _ hq he
      have hzero : (Fin.last 0 : Fin (0+1))=0 := rfl
      change p (Fin.last 0)=q 0 at he
      rw [hzero] at he
      exact ⟨q,hq,he.symm,rfl,by
        change M.tropicalRunWeight v q =
          M.tropicalRunWeight [] p+M.tropicalRunWeight v q
        simp [tropicalRunWeight]⟩
  | cons a u ih =>
      intro p q hp hq he
      let r : Fin (u.length+1) → Fin d := fun i => p i.succ
      have hr : M.Legal u r := fun i => hp i.succ
      have hhead : (M.weight (p 0) a (r 0)).isSome = true :=
        hp (0 : Fin (u.length+1))
      have hlast : r (Fin.last u.length)=q 0 := he
      obtain ⟨z,hz,hz0,hzend,hzw⟩ := ih r q hr hq hlast
      refine ⟨runCons (p 0) z,?_,runCons_zero (p 0) z,?_,?_⟩
      · apply cons_legal M a (u++v) (p 0) z _ hz
        rwa [hz0]
      · change runCons (p 0) z (Fin.last (u++v).length).succ =
          q (Fin.last v.length)
        rw [runCons_succ]
        exact hzend
      · change M.tropicalRunWeight (a::(u++v)) (runCons (p 0) z) =
          M.tropicalRunWeight (a::u) p+M.tropicalRunWeight v q
        rw [cons_runWeight,hz0,hzw,runWeight_cons]
        change (M.weight (p 0) a (r 0)).getD 0+
          (M.tropicalRunWeight u r+M.tropicalRunWeight v q) =
          (M.weight (p 0) a (r 0)).getD 0+
            M.tropicalRunWeight u r+M.tropicalRunWeight v q
        exact (add_assoc _ _ _).symm

/-- Splitting a legal concatenated run preserves its weight and
provides two legal runs with the same intermediate state. -/
theorem tropicalRun_cut {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) :
    ∀ z : Fin ((u++v).length+1) → Fin d, M.Legal (u++v) z →
      ∃ (p : Fin (u.length+1) → Fin d) (q : Fin (v.length+1) → Fin d),
        M.Legal u p ∧ M.Legal v q ∧ p 0=z 0 ∧
        p (Fin.last u.length)=q 0 ∧
        q (Fin.last v.length)=z (Fin.last (u++v).length) ∧
        M.tropicalRunWeight (u++v) z =
          M.tropicalRunWeight u p+M.tropicalRunWeight v q := by
  induction u with
  | nil =>
      intro z hz
      refine ⟨fun _ => z 0,z,?_,hz,rfl,rfl,rfl,?_⟩
      · intro i
        exact Fin.elim0 i
      · change M.tropicalRunWeight v z =
          M.tropicalRunWeight [] (fun _ => z 0)+M.tropicalRunWeight v z
        simp [tropicalRunWeight]
  | cons a u ih =>
      intro z hz
      let r : Fin ((u++v).length+1) → Fin d := fun i => z i.succ
      have hr : M.Legal (u++v) r := fun i => hz i.succ
      have hhead : (M.weight (z 0) a (r 0)).isSome = true :=
        hz (0 : Fin ((u++v).length+1))
      obtain ⟨p,q,hp,hq,hp0,hmeet,hend,hw⟩ := ih r hr
      refine ⟨runCons (z 0) p,q,?_,hq,runCons_zero (z 0) p,?_,hend,?_⟩
      · apply cons_legal M a u (z 0) p _ hp
        rwa [hp0]
      · change runCons (z 0) p (Fin.last u.length).succ=q 0
        rw [runCons_succ]
        exact hmeet
      · change M.tropicalRunWeight (a::(u++v)) z =
          M.tropicalRunWeight (a::u) (runCons (z 0) p)+M.tropicalRunWeight v q
        rw [runWeight_cons,cons_runWeight,hp0]
        change (M.weight (z 0) a (r 0)).getD 0+M.tropicalRunWeight (u++v) r =
          (M.weight (z 0) a (r 0)).getD 0+
            M.tropicalRunWeight u p+M.tropicalRunWeight v q
        rw [hw]
        exact (add_assoc _ _ _).symm

/-- Exponential weight of a legal run, with zero assigned to an
illegal state tuple. -/
def tropicalTupleMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length+1) → Fin d) : ℝ :=
  if M.Legal w q then (2 : ℝ)^(M.tropicalRunWeight w q) else 0

/-- Max-product word mass, with zero available even when the word
has no legal run. On nonempty state spaces the empty mass is one. -/
def tropicalWordMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : ℝ :=
  sSup (insert 0 (Set.range (M.tropicalTupleMass w)))

private theorem tropicalMassSet_finite {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    (insert 0 (Set.range (M.tropicalTupleMass w))).Finite :=
  (Set.finite_range (M.tropicalTupleMass w)).insert 0

theorem tropicalWordMass_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : 0≤M.tropicalWordMass w := by
  unfold tropicalWordMass
  apply le_csSup (tropicalMassSet_finite M w).bddAbove
  exact Set.mem_insert _ _

/-- A legal run supplies a lower bound on the max-product mass. -/
theorem tropicalRunMass_le_wordMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length+1) → Fin d)
    (hq : M.Legal w q) :
    (2 : ℝ)^(M.tropicalRunWeight w q)≤M.tropicalWordMass w := by
  unfold tropicalWordMass
  apply le_csSup (tropicalMassSet_finite M w).bddAbove
  have he : M.tropicalTupleMass w q=(2 : ℝ)^(M.tropicalRunWeight w q) :=
    if_pos hq
  rw [← he]
  exact Set.mem_insert_of_mem _ (Set.mem_range_self q)

/-- A positive max-product mass is attained by a legal run. -/
theorem exists_tropicalWordMass_run {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (hw : 0<M.tropicalWordMass w) :
    ∃ q, M.Legal w q ∧
      M.tropicalWordMass w=(2 : ℝ)^(M.tropicalRunWeight w q) := by
  let S := insert (0 : ℝ) (Set.range (M.tropicalTupleMass w))
  have hn : S.Nonempty := ⟨0,Set.mem_insert _ _⟩
  have hm : M.tropicalWordMass w∈S :=
    hn.csSup_mem (tropicalMassSet_finite M w)
  change M.tropicalWordMass w ∈ insert 0 (Set.range (M.tropicalTupleMass w)) at hm
  rw [Set.mem_insert_iff] at hm
  rcases hm with hz | ⟨q,hq⟩
  · exact (hw.ne' hz).elim
  · by_cases hl : M.Legal w q
    · refine ⟨q,hl,?_⟩
      exact hq.symm.trans (if_pos hl)
    · have he : M.tropicalTupleMass w q=0 := if_neg hl
      exact (hw.ne' (hq.symm.trans he)).elim

/-- On every word, including the empty word, a complete automaton's
max-product mass is the exponential of its frozen tropical energy. -/
theorem tropicalWordMass_eq_energy {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) :
    M.tropicalWordMass w=(2 : ℝ)^(M.energy .tropical w) := by
  obtain ⟨q,hq,he⟩ := M.exists_tropicalMaximizer hM w
  have hlo := M.tropicalRunMass_le_wordMass w q hq
  rw [he] at hlo
  have hp : 0<M.tropicalWordMass w :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le hlo
  obtain ⟨r,hr,hrw⟩ := M.exists_tropicalWordMass_run w hp
  apply le_antisymm _ hlo
  rw [hrw]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (M.tropicalRunWeight_le_energy hM w r hr)

/-- Submultiplicativity holds without completeness, because an
illegal word has mass zero rather than a spurious finite energy. -/
theorem tropicalWordMass_append_le {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) :
    M.tropicalWordMass (u++v)≤M.tropicalWordMass u*M.tropicalWordMass v := by
  by_cases h : 0<M.tropicalWordMass (u++v)
  · obtain ⟨z,hz,hm⟩ := M.exists_tropicalWordMass_run (u++v) h
    obtain ⟨p,q,hp,hq,_,_,_,hw⟩ := M.tropicalRun_cut u v z hz
    rw [hm,hw,Real.rpow_add (by norm_num : (0 : ℝ)<2)]
    exact mul_le_mul (M.tropicalRunMass_le_wordMass u p hp)
      (M.tropicalRunMass_le_wordMass v q hq)
      (Real.rpow_nonneg (by norm_num) _) (M.tropicalWordMass_nonneg u)
  · exact (le_of_not_gt h).trans
      (mul_nonneg (M.tropicalWordMass_nonneg u) (M.tropicalWordMass_nonneg v))

/-- Every pair of states has a legal connecting word under the
usual internal strong connectivity assumption. A uniform finite
length and positive mass charge suffice for all outside words. -/
theorem tropicalWordMass_connecting_lower {b d : ℕ} (M : WeightedEdges b d)
    (hconn : ∀ p q : Fin d, ∃ (w : List (Fin b))
      (z : Fin (w.length+1) → Fin d), M.Legal w z ∧
        z 0=p ∧ z (Fin.last w.length)=q) :
    ∃ L : ℕ, ∃ C : ℝ, 0<C ∧
      ∀ u v : List (Fin b), ∃ t : List (Fin b), t.length≤L ∧
        C*M.tropicalWordMass u*M.tropicalWordMass v≤
          M.tropicalWordMass (u++t++v) := by
  choose w z hz hstart hend using hconn
  obtain ⟨B,hB,hbound⟩ := M.exists_tropicalEdgeBound
  let L := ∑ p : Fin d, ∑ q : Fin d, (w p q).length
  let C : ℝ := (2 : ℝ)^(-B*(L : ℝ))
  have hC : 0<C := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨L,C,hC,?_⟩
  intro u v
  by_cases hu : 0<M.tropicalWordMass u
  · by_cases hv : 0<M.tropicalWordMass v
    · obtain ⟨p,hp,hpu⟩ := M.exists_tropicalWordMass_run u hu
      obtain ⟨q,hq,hqv⟩ := M.exists_tropicalWordMass_run v hv
      let i := p (Fin.last u.length)
      let j := q 0
      let t := w i j
      let r := z i j
      have ht : t.length≤L := by
        calc
          _ ≤ ∑ k : Fin d, (w i k).length :=
            Finset.single_le_sum (fun k _ => Nat.zero_le (w i k).length)
              (Finset.mem_univ j)
          _ ≤ L := Finset.single_le_sum
            (fun k _ => Nat.zero_le (∑ l : Fin d, (w k l).length))
            (Finset.mem_univ i)
      have hbound' : -B*(L : ℝ)≤M.tropicalRunWeight t r := by
        have hlen : (t.length : ℝ)≤L := by exact_mod_cast ht
        calc
          _ ≤ -B*(t.length : ℝ) :=
            mul_le_mul_of_nonpos_left hlen (neg_nonpos.mpr hB)
          _ ≤ _ := by
            rw [neg_mul]
            exact (abs_le.mp (M.tropicalRunWeight_bound B hbound t r)).1
      obtain ⟨p',hp',_,hp'end,hp'w⟩ :=
        M.tropicalRun_join u t p r hp (hz i j) (hstart i j).symm
      have hmeet : p' (Fin.last (u++t).length)=q 0 :=
        hp'end.trans (hend i j)
      obtain ⟨q',hq',_,_,hw⟩ := M.tropicalRun_join (u++t) v p' q hp' hq hmeet
      have hl : C≤(2 : ℝ)^(M.tropicalRunWeight t r) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hbound'
      refine ⟨t,ht,?_⟩
      calc
        _ ≤ (2 : ℝ)^(M.tropicalRunWeight t r)*
            M.tropicalWordMass u*M.tropicalWordMass v :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hl hu.le) hv.le
        _ = (2 : ℝ)^(M.tropicalRunWeight (u++t++v) q') := by
          rw [hpu,hqv,hw,hp'w,Real.rpow_add (by norm_num : (0 : ℝ)<2),
            Real.rpow_add (by norm_num : (0 : ℝ)<2)]
          ring
        _ ≤ _ := M.tropicalRunMass_le_wordMass _ q' hq'
    · have he : M.tropicalWordMass v=0 :=
        le_antisymm (le_of_not_gt hv) (M.tropicalWordMass_nonneg v)
      refine ⟨[],Nat.zero_le _,?_⟩
      rw [he,mul_zero]
      exact M.tropicalWordMass_nonneg _
  · have he : M.tropicalWordMass u=0 :=
      le_antisymm (le_of_not_gt hu) (M.tropicalWordMass_nonneg u)
    refine ⟨[],Nat.zero_le _,?_⟩
    rw [he,mul_zero,zero_mul]
    exact M.tropicalWordMass_nonneg _

/-- An outgoing legal edge at every state permits a legal extension
of any prescribed finite length from any specified state. -/
theorem exists_tropicalRun_length {b d : ℕ} (M : WeightedEdges b d)
    (hout : ∀ p : Fin d, ∃ (a : Fin b) (q : Fin d),
      (M.weight p a q).isSome = true) :
    ∀ k (p : Fin d), ∃ (w : List (Fin b))
      (q : Fin (w.length+1) → Fin d), w.length=k ∧ M.Legal w q ∧ q 0=p := by
  intro k
  induction k with
  | zero =>
      intro p
      refine ⟨[],fun _ => p,rfl,?_,rfl⟩
      intro i
      exact Fin.elim0 i
  | succ k ih =>
      intro p
      obtain ⟨a,r,ha⟩ := hout p
      obtain ⟨w,q,hw,hq,hq0⟩ := ih r
      refine ⟨a::w,runCons p q,?_,?_,runCons_zero p q⟩
      · rw [List.length_cons,hw]
      · apply cons_legal M a w p q _ hq
        rwa [hq0]

/-- The fixed-length extension bound needed in the lower Gibbs
cylinder estimate; it is valid for incomplete automata as well. -/
theorem tropicalWordMass_extension_lower {b d : ℕ} (M : WeightedEdges b d)
    (hout : ∀ p : Fin d, ∃ (a : Fin b) (q : Fin d),
      (M.weight p a q).isSome = true) (hb : 0<b) :
    ∃ B : ℝ, 0≤B ∧ ∀ (u : List (Fin b)) (k : ℕ),
      ∃ t : List (Fin b), t.length=k ∧
        (2 : ℝ)^(-B*(k : ℝ))*M.tropicalWordMass u≤
          M.tropicalWordMass (u++t) := by
  obtain ⟨B,hB,hbound⟩ := M.exists_tropicalEdgeBound
  refine ⟨B,hB,?_⟩
  intro u k
  by_cases hu : 0<M.tropicalWordMass u
  · obtain ⟨p,hp,hpu⟩ := M.exists_tropicalWordMass_run u hu
    obtain ⟨t,q,ht,hq,hq0⟩ :=
      M.exists_tropicalRun_length hout k (p (Fin.last u.length))
    obtain ⟨r,hr,_,_,hw⟩ := M.tropicalRun_join u t p q hp hq hq0.symm
    have hlow := (abs_le.mp (M.tropicalRunWeight_bound B hbound t q)).1
    rw [ht,← neg_mul] at hlow
    refine ⟨t,ht,?_⟩
    calc
      _ ≤ (2 : ℝ)^(M.tropicalRunWeight t q)*M.tropicalWordMass u :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlow) hu.le
      _ = (2 : ℝ)^(M.tropicalRunWeight (u++t) r) := by
        rw [hpu,hw,Real.rpow_add (by norm_num : (0 : ℝ)<2),mul_comm]
      _ ≤ _ := M.tropicalRunMass_le_wordMass _ r hr
  · have he : M.tropicalWordMass u=0 :=
      le_antisymm (le_of_not_gt hu) (M.tropicalWordMass_nonneg u)
    refine ⟨List.replicate k ⟨0,hb⟩,List.length_replicate,?_⟩
    rw [he,mul_zero]
    exact M.tropicalWordMass_nonneg _

end WeightedEdges
end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRun_join
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRun_cut
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWordMass_nonneg
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRunMass_le_wordMass
#print axioms Agafonov.Algthermo.WeightedEdges.exists_tropicalWordMass_run
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWordMass_eq_energy
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWordMass_append_le
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWordMass_connecting_lower
#print axioms Agafonov.Algthermo.WeightedEdges.exists_tropicalRun_length
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWordMass_extension_lower
