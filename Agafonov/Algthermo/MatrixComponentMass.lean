import Agafonov.Algthermo.ComponentGibbsEquilibria
import Agafonov.Algthermo.ConnectingPartitionBounds
import Mathlib.Data.Finset.Max

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- The matrix word mass on a component, with the empty word
normalized to one. A forbidden nonempty word retains zero mass. -/
def matrixComponentMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : ℝ :=
  if w=[] then 1 else matrixMass M w

theorem matrixComponentMass_nil {b d : ℕ} (M : WeightedEdges b d) :
    matrixComponentMass M []=1 := by simp [matrixComponentMass]

theorem matrixComponentMass_of_ne_nil {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (hw : w≠[]) :
    matrixComponentMass M w=matrixMass M w := if_neg hw

theorem matrixComponentMass_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : 0≤matrixComponentMass M w := by
  by_cases hw : w=[]
  · rw [hw,matrixComponentMass_nil]
    exact zero_le_one
  · rw [matrixComponentMass_of_ne_nil M w hw]
    exact matrixMass_nonneg M w

private theorem matrixRawMass_nil {b d : ℕ} (M : WeightedEdges b d) :
    matrixMass M []=(d : ℝ) := by
  simp [matrixMass,matrixMassFrom]

theorem matrixComponentMass_le_raw {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d) (w : List (Fin b)) :
    matrixComponentMass M w≤matrixMass M w := by
  by_cases hw : w=[]
  · rw [hw,matrixComponentMass_nil,matrixRawMass_nil]
    exact_mod_cast (Nat.succ_le_of_lt hd)
  · rw [matrixComponentMass_of_ne_nil M w hw]

/-- Normalizing the empty word does not change submultiplicativity. -/
theorem matrixComponentMass_append_le {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) :
    matrixComponentMass M (u++v)≤matrixComponentMass M u*matrixComponentMass M v := by
  by_cases hu : u=[]
  · rw [hu,List.nil_append,matrixComponentMass_nil,one_mul]
  · by_cases hv : v=[]
    · rw [hv,List.append_nil,matrixComponentMass_nil,mul_one]
    · have huv : u++v≠[] := fun h => hu (List.append_eq_nil_iff.mp h).1
      rw [matrixComponentMass_of_ne_nil M _ huv,
        matrixComponentMass_of_ne_nil M _ hu,matrixComponentMass_of_ne_nil M _ hv]
      exact matrixMass_append_le M u v

/-- Positive connecting entries imply the bounded connecting-word
estimate for the normalized component mass. -/
theorem matrixComponentMass_connecting {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d,∃ w : List (Fin b),0<matrixEntryMass M p w q) :
    ∃ L : ℕ,∃ C : ℝ,0<C ∧ ∀ u v : List (Fin b),
      ∃ t : List (Fin b),t.length≤L ∧
        C*matrixComponentMass M u*matrixComponentMass M v≤matrixComponentMass M (u++t++v) := by
  obtain ⟨L,C,hC,hc⟩ := matrixMass_connecting_lower M hd hconn
  let c := min C 1
  have hcpos : 0<c := lt_min_iff.mpr ⟨hC,zero_lt_one⟩
  refine ⟨L,c,hcpos,?_⟩
  intro u v
  by_cases hu : u=[]
  · subst u
    refine ⟨[],Nat.zero_le _,?_⟩
    simp only [List.nil_append,matrixComponentMass_nil,mul_one]
    calc
      c*matrixComponentMass M v≤1*matrixComponentMass M v :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (matrixComponentMass_nonneg M v)
      _ = _ := one_mul _
  · by_cases hv : v=[]
    · subst v
      refine ⟨[],Nat.zero_le _,?_⟩
      simp only [List.append_nil,matrixComponentMass_nil,mul_one]
      calc
        c*matrixComponentMass M u≤1*matrixComponentMass M u :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (matrixComponentMass_nonneg M u)
        _ = _ := one_mul _
    · obtain ⟨t,ht,h⟩ := hc u v
      have hword : u++t++v≠[] := by
        intro he
        exact hu (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1
      refine ⟨t,ht,?_⟩
      rw [matrixComponentMass_of_ne_nil M _ hu,matrixComponentMass_of_ne_nil M _ hv,
        matrixComponentMass_of_ne_nil M _ hword]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left C 1) (matrixMass_nonneg M u))
        (matrixMass_nonneg M v)).trans h

/-- An available outgoing edge at every state supplies a strictly
positive row mass at every prescribed word length. -/
theorem matrixMassFrom_pos_at_length {b d : ℕ} (M : WeightedEdges b d)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q) :
    ∀ k (p : Fin d),∃ w : List (Fin b),w.length=k ∧ 0<matrixMassFrom M p w := by
  intro k
  induction k with
  | zero =>
      intro p
      exact ⟨[],rfl,by change (0 : ℝ)<1; exact zero_lt_one⟩
  | succ k ih =>
      intro p
      obtain ⟨a,q,ha⟩ := hout p
      obtain ⟨w,hw,hpos⟩ := ih q
      refine ⟨a::w,by rw [List.length_cons,hw],?_⟩
      rw [matrixMassFrom]
      exact (mul_pos ha hpos).trans_le
        (Finset.single_le_sum
          (f:=fun r => matrixEdgeMass M p a r*matrixMassFrom M r w)
          (fun r _ => mul_nonneg (matrixEdgeMass_nonneg M p a r)
            (matrixMassFrom_nonneg M r w)) (Finset.mem_univ q))

/-- The mass through one prescribed intermediate state is bounded
by the unrestricted mass from the initial state. -/
theorem matrixMassFrom_append_ge {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) (p q : Fin d) :
    matrixEntryMass M p u q*matrixMassFrom M q v≤matrixMassFrom M p (u++v) := by
  rw [matrixMassFrom_eq_entrySum M v q,Finset.mul_sum,
    matrixMassFrom_eq_entrySum M (u++v) p]
  exact Finset.sum_le_sum (fun r _ => matrixEntryMass_append_ge M u v p q r)

/-- Bounded positive extensions exist uniformly over all starting
words, even when the component is not complete. Only finitely many
extension lengths are requested, so no asymptotic constant is needed. -/
theorem matrixComponentMass_boundedExtension {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q)
    (H : ℕ) :
    ∃ E : ℝ,0<E ∧ ∀ (u : List (Fin b)) (k : ℕ),k≤H →
      ∃ t : List (Fin b),t.length=k ∧
        E*matrixComponentMass M u≤matrixComponentMass M (u++t) := by
  have hex (p : Fin d) (k : Fin (H+1)) :
      ∃ w : List (Fin b),w.length=k.val ∧ 0<matrixMassFrom M p w :=
    matrixMassFrom_pos_at_length M hout k.val p
  choose w hw hwp using hex
  let f (z : Fin d × Fin (H+1)) := matrixMassFrom M z.1 (w z.1 z.2)
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ f
    ⟨(⟨0,hd⟩,⟨0,Nat.succ_pos H⟩),Finset.mem_univ _⟩
  let D : ℝ := (d : ℝ)^2
  have hD : 0<D := pow_pos (Nat.cast_pos.mpr hd) _
  have hf : 0<f z := hwp z.1 z.2
  let E := min (f z/D) 1
  refine ⟨E,lt_min_iff.mpr ⟨div_pos hf hD,zero_lt_one⟩,?_⟩
  intro u k hk
  by_cases hkzero : k=0
  · subst k
    refine ⟨[],rfl,?_⟩
    rw [List.append_nil]
    exact (mul_le_mul_of_nonneg_right (min_le_right (f z/D) 1)
      (matrixComponentMass_nonneg M u)).trans_eq (one_mul _)
  · obtain ⟨p,q,hentry⟩ := matrixMass_le_largeEntry M hd u
    let i : Fin (H+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    let t := w q i
    have ht : t.length=k := hw q i
    have htne : t≠[] := by
      intro he
      rw [he,List.length_nil] at ht
      exact hkzero ht.symm
    have hut : u++t≠[] := fun he => htne (List.append_eq_nil_iff.mp he).2
    have hrow : f z≤matrixMassFrom M q t := hz (q,i) (Finset.mem_univ _)
    have hdiv : matrixComponentMass M u/D≤matrixEntryMass M p u q := by
      apply (div_le_iff₀ hD).mpr
      rw [mul_comm]
      exact (matrixComponentMass_le_raw M hd u).trans hentry
    refine ⟨t,ht,?_⟩
    calc
      _ ≤ (f z/D)*matrixComponentMass M u :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (matrixComponentMass_nonneg M u)
      _ = (matrixComponentMass M u/D)*f z := by ring
      _ ≤ matrixEntryMass M p u q*matrixMassFrom M q t :=
        mul_le_mul hdiv hrow hf.le (matrixEntryMass_nonneg M u p q)
      _ ≤ matrixMassFrom M p (u++t) := matrixMassFrom_append_ge M u t p q
      _ ≤ matrixMass M (u++t) :=
        Finset.single_le_sum (f:=fun j => matrixMassFrom M j (u++t))
          (fun j _ => matrixMassFrom_nonneg M j (u++t)) (Finset.mem_univ p)
      _ = _ := (matrixComponentMass_of_ne_nil M _ hut).symm

theorem matrixComponentMass_pos_at_length {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q)
    (n : ℕ) :
    ∃ w : List (Fin b),w.length=n ∧ 0<matrixComponentMass M w := by
  obtain ⟨E,hE,hext⟩ := matrixComponentMass_boundedExtension M hd hout n
  obtain ⟨t,ht,h⟩ := hext [] n le_rfl
  rw [matrixComponentMass_nil,mul_one,List.nil_append] at h
  exact ⟨t,ht,hE.trans_le h⟩

/-- Every legal edge has positive matrix mass. -/
theorem matrixEdgeMass_pos_of_some {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (a : Fin b) (q : Fin d)
    (h : (M.weight p a q).isSome=true) :
    0<matrixEdgeMass M p a q := by
  cases he : M.weight p a q with
  | none => rw [he] at h; cases h
  | some x =>
      rw [matrixEdgeMass,he]
      exact Real.rpow_pos_of_pos (by norm_num) _

/-- Domination by a complete ambient automaton, for a restriction
whose edge masses are bounded by those on the embedded states. -/
theorem matrixComponentMass_le_energy {b d e : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (N : WeightedEdges b e) (ι : Fin e ↪ Fin d)
    (h : ∀ p a q,matrixEdgeMass N p a q≤matrixEdgeMass M (ι p) a (ι q))
    (w : List (Fin b)) :
    matrixComponentMass N w≤(2 : ℝ)^(M.energy .matrixProduct w) := by
  by_cases hw : w=[]
  · subst w
    rw [matrixComponentMass_nil]
    change (1 : ℝ)≤(2 : ℝ)^(0 : ℝ)
    rw [Real.rpow_zero]
  · rw [matrixComponentMass_of_ne_nil N w hw,
      ← matrixMass_eq_energyExponential M hM w hw]
    exact matrixMass_le_of_embedding M N ι h w

/-- Positive powers retain submultiplicativity and all connecting
and bounded-extension estimates, including at zero word masses. -/
theorem matrixComponentMass_power_suppliers {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d,∃ w : List (Fin b),0<matrixEntryMass M p w q)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q)
    (β : ℝ) (hβ : 0<β) :
    let ψ := fun w : List (Fin b) => (matrixComponentMass M w)^β
    (∀ w,0≤ψ w) ∧ ψ []=1 ∧
    (∀ u v,ψ (u++v)≤ψ u*ψ v) ∧
    (∀ n,0<connectingPartition ψ n) ∧
    ∃ L : ℕ,∃ C E : ℝ,0<C ∧ 0<E ∧
      (∀ u v,∃ t : List (Fin b),t.length≤L ∧ C*ψ u*ψ v≤ψ (u++t++v)) ∧
      (∀ (u : List (Fin b)) (k : ℕ),k≤2*L →
        ∃ t : List (Fin b),t.length=k ∧ E*ψ u≤ψ (u++t)) := by
  let φ := matrixComponentMass M
  let ψ := fun w : List (Fin b) => (φ w)^β
  have hφ (w : List (Fin b)) : 0≤φ w := matrixComponentMass_nonneg M w
  have hψ (w : List (Fin b)) : 0≤ψ w := Real.rpow_nonneg (hφ w) _
  refine ⟨hψ,?_,?_,?_,?_⟩
  · change (matrixComponentMass M [])^β=1
    rw [matrixComponentMass_nil,Real.one_rpow]
  · intro u v
    change (φ (u++v))^β≤(φ u)^β*(φ v)^β
    rw [← Real.mul_rpow (hφ u) (hφ v)]
    exact Real.rpow_le_rpow (hφ _) (matrixComponentMass_append_le M u v) hβ.le
  · intro n
    apply connectingPartition_pos ψ hψ n
    obtain ⟨w,hw,h⟩ := matrixComponentMass_pos_at_length M hd hout n
    exact ⟨w,hw,Real.rpow_pos_of_pos h β⟩
  · obtain ⟨L,C,hC,hc⟩ := matrixComponentMass_connecting M hd hconn
    obtain ⟨E,hE,he⟩ := matrixComponentMass_boundedExtension M hd hout (2*L)
    refine ⟨L,C^β,E^β,Real.rpow_pos_of_pos hC _,Real.rpow_pos_of_pos hE _,?_,?_⟩
    · intro u v
      obtain ⟨t,ht,h⟩ := hc u v
      refine ⟨t,ht,?_⟩
      change C^β*(φ u)^β*(φ v)^β≤(φ (u++t++v))^β
      rw [← Real.mul_rpow hC.le (hφ u),
        ← Real.mul_rpow (mul_nonneg hC.le (hφ u)) (hφ v)]
      exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg hC.le (hφ u)) (hφ v)) h hβ.le
    · intro u k hk
      obtain ⟨t,ht,h⟩ := he u k hk
      refine ⟨t,ht,?_⟩
      change E^β*(φ u)^β≤(φ (u++t))^β
      rw [← Real.mul_rpow hE.le (hφ u)]
      exact Real.rpow_le_rpow (mul_nonneg hE.le (hφ u)) h hβ.le

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixComponentMass_nil
#print axioms Agafonov.Algthermo.matrixComponentMass_of_ne_nil
#print axioms Agafonov.Algthermo.matrixComponentMass_nonneg
#print axioms Agafonov.Algthermo.matrixComponentMass_le_raw
#print axioms Agafonov.Algthermo.matrixComponentMass_append_le
#print axioms Agafonov.Algthermo.matrixComponentMass_connecting
#print axioms Agafonov.Algthermo.matrixMassFrom_pos_at_length
#print axioms Agafonov.Algthermo.matrixMassFrom_append_ge
#print axioms Agafonov.Algthermo.matrixComponentMass_boundedExtension
#print axioms Agafonov.Algthermo.matrixComponentMass_pos_at_length
#print axioms Agafonov.Algthermo.matrixEdgeMass_pos_of_some
#print axioms Agafonov.Algthermo.matrixComponentMass_le_energy
#print axioms Agafonov.Algthermo.matrixComponentMass_power_suppliers
