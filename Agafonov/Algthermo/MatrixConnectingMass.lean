import Agafonov.Algthermo.MatrixRunEnergy
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint-resolved matrix word masses

Matrix entries compose across concatenation. Positive connections
between states supply a bounded connecting-word lower bound, and
state embeddings preserve domination of nonnegative word masses.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

/-- Matrix word mass with both endpoints prescribed. Unlike the
all-endpoints energy, the empty word retains the identity matrix. -/
def matrixEntryMass {b d : ℕ} (M : WeightedEdges b d) :
    Fin d → List (Fin b) → Fin d → ℝ
  | p, [], q => if p = q then 1 else 0
  | p, a :: w, q =>
      ∑ r : Fin d, matrixEdgeMass M p a r * matrixEntryMass M r w q

theorem matrixEntryMass_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p q : Fin d) :
    0 ≤ matrixEntryMass M p w q := by
  induction w generalizing p with
  | nil =>
      by_cases h : p=q
      · simp [matrixEntryMass,h]
      · simp [matrixEntryMass,h]
  | cons a w ih =>
      rw [matrixEntryMass]
      exact Finset.sum_nonneg (fun r _ =>
        mul_nonneg (matrixEdgeMass_nonneg M p a r) (ih r))

/-- Summing the endpoint-resolved word masses recovers the original
mass from a fixed initial state. -/
theorem matrixMassFrom_eq_entrySum {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : Fin d) :
    matrixMassFrom M p w = ∑ q : Fin d, matrixEntryMass M p w q := by
  induction w generalizing p with
  | nil => simp [matrixMassFrom,matrixEntryMass]
  | cons a w ih =>
      simp only [matrixMassFrom,matrixEntryMass]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [ih r,Finset.mul_sum]

theorem matrixMass_eq_entrySum {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    matrixMass M w = ∑ p : Fin d, ∑ q : Fin d, matrixEntryMass M p w q := by
  unfold matrixMass
  exact Finset.sum_congr rfl (fun p _ => matrixMassFrom_eq_entrySum M w p)

/-- Exact matrix multiplication across a word concatenation. -/
theorem matrixEntryMass_append {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) (p q : Fin d) :
    matrixEntryMass M p (u++v) q =
      ∑ r : Fin d, matrixEntryMass M p u r * matrixEntryMass M r v q := by
  induction u generalizing p with
  | nil => simp [matrixEntryMass,ite_mul]
  | cons a u ih =>
      simp only [List.cons_append,matrixEntryMass]
      simp_rw [ih,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- One chosen intermediate state provides a lower bound for the
entire concatenated entry. -/
theorem matrixEntryMass_append_ge {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) (p r q : Fin d) :
    matrixEntryMass M p u r * matrixEntryMass M r v q ≤
      matrixEntryMass M p (u++v) q := by
  rw [matrixEntryMass_append]
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (matrixEntryMass_nonneg M u p j)
      (matrixEntryMass_nonneg M v j q)) (Finset.mem_univ r)

/-- An entry corresponding to an actual legal state tuple is positive. -/
theorem matrixEntryMass_pos_of_legal {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    ∀ q : Fin (w.length+1) → Fin d, M.Legal w q →
      0 < matrixEntryMass M (q 0) w (q (Fin.last w.length)) := by
  induction w with
  | nil =>
      intro q _
      have he : (0 : Fin (0+1)) = Fin.last 0 := Fin.ext rfl
      change 0 < matrixEntryMass M (q 0) [] (q (Fin.last 0))
      rw [← he]
      simp [matrixEntryMass]
  | cons a w ih =>
      intro q hq
      let r : Fin (w.length+1) → Fin d := fun i => q i.succ
      have hr : M.Legal w r := by
        intro i
        exact hq i.succ
      have htail := ih r hr
      have hhead : (M.weight (q 0) a (r 0)).isSome = true :=
        hq (0 : Fin (w.length+1))
      have hp : 0 < matrixEdgeMass M (q 0) a (r 0) := by
        cases h : M.weight (q 0) a (r 0) with
        | none => rw [h] at hhead; cases hhead
        | some x =>
            rw [matrixEdgeMass,h]
            exact Real.rpow_pos_of_pos (by norm_num) _
      change 0 < matrixEntryMass M (q 0) (a::w) (r (Fin.last w.length))
      rw [matrixEntryMass]
      exact (mul_pos hp htail).trans_le
        (Finset.single_le_sum
          (fun j _ => mul_nonneg (matrixEdgeMass_nonneg M (q 0) a j)
            (matrixEntryMass_nonneg M w j (r (Fin.last w.length))))
          (Finset.mem_univ (r 0)))

/-- Each entry is bounded by the all-endpoints word mass. -/
theorem matrixEntryMass_le_mass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p q : Fin d) :
    matrixEntryMass M p w q ≤ matrixMass M w := by
  rw [matrixMass_eq_entrySum]
  calc
    _ ≤ ∑ j : Fin d, matrixEntryMass M p w j :=
      Finset.single_le_sum (fun j _ => matrixEntryMass_nonneg M w p j)
        (Finset.mem_univ q)
    _ ≤ _ := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (fun j _ => matrixEntryMass_nonneg M w i j))
      (Finset.mem_univ p)

/-- At least one entry carries a fraction of at least the reciprocal
of the square of the state count of the all-endpoints mass. -/
theorem matrixMass_le_largeEntry {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d) (w : List (Fin b)) :
    ∃ p q : Fin d, matrixMass M w ≤
      (d : ℝ)^2 * matrixEntryMass M p w q := by
  let f (z : Fin d × Fin d) := matrixEntryMass M z.1 w z.2
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ f
    ⟨(⟨0,hd⟩,⟨0,hd⟩),Finset.mem_univ _⟩
  refine ⟨z.1,z.2,?_⟩
  rw [matrixMass_eq_entrySum]
  calc
    _ ≤ ∑ _p : Fin d, ∑ _q : Fin d, f z := by
      apply Finset.sum_le_sum
      intro p _
      exact Finset.sum_le_sum (fun q _ => hz (p,q) (Finset.mem_univ _))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        pow_two,mul_assoc,f]

/-- If every ordered state pair is connected by a positive word
entry, a bounded connecting word gives a uniform multiplicative
lower bound. The empty word and zero-mass words are allowed. -/
theorem matrixMass_connecting_lower {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d, ∃ w : List (Fin b), 0<matrixEntryMass M p w q) :
    ∃ L : ℕ, ∃ C : ℝ, 0<C ∧
      ∀ u v : List (Fin b), ∃ t : List (Fin b),
        t.length≤L ∧ C*matrixMass M u*matrixMass M v≤matrixMass M (u++t++v) := by
  choose w hw using hconn
  let f (z : Fin d × Fin d) := matrixEntryMass M z.1 (w z.1 z.2) z.2
  let L := ∑ p : Fin d, ∑ q : Fin d, (w p q).length
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ f
    ⟨(⟨0,hd⟩,⟨0,hd⟩),Finset.mem_univ _⟩
  let D : ℝ := (d : ℝ)^2
  have hD : 0<D := pow_pos (Nat.cast_pos.mpr hd) _
  have hδ : 0<f z := hw z.1 z.2
  refine ⟨L,f z/(D*D),div_pos hδ (mul_pos hD hD),?_⟩
  intro u v
  obtain ⟨p,q,hu⟩ := matrixMass_le_largeEntry M hd u
  obtain ⟨r,s,hv⟩ := matrixMass_le_largeEntry M hd v
  let t := w q r
  have ht : t.length≤L := by
    calc
      _ ≤ ∑ j : Fin d, (w q j).length :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (w q j).length) (Finset.mem_univ r)
      _ ≤ L := Finset.single_le_sum
        (fun i _ => Nat.zero_le (∑ j : Fin d, (w i j).length)) (Finset.mem_univ q)
  have htMass : f z≤matrixEntryMass M q t r := hz (q,r) (Finset.mem_univ _)
  have hu' : matrixMass M u/D≤matrixEntryMass M p u q := by
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm]
    exact hu
  have hv' : matrixMass M v/D≤matrixEntryMass M r v s := by
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm]
    exact hv
  refine ⟨t,ht,?_⟩
  calc
    _ = (matrixMass M u/D)*f z*(matrixMass M v/D) := by
      field_simp [hD.ne']
    _ ≤ matrixEntryMass M p u q * matrixEntryMass M q t r *
        matrixEntryMass M r v s := by
      apply mul_le_mul
      · exact mul_le_mul hu' htMass hδ.le (matrixEntryMass_nonneg M u p q)
      · exact hv'
      · exact div_nonneg (matrixMass_nonneg M v) hD.le
      · exact mul_nonneg (matrixEntryMass_nonneg M u p q)
          (matrixEntryMass_nonneg M t q r)
    _ ≤ matrixEntryMass M p (u++t) r * matrixEntryMass M r v s :=
      mul_le_mul_of_nonneg_right (matrixEntryMass_append_ge M u t p q r)
        (matrixEntryMass_nonneg M v r s)
    _ ≤ matrixEntryMass M p (u++t++v) s :=
      matrixEntryMass_append_ge M (u++t) v p r s
    _ ≤ _ := matrixEntryMass_le_mass M _ p s

/-- An embedding of finite state spaces can only increase a sum of
nonnegative weights when the ambient states are also allowed. -/
private theorem embedded_sum_le {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (f : J → ℝ) (hf : ∀ j, 0≤f j) :
    (∑ i : I, f (e i)) ≤ ∑ j : J, f j := by
  calc
    _ = ∑ j ∈ (Finset.univ : Finset I).map e, f j := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hf j)

/-- Restricting the states and reducing edge masses does not
increase the word mass from an embedded initial state. -/
theorem matrixMassFrom_le_of_embedding {b d e : ℕ}
    (M : WeightedEdges b d) (N : WeightedEdges b e)
    (ι : Fin e ↪ Fin d)
    (h : ∀ p a q, matrixEdgeMass N p a q≤matrixEdgeMass M (ι p) a (ι q))
    (w : List (Fin b)) (p : Fin e) :
    matrixMassFrom N p w≤matrixMassFrom M (ι p) w := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons a w ih =>
      simp only [matrixMassFrom]
      calc
        _ ≤ ∑ q : Fin e, matrixEdgeMass M (ι p) a (ι q) *
            matrixMassFrom M (ι q) w := by
          apply Finset.sum_le_sum
          intro q _
          exact mul_le_mul (h p a q) (ih q) (matrixMassFrom_nonneg N q w)
            (matrixEdgeMass_nonneg M (ι p) a (ι q))
        _ ≤ _ := embedded_sum_le ι
          (fun q => matrixEdgeMass M (ι p) a q * matrixMassFrom M q w)
          (fun q => mul_nonneg (matrixEdgeMass_nonneg M (ι p) a q)
            (matrixMassFrom_nonneg M q w))

/-- The mass of any embedded component is at most the full mass,
including when the component does not accept the word. -/
theorem matrixMass_le_of_embedding {b d e : ℕ}
    (M : WeightedEdges b d) (N : WeightedEdges b e)
    (ι : Fin e ↪ Fin d)
    (h : ∀ p a q, matrixEdgeMass N p a q≤matrixEdgeMass M (ι p) a (ι q))
    (w : List (Fin b)) :
    matrixMass N w≤matrixMass M w := by
  unfold matrixMass
  calc
    _ ≤ ∑ p : Fin e, matrixMassFrom M (ι p) w :=
      Finset.sum_le_sum (fun p _ => matrixMassFrom_le_of_embedding M N ι h w p)
    _ ≤ _ := embedded_sum_le ι (fun p => matrixMassFrom M p w)
      (fun p => matrixMassFrom_nonneg M p w)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixEntryMass_nonneg
#print axioms Agafonov.Algthermo.matrixMassFrom_eq_entrySum
#print axioms Agafonov.Algthermo.matrixMass_eq_entrySum
#print axioms Agafonov.Algthermo.matrixEntryMass_append
#print axioms Agafonov.Algthermo.matrixEntryMass_append_ge
#print axioms Agafonov.Algthermo.matrixEntryMass_pos_of_legal
#print axioms Agafonov.Algthermo.matrixEntryMass_le_mass
#print axioms Agafonov.Algthermo.matrixMass_le_largeEntry
#print axioms Agafonov.Algthermo.matrixMass_connecting_lower
#print axioms Agafonov.Algthermo.matrixMassFrom_le_of_embedding
#print axioms Agafonov.Algthermo.matrixMass_le_of_embedding
