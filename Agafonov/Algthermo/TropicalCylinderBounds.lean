import Agafonov.Algthermo.ConnectingPartitionBounds

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

/-- Sum of the masses of all extensions of a prescribed word by
exactly the indicated number of letters. -/
def tropicalMassExtensionSum {b : ℕ} (ψ : List (Fin b) → ℝ)
    (u : List (Fin b)) (n : ℕ) : ℝ :=
  ∑ v : Fin n → Fin b, ψ (u ++ List.ofFn v)

/-- Unnormalized cylinder mass with prescribed lengths on both
sides of the cylinder. No wraparound is included. -/
def tropicalMassCylinderSum {b : ℕ} (ψ : List (Fin b) → ℝ)
    (u : List (Fin b)) (n m : ℕ) : ℝ :=
  ∑ v : Fin n → Fin b, ∑ w : Fin m → Fin b,
    ψ (List.ofFn v ++ u ++ List.ofFn w)

private theorem tropicalMassWordSum_split {b : ℕ}
    (f : List (Fin b) → ℝ) (n m : ℕ) :
    (∑ w : Fin (n+m) → Fin b, f (List.ofFn w)) =
      ∑ u : Fin n → Fin b, ∑ v : Fin m → Fin b,
        f (List.ofFn u ++ List.ofFn v) := by
  calc
    _ = ∑ z : (Fin n → Fin b) × (Fin m → Fin b),
        f (List.ofFn (Fin.append z.1 z.2)) :=
      (Fintype.sum_equiv (Fin.appendEquiv (α:=Fin b) n m)
        (fun z => f (List.ofFn (Fin.append z.1 z.2)))
        (fun w => f (List.ofFn w)) (by intro z; rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [List.ofFn_fin_append]

private theorem tropicalMassExtensionSum_split {b : ℕ}
    (ψ : List (Fin b) → ℝ) (u : List (Fin b)) (n m : ℕ) :
    tropicalMassExtensionSum ψ u (n+m) =
      ∑ v : Fin n → Fin b, tropicalMassExtensionSum ψ (u++List.ofFn v) m := by
  unfold tropicalMassExtensionSum
  simpa only [List.append_assoc] using
    tropicalMassWordSum_split (fun v => ψ (u++v)) n m

private theorem tropicalMassCylinderSum_split_left {b : ℕ}
    (ψ : List (Fin b) → ℝ) (u : List (Fin b)) (n i m : ℕ) :
    tropicalMassCylinderSum ψ u (n+i) m =
      ∑ x : Fin n → Fin b, ∑ t : Fin i → Fin b,
        tropicalMassExtensionSum ψ (List.ofFn x++List.ofFn t++u) m := by
  exact tropicalMassWordSum_split (fun v => tropicalMassExtensionSum ψ (v++u) m) n i

theorem tropicalMassCylinderSum_nonneg {b : ℕ}
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w, 0≤ψ w)
    (u : List (Fin b)) (n m : ℕ) :
    0≤tropicalMassCylinderSum ψ u n m :=
  Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ =>
    hψ (List.ofFn v ++ u ++ List.ofFn w)))

/-- Submultiplicativity bounds a cylinder by the product of its
own mass and the two exterior partition sums. -/
theorem tropicalMassCylinderSum_upper {b : ℕ}
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w,0≤ψ w)
    (hsub : ∀ u v, ψ (u++v)≤ψ u*ψ v)
    (u : List (Fin b)) (n m : ℕ) :
    tropicalMassCylinderSum ψ u n m≤
      connectingPartition ψ n*ψ u*connectingPartition ψ m := by
  unfold tropicalMassCylinderSum
  calc
    _ ≤ ∑ x : Fin n → Fin b, ∑ y : Fin m → Fin b,
        ψ (List.ofFn x)*ψ u*ψ (List.ofFn y) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      exact (hsub (List.ofFn x++u) (List.ofFn y)).trans
        (mul_le_mul_of_nonneg_right (hsub (List.ofFn x) u) (hψ _))
    _ = _ := by
      unfold connectingPartition
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]

private theorem tropicalConnectorMassSum_lower {b : ℕ}
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w,0≤ψ w)
    (L : ℕ) (C : ℝ)
    (hconn : ∀ u v, ∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (u v : List (Fin b)) :
    C*ψ u*ψ v≤∑ i ∈ Finset.range (L+1),
      ∑ t : Fin i → Fin b, ψ (u++List.ofFn t++v) := by
  obtain ⟨t,ht,h⟩ := hconn u v
  calc
    _ ≤ ψ (u++t++v) := h
    _ = ψ (u++List.ofFn t.get++v) := by rw [List.ofFn_get]
    _ ≤ ∑ z : Fin t.length → Fin b,ψ (u++List.ofFn z++v) :=
      Finset.single_le_sum (f:=fun z => ψ (u++List.ofFn z++v))
        (fun z _ => hψ (u ++ List.ofFn z ++ v)) (Finset.mem_univ t.get)
    _ ≤ _ := Finset.single_le_sum
      (f:=fun i : ℕ => ∑ z : Fin i → Fin b,ψ (u++List.ofFn z++v))
      (fun i _ => Finset.sum_nonneg (fun z : Fin i → Fin b => fun _ =>
        hψ (u ++ List.ofFn z ++ v)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- A bounded connecting word followed by a bounded extension gives
a lower bound at one prescribed total extension length. The factor
L+1 accounts for the possible lengths of the connecting word. -/
theorem tropicalMassExtensionSum_connecting_lower {b : ℕ}
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w,0≤ψ w)
    (L : ℕ) (C E : ℝ) (hE : 0≤E)
    (hconn : ∀ u v,∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (hext : ∀ (u : List (Fin b)) (k : ℕ), k≤2*L →
      ∃ t : List (Fin b),t.length=k ∧ E*ψ u≤ψ (u++t))
    (u : List (Fin b)) (m D : ℕ) (hD : L≤D) (hD' : D≤2*L) :
    E*C*ψ u*connectingPartition ψ m≤
      ((L+1 : ℕ) : ℝ)*tropicalMassExtensionSum ψ u (m+D) := by
  let F (v : Fin m → Fin b) (i : ℕ) (t : Fin i → Fin b) : ℝ :=
    tropicalMassExtensionSum ψ (u++List.ofFn t++List.ofFn v) (D-i)
  have hF (v : Fin m → Fin b) (i : ℕ) (t : Fin i → Fin b) :
      0≤F v i t := Finset.sum_nonneg (fun z _ =>
        hψ (u ++ List.ofFn t ++ List.ofFn v ++ List.ofFn z))
  have hpoint (v : Fin m → Fin b) :
      E*C*ψ u*ψ (List.ofFn v)≤
        ∑ i ∈ Finset.range (L+1), ∑ t : Fin i → Fin b, F v i t := by
    obtain ⟨t,ht,h⟩ := hconn u (List.ofFn v)
    obtain ⟨z,hz,hpad⟩ := hext (u++t++List.ofFn v) (D-t.length) (by omega)
    have hpad' : E*ψ (u++t++List.ofFn v)≤F v t.length t.get := by
      calc
        _ ≤ ψ (u++t++List.ofFn v++z) := hpad
        _ = ψ (u++List.ofFn t.get++List.ofFn v++List.ofFn z.get) := by
          rw [List.ofFn_get,List.ofFn_get]
        _ ≤ tropicalMassExtensionSum ψ (u++List.ofFn t.get++List.ofFn v) z.length :=
          Finset.single_le_sum
            (f:=fun w : Fin z.length → Fin b =>
              ψ (u++List.ofFn t.get++List.ofFn v++List.ofFn w))
            (fun w _ => hψ (u ++ List.ofFn t.get ++ List.ofFn v ++ List.ofFn w))
            (Finset.mem_univ z.get)
        _ = F v t.length t.get :=
          congrArg (tropicalMassExtensionSum ψ (u++List.ofFn t.get++List.ofFn v)) hz
    calc
      _ = E*(C*ψ u*ψ (List.ofFn v)) := by ring
      _ ≤ E*ψ (u++t++List.ofFn v) := mul_le_mul_of_nonneg_left h hE
      _ ≤ F v t.length t.get := hpad'
      _ ≤ ∑ z : Fin t.length → Fin b,F v t.length z :=
        Finset.single_le_sum (f:=F v t.length) (fun z _ => hF v _ z)
          (Finset.mem_univ t.get)
      _ ≤ _ := Finset.single_le_sum
        (f:=fun i : ℕ => ∑ z : Fin i → Fin b,F v i z)
        (fun i _ => Finset.sum_nonneg (fun z _ => hF v i z))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hsplit (i : ℕ) (hi : i≤L) :
      (∑ v : Fin m → Fin b,∑ t : Fin i → Fin b,F v i t)=
        tropicalMassExtensionSum ψ u (m+D) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ t : Fin i → Fin b,
          tropicalMassExtensionSum ψ (u++List.ofFn t) (m+(D-i)) := by
        apply Finset.sum_congr rfl
        intro t _
        exact (tropicalMassExtensionSum_split ψ (u++List.ofFn t) m (D-i)).symm
      _ = tropicalMassExtensionSum ψ u (i+(m+(D-i))) :=
        (tropicalMassExtensionSum_split ψ u i (m+(D-i))).symm
      _ = _ := congrArg (tropicalMassExtensionSum ψ u) (by omega)
  calc
    _ = ∑ v : Fin m → Fin b,E*C*ψ u*ψ (List.ofFn v) := by
      unfold connectingPartition
      rw [Finset.mul_sum]
    _ ≤ ∑ v : Fin m → Fin b,
        ∑ i ∈ Finset.range (L+1),∑ t : Fin i → Fin b,F v i t :=
      Finset.sum_le_sum (fun v _ => hpoint v)
    _ = ∑ i ∈ Finset.range (L+1),
        ∑ v : Fin m → Fin b,∑ t : Fin i → Fin b,F v i t := Finset.sum_comm
    _ = ∑ _i ∈ Finset.range (L+1),tropicalMassExtensionSum ψ u (m+D) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hsplit i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Two bounded connecting words and a bounded extension supply a
lower cylinder sum at a common total word length. The first offset
is summed explicitly, and the second has at most L+1 choices. -/
theorem tropicalMassCylinderSum_connecting_lower {b : ℕ}
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w,0≤ψ w)
    (L : ℕ) (C E : ℝ) (hC : 0≤C) (hE : 0≤E)
    (hconn : ∀ u v,∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (hext : ∀ (u : List (Fin b)) (k : ℕ), k≤2*L →
      ∃ t : List (Fin b),t.length=k ∧ E*ψ u≤ψ (u++t))
    (u : List (Fin b)) (n m : ℕ) :
    E*C*C*connectingPartition ψ n*ψ u*connectingPartition ψ m≤
      ((L+1 : ℕ) : ℝ)*∑ i ∈ Finset.range (L+1),
        tropicalMassCylinderSum ψ u (n+i) (m+(2*L-i)) := by
  let Z := connectingPartition ψ
  let F (x : Fin n → Fin b) (i : ℕ) (t : Fin i → Fin b) : ℝ :=
    tropicalMassExtensionSum ψ (List.ofFn x++List.ofFn t++u) (m+(2*L-i))
  have hpoint (x : Fin n → Fin b) :
      E*C*C*ψ (List.ofFn x)*ψ u*Z m≤
        ((L+1 : ℕ) : ℝ)*∑ i ∈ Finset.range (L+1),
          ∑ t : Fin i → Fin b,F x i t := by
    have H := tropicalConnectorMassSum_lower ψ hψ L C hconn (List.ofFn x) u
    have hZ : 0≤Z m := connectingPartition_nonneg ψ hψ m
    calc
      _ = (E*C*Z m)*(C*ψ (List.ofFn x)*ψ u) := by ring
      _ ≤ (E*C*Z m)*∑ i ∈ Finset.range (L+1),
          ∑ t : Fin i → Fin b,ψ (List.ofFn x++List.ofFn t++u) :=
        mul_le_mul_of_nonneg_left H (mul_nonneg (mul_nonneg hE hC) hZ)
      _ = ∑ i ∈ Finset.range (L+1),∑ t : Fin i → Fin b,
          E*C*ψ (List.ofFn x++List.ofFn t++u)*Z m := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ ≤ ∑ i ∈ Finset.range (L+1),∑ t : Fin i → Fin b,
          ((L+1 : ℕ) : ℝ)*F x i t := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        apply Finset.sum_le_sum
        intro t _
        exact tropicalMassExtensionSum_connecting_lower ψ hψ L C E hE hconn hext
          (List.ofFn x++List.ofFn t++u) m (2*L-i) (by omega) (by omega)
      _ = _ := by simp only [Finset.mul_sum]
  calc
    _ = ∑ x : Fin n → Fin b,E*C*C*ψ (List.ofFn x)*ψ u*Z m := by
      change E*C*C*(∑ x : Fin n → Fin b,ψ (List.ofFn x))*ψ u*Z m = _
      rw [Finset.mul_sum (Finset.univ : Finset (Fin n → Fin b))
        (fun x => ψ (List.ofFn x)) (E*C*C),Finset.sum_mul,Finset.sum_mul]
    _ ≤ ∑ x : Fin n → Fin b,((L+1 : ℕ) : ℝ)*
        ∑ i ∈ Finset.range (L+1),∑ t : Fin i → Fin b,F x i t :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = ((L+1 : ℕ) : ℝ)*
        ∑ x : Fin n → Fin b,∑ i ∈ Finset.range (L+1),
          ∑ t : Fin i → Fin b,F x i t := by rw [Finset.mul_sum]
    _ = ((L+1 : ℕ) : ℝ)*
        ∑ i ∈ Finset.range (L+1),∑ x : Fin n → Fin b,
          ∑ t : Fin i → Fin b,F x i t := by
      apply congrArg (fun r : ℝ => ((L+1 : ℕ) : ℝ)*r)
      exact Finset.sum_comm
    _ = _ := by
      apply congrArg (fun r : ℝ => ((L+1 : ℕ) : ℝ)*r)
      apply Finset.sum_congr rfl
      intro i _
      exact (tropicalMassCylinderSum_split_left ψ u n i (m+(2*L-i))).symm

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.tropicalMassCylinderSum_nonneg
#print axioms Agafonov.Algthermo.tropicalMassCylinderSum_upper
#print axioms Agafonov.Algthermo.tropicalMassExtensionSum_connecting_lower
#print axioms Agafonov.Algthermo.tropicalMassCylinderSum_connecting_lower
