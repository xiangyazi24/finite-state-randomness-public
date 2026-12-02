import Agafonov.Algthermo.ConnectingCylinderBounds
import Agafonov.Algthermo.CyclicWordLaws
import Agafonov.Kamae1973.LimitProfiles
import Mathlib.Tactic.FieldSimp

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical Fin.NatCast
noncomputable section

/-- Finite-volume probability obtained by normalizing the given
nonnegative word mass at one length. -/
def massWordLaw {b : ℕ} (ψ : List (Fin b) → ℝ) (N : ℕ)
    (w : Fin N → Fin b) : ℝ :=
  ψ (List.ofFn w)/connectingPartition ψ N

private theorem massWordLaw_nonneg {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hZ : ∀ n,0<connectingPartition ψ n)
    (N : ℕ) (w : Fin N → Fin b) :
    0≤massWordLaw ψ N w :=
  div_nonneg (hψ _) (hZ N).le

private theorem massWordLaw_sum {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hZ : ∀ n,0<connectingPartition ψ n) (N : ℕ) :
    ∑ w, massWordLaw ψ N w=1 := by
  unfold massWordLaw
  rw [← Finset.sum_div]
  exact div_self (hZ N).ne'

/-- Periodically extend each sampled finite word and average its
cyclic starting phase. This is an actual stationary cylinder law. -/
def massCyclicFamily {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hZ : ∀ n,0<connectingPartition ψ n)
    (N : ℕ) [NeZero N] : BlockFamily (Fin b) :=
  cyclicBlockFamily (massWordLaw ψ N)
    (massWordLaw_nonneg ψ hψ hZ N) (massWordLaw_sum ψ hZ N)

/-- The projected cylinder probability at a specified cyclic phase. -/
def massPhaseLaw {b : ℕ} (ψ : List (Fin b) → ℝ) (N : ℕ) [NeZero N]
    (n : ℕ) (v : Fin n → Fin b) (k : ℕ) : ℝ :=
  projected_law (massWordLaw ψ N)
    (fun w => cyclicWordView w (k : Fin N) n) v

private theorem massPhaseLaw_nonneg {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hZ : ∀ n,0<connectingPartition ψ n)
    (N : ℕ) [NeZero N] (n : ℕ) (v : Fin n → Fin b) (k : ℕ) :
    0≤massPhaseLaw ψ N n v k :=
  projected_law_nonneg _ _ (massWordLaw_nonneg ψ hψ hZ N) v

private theorem massPhaseLaw_le_one {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hZ : ∀ n,0<connectingPartition ψ n)
    (N : ℕ) [NeZero N] (n : ℕ) (v : Fin n → Fin b) (k : ℕ) :
    massPhaseLaw ψ N n v k≤1 := by
  unfold massPhaseLaw projected_law
  calc
    _ ≤ ∑ w : Fin N → Fin b,massWordLaw ψ N w := by
      apply Finset.sum_le_sum
      intro w _
      split_ifs
      · exact le_rfl
      · exact massWordLaw_nonneg ψ hψ hZ N w
    _ = _ := massWordLaw_sum ψ hZ N

private theorem massTupleSum_split {b : ℕ} (n m : ℕ)
    (f : (Fin (n+m) → Fin b) → ℝ) :
    (∑ z, f z)=∑ x : Fin n → Fin b,∑ y : Fin m → Fin b,
      f (Fin.append x y) := by
  calc
    _ = ∑ z : (Fin n → Fin b) × (Fin m → Fin b),
        f (Fin.append z.1 z.2) :=
      (Fintype.sum_equiv (Fin.appendEquiv (α:=Fin b) n m)
        (fun z => f (Fin.append z.1 z.2)) f (by intro z; rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type]

/-- At a nonwrapping phase the selected middle tuple is exactly
the middle word in the three consecutive word decomposition. -/
private theorem cyclicWordView_middle {b k n r : ℕ} [NeZero (k+n+r)]
    (hk : k<k+n+r) (x : Fin k → Fin b) (v : Fin n → Fin b)
    (y : Fin r → Fin b) :
    cyclicWordView (Fin.append (Fin.append x v) y)
      (k : Fin (k+n+r)) n=v := by
  funext i
  change Fin.append (Fin.append x v) y
    ((k : Fin (k+n+r))+(i.val : Fin (k+n+r)))=v i
  have hindex :
      (k : Fin (k+n+r))+(i.val : Fin (k+n+r)) =
        (Fin.natAdd k i).castAdd r := by
    apply Fin.ext
    change ((k%(k+n+r))+(i.val%(k+n+r)))%(k+n+r)=k+i.val
    have hi' := i.isLt
    have hi : i.val<k+n+r := by omega
    have hki : k+i.val<k+n+r := by omega
    rw [Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hki]
  rw [hindex,Fin.append_left,Fin.append_right]

/-- The phase law at every nonwrapping position is the corresponding
cylinder sum divided by the finite-volume partition function. -/
theorem massPhaseLaw_eq_cylinder {b : ℕ} (ψ : List (Fin b) → ℝ)
    (N k n r : ℕ) [NeZero N] (hN : k+n+r=N) (hk : k<N)
    (v : Fin n → Fin b) :
    massPhaseLaw ψ N n v k=
      massCylinderSum ψ (List.ofFn v) k r/connectingPartition ψ N := by
  subst N
  let f (w : Fin (k+n+r) → Fin b) : ℝ :=
    if cyclicWordView w (k : Fin (k+n+r)) n=v then
      massWordLaw ψ (k+n+r) w else 0
  calc
    massPhaseLaw ψ (k+n+r) n v k = ∑ w, f w := by
      unfold massPhaseLaw projected_law
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : cyclicWordView w (k : Fin (k+n+r)) n = v
      · simp only [f,if_pos hw]
      · simp only [f,if_neg hw]
    _ = ∑ z : Fin (k+n) → Fin b,∑ y : Fin r → Fin b,
        f (Fin.append z y) := massTupleSum_split (k+n) r f
    _ = ∑ x : Fin k → Fin b,∑ z : Fin n → Fin b,∑ y : Fin r → Fin b,
        f (Fin.append (Fin.append x z) y) :=
      massTupleSum_split k n (fun z => ∑ y : Fin r → Fin b,f (Fin.append z y))
    _ = ∑ x : Fin k → Fin b,∑ z : Fin n → Fin b,∑ y : Fin r → Fin b,
        if z=v then ψ (List.ofFn x++List.ofFn z++List.ofFn y)/
          connectingPartition ψ (k+n+r) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro y _
      have hv := cyclicWordView_middle hk x z y
      by_cases hz : z = v
      · simp only [f,hv,if_pos hz,massWordLaw,List.ofFn_fin_append]
      · simp only [f,hv,if_neg hz]
    _ = ∑ x : Fin k → Fin b,∑ y : Fin r → Fin b,
        ψ (List.ofFn x++List.ofFn v++List.ofFn y)/
          connectingPartition ψ (k+n+r) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = (if v=v then ψ (List.ofFn x++List.ofFn v++List.ofFn y)/
            connectingPartition ψ (k+n+r) else 0) := by
          apply Finset.sum_eq_single v
          · intro z _ hz
            exact if_neg hz
          · intro hv
            exact (hv (Finset.mem_univ _)).elim
        _ = _ := if_pos rfl
    _ = _ := by
      unfold massCylinderSum
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_div]

private theorem massCyclicFamily_phaseSum {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hZ : ∀ n,0<connectingPartition ψ n)
    (N : ℕ) [NeZero N] (n : ℕ) (v : Fin n → Fin b) :
    (N : ℝ)*(massCyclicFamily ψ hψ hZ N).law n v=
      ∑ k ∈ Finset.range N,massPhaseLaw ψ N n v k := by
  have hNR : (N : ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  change (N : ℝ)*(∑ s : Fin N,(N : ℝ)⁻¹*
    projected_law (massWordLaw ψ N) (fun w => cyclicWordView w s n) v)=_
  rw [Finset.mul_sum]
  calc
    _ = ∑ s : Fin N,massPhaseLaw ψ N n v s.val := by
      apply Finset.sum_congr rfl
      intro s _
      unfold massPhaseLaw
      rw [Fin.cast_val_eq_self,← mul_assoc,mul_inv_cancel₀ hNR,one_mul]
    _ = _ := Fin.sum_univ_eq_sum_range (massPhaseLaw ψ N n v) N

private theorem shifted_mass_sum_le (f : ℕ → ℝ) (hf : ∀ k,0≤f k)
    (i R N : ℕ) (h : i+R≤N) :
    (∑ k ∈ Finset.range R,f (k+i))≤∑ k ∈ Finset.range N,f k := by
  calc
    _ = ∑ k ∈ Finset.range R,f (i+k) :=
      Finset.sum_congr rfl (fun k _ => congrArg f (Nat.add_comm k i))
    _ ≤ (∑ k ∈ Finset.range i,f k)+∑ k ∈ Finset.range R,f (i+k) :=
      le_add_of_nonneg_left (Finset.sum_nonneg (fun k _ => hf k))
    _ = ∑ k ∈ Finset.range (i+R),f k := (Finset.sum_range_add f i R).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (fun k _ _ => hf k)

private theorem massPhaseLaw_upper_uniform {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hsub : ∀ u v,ψ (u++v)≤ψ u*ψ v)
    (K : ℝ) (hK : 0<K)
    (hZ : ∀ n,1≤connectingPartition ψ n ∧ connectingPartition ψ n≤K)
    (N : ℕ) [NeZero N] (n : ℕ) (v : Fin n → Fin b)
    (k : ℕ) (hk : k<N) (hkn : k+n≤N) :
    massPhaseLaw ψ N n v k≤K*K*ψ (List.ofFn v) := by
  let r := N-(k+n)
  have he : k+n+r=N := by omega
  rw [massPhaseLaw_eq_cylinder ψ N k n r he hk v]
  apply (div_le_iff₀ (zero_lt_one.trans_le (hZ N).1)).mpr
  calc
    _ ≤ connectingPartition ψ k*ψ (List.ofFn v)*connectingPartition ψ r :=
      massCylinderSum_upper ψ hψ hsub (List.ofFn v) k r
    _ ≤ K*ψ (List.ofFn v)*K :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (hZ k).2 (hψ _)) (hZ r).2
        (connectingPartition_nonneg ψ hψ r) (mul_nonneg hK.le (hψ _))
    _ = (K*K*ψ (List.ofFn v))*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hZ N).1
      (mul_nonneg (mul_nonneg hK.le hK.le) (hψ _))

/-- The wraparound phases have total error at most n/N.
All other phases obey the same uniform upper Gibbs bound. -/
theorem massCyclicFamily_upper_uniform {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hsub : ∀ u v,ψ (u++v)≤ψ u*ψ v)
    (K : ℝ) (hK : 0<K)
    (hZ : ∀ n,1≤connectingPartition ψ n ∧ connectingPartition ψ n≤K)
    (N : ℕ) [NeZero N] (n : ℕ) (hn : n≤N) (v : Fin n → Fin b) :
    (massCyclicFamily ψ hψ (fun j => zero_lt_one.trans_le (hZ j).1) N).law n v
      ≤ K*K*ψ (List.ofFn v)+(n : ℝ)/(N : ℝ) := by
  let hpos (j : ℕ) : 0<connectingPartition ψ j :=
    zero_lt_one.trans_le (hZ j).1
  let f := massPhaseLaw ψ N n v
  let R := N-n
  let B := K*K*ψ (List.ofFn v)
  have hB : 0≤B := mul_nonneg (mul_nonneg hK.le hK.le) (hψ _)
  have hNR : 0<(N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsum : (∑ k ∈ Finset.range N,f k)≤(N : ℝ)*B+n := by
    have he : R+n=N := by omega
    calc
      _ = ∑ k ∈ Finset.range (R+n),f k :=
        congrArg (fun m => ∑ k ∈ Finset.range m,f k) he.symm
      _ = (∑ k ∈ Finset.range R,f k)+∑ k ∈ Finset.range n,f (R+k) :=
        Finset.sum_range_add f R n
      _ ≤ (∑ _k ∈ Finset.range R,B)+∑ _k ∈ Finset.range n,(1 : ℝ) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_range.mp hk
          exact massPhaseLaw_upper_uniform ψ hψ hsub K hK hZ N n v k
            (by omega) (by omega)
        · exact Finset.sum_le_sum (fun k _ => massPhaseLaw_le_one ψ hψ hpos N n v (R+k))
      _ = (R : ℝ)*B+n := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N n)) hB)
        (le_refl (n : ℝ))
  rw [← massCyclicFamily_phaseSum ψ hψ hpos N n v] at hsum
  have H : (N : ℝ)*(massCyclicFamily ψ hψ hpos N).law n v ≤
      (N : ℝ)*(B+(n : ℝ)/(N : ℝ)) := by
    calc
      _ ≤ (N : ℝ)*B+n := hsum
      _ = (N : ℝ)*(B+(n : ℝ)/(N : ℝ)) := by
        rw [mul_add,mul_comm (N : ℝ) ((n : ℝ)/(N : ℝ)),div_mul_cancel₀ _ hNR.ne']
  exact le_of_mul_le_mul_left H hNR

private theorem massPhaseLaw_offset_lower {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (K C E : ℝ) (hK : 0<K) (hC : 0<C) (hE : 0<E)
    (hZ : ∀ n,1≤connectingPartition ψ n ∧ connectingPartition ψ n≤K)
    (L : ℕ)
    (hconn : ∀ u v,∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (hext : ∀ (u : List (Fin b)) (j : ℕ),j≤2*L →
      ∃ t : List (Fin b),t.length=j ∧ E*ψ u≤ψ (u++t))
    (N : ℕ) [NeZero N] (k n r : ℕ) (hr : 0<r) (hN : k+n+2*L+r=N)
    (v : Fin n → Fin b) :
    E*C*C*ψ (List.ofFn v)/K≤
      ((L+1 : ℕ) : ℝ)*∑ i ∈ Finset.range (L+1),massPhaseLaw ψ N n v (k+i) := by
  let u := List.ofFn v
  let Z := connectingPartition ψ
  let f := massPhaseLaw ψ N n v
  have hpos (j : ℕ) : 0<Z j := zero_lt_one.trans_le (hZ j).1
  have hc : 0≤E*C*C := mul_nonneg (mul_nonneg hE.le hC.le) hC.le
  have hraw : E*C*C*ψ u≤((L+1 : ℕ) : ℝ)*∑ i ∈ Finset.range (L+1),
      massCylinderSum ψ u (k+i) (r+(2*L-i)) := by
    calc
      _ = E*C*C*1*ψ u*1 := by ring
      _ ≤ E*C*C*Z k*ψ u*Z r :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hZ k).1 hc) (hψ u))
          (hZ r).1 zero_le_one
          (mul_nonneg (mul_nonneg hc (hpos k).le) (hψ u))
      _ ≤ _ := massCylinderSum_connecting_lower ψ hψ L C E hC.le hE.le
        hconn hext u k r
  have he : (∑ i ∈ Finset.range (L+1),massCylinderSum ψ u (k+i) (r+(2*L-i))) =
      Z N*∑ i ∈ Finset.range (L+1),f (k+i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := massPhaseLaw_eq_cylinder ψ N (k+i) n (r+(2*L-i))
      (by omega) (by omega) v
    change f (k+i)=massCylinderSum ψ u (k+i) (r+(2*L-i))/Z N at h
    rw [h,mul_comm (Z N),div_mul_cancel₀ _ (hpos N).ne']
  have hnon : 0≤((L+1 : ℕ) : ℝ)*∑ i ∈ Finset.range (L+1),f (k+i) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _ =>
      massPhaseLaw_nonneg ψ hψ hpos N n v (k+i)))
  apply (div_le_iff₀ hK).mpr
  calc
    _ ≤ ((L+1 : ℕ) : ℝ)*∑ i ∈ Finset.range (L+1),
        massCylinderSum ψ u (k+i) (r+(2*L-i)) := hraw
    _ = (((L+1 : ℕ) : ℝ)*∑ i ∈ Finset.range (L+1),f (k+i))*Z N := by
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hZ N).2 hnon

/-- A uniform lower bound for sufficiently long cyclic averages.
Using only the first half of the available positions costs an
additional factor two independent of the cylinder length. -/
theorem massCyclicFamily_lower_uniform {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (K C E : ℝ) (hK : 0<K) (hC : 0<C) (hE : 0<E)
    (hZ : ∀ n,1≤connectingPartition ψ n ∧ connectingPartition ψ n≤K)
    (L : ℕ)
    (hconn : ∀ u v,∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (hext : ∀ (u : List (Fin b)) (j : ℕ),j≤2*L →
      ∃ t : List (Fin b),t.length=j ∧ E*ψ u≤ψ (u++t))
    (N : ℕ) [NeZero N] (n : ℕ) (hN : 2*(n+2*L)≤N) (v : Fin n → Fin b) :
    (E*C*C/(2*K*((L+1 : ℕ) : ℝ)^2))*ψ (List.ofFn v)≤
      (massCyclicFamily ψ hψ (fun j => zero_lt_one.trans_le (hZ j).1) N).law n v := by
  let hpos (j : ℕ) : 0<connectingPartition ψ j :=
    zero_lt_one.trans_le (hZ j).1
  let μ := massCyclicFamily ψ hψ hpos N
  let f := massPhaseLaw ψ N n v
  let R := N-(n+2*L)
  let D : ℝ := ((L+1 : ℕ) : ℝ)
  let A := E*C*C*ψ (List.ofFn v)/K
  have hA : 0≤A := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hE.le hC.le) hC.le) (hψ _)) hK.le
  have hD : 0<D := Nat.cast_pos.mpr (Nat.succ_pos L)
  have hNR : 0<(N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hf (k : ℕ) : 0≤f k := massPhaseLaw_nonneg ψ hψ hpos N n v k
  have hlocal (k : ℕ) (hk : k<R) :
      A≤D*∑ i ∈ Finset.range (L+1),f (k+i) := by
    let r := N-(k+n+2*L)
    exact massPhaseLaw_offset_lower ψ hψ K C E hK hC hE hZ L hconn hext
      N k n r (by omega) (by omega) v
  have hsum : (R : ℝ)*A≤D*D*((N : ℝ)*μ.law n v) := by
    calc
      _ = ∑ _k ∈ Finset.range R,A := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range R,D*∑ i ∈ Finset.range (L+1),f (k+i) :=
        Finset.sum_le_sum (fun k hk => hlocal k (Finset.mem_range.mp hk))
      _ = D*∑ k ∈ Finset.range R,∑ i ∈ Finset.range (L+1),f (k+i) := by
        rw [Finset.mul_sum]
      _ = D*∑ i ∈ Finset.range (L+1),∑ k ∈ Finset.range R,f (k+i) := by
        apply congrArg (fun a : ℝ => D*a)
        exact Finset.sum_comm
      _ ≤ D*∑ _i ∈ Finset.range (L+1),∑ k ∈ Finset.range N,f k := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact shifted_mass_sum_le f hf i R N (by omega)
      _ = D*D*((N : ℝ)*μ.law n v) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
          ← massCyclicFamily_phaseSum ψ hψ hpos N n v]
        change D*(D*((N : ℝ)*μ.law n v))=_
        ring
  have hhalf : (N : ℝ)/2≤(R : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
    rw [mul_comm]
    exact_mod_cast (show N≤2*R by omega)
  change (E*C*C/(2*K*D^2))*ψ (List.ofFn v)≤μ.law n v
  have H : (D^2*(N : ℝ))*((E*C*C/(2*K*D^2))*ψ (List.ofFn v)) ≤
      (D^2*(N : ℝ))*μ.law n v := by
    calc
      _ = ((N : ℝ)/2)*A := by
        dsimp [A]
        field_simp [hK.ne',hD.ne']
      _ ≤ (R : ℝ)*A := mul_le_mul_of_nonneg_right hhalf hA
      _ ≤ D*D*((N : ℝ)*μ.law n v) := hsum
      _ = _ := by ring
  exact le_of_mul_le_mul_left H (mul_pos (pow_pos hD 2) hNR)

/-- A nonnegative word mass with uniform partition bounds, bounded
connecting words and bounded positive extensions admits an actual
stationary two-sided Gibbs cylinder family. No completeness or
positivity of individual forbidden words is assumed. -/
theorem uniformPartition_exists_gibbsLaw {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hsub : ∀ u v,ψ (u++v)≤ψ u*ψ v)
    (K C E : ℝ) (hK : 0<K) (hC : 0<C) (hE : 0<E)
    (hZ : ∀ n,1≤connectingPartition ψ n ∧ connectingPartition ψ n≤K)
    (L : ℕ)
    (hconn : ∀ u v,∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (hext : ∀ (u : List (Fin b)) (j : ℕ),j≤2*L →
      ∃ t : List (Fin b),t.length=j ∧ E*ψ u≤ψ (u++t)) :
    ∃ μ : BlockFamily (Fin b),∃ a B : ℝ,0<a ∧ 0<B ∧
      ∀ n (v : Fin n → Fin b),a*ψ (List.ofFn v)≤μ.law n v ∧
        μ.law n v≤B*ψ (List.ofFn v) := by
  let hpos (j : ℕ) : 0<connectingPartition ψ j :=
    zero_lt_one.trans_le (hZ j).1
  let ν (k : ℕ) : BlockFamily (Fin b) := by
    letI : NeZero (k+1) := ⟨Nat.succ_ne_zero k⟩
    exact massCyclicFamily ψ hψ hpos (k+1)
  let a := E*C*C/(2*K*((L+1 : ℕ) : ℝ)^2)
  let B := K*K
  have ha : 0<a := div_pos (mul_pos (mul_pos hE hC) hC)
    (mul_pos (mul_pos (by norm_num) hK) (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos L)) _))
  obtain ⟨φ,hφ,μ,hlim⟩ := BlockFamily.exists_subseq_tendsto ν
  have hφ' : Tendsto (fun j : ℕ => φ j+1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).mono
      (fun j hj => hj.trans (Nat.le_succ (φ j)))
  refine ⟨μ,a,B,ha,mul_pos hK hK,?_⟩
  intro n v
  constructor
  · apply ge_of_tendsto (hlim n v)
    filter_upwards [hφ'.eventually (eventually_ge_atTop (2*(n+2*L)))] with j hj
    letI : NeZero (φ j+1) := ⟨Nat.succ_ne_zero (φ j)⟩
    exact massCyclicFamily_lower_uniform ψ hψ K C E hK hC hE hZ L hconn hext
      (φ j+1) n hj v
  · have hinv := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hφ')
    have herr : Tendsto (fun j : ℕ => (n : ℝ)/((φ j+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using hinv.const_mul (n : ℝ)
    have hu : Tendsto (fun j : ℕ => B*ψ (List.ofFn v)+(n : ℝ)/((φ j+1 : ℕ) : ℝ))
        atTop (𝓝 (B*ψ (List.ofFn v))) := by
      simpa only [add_zero] using (tendsto_const_nhds (x:=B*ψ (List.ofFn v))).add herr
    apply le_of_tendsto_of_tendsto (hlim n v) hu
    filter_upwards [hφ'.eventually (eventually_ge_atTop n)] with j hj
    letI : NeZero (φ j+1) := ⟨Nat.succ_ne_zero (φ j)⟩
    exact massCyclicFamily_upper_uniform ψ hψ hsub K hK hZ (φ j+1) n hj v

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.massPhaseLaw_eq_cylinder
#print axioms Agafonov.Algthermo.massCyclicFamily_upper_uniform
#print axioms Agafonov.Algthermo.massCyclicFamily_lower_uniform
#print axioms Agafonov.Algthermo.uniformPartition_exists_gibbsLaw
