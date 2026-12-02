import Agafonov.Algthermo.AffineProbeProfiles
import Agafonov.Algthermo.AffineCycleBoundedness
import Agafonov.Algthermo.UniformProjection
import Agafonov.Algthermo.SortedSlopeGroups

/-!
# Affine tests and oblivious multi-head gambling

A finite parameter shift places all window origins in the natural
numbers and makes every slower origin precede each faster origin.
A common phase period then makes room for capture and target
wagers. Uniformity of these enlarged windows implies the original
test by projection and finite-phase recombination.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

noncomputable section

private theorem affineFrequency_of_shift (P : ℕ → Prop) (B : ℕ) (z : ℝ)
    (H : Tendsto (frequency (fun t => P (t+B))) atTop (𝓝 z)) :
    Tendsto (frequency P) atTop (𝓝 z) := by
  classical
  rw [show frequency P = (fun n => (affineEventCount P n : ℝ)/n) from
    funext (frequency_eq_affineEventCount P)]
  have hlim : Tendsto (fun n : ℕ => (affineEventCount (fun t => P (t+B)) n : ℝ)/n)
      atTop (𝓝 z) :=
    H.congr (frequency_eq_affineEventCount (fun t => P (t+B)))
  refine frequency_tendsto_of_bounded_difference _ _ (B : ℝ) z ?_ hlim
  intro n
  have hsplit : affineEventCount P (B+n) =
      affineEventCount P B + affineEventCount (fun t => P (t+B)) n := by
    unfold affineEventCount
    rw [Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.add_comm B t]
  have hsplit' : affineEventCount P (B+n) =
      affineEventCount P n + affineEventCount (fun t => P (t+n)) B := by
    unfold affineEventCount
    rw [Nat.add_comm B n, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.add_comm n t]
  have bound (Q : ℕ → Prop) : affineEventCount Q B ≤ B := by
    unfold affineEventCount
    calc
      _ ≤ ∑ _t ∈ Finset.range B, (1 : ℕ) :=
        Finset.sum_le_sum (fun t _ => by split <;> omega)
      _ = B := by simp
  have hbase := bound P
  have htail := bound (fun t => P (t+n))
  have hlo : -(B : ℝ) ≤
      (affineEventCount P n : ℝ) - affineEventCount (fun t => P (t+B)) n := by
    apply neg_le_sub_iff_le_add.mpr
    exact_mod_cast (show affineEventCount (fun t => P (t+B)) n ≤
      affineEventCount P n + B by omega)
  have hhi : (affineEventCount P n : ℝ) -
      affineEventCount (fun t => P (t+B)) n ≤ B := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show affineEventCount P n ≤
      (B + affineEventCount (fun t => P (t+B)) n) by omega)
  exact abs_le.mpr ⟨hlo,hhi⟩

/-- A single parameter translation makes all affine starts large
enough for capture and orders them with an arbitrary fixed gap. -/
theorem affineSeparated_origins {r : ℕ} (a : Fin r → ℕ) (c : Fin r → ℤ)
    (ha : ∀ i, 0 < a i) (hm : StrictMono a) (d : ℕ) :
    ∃ B : ℕ, ∃ C : Fin r → ℕ,
      (∀ i, (C i : ℤ) = (a i : ℤ) * (B : ℤ) + c i) ∧
      (∀ i, d ≤ C i) ∧ ∀ i j, i < j → C i + d ≤ C j := by
  classical
  let slope (z : Fin r × Fin r) : ℕ :=
    if z.1 < z.2 then a z.2 - a z.1 else 1
  let offset (z : Fin r × Fin r) : ℤ :=
    c z.2 - c z.1 - (d : ℤ)
  have hpositive (z : Fin r × Fin r) : 0 < slope z := by
    by_cases hz : z.1 < z.2
    · simp only [slope, if_pos hz]
      exact Nat.sub_pos_of_lt (hm hz)
    · simp [slope,hz]
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (eventually_nonnegative_slope_bases a (fun i => c i - (d : ℤ)) ha)
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    (eventually_nonnegative_slope_bases slope offset hpositive)
  let T := max B D
  let C : Fin r → ℕ := fun i => ((a i : ℤ) * (T : ℤ) + c i).toNat
  have hnonneg (i : Fin r) : 0 ≤ (a i : ℤ) * (T : ℤ) + c i := by
    have H := hB T (le_max_left B D) i
    have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    omega
  have hcast (i : Fin r) : (C i : ℤ) = (a i : ℤ) * (T : ℤ) + c i :=
    Int.toNat_of_nonneg (hnonneg i)
  refine ⟨T,C,hcast,?_,?_⟩
  · intro i
    have H := hB T (le_max_left B D) i
    have hd : (d : ℤ) ≤ (C i : ℤ) := by
      rw [hcast]
      omega
    exact_mod_cast hd
  · intro i j hij
    have H := hD T (le_max_right B D) (i,j)
    change 0 ≤ (slope (i,j) : ℤ) * (T : ℤ) + offset (i,j) at H
    simp only [slope,offset,if_pos hij] at H
    rw [Nat.cast_sub (hm hij).le, sub_mul] at H
    have he : (C i : ℤ) + (d : ℤ) ≤ (C j : ℤ) := by
      rw [hcast i,hcast j]
      omega
    exact_mod_cast he

/-- Uniformity of the encoded full block sample gives uniformity of
all shorter prescribed windows by injective projection of cells. -/
theorem affineBlockSample_projected_limit {b r d : ℕ} (hb : 0 < b)
    (x : ℕ → Fin b) (a c : Fin r → ℕ) (w : Fin r → List (Fin b))
    (hw : ∀ i, (w i).length ≤ d)
    (H : ∀ v, Tendsto (frequency (fun t => affineBlockSample d x a c t = v))
      atTop (𝓝 ((((b ^ d : ℕ) : ℝ) ^ r)⁻¹))) :
    Tendsto (frequency (fun t => ∀ i,
      prefixList (fun j => x (c i + t*a i + j)) (w i).length = w i))
      atTop (𝓝 (((b : ℝ) ^ (∑ i, (w i).length))⁻¹)) := by
  classical
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let I := Σ i : Fin r, Fin (w i).length
  let J := Fin r × Fin d
  let slot : I → J := fun v => (v.1, ⟨v.2.val,v.2.isLt.trans_le (hw v.1)⟩)
  have hinj : Function.Injective slot := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hi : i=j := congrArg Prod.fst he
    subst j
    have huv : u=v := Fin.ext (congrArg (fun z : J => z.2.val) he)
    subst v
    rfl
  let target : I → Fin b := fun v => (w v.1).get v.2
  let y : ℕ → J → Fin b := fun t v => x (c v.1 + t*a v.1 + v.2.val)
  have hfull (v : J → Fin b) :
      Tendsto (frequency (fun t => y t=v)) atTop
        (𝓝 ((1 : ℝ)/(Fintype.card (Fin b) : ℝ)^Fintype.card J)) := by
    let z : Fin r → Fin (b^d) := fun i => affineBlockCode b d (fun j => v (i,j))
    have hevent : (fun t => affineBlockSample d x a c t=z) = (fun t => y t=v) := by
      funext t
      apply propext
      constructor
      · intro ht
        funext q
        have h := (affineBlockCode b d).injective (congrFun ht q.1)
        exact congrFun h q.2
      · intro ht
        funext i
        apply congrArg (affineBlockCode b d)
        funext j
        exact congrFun ht (i,j)
    have h := H z
    rw [hevent] at h
    have he : ((((b ^ d : ℕ) : ℝ) ^ r)⁻¹) =
        (1 : ℝ)/(Fintype.card (Fin b) : ℝ)^Fintype.card J := by
      simp only [J,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,← pow_mul,one_div]
      rw [Nat.mul_comm d r]
    rw [he] at h
    exact h
  have hproj := tendsto_uniform_projection slot hinj target
    (fun N v => frequency (fun t => y t=v) N) atTop hfull
  have freq_eq (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
      frequency P N = ((Finset.range N).filter P).card / (N : ℝ) := by
    unfold frequency
    have E : @Finset.filter ℕ P (Classical.decPred P) (Finset.range N) =
        (Finset.range N).filter P := by
      ext t
      simp only [Finset.mem_filter]
    rw [E]
  have hsums (N : ℕ) :
      (∑ v : J → Fin b, if v ∘ slot=target then
        frequency (fun t => y t=v) N else 0) =
        frequency (fun t => y t ∘ slot=target) N := by
    conv_lhs =>
      enter [2, v, 2]
      rw [freq_eq]
    rw [freq_eq]
    exact (projected_sample_frequency slot target y N).symm
  have hlim := hproj.congr hsums
  have hcard : Fintype.card I = ∑ i, (w i).length := by
    simp [I]
  have hevent : (fun t => y t ∘ slot=target) =
      (fun t => ∀ i, prefixList (fun j => x (c i+t*a i+j)) (w i).length=w i) := by
    funext t
    apply propext
    constructor
    · intro H' i
      change List.ofFn (fun j : Fin (w i).length => x (c i+t*a i+j.val))=w i
      calc
        _ = List.ofFn (w i).get :=
          congrArg List.ofFn (funext (fun j => congrFun H' (⟨i,j⟩ : I)))
        _ = _ := List.ofFn_get (w i)
    · intro H'
      funext q
      have heq : List.ofFn (fun j : Fin (w q.1).length =>
          x (c q.1+t*a q.1+j.val)) = List.ofFn (w q.1).get :=
        (H' q.1).trans (List.ofFn_get (w q.1)).symm
      exact congrFun (List.ofFn_inj.mp heq) q.2
  rw [hevent, hcard, Fintype.card_fin, one_div] at hlim
  exact hlim

/-- Absence of cofinal exponential gain implies every joint affine
test, at its original offsets, word lengths, and arbitrary cutoffs. -/
theorem jointNormal_of_no_affineGain {b h : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b)
    (hno : ¬ ∃ t q, ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h-1),
      ExponentialGain (G.normalizedCapital x)) :
    JointNormal h x := by
  classical
  intro r _ hrh a ha hm c w _
  let P : ℕ → Prop := fun t => ∀ i, ∃ n : ℕ,
    (n : ℤ) = (a i : ℤ)*(t : ℤ)+c i ∧
      prefixList (fun j => x (n+j)) (w i).length=w i
  let z := (((b : ℝ) ^ (∑ i, (w i).length))⁻¹)
  change Tendsto (frequency P) atTop (𝓝 z)
  let d := (∑ i, (w i).length)+1
  have hd : 0 < d := Nat.succ_pos _
  have hw (i : Fin r) : (w i).length ≤ d := by
    have H : (w i).length ≤ ∑ j : Fin r, (w j).length :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (w j).length) (Finset.mem_univ i)
    exact H.trans (Nat.le_succ _)
  obtain ⟨B,C,hC,hmin,hsep⟩ := affineSeparated_origins a c ha hm d
  let R := d+d
  have hR : 0 < R := by omega
  apply affineFrequency_of_shift P B z
  apply frequency_of_all_parameter_phases (fun t => P (t+B)) R hR z
  intro s _
  let A : Fin r → ℕ := fun i => a i*R
  let D : Fin r → ℕ := fun i => C i+a i*s
  have hA : StrictMono A := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_right (hm hij) hR
  have hstride (i : Fin r) : d+d ≤ A i := Nat.le_mul_of_pos_left R (ha i)
  have hD (i : Fin r) : d ≤ D i := (hmin i).trans (Nat.le_add_right _ _)
  have hgap (i j : Fin r) (hij : i<j) : D i+d ≤ D j := by
    have H := hsep i j hij
    have H' := Nat.mul_le_mul_right s (hm hij).le
    change C i+a i*s+d ≤ C j+a j*s
    omega
  have hU := affineBlockSample_uniform_of_no_gain hb hrh hd x A D hA
    hstride hD hgap hno
  have hL := affineBlockSample_projected_limit (by omega : 0 < b) x A D w hw hU
  have haddress (i : Fin r) (t : ℕ) :
      ((D i+t*A i : ℕ) : ℤ) =
        (a i : ℤ)*((t*R+s+B : ℕ) : ℤ)+c i := by
    dsimp only [D,A]
    push_cast
    rw [hC]
    ring
  have hevent : (fun t => ∀ i,
      prefixList (fun j => x (D i+t*A i+j)) (w i).length=w i) =
      (fun t => P (t*R+s+B)) := by
    funext t
    apply propext
    constructor
    · intro H i
      exact ⟨D i+t*A i,haddress i t,H i⟩
    · intro H i
      obtain ⟨n,hn,hword⟩ := H i
      have he : n=D i+t*A i := by
        exact_mod_cast hn.trans (haddress i t).symm
      rw [he] at hword
      exact hword
  rw [hevent] at hL
  exact hL

/-- A failed affine test yields an oblivious gambler using exactly the
allowed number of trailing heads, with cofinal exponential capital. -/
theorem affineGain_of_not_jointNormal {b h : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hn : ¬ JointNormal h x) :
    ∃ t q, ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h-1),
      ExponentialGain (G.normalizedCapital x) := by
  classical
  by_cases H : ∃ t q, ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h-1),
      ExponentialGain (G.normalizedCapital x)
  · exact H
  · exact (hn (jointNormal_of_no_affineGain hb x H)).elim

/-- Joint affine normality, full fixed-head predimension, and bounded
capital are equivalent; a failed test gives exponential gain. -/
theorem affineGambling : AffineGamblingStatement := by
  intro b h hb hh x
  refine ⟨⟨jointNormal_dimH_eq_one hb hh x,?_⟩,⟨?_,?_⟩,
    affineGain_of_not_jointNormal hb x⟩
  · intro hd
    by_cases H : JointNormal h x
    · exact H
    · obtain ⟨t,q,G,hgain⟩ := affineGain_of_not_jointNormal hb x H
      have hlt := dimH_lt_one_of_exponentialGain hb hh G x hgain
      rw [hd] at hlt
      exact ((lt_irrefl (1 : ℝ)) hlt).elim
  · intro H t q G
    exact jointNormal_bddAbove_capital hb (by omega) x H G
  · intro H
    by_cases hnormal : JointNormal h x
    · exact hnormal
    · obtain ⟨t,q,G,hgain⟩ := affineGain_of_not_jointNormal hb x hnormal
      exact (exponentialGain_not_bddAbove hgain (H t q G)).elim

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.affineSeparated_origins
#print axioms Agafonov.Algthermo.affineBlockSample_projected_limit
#print axioms Agafonov.Algthermo.jointNormal_of_no_affineGain
#print axioms Agafonov.Algthermo.affineGain_of_not_jointNormal
#print axioms Agafonov.Algthermo.affineGambling
