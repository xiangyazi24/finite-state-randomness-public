import Agafonov.Algthermo.QuotaMacroCompiler
import Agafonov.Algthermo.AffinePhaseExtraction
import Agafonov.Algthermo.PairProfileObservations
import Agafonov.Algthermo.UniformProjection

/-!
# Affine rank tests from normal macro streams

Finite macro windows have the uniform product law. Quotient and
remainder place any output rank test in one such window, after a
finite shift of the parameter. The retained alignment offset is kept.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Removing a finite parameter shift preserves the limiting event
frequency. Only the two bounded endpoint counts are changed. -/
theorem quotaFrequency_removeShift (P Q : ℕ → Prop) (m : ℕ)
    (he : ∀ t,P (t+m) ↔ Q t) (z : ℝ)
    (h : Tendsto (frequency Q) atTop (𝓝 z)) :
    Tendsto (frequency P) atTop (𝓝 z) := by
  classical
  let count (R : ℕ → Prop) (n : ℕ) := ∑ t ∈ Finset.range n, (if R t then 1 else 0 : ℕ)
  have H (R : ℕ → Prop) : frequency R =
      fun n => (count R n : ℝ)/(n : ℝ) := by
    funext n
    change _ = (↑(∑ t ∈ Finset.range n, (if R t then 1 else 0 : ℕ)) : ℝ)/n
    rw [Finset.sum_boole]
    rfl
  rw [H] at h ⊢
  refine frequency_tendsto_of_bounded_difference _ _ (m : ℝ) z ?_ h
  intro n
  have hsplit : count P (m+n)=count P m+count Q n := by
    dsimp only [count]
    rw [Finset.sum_range_add]
    change count P m + _ = _
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have ht : P (m+t) ↔ Q t := by
      rw [Nat.add_comm m t]
      exact he t
    by_cases hq : Q t
    · rw [if_pos (ht.mpr hq), if_pos hq]
    · rw [if_neg (fun hp => hq (ht.mp hp)), if_neg hq]
  have hsplit' : count P (m+n)=count P n+
      ∑ t ∈ Finset.range m,(if P (n+t) then 1 else 0 : ℕ) := by
    dsimp only [count]
    rw [Nat.add_comm m n,Finset.sum_range_add]
  have hb (a : ℕ) :
      (∑ t ∈ Finset.range m,(if P (a+t) then 1 else 0 : ℕ)) ≤ m := by
    calc
      _ ≤ ∑ _t ∈ Finset.range m,(1 : ℕ) :=
        Finset.sum_le_sum (fun t _ => by split <;> omega)
      _ = m := by simp
  have hbase : count P m ≤ m := by simpa [count] using hb 0
  have hlo : (count P n : ℝ)-count Q n ≤ (m : ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show count P n ≤ m+count Q n by
      have Hn := hb n
      omega)
  have hhi : -(m : ℝ) ≤ (count P n : ℝ)-count Q n := by
    apply neg_le_sub_iff_le_add.mpr
    exact_mod_cast (show count Q n ≤ count P n+m by
      have Hn := hb n
      omega)
  exact abs_le.mpr ⟨hhi,hlo⟩

/-- A normal encoded product stream has the uniform finite law on
all the original coordinates of a positive-length macro window. -/
theorem quotaEncodedWindow_law {b : ℕ} (hb : 0 < b)
    {I : Type} [Fintype I]
    (e : (I → Fin b) ≃ Fin (b^Fintype.card I))
    (C : ℕ → I → Fin b) (hC : IsNormal (fun t => e (C t)))
    (m : ℕ) (hm : 0 < m) (w : Fin m × I → Fin b) :
    Tendsto (frequency (fun t =>
      (fun z : Fin m × I => C (t+z.1.val) z.2)=w)) atTop
      (𝓝 (((b : ℝ)^Fintype.card (Fin m × I))⁻¹)) := by
  let B := b^Fintype.card I
  let y : ℕ → Fin B := fun t => e (C t)
  let u : List (Fin B) := List.ofFn (fun j : Fin m => e (fun i => w (j,i)))
  have hu : u.length=m := List.length_ofFn
  have hB : 0 < B := Nat.pow_pos hb
  have hmono : StrictMono (fun _ : Fin 1 => (1 : ℕ)) := by
    intro i j hij
    have he : i = j := Subsingleton.elim i j
    subst j
    exact (lt_irrefl i hij).elim
  have hJ : JointNormal 1 y := normal_joint_singleton hB hC
  have hu' : u ≠ [] := List.length_pos_iff.mp (by rw [hu]; exact hm)
  have H₀ := hJ 1 (by decide) (by decide)
    (fun _ => 1) (fun _ => by decide) hmono (fun _ => 0) (fun _ => u) (fun _ => hu')
  have H : Tendsto (frequency (fun t : ℕ => ∃ n : ℕ,
        (n : ℤ)=(1 : ℤ)*(t : ℤ)+0 ∧
          prefixList (fun j => y (n+j)) u.length=u)) atTop
        (𝓝 (((B : ℝ)^u.length)⁻¹)) := by
    simpa only [Fin.forall_fin_one,Fin.sum_univ_one,Nat.cast_one] using H₀
  have he : (fun t : ℕ => ∃ n : ℕ,(n : ℤ)=(1 : ℤ)*(t : ℤ)+0 ∧
        prefixList (fun j => y (n+j)) u.length=u) =
      (fun t => (fun z : Fin m × I => C (t+z.1.val) z.2)=w) := by
    funext t
    apply propext
    constructor
    · rintro ⟨n,hn,hw⟩
      have hn' : n=t := by
        simp only [one_mul,add_zero] at hn
        exact_mod_cast hn
      subst n
      rw [hu] at hw
      have hw' : (fun j : Fin m => y (t+j.val))=
          (fun j : Fin m => e (fun i => w (j,i))) :=
        List.ofFn_injective hw
      funext z
      have hz := e.injective (congrFun hw' z.1)
      exact congrFun hz z.2
    · intro hw
      refine ⟨t,by simp,?_⟩
      rw [hu]
      apply congrArg List.ofFn
      funext j
      apply congrArg e
      funext i
      exact congrFun hw (j,i)
  rw [he,hu] at H
  have hpow : (B : ℝ)^m=(b : ℝ)^Fintype.card (Fin m × I) := by
    simp only [B,Nat.cast_pow,← pow_mul,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.mul_comm]
  rw [hpow] at H
  exact H

/-- Injectively choosing coordinates of a macro window gives the
uniform law on the chosen letters. -/
theorem quotaEncodedWindow_projection {b : ℕ} (hb : 0 < b)
    {I A : Type} [Fintype I] [Fintype A]
    (e : (I → Fin b) ≃ Fin (b^Fintype.card I))
    (C : ℕ → I → Fin b) (hC : IsNormal (fun t => e (C t)))
    (m : ℕ) (hm : 0 < m) (slot : A → Fin m × I)
    (hslot : Function.Injective slot) (a : A → Fin b) :
    Tendsto (frequency (fun t =>
      (fun j : A => C (t+(slot j).1.val) (slot j).2)=a)) atTop
      (𝓝 (((b : ℝ)^Fintype.card A)⁻¹)) := by
  classical
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let W : ℕ → (Fin m × I) → Fin b := fun t z => C (t+z.1.val) z.2
  have H (w : Fin m × I → Fin b) :
      Tendsto (frequency (fun t => W t=w)) atTop
        (𝓝 ((1 : ℝ)/(Fintype.card (Fin b) : ℝ)^Fintype.card (Fin m × I))) := by
    simpa only [Fintype.card_fin,one_div] using quotaEncodedWindow_law hb e C hC m hm w
  have ht := tendsto_uniform_projection slot hslot a
    (fun N w => frequency (fun t => W t=w) N) atTop H
  have E (N : ℕ) :
      (∑ w : Fin m × I → Fin b,
        if w ∘ slot=a then frequency (fun t => W t=w) N else 0) =
        frequency (fun t => W t ∘ slot=a) N := by
    calc
      _ = samplePushforward (fun w => frequency (fun t => W t=w) N)
          (fun w => w ∘ slot) a := by
        unfold samplePushforward
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w ∘ slot=a
        · simp only [if_pos hw]
        · simp only [if_neg hw]
      _ = _ := (observed_frequency_eq_pushforward W (fun w => w ∘ slot) a N).symm
  simp only [E,Fintype.card_fin,one_div] at ht
  exact ht

/-- A normal macro stream containing contiguous selected rank
blocks of widths a_i*K gives every affine test on those slopes.
The offsets may be negative and the initial selected count is arbitrary. -/
theorem quotaMacro_rankTest {b s : ℕ} (hb : 0 < b)
    (y : ℕ → Fin b) (a : Fin s → ℕ) (ha : ∀ i,0 < a i)
    (K base : ℕ) (hK : 0 < K)
    {I : Type} [Fintype I]
    (e : (I → Fin b) ≃ Fin (b^Fintype.card I))
    (C : ℕ → I → Fin b) (hC : IsNormal (fun t => e (C t)))
    (slot : (Σ i : Fin s,Fin (a i*K)) → I) (hslot : Function.Injective slot)
    (hmacro : ∀ t (i : Fin s) (j : Fin (a i*K)),
      C t (slot ⟨i,j⟩)=y (base+(a i*K)*t+j.val))
    (c : Fin s → ℤ) (w : Fin s → List (Fin b)) :
    Tendsto (frequency (fun t => ∀ i, ∃ n : ℕ,
      (n : ℤ)=(a i : ℤ)*(t : ℤ)+c i ∧
      prefixList (fun j => y (n+j)) (w i).length=w i))
      atTop (𝓝 (((b : ℝ)^(∑ i,(w i).length))⁻¹)) := by
  classical
  let P (t : ℕ) := ∀ i, ∃ n : ℕ,(n : ℤ)=(a i : ℤ)*(t : ℤ)+c i ∧
    prefixList (fun j => y (n+j)) (w i).length=w i
  change Tendsto (frequency P) atTop (𝓝 (((b : ℝ)^(∑ i,(w i).length))⁻¹))
  apply frequency_of_all_parameter_phases P K hK
  intro θ _hθ
  let d (i : Fin s) := a i*K
  have hd (i : Fin s) : 0 < d i := Nat.mul_pos (ha i) hK
  let c' (i : Fin s) : ℤ := (a i : ℤ)*(θ : ℤ)+c i-(base : ℤ)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_nonnegative_slope_bases d c' hd)
  let start (i : Fin s) : ℕ := ((d i : ℤ)*(m : ℤ)+c' i).toNat
  have hstart (i : Fin s) : (start i : ℤ)=(d i : ℤ)*(m : ℤ)+c' i :=
    Int.toNat_of_nonneg (hm m le_rfl i)
  let A := Σ i : Fin s,Fin (w i).length
  let off (z : A) := start z.1+z.2.val
  let q (z : A) := off z/d z.1
  let R := (∑ z : A,q z)+1
  have hR : 0 < R := Nat.succ_pos _
  have hq (z : A) : q z < R := by
    have H : q z ≤ ∑ t : A,q t :=
      Finset.single_le_sum (fun t _ => Nat.zero_le (q t)) (Finset.mem_univ z)
    dsimp only [R]
    omega
  let probe (z : A) : Fin R × I :=
    (⟨q z,hq z⟩,slot ⟨z.1,⟨off z%d z.1,Nat.mod_lt _ (hd z.1)⟩⟩)
  have hprobe : Function.Injective probe := by
    rintro ⟨i,j⟩ ⟨l,k⟩ H
    have he := hslot (congrArg Prod.snd H)
    have hi : i=l := congrArg Sigma.fst he
    subst l
    have hr : off ⟨i,j⟩%d i=off ⟨i,k⟩%d i :=
      congrArg (fun z : Σ i : Fin s,Fin (a i*K) => z.2.val) he
    have hq' : q ⟨i,j⟩=q ⟨i,k⟩ := congrArg (fun z : Fin R × I => z.1.val) H
    have hdiv (z : A) : d z.1*q z+off z%d z.1=off z :=
      Nat.div_add_mod (off z) (d z.1)
    have h₁ := hdiv ⟨i,j⟩
    have h₂ := hdiv ⟨i,k⟩
    change d i*q ⟨i,j⟩+off ⟨i,j⟩%d i=off ⟨i,j⟩ at h₁
    change d i*q ⟨i,k⟩+off ⟨i,k⟩%d i=off ⟨i,k⟩ at h₂
    rw [hq',hr] at h₁
    have hof : off ⟨i,j⟩=off ⟨i,k⟩ := h₁.symm.trans h₂
    change start i+j.val=start i+k.val at hof
    have hj : j=k := Fin.ext (by omega)
    subst k
    rfl
  let target (z : A) : Fin b := (w z.1).get z.2
  let E (t : ℕ) := (fun z : A => C (t+(probe z).1.val) (probe z).2)=target
  have hcard : Fintype.card A=∑ i,(w i).length := by simp [A]
  have hE : Tendsto (frequency E) atTop
      (𝓝 (((b : ℝ)^(∑ i,(w i).length))⁻¹)) := by
    unfold E
    rw [← hcard]
    exact quotaEncodedWindow_projection hb e C hC R hR probe hprobe target
  have haddr (t : ℕ) (i : Fin s) :
      (a i : ℤ)*(((t+m)*K+θ : ℕ) : ℤ)+c i =
        ((base+d i*t+start i : ℕ) : ℤ) := by
    push_cast
    rw [hstart]
    dsimp only [d,c']
    push_cast
    ring
  have hread (t : ℕ) (z : A) :
      C (t+(probe z).1.val) (probe z).2 =
        y (base+d z.1*t+start z.1+z.2.val) := by
    change C (t+q z) (slot ⟨z.1,⟨off z%d z.1,Nat.mod_lt _ (hd z.1)⟩⟩)=_
    rw [hmacro]
    apply congrArg y
    change base+d z.1*(t+q z)+off z%d z.1 =
      base+d z.1*t+start z.1+z.2.val
    have H : d z.1*q z+off z%d z.1=off z :=
      Nat.div_add_mod (off z) (d z.1)
    change d z.1*q z+off z%d z.1=start z.1+z.2.val at H
    rw [Nat.mul_add]
    omega
  refine quotaFrequency_removeShift (fun t => P (t*K+θ)) E m ?_
    (((b : ℝ)^(∑ i,(w i).length))⁻¹) hE
  intro t
  constructor
  · intro H
    funext z
    obtain ⟨n,hn,hw⟩ := H z.1
    have hn' : n=base+d z.1*t+start z.1 := by
      have hi := hn.trans (haddr t z.1)
      exact_mod_cast hi
    subst n
    have hw' : (fun j : Fin (w z.1).length =>
        y (base+d z.1*t+start z.1+j.val))=(w z.1).get :=
      List.ofFn_injective (hw.trans (List.ofFn_get _).symm)
    rw [hread]
    exact congrFun hw' z.2
  · intro H i
    refine ⟨base+d i*t+start i,(haddr t i).symm,?_⟩
    change List.ofFn (fun j : Fin (w i).length =>
      y (base+d i*t+start i+j.val))=w i
    calc
      _ = List.ofFn (w i).get := by
        apply congrArg List.ofFn
        funext j
        have H' := congrFun H ⟨i,j⟩
        change C (t+(probe ⟨i,j⟩).1.val) (probe ⟨i,j⟩).2 =
          target ⟨i,j⟩ at H'
        rw [hread] at H'
        exact H'
      _ = w i := List.ofFn_get _

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.quotaFrequency_removeShift
#print axioms Agafonov.Algthermo.quotaEncodedWindow_law
#print axioms Agafonov.Algthermo.quotaEncodedWindow_projection
#print axioms Agafonov.Algthermo.quotaMacro_rankTest
