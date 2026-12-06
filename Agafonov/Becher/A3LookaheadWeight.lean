module
public import Agafonov.Becher.A3Lookahead
@[expose] public section

/-!
# Stationary weights of full buffers

Álvarez, Becher and Carton (2019), Lemma 10. Incoming refill
pairs are reindexed by their consumed letter and successor buffer.
A stationary law has uniform mass on active buffers and may
concentrate on a fixed inactive buffer.
-/

namespace Agafonov.Becher.A3

open scoped BigOperators Matrix Classical

/-! ## Incoming refill mass (Lemma 10) -/

private theorem refill_pair_bijective {α : Type} {k : ℕ} (hk : 0 < k) :
    Function.Bijective (fun t : (Fin k → α) × α =>
      (t.1 ⟨0,hk⟩,refill t.1 t.2)) := by
  constructor
  · rintro ⟨U,c⟩ ⟨V,d⟩ h
    have hh : U ⟨0,hk⟩ = V ⟨0,hk⟩ := congrArg Prod.fst h
    have hr : refill U c = refill V d := congrArg Prod.snd h
    apply Prod.ext
    · funext i
      by_cases hi : i.val = 0
      · have he : i = ⟨0,hk⟩ := Fin.ext hi
        rw [he]
        exact hh
      · have hil := i.isLt
        let j : Fin k := ⟨i.val-1,by omega⟩
        have hj : j.val + 1 < k := by
          change i.val - 1 + 1 < k
          omega
        have he : (⟨j.val+1,hj⟩ : Fin k) = i := by
          apply Fin.ext
          change i.val - 1 + 1 = i.val
          omega
        have hv := congrFun hr j
        simp only [refill,dite_eq_left hj,he] at hv
        exact hv
    · let j : Fin k := ⟨k-1,by omega⟩
      have hj : j.val+1 = k := by
        change k-1+1 = k
        omega
      have hv := congrFun hr j
      rw [refill_last U c j hj,refill_last V d j hj] at hv
      exact hv
  · rintro ⟨c,W⟩
    refine ⟨(pathBuffer [c] W,W ⟨k-1,by omega⟩),?_⟩
    apply Prod.ext
    · exact pathBuffer_head hk c [] W
    · have h := pathBuffer_refill hk c [] W
      rw [pathBuffer_nil] at h
      exact h

/-- Reindex the incoming buffer/letter pairs, without specializing
the decidability of any indicator predicate. -/
private theorem sum_refill_reindex {α : Type} [Fintype α] {k : ℕ}
    (hk : 0 < k) (F : α → (Fin k → α) → ℝ) :
    (∑ U : Fin k → α, ∑ c : α, F (U ⟨0,hk⟩) (refill U c)) =
      ∑ c : α, ∑ V : Fin k → α, F c V := by
  classical
  let e : ((Fin k → α) × α) ≃ (α × (Fin k → α)) :=
    Equiv.ofBijective (fun t => (t.1 ⟨0,hk⟩,refill t.1 t.2))
      (refill_pair_bijective hk)
  calc
    _ = ∑ t : (Fin k → α) × α, F (t.1 ⟨0,hk⟩) (refill t.1 t.2) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ t : α × (Fin k → α), F t.1 t.2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

/-- Equal truth conditions give equal masses, even when their
decidability instances differ. -/
private theorem refillWeight_ite_congr {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (z : ℝ) :
    (if P then z else 0) = (if Q then z else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

/-- The incoming refill mass reduces to the consumed-letter mass.
Use the actual finite alphabet in the indicator sums. -/
private theorem sum_refill {a k : ℕ} {Q : Type} (hk : 0 < k)
    (W : Fin k → Fin a) (f : Fin a → Q) (r : Q) (z : ℝ) :
    (∑ U : Fin k → Fin a, ∑ c : Fin a,
      (if f (U ⟨0,hk⟩) = r ∧ refill U c = W then z else 0)) =
      ∑ c : Fin a, if f c = r then z else 0 := by
  classical
  let F : Fin a → (Fin k → Fin a) → ℝ :=
    fun c V => if f c = r ∧ V = W then z else 0
  calc
    _ = ∑ U : Fin k → Fin a, ∑ c : Fin a, F (U ⟨0,hk⟩) (refill U c) := by
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr rfl
      intro c _
      exact refillWeight_ite_congr
        (Iff.rfl : (f (U ⟨0,hk⟩) = r ∧ refill U c = W) ↔
          (f (U ⟨0,hk⟩) = r ∧ refill U c = W)) z
    _ = ∑ c : Fin a, ∑ V : Fin k → Fin a, F c V :=
      sum_refill_reindex hk F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_eq_single W]
      · change (if f c = r ∧ W = W then z else 0) =
          (if f c = r then z else 0)
        exact refillWeight_ite_congr
          (show (f c = r ∧ W = W) ↔ f c = r from
            ⟨fun h => h.1, fun h => ⟨h,rfl⟩⟩) z
      · intro V _ hV
        change (if f c = r ∧ V = W then z else 0) = 0
        exact ite_eq_right (fun h => hV h.2)
      · intro hW
        exact (hW (Finset.mem_univ W)).elim

/-- A left-reading row has no contribution from right-tagged letters.
The table is exposed only in the two pointwise target equations. -/
private theorem kernel_left_letters {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (p r : Q) (f : Fin a → Q)
    (ht : M.table p = .inl f) :
    M.kernel p r = ∑ c : Fin a, (if f c = r then (a : ℝ)⁻¹ else 0) := by
  classical
  have hd : M.degree p = a := by
    change (match M.table p with
      | .inl _ => a
      | .inr _ => b) = a
    rw [ht]
  rw [CompleteDriver.kernel_letter_sum M p r, Fintype.sum_sum_type, hd]
  have hz : (∑ c : Fin b,
      (if M.target p (.inr c) = some r then (a : ℝ)⁻¹ else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have hc : M.target p (.inr c) = none := by
      rw [M.target_eq_table_match p (.inr c), ht]
    apply ite_eq_right
    intro he
    have hn : (none : Option Q) = some r := hc.symm.trans he
    cases hn
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro c _
  have hc : M.target p (.inl c) = some (f c) := by
    rw [M.target_eq_table_match p (.inl c), ht]
  have he : M.target p (.inl c) = some r ↔ f c = r :=
    ⟨fun h => Option.some.inj (hc.symm.trans h),
      fun h => hc.trans (congrArg some h)⟩
  exact refillWeight_ite_congr he ((a : ℝ)⁻¹)

/-- A right-reading row has no contribution from left-tagged letters. -/
private theorem kernel_right_letters {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (p r : Q) (f : Fin b → Q)
    (ht : M.table p = .inr f) :
    M.kernel p r = ∑ c : Fin b, (if f c = r then (b : ℝ)⁻¹ else 0) := by
  classical
  have hd : M.degree p = b := by
    change (match M.table p with
      | .inl _ => a
      | .inr _ => b) = b
    rw [ht]
  rw [CompleteDriver.kernel_letter_sum M p r, Fintype.sum_sum_type, hd]
  have hz : (∑ c : Fin a,
      (if M.target p (.inl c) = some r then (b : ℝ)⁻¹ else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have hc : M.target p (.inl c) = none := by
      rw [M.target_eq_table_match p (.inl c), ht]
    apply ite_eq_right
    intro he
    have hn : (none : Option Q) = some r := hc.symm.trans he
    cases hn
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro c _
  have hc : M.target p (.inr c) = some (f c) := by
    rw [M.target_eq_table_match p (.inr c), ht]
  have he : M.target p (.inr c) = some r ↔ f c = r :=
    ⟨fun h => Option.some.inj (hc.symm.trans h),
      fun h => hc.trans (congrArg some h)⟩
  exact refillWeight_ite_congr he ((b : ℝ)⁻¹)

/-- The inactive right buffer is unchanged by a left refill.
Separate the table equation from the finite sum and use only the
three coordinate equalities to reduce each summand. -/
private theorem buffer_kernel_left {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b) (p r : Q)
    (w : Fin k → Fin a) (z : Fin l → Fin b)
    (f : Fin a → Q) (ht : M.table p = .inl f)
    (U : Fin k → Fin a) (V : Fin l → Fin b) :
    (fullBuffer M hk hl u₀ v₀).kernel (p,U,V) (r,w,z) =
      if V = z then ∑ c : Fin a,
        (if f (U ⟨0,hk⟩) = r ∧ refill U c = w then (a : ℝ)⁻¹ else 0)
      else 0 := by
  classical
  let g : Fin a → BufferedState a b k l Q :=
    fun c => (f (U ⟨0,hk⟩), refill U c, V)
  have hg : (fullBuffer M hk hl u₀ v₀).table (p,U,V) = .inl g := by
    change (match M.table p with
      | Sum.inl d => Sum.inl (fun c => (d (U ⟨0,hk⟩), refill U c, V))
      | Sum.inr d => Sum.inr (fun c => (d (V ⟨0,hl⟩), U, refill V c))) =
        (Sum.inl g : (Fin a → BufferedState a b k l Q) ⊕
          (Fin b → BufferedState a b k l Q))
    rw [ht]
  rw [kernel_left_letters (fullBuffer M hk hl u₀ v₀) (p,U,V) (r,w,z) g hg]
  by_cases hv : V = z
  · rw [ite_eq_left hv]
    apply Finset.sum_congr rfl
    intro c _
    have he : g c = (r,w,z) ↔ f (U ⟨0,hk⟩) = r ∧ refill U c = w := by
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h,
          congrArg (fun s : BufferedState a b k l Q => s.2.1) h⟩
      · rintro ⟨hp,hu⟩
        exact Prod.ext hp (Prod.ext hu hv)
    exact @refillWeight_ite_congr _ _ (Classical.propDecidable _) _ he ((a : ℝ)⁻¹)
  · rw [ite_eq_right hv]
    apply Finset.sum_eq_zero
    intro c _
    apply ite_eq_right
    intro he
    exact hv (congrArg (fun s : BufferedState a b k l Q => s.2.2) he)

/-- The inactive left buffer is unchanged by a right refill. -/
private theorem buffer_kernel_right {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b) (p r : Q)
    (w : Fin k → Fin a) (z : Fin l → Fin b)
    (f : Fin b → Q) (ht : M.table p = .inr f)
    (U : Fin k → Fin a) (V : Fin l → Fin b) :
    (fullBuffer M hk hl u₀ v₀).kernel (p,U,V) (r,w,z) =
      if U = w then ∑ c : Fin b,
        (if f (V ⟨0,hl⟩) = r ∧ refill V c = z then (b : ℝ)⁻¹ else 0)
      else 0 := by
  classical
  let g : Fin b → BufferedState a b k l Q :=
    fun c => (f (V ⟨0,hl⟩), U, refill V c)
  have hg : (fullBuffer M hk hl u₀ v₀).table (p,U,V) = .inr g := by
    change (match M.table p with
      | Sum.inl d => Sum.inl (fun c => (d (U ⟨0,hk⟩), refill U c, V))
      | Sum.inr d => Sum.inr (fun c => (d (V ⟨0,hl⟩), U, refill V c))) =
        (Sum.inr g : (Fin a → BufferedState a b k l Q) ⊕
          (Fin b → BufferedState a b k l Q))
    rw [ht]
  rw [kernel_right_letters (fullBuffer M hk hl u₀ v₀) (p,U,V) (r,w,z) g hg]
  by_cases hu : U = w
  · rw [ite_eq_left hu]
    apply Finset.sum_congr rfl
    intro c _
    have he : g c = (r,w,z) ↔ f (V ⟨0,hl⟩) = r ∧ refill V c = z := by
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h,
          congrArg (fun s : BufferedState a b k l Q => s.2.2) h⟩
      · rintro ⟨hp,hv⟩
        exact Prod.ext hp (Prod.ext hu hv)
    exact @refillWeight_ite_congr _ _ (Classical.propDecidable _) _ he ((b : ℝ)⁻¹)
  · rw [ite_eq_right hu]
    apply Finset.sum_eq_zero
    intro c _
    apply ite_eq_right
    intro he
    exact hu (congrArg (fun s : BufferedState a b k l Q => s.2.1) he)

/-- Incoming mass from a left-reading control (Lemma 10). -/
private theorem buffer_incoming_left {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b) (p r : Q)
    (w : Fin k → Fin a) (z : Fin l → Fin b)
    (A : (Fin k → Fin a) → ℝ) (B : (Fin l → Fin b) → ℝ)
    (f : Fin a → Q) (ht : M.table p = .inl f)
    (hA : ∀ U, A U = A w) :
    (∑ U : Fin k → Fin a, ∑ V : Fin l → Fin b,
      (A U * B V * (fullBuffer M hk hl u₀ v₀).kernel (p,U,V) (r,w,z))) =
      A w * B z * M.kernel p r := by
  classical
  have he := buffer_kernel_left M hk hl u₀ v₀ p r w z f ht
  calc
    _ = ∑ U : Fin k → Fin a, (A w * B z *
        ∑ c : Fin a, (if f (U ⟨0,hk⟩) = r ∧ refill U c = w
          then (a : ℝ)⁻¹ else 0)) := by
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.sum_eq_single z]
      · rw [he U z, ite_eq_left rfl, hA U]
      · intro V _ hV
        rw [he U V, ite_eq_right hV, mul_zero]
      · intro hz
        exact (hz (Finset.mem_univ z)).elim
    _ = A w * B z * (∑ U : Fin k → Fin a, ∑ c : Fin a,
        (if f (U ⟨0,hk⟩) = r ∧ refill U c = w then (a : ℝ)⁻¹ else 0)) := by
      rw [Finset.mul_sum]
    _ = A w * B z * (∑ c : Fin a, (if f c = r then (a : ℝ)⁻¹ else 0)) := by
      have hsum := sum_refill hk w f r ((a : ℝ)⁻¹)
      rw [hsum]
    _ = _ := congrArg (fun t : ℝ => A w * B z * t)
      (kernel_left_letters M p r f ht).symm

/-- Incoming mass from a right-reading control (Lemma 10). -/
private theorem buffer_incoming_right {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b) (p r : Q)
    (w : Fin k → Fin a) (z : Fin l → Fin b)
    (A : (Fin k → Fin a) → ℝ) (B : (Fin l → Fin b) → ℝ)
    (f : Fin b → Q) (ht : M.table p = .inr f)
    (hB : ∀ V, B V = B z) :
    (∑ U : Fin k → Fin a, ∑ V : Fin l → Fin b,
      (A U * B V * (fullBuffer M hk hl u₀ v₀).kernel (p,U,V) (r,w,z))) =
      A w * B z * M.kernel p r := by
  classical
  have he := buffer_kernel_right M hk hl u₀ v₀ p r w z f ht
  rw [Finset.sum_comm]
  calc
    _ = ∑ V : Fin l → Fin b, (A w * B z *
        ∑ c : Fin b, (if f (V ⟨0,hl⟩) = r ∧ refill V c = z
          then (b : ℝ)⁻¹ else 0)) := by
      apply Finset.sum_congr rfl
      intro V _
      rw [Finset.sum_eq_single w]
      · rw [he w V, ite_eq_left rfl, hB V]
      · intro U _ hU
        rw [he U V, ite_eq_right hU, mul_zero]
      · intro hw
        exact (hw (Finset.mem_univ w)).elim
    _ = A w * B z * (∑ V : Fin l → Fin b, ∑ c : Fin b,
        (if f (V ⟨0,hl⟩) = r ∧ refill V c = z then (b : ℝ)⁻¹ else 0)) := by
      rw [Finset.mul_sum]
    _ = A w * B z * (∑ c : Fin b, (if f c = r then (b : ℝ)⁻¹ else 0)) := by
      have hsum := sum_refill hl z f r ((b : ℝ)⁻¹)
      rw [hsum]
    _ = _ := congrArg (fun t : ℝ => A w * B z * t)
      (kernel_right_letters M p r f ht).symm

private theorem buffer_incoming_row {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b) (p r : Q)
    (w : Fin k → Fin a) (z : Fin l → Fin b)
    (A : (Fin k → Fin a) → ℝ) (B : (Fin l → Fin b) → ℝ)
    (hA : M.leftSide p → ∀ U, A U = A w)
    (hB : ¬ M.leftSide p → ∀ V, B V = B z) :
    (∑ U : Fin k → Fin a, ∑ V : Fin l → Fin b,
      (A U * B V * (fullBuffer M hk hl u₀ v₀).kernel (p,U,V) (r,w,z))) =
      A w * B z * M.kernel p r := by
  cases ht : M.table p with
  | inl f =>
    have hp : M.leftSide p := by simp only [CompleteDriver.leftSide, ht]
    exact buffer_incoming_left M hk hl u₀ v₀ p r w z A B f ht (hA hp)
  | inr f =>
    have hp : ¬ M.leftSide p := by simp only [CompleteDriver.leftSide, ht, not_false_eq_true]
    exact buffer_incoming_right M hk hl u₀ v₀ p r w z A B f ht (hB hp)

/-- A normalized product law is stationary when each active buffer
has a constant mass function. An inactive buffer may have any law. -/
private theorem buffer_product_stationary {a b k l : ℕ} {Q : Type} [Fintype Q]
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b)
    (π : Q → ℝ) (hπ : M.ComponentLaw Set.univ π)
    (A : (Fin k → Fin a) → ℝ) (B : (Fin l → Fin b) → ℝ)
    (hAn : ∀ U, 0 ≤ A U) (hBn : ∀ V, 0 ≤ B V)
    (hAs : (∑ U, A U) = 1) (hBs : (∑ V, B V) = 1)
    (hA : ∀ p, M.leftSide p → ∀ U W, A U = A W)
    (hB : ∀ p, ¬ M.leftSide p → ∀ V Z, B V = B Z) :
    FiniteMarkov.IsStationary (fullBuffer M hk hl u₀ v₀).kernel
      (fun s => π s.1 * (A s.2.1 * B s.2.2)) := by
  classical
  let N := fullBuffer M hk hl u₀ v₀
  refine ⟨⟨fun s => mul_nonneg (hπ.1.1.1 s.1)
    (mul_nonneg (hAn s.2.1) (hBn s.2.2)),?_⟩,?_⟩
  · change (∑ s : BufferedState a b k l Q, π s.1 * (A s.2.1 * B s.2.2)) = 1
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ p : Q, π p := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum,hBs,mul_one,hAs]
      _ = 1 := hπ.1.1.2
  · funext t
    change (∑ s : BufferedState a b k l Q,
      π s.1 * (A s.2.1 * B s.2.2) * N.kernel s t) =
        π t.1 * (A t.2.1 * B t.2.2)
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ p : Q, (π p * (∑ U : Fin k → Fin a, ∑ V : Fin l → Fin b,
          (A U * B V * N.kernel (p,U,V) t))) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro V _
        ring
      _ = ∑ p : Q, ((π p * M.kernel p t.1) * (A t.2.1 * B t.2.2)) := by
        apply Finset.sum_congr rfl
        intro p _
        have hh := buffer_incoming_row M hk hl u₀ v₀ p t.1 t.2.1 t.2.2 A B
          (fun hp U => hA p hp U t.2.1) (fun hp V => hB p hp V t.2.2)
        change (∑ U : Fin k → Fin a, ∑ V : Fin l → Fin b,
          (A U * B V * N.kernel (p,U,V) t)) =
          A t.2.1 * B t.2.2 * M.kernel p t.1 at hh
        rw [hh]
        ring
      _ = _ := by
        rw [← Finset.sum_mul]
        have hh := congrFun hπ.1.2 t.1
        change (∑ p : Q, π p * M.kernel p t.1) = π t.1 at hh
        rw [hh]

private noncomputable def uniformBuffer (a k : ℕ) : (Fin k → Fin a) → ℝ :=
  fun _ => ((a : ℝ)^k)⁻¹

private theorem uniformBuffer_pos {a k : ℕ} (ha : 0 < a) (U : Fin k → Fin a) :
    0 < uniformBuffer a k U := by
  change 0 < ((a : ℝ)^k)⁻¹
  positivity

private theorem uniformBuffer_sum (a k : ℕ) (ha : 0 < a) :
    (∑ U, uniformBuffer a k U) = 1 := by
  classical
  have hz : (a : ℝ)^k ≠ 0 := by positivity
  simp [uniformBuffer,nsmul_eq_mul,hz]

private noncomputable def pointBuffer {α : Type} (w : α) : α → ℝ :=
  fun v => if v = w then 1 else 0

private theorem pointBuffer_nonneg {α : Type} (w v : α) :
    0 ≤ pointBuffer w v := by
  classical
  by_cases h : v = w <;> simp [pointBuffer,h]

private theorem pointBuffer_sum {α : Type} [Fintype α] (w : α) :
    (∑ v, pointBuffer w v) = 1 := by
  classical
  simp [pointBuffer]

private theorem weight_eq_on_class {a b : ℕ} {Q : Type} [Fintype Q]
    (M : CompleteDriver a b Q) (ha : 0 < a) (hb : 0 < b)
    (C : Set Q) (hC : M.ClosedClass C) (ls ρ : Q → ℝ)
    (hls : M.ComponentWeight ls) (hρ : M.ComponentLaw C ρ)
    (s : Q) (hs : s ∈ C) : ls s = ρ s := by
  classical
  have he := M.componentLaw_unique ha hb C hC
    (fun p => if p ∈ C then ls p else 0) ρ (hls.1 C hC) hρ
  have h := congrFun he s
  rw [ite_eq_left hs] at h
  exact h

/-- Lemma 10: the component weight is the base stationary law
times the uniform law on the active buffers only. -/
theorem lookaheadWeightStatement_holds : lookaheadWeightStatement := by
  classical
  intro a b ha hb q k l hk hl M hsc u v π ls hπ hls
  let N := fullBuffer M hk hl u v
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hconn := lookaheadConnectivityStatement_holds a b ha hb q k l hk hl M hsc u v
  have hApos := uniformBuffer_pos (k := k) ha'
  have hBpos := uniformBuffer_pos (k := l) hb'
  have hApi := uniformBuffer_sum a k ha'
  have hBpi := uniformBuffer_sum b l hb'
  have hπpos (p : Fin q) : 0 < π p := hπ.2.1 p (Set.mem_univ _)
  constructor
  · intro hBoth s
    let ρ : BufferedState a b k l (Fin q) → ℝ :=
      fun t => π t.1 * (uniformBuffer a k t.2.1 * uniformBuffer b l t.2.2)
    have hC : N.ClosedClass Set.univ :=
      ⟨⟨N.start,Set.mem_univ _⟩,fun p _ r _ => hconn.1 hBoth p r,
        fun _ _ _ _ => Set.mem_univ _⟩
    have hρ : N.ComponentLaw Set.univ ρ := by
      refine ⟨buffer_product_stationary M hk hl u v π hπ
        (uniformBuffer a k) (uniformBuffer b l)
        (fun U => (hApos U).le) (fun V => (hBpos V).le) hApi hBpi
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl),?_,?_⟩
      · intro t _
        exact mul_pos (hπpos t.1) (mul_pos (hApos t.2.1) (hBpos t.2.2))
      · intro t ht
        exact (ht (Set.mem_univ t)).elim
    have he := weight_eq_on_class N ha' hb' Set.univ hC ls ρ hls hρ s (Set.mem_univ _)
    rw [he]
    change π s.1 * (((a : ℝ)^k)⁻¹ * ((b : ℝ)^l)⁻¹) =
      π s.1 / ((a : ℝ)^k * (b : ℝ)^l)
    rw [div_eq_mul_inv,mul_inv_rev]
    ring
  · constructor
    · intro hL s
      let C : Set (BufferedState a b k l (Fin q)) := {t | t.2.2 = s.2.2}
      let ρ : BufferedState a b k l (Fin q) → ℝ :=
        fun t => π t.1 * (uniformBuffer a k t.2.1 * pointBuffer s.2.2 t.2.2)
      have hC : N.ClosedClass C := hconn.2.1 hL s.2.2
      have hρ : N.ComponentLaw C ρ := by
        refine ⟨buffer_product_stationary M hk hl u v π hπ
          (uniformBuffer a k) (pointBuffer s.2.2)
          (fun U => (hApos U).le) (pointBuffer_nonneg s.2.2)
          hApi (pointBuffer_sum s.2.2) (fun _ _ _ _ => rfl)
          (fun p hp _ _ => (hp (hL p)).elim),?_,?_⟩
        · intro t ht
          have ht' : t.2.2 = s.2.2 := ht
          change 0 < π t.1 * (uniformBuffer a k t.2.1 * pointBuffer s.2.2 t.2.2)
          simp only [pointBuffer,ite_eq_left ht',mul_one]
          exact mul_pos (hπpos t.1) (hApos t.2.1)
        · intro t ht
          have ht' : t.2.2 ≠ s.2.2 := ht
          change π t.1 * (uniformBuffer a k t.2.1 * pointBuffer s.2.2 t.2.2) = 0
          simp [pointBuffer,ht']
      have he := weight_eq_on_class N ha' hb' C hC ls ρ hls hρ s rfl
      rw [he]
      change π s.1 * (uniformBuffer a k s.2.1 * pointBuffer s.2.2 s.2.2) =
        π s.1 / (a : ℝ)^k
      simp [uniformBuffer,pointBuffer,div_eq_mul_inv]
    · intro hR s
      let C : Set (BufferedState a b k l (Fin q)) := {t | t.2.1 = s.2.1}
      let ρ : BufferedState a b k l (Fin q) → ℝ :=
        fun t => π t.1 * (pointBuffer s.2.1 t.2.1 * uniformBuffer b l t.2.2)
      have hC : N.ClosedClass C := hconn.2.2 hR s.2.1
      have hρ : N.ComponentLaw C ρ := by
        refine ⟨buffer_product_stationary M hk hl u v π hπ
          (pointBuffer s.2.1) (uniformBuffer b l)
          (pointBuffer_nonneg s.2.1) (fun V => (hBpos V).le)
          (pointBuffer_sum s.2.1) hBpi
          (fun p hp _ _ => (hR p hp).elim) (fun _ _ _ _ => rfl),?_,?_⟩
        · intro t ht
          have ht' : t.2.1 = s.2.1 := ht
          change 0 < π t.1 * (pointBuffer s.2.1 t.2.1 * uniformBuffer b l t.2.2)
          simp only [pointBuffer,ite_eq_left ht',one_mul]
          exact mul_pos (hπpos t.1) (hBpos t.2.2)
        · intro t ht
          have ht' : t.2.1 ≠ s.2.1 := ht
          change π t.1 * (pointBuffer s.2.1 t.2.1 * uniformBuffer b l t.2.2) = 0
          simp [pointBuffer,ht']
      have he := weight_eq_on_class N ha' hb' C hC ls ρ hls hρ s rfl
      rw [he]
      change π s.1 * (pointBuffer s.2.1 s.2.1 * uniformBuffer b l s.2.2) =
        π s.1 / (b : ℝ)^l
      simp [uniformBuffer,pointBuffer,div_eq_mul_inv]

end Agafonov.Becher.A3
