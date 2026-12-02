import Agafonov.Wall1949.WallDeBruijnMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moments of disjoint window counts

Wall, *Normal numbers* (1949), Section 5, in the corrected concatenation
argument. A uniform binary word restricted to pairwise disjoint windows is a
product of independent windows, so the exponential moment of the centered
count of a fixed word over disjoint windows factors; the centered Bernoulli
bound `p e^(t(1-p)) + (1-p) e^(-tp) ≤ e^(t²/8)` then bounds each factor.
-/

namespace Agafonov.Wall1949

open scoped BigOperators

private noncomputable def wallWindowFreeCoordinateEquiv
    {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → Fin 2) :
    {u : ι → Fin 2 // ∀ x ∈ S, u x = v x} ≃
      ({x : ι // x ∉ S} → Fin 2) := by
  classical
  refine
    { toFun := fun u x => u.1 x.1
      invFun := fun g =>
        ⟨fun x => if hx : x ∈ S then v x else g ⟨x, hx⟩,
          by
            intro x hx
            simp [hx]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro u
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [hx, u.2 x hx]
    · simp [hx]
  · intro g
    funext x
    simp [x.2]

private theorem wallWindowFixedCoordinatesSum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : ι → Fin 2) :
    (∑ u : ι → Fin 2,
      if ∀ x ∈ S, u x = v x then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (Fintype.card ι - S.card) := by
  classical
  let T : Finset (ι → Fin 2) :=
    Finset.univ.filter (fun u => ∀ x ∈ S, u x = v x)
  have hc : Fintype.card {x : ι // x ∉ S} =
      Fintype.card ι - S.card := by
    calc
      Fintype.card {x : ι // x ∉ S} = (Sᶜ).card := by
        apply Fintype.card_of_subtype (Sᶜ)
        intro x
        simp
      _ = Fintype.card ι - S.card := Finset.card_compl S
  have hT : T.card = 2 ^ (Fintype.card ι - S.card) := by
    calc
      T.card =
          Fintype.card {u : ι → Fin 2 // ∀ x ∈ S, u x = v x} := by
            symm
            apply Fintype.card_of_subtype T
            intro u
            simp [T]
      _ = Fintype.card ({x : ι // x ∉ S} → Fin 2) :=
        Fintype.card_congr (wallWindowFreeCoordinateEquiv S v)
      _ = 2 ^ (Fintype.card ι - S.card) := by
        rw [Fintype.card_fun, Fintype.card_fin, hc]
  calc
    (∑ u : ι → Fin 2,
      if ∀ x ∈ S, u x = v x then (1 : ℝ) else 0) =
        ∑ u ∈ T, (1 : ℝ) := by
          simp only [T, Finset.sum_filter]
    _ = (T.card : ℝ) := by simp
    _ = (2 : ℝ) ^ (Fintype.card ι - S.card) := by
      exact_mod_cast hT

private theorem wallWindowInjectiveCoordinatesSum
    {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (e : β → ι) (he : Function.Injective e)
    (w : β → Fin 2) :
    (∑ u : ι → Fin 2,
      if ∀ i : β, u (e i) = w i then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) := by
  classical
  let S : Finset ι := Finset.univ.image e
  let v : ι → Fin 2 := fun x =>
    if hx : ∃ i : β, e i = x then w (Classical.choose hx) else 0
  have hv (i : β) : v (e i) = w i := by
    dsimp [v]
    have hx : ∃ t : β, e t = e i := ⟨i, rfl⟩
    rw [dif_pos hx]
    have hh : Classical.choose hx = i :=
      he (Classical.choose_spec hx)
    rw [hh]
  have hiff (u : ι → Fin 2) :
      (∀ i : β, u (e i) = w i) ↔
        (∀ x ∈ S, u x = v x) := by
    constructor
    · intro hu x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hu i).trans (hv i).symm
    · intro hu i
      have hi : e i ∈ S :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact (hu (e i) hi).trans (hv i)
  have hcard : S.card = Fintype.card β := by
    calc
      S.card = (Finset.univ : Finset β).card :=
        Finset.card_image_of_injective _ he
      _ = Fintype.card β := Finset.card_univ
  calc
    (∑ u : ι → Fin 2,
      if ∀ i : β, u (e i) = w i then (1 : ℝ) else 0) =
        ∑ u : ι → Fin 2,
          if ∀ x ∈ S, u x = v x then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            exact if_congr (hiff u) rfl rfl
    _ = (2 : ℝ) ^ (Fintype.card ι - S.card) :=
      wallWindowFixedCoordinatesSum S v
    _ = (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) := by
      rw [hcard]

private theorem wall_sum_if_eq
    {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (x y : ℝ) :
    (∑ z : α, if z = a then x else y) =
      x + ((Fintype.card α : ℝ) - 1) * y := by
  classical
  calc
    (∑ z : α, if z = a then x else y) =
        ∑ z : α, (y + if z = a then x - y else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : z = a
      · simp only [if_pos h]
        ring
      · simp only [if_neg h]
        ring
    _ = (Fintype.card α : ℝ) * y + (x - y) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = x + ((Fintype.card α : ℝ) - 1) * y := by
      ring

private theorem wall_window_function_sum
    (k : ℕ) (w : Fin k → Fin 2) (g : ℝ → ℝ) :
    (∑ z : Fin k → Fin 2,
      g (if ∀ i : Fin k, z i = w i then (1 : ℝ) else 0)) =
        g 1 + ((2 : ℝ) ^ k - 1) * g 0 := by
  classical
  have hiff (z : Fin k → Fin 2) :
      (∀ i : Fin k, z i = w i) ↔ z = w := by
    constructor
    · intro hz
      funext i
      exact hz i
    · intro hz i
      exact congrFun hz i
  have hcardNat : Fintype.card (Fin k → Fin 2) = 2 ^ k := by
    simp
  have hcard :
      (Fintype.card (Fin k → Fin 2) : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast hcardNat
  calc
    (∑ z : Fin k → Fin 2,
      g (if ∀ i : Fin k, z i = w i then (1 : ℝ) else 0)) =
        ∑ z : Fin k → Fin 2, if z = w then g 1 else g 0 := by
          apply Finset.sum_congr rfl
          intro z _
          simp only [hiff z]
          by_cases hz : z = w <;> simp [hz]
    _ = g 1 + ((Fintype.card (Fin k → Fin 2) : ℝ) - 1) * g 0 :=
      wall_sum_if_eq w (g 1) (g 0)
    _ = g 1 + ((2 : ℝ) ^ k - 1) * g 0 := by
      rw [hcard]

private theorem wall_product_subtype_eq
    {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∏ x : {x // x ∈ s}, g x.1) = ∏ x ∈ s, g x := by
  classical
  simpa only [Finset.univ_eq_attach] using (Finset.prod_attach s g)

private theorem wall_injective_coordinate_sum
    {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (e : β → ι) (he : Function.Injective e)
    (F : (β → Fin 2) → ℝ) :
    (∑ u : ι → Fin 2, F (fun b => u (e b))) =
      (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) *
        ∑ v : β → Fin 2, F v := by
  classical
  have hinner (u : ι → Fin 2) :
      (∑ v : β → Fin 2,
        if ∀ b : β, u (e b) = v b then F v else 0) =
          F (fun b => u (e b)) := by
    have hiff (v : β → Fin 2) :
        (∀ b : β, u (e b) = v b) ↔
          v = (fun b => u (e b)) := by
      constructor
      · intro hv
        funext b
        exact (hv b).symm
      · intro hv
        subst v
        intro b
        rfl
    calc
      (∑ v : β → Fin 2,
        if ∀ b : β, u (e b) = v b then F v else 0) =
          ∑ v : β → Fin 2,
            if v = (fun b => u (e b)) then F v else 0 := by
              apply Finset.sum_congr rfl
              intro v _
              exact if_congr (hiff v) rfl rfl
      _ = F (fun b => u (e b)) := by simp
  calc
    (∑ u : ι → Fin 2, F (fun b => u (e b))) =
        ∑ u : ι → Fin 2,
          ∑ v : β → Fin 2,
            if ∀ b : β, u (e b) = v b then F v else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          exact (hinner u).symm
    _ = ∑ v : β → Fin 2,
          ∑ u : ι → Fin 2,
            if ∀ b : β, u (e b) = v b then F v else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ v : β → Fin 2,
          (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) * F v := by
          apply Finset.sum_congr rfl
          intro v _
          calc
            (∑ u : ι → Fin 2,
              if ∀ b : β, u (e b) = v b then F v else 0) =
                (∑ u : ι → Fin 2,
                  if ∀ b : β, u (e b) = v b then (1 : ℝ) else 0) * F v := by
                    rw [Finset.sum_mul]
                    apply Finset.sum_congr rfl
                    intro u _
                    split_ifs <;> ring
            _ = (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) * F v := by
              rw [wallWindowInjectiveCoordinatesSum e he v]
    _ = (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) *
          ∑ v : β → Fin 2, F v := by
          rw [← Finset.mul_sum]

private def wallWindowPosition
    (n k : ℕ) (hkn : k ≤ n)
    (j : Fin (n - k + 1)) (i : Fin k) : Fin n :=
  ⟨j.val + i.val, by
    have hj := j.isLt
    have hi := i.isLt
    omega⟩

private theorem wallUniformWordIndicator_eq_windowPosition
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (j : Fin (n - k + 1)) (u : Fin n → Fin 2) :
    wallUniformWordIndicator n k hkn w j u =
      (if ∀ i : Fin k, u (wallWindowPosition n k hkn j i) = w i
        then (1 : ℝ) else 0) := by
  rfl

private theorem wall_disjoint_coordinate_embedding_injective
    (n k : ℕ) (hkn : k ≤ n)
    (s : Finset (Fin (n - k + 1)))
    (hs : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' →
      j.val + k ≤ j'.val ∨ j'.val + k ≤ j.val) :
    Function.Injective
      (fun x : {j : Fin (n - k + 1) // j ∈ s} × Fin k =>
        wallWindowPosition n k hkn x.1.1 x.2) := by
  intro a b hab
  have hstart : a.1.1.val = b.1.1.val := by
    by_contra hne
    have hsep := hs a.1.1 a.1.2 b.1.1 b.1.2
      (fun heq => hne (congrArg Fin.val heq))
    have hv := congrArg Fin.val hab
    change a.1.1.val + a.2.val = b.1.1.val + b.2.val at hv
    have ha := a.2.isLt
    have hb := b.2.isLt
    rcases hsep with hleft | hright
    · omega
    · omega
  have hfirst : a.1 = b.1 := Subtype.ext (Fin.ext hstart)
  apply Prod.ext
  · exact hfirst
  · apply Fin.ext
    have hv := congrArg Fin.val hab
    change a.1.1.val + a.2.val = b.1.1.val + b.2.val at hv
    omega

private theorem wall_exp_prod
    {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∏ j ∈ s, Real.exp (g j)) =
      Real.exp (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp [ha, ih, Real.exp_add]

private theorem wallBernoulli_log_mgf_le
    {p p' t : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hsum : p + p' = 1) (ht : 0 ≤ t) :
    Real.log (p' + p * Real.exp (-t)) ≤ -p * t + t ^ 2 / 8 := by
  have hp'₀ : 0 ≤ p' := by linarith
  have hsum' : p' + p = 1 := by linarith
  let B : ℝ → ℝ := fun x => p' + p * Real.exp (-x)
  let f : ℝ → ℝ := fun x => Real.log (B x) + p * x - x ^ 2 / 8
  let f' : ℝ → ℝ := fun x => -p * Real.exp (-x) / B x + p - x / 4
  let f'' : ℝ → ℝ := fun x => p * p' * Real.exp (-x) / (B x) ^ 2 - 1 / 4
  have hBpos (x : ℝ) : 0 < B x := by
    dsimp [B]
    by_cases hp : p = 0
    · have hp'eq : p' = 1 := by linarith
      simp [hp, hp'eq]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hp)
      positivity
  have hBderiv (x : ℝ) : HasDerivAt B (-p * Real.exp (-x)) x := by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    simpa [B, mul_neg, neg_mul] using
      (hexp.const_mul p).const_add p'
  have hfderiv (x : ℝ) : HasDerivAt f (f' x) x := by
    have hlog := (hBderiv x).log (hBpos x).ne'
    have hlin := (hasDerivAt_id x).const_mul p
    have hsq := (hasDerivAt_pow 2 x).div_const 8
    refine ((hlog.add hlin).sub hsq).congr_deriv ?_
    simp only [f', B]
    ring
  have hf'deriv (x : ℝ) : HasDerivAt f' (f'' x) x := by
    have hnum : HasDerivAt (fun y : ℝ => -p * Real.exp (-y))
        (p * Real.exp (-x)) x := by
      have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      simpa [mul_neg, neg_mul] using hexp.const_mul (-p)
    have hquot := hnum.div (hBderiv x) (hBpos x).ne'
    have hlin := (hasDerivAt_id x).div_const 4
    refine ((hquot.add_const p).sub hlin).congr_deriv ?_
    have hB := (hBpos x).ne'
    simp only [f'', B] at hB ⊢
    field_simp
    ring
  have hf''nonpos (x : ℝ) : f'' x ≤ 0 := by
    have hamgm :
        4 * p' * (p * Real.exp (-x)) ≤
          (p' + p * Real.exp (-x)) ^ 2 := by
      nlinarith [sq_nonneg (p' - p * Real.exp (-x))]
    have hBsq : 0 < (B x) ^ 2 := sq_pos_of_pos (hBpos x)
    dsimp [f'', B]
    rw [sub_nonpos, div_le_iff₀ hBsq]
    nlinarith
  have hconcave : ConcaveOn ℝ Set.univ f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (D := Set.univ) (f' := f') (f'' := f'')
      convex_univ ?_ ?_ ?_ ?_
    · exact fun x _ => (hfderiv x).continuousAt.continuousWithinAt
    · intro x _
      simpa using hfderiv x
    · intro x _
      simpa using hf'deriv x
    · intro x _
      exact hf''nonpos x
  have hfzero : f 0 = 0 := by simp [f, B, hsum']
  have hfderivzero : HasDerivAt f 0 0 := by
    convert hfderiv 0 using 1
    simp [f', B, hsum']
  have hft : f t ≤ 0 := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hfzero.le
    · have hslope := hconcave.slope_le_of_hasDerivAt
          (Set.mem_univ 0) (Set.mem_univ t) ht hfderivzero
      rw [slope_def_field, hfzero, sub_zero, sub_zero, div_le_iff₀ ht] at hslope
      simpa using hslope
  dsimp [f, B] at hft
  linarith

private theorem wallBernoulli_hoeffding
    {p p' t : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hsum : p + p' = 1) (ht : 0 ≤ t) :
    p' + p * Real.exp (-t) ≤ Real.exp (-p * t + t ^ 2 / 8) := by
  have hp'₀ : 0 ≤ p' := by linarith
  have hbase : 0 < p' + p * Real.exp (-t) := by
    by_cases hp : p = 0
    · have hpeq : p' = 1 := by linarith
      simp [hp, hpeq]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hp)
      positivity
  exact (Real.log_le_iff_le_exp hbase).mp
    (wallBernoulli_log_mgf_le hp₀ hp₁ hsum ht)

/-- The centered Bernoulli exponential moment is bounded by the
Gaussian moment for either sign of the parameter.
Wall (1949), *Normal numbers*, Section 5, exponential-moment estimate. -/
theorem wallBernoulli_centered_mgf
    {p t : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p * Real.exp (t * (1 - p)) +
      (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  by_cases ht : 0 ≤ t
  · have h : p + (1 - p) * Real.exp (-t) ≤
        Real.exp (-(1 - p) * t + t ^ 2 / 8) :=
      wallBernoulli_hoeffding (sub_nonneg.mpr hp₁) (by linarith) (by ring) ht
    have hExp :
        Real.exp (t * (1 - p)) * Real.exp (-t) =
          Real.exp (-t * p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      p * Real.exp (t * (1 - p)) +
          (1 - p) * Real.exp (-t * p) =
        Real.exp (t * (1 - p)) *
          (p + (1 - p) * Real.exp (-t)) := by
            rw [← hExp]
            ring
      _ ≤ Real.exp (t * (1 - p)) *
          Real.exp (-(1 - p) * t + t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
      _ = Real.exp (t ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        ring
  · have hneg : 0 ≤ -t := by linarith
    have h : (1 - p) + p * Real.exp t ≤
        Real.exp (p * t + t ^ 2 / 8) := by
      simpa [pow_two] using
        (wallBernoulli_hoeffding hp₀ hp₁ (by ring) hneg)
    have hExp :
        Real.exp (p * (-t)) * Real.exp t =
          Real.exp (t * (1 - p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hExp' : Real.exp (-t * p) = Real.exp (p * (-t)) := by
      congr 1
      ring
    calc
      p * Real.exp (t * (1 - p)) +
          (1 - p) * Real.exp (-t * p) =
        p * (Real.exp (p * (-t)) * Real.exp t) +
          (1 - p) * Real.exp (p * (-t)) := by
            rw [← hExp, hExp']
      _ = Real.exp (p * (-t)) *
          ((1 - p) + p * Real.exp t) := by ring
      _ ≤ Real.exp (p * (-t)) *
          Real.exp (p * t + t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
      _ = Real.exp (t ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- For pairwise disjoint length-k windows, the values of their word
indicators are independent under the uniform binary word.
Wall (1949), *Normal numbers*, Section 5, disjoint-window factorization. -/
theorem wallUniform_product_factor
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (s : Finset (Fin (n - k + 1)))
    (hs : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' →
      j.val + k ≤ j'.val ∨ j'.val + k ≤ j.val)
    (f : Fin (n - k + 1) → ℝ → ℝ) :
    (∑ u : Fin n → Fin 2,
      ∏ j ∈ s, f j (wallUniformWordIndicator n k hkn w j u)) =
      (2 : ℝ) ^ n *
        ∏ j ∈ s,
          (((2 : ℝ) ^ k)⁻¹ * f j 1 +
            (1 - ((2 : ℝ) ^ k)⁻¹) * f j 0) := by
  classical
  let α := {j : Fin (n - k + 1) // j ∈ s}
  let β := α × Fin k
  let e : β → Fin n := fun x =>
    wallWindowPosition n k hkn x.1.1 x.2
  let F : (β → Fin 2) → ℝ := fun v =>
    ∏ j : α,
      f j.1 (if ∀ i : Fin k, v (j, i) = w i then (1 : ℝ) else 0)
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  have he : Function.Injective e := by
    exact wall_disjoint_coordinate_embedding_injective n k hkn s hs
  have hcardα : Fintype.card α = s.card := by
    change (Finset.univ :
      Finset {j : Fin (n - k + 1) // j ∈ s}).card = s.card
    rw [Finset.univ_eq_attach]
    exact Finset.card_attach
  have hcardβ : Fintype.card β = s.card * k := by
    dsimp [β]
    rw [Fintype.card_prod, Fintype.card_fin, hcardα]
  have hcardle : s.card * k ≤ n := by
    have h := Fintype.card_le_of_injective e he
    rw [hcardβ, Fintype.card_fin] at h
    exact h
  have hpowSub :
      (2 : ℝ) ^ (n - s.card * k) = (2 : ℝ) ^ n * p ^ s.card := by
    dsimp [p]
    rw [inv_pow, ← pow_mul, Nat.mul_comm k s.card]
    exact pow_sub₀ (2 : ℝ) (by norm_num) hcardle
  have hsumV :
      (∑ v : β → Fin 2, F v) =
        ∏ j : α,
          (f j.1 1 + ((2 : ℝ) ^ k - 1) * f j.1 0) := by
    let G : α → (Fin k → Fin 2) → ℝ :=
      fun j z => f j.1
        (if ∀ i : Fin k, z i = w i then (1 : ℝ) else 0)
    calc
      (∑ v : β → Fin 2, F v) =
          ∑ g : α → Fin k → Fin 2, ∏ j : α, G j (g j) := by
            exact Fintype.sum_equiv
              (Equiv.curry α (Fin k) (Fin 2)) F
              (fun g => ∏ j : α, G j (g j))
              (by intro v; rfl)
      _ = ∏ j : α, ∑ z : Fin k → Fin 2, G j z := by
            exact (Fintype.prod_sum G).symm
      _ = ∏ j : α,
            (f j.1 1 + ((2 : ℝ) ^ k - 1) * f j.1 0) := by
            apply Fintype.prod_congr
            intro j
            exact wall_window_function_sum k w (f j.1)
  have hcoord :
      (∑ u : Fin n → Fin 2, F (fun x => u (e x))) =
        (2 : ℝ) ^ (n - s.card * k) *
          ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) := by
    calc
      (∑ u : Fin n → Fin 2, F (fun x => u (e x))) =
          (2 : ℝ) ^ (Fintype.card (Fin n) - Fintype.card β) *
            ∑ v : β → Fin 2, F v :=
        wall_injective_coordinate_sum e he F
      _ = (2 : ℝ) ^ (n - s.card * k) *
            ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) := by
              rw [Fintype.card_fin, hcardβ, hsumV]
              rw [wall_product_subtype_eq s
                (fun j => f j 1 + ((2 : ℝ) ^ k - 1) * f j 0)]
  have hLhs (u : Fin n → Fin 2) :
      (∏ j ∈ s, f j (wallUniformWordIndicator n k hkn w j u)) =
        F (fun x => u (e x)) := by
    calc
      (∏ j ∈ s, f j (wallUniformWordIndicator n k hkn w j u)) =
          ∏ j : α, f j.1 (wallUniformWordIndicator n k hkn w j.1 u) :=
        (wall_product_subtype_eq s
          (fun j => f j (wallUniformWordIndicator n k hkn w j u))).symm
      _ = F (fun x => u (e x)) := by
        dsimp [F]
        apply Fintype.prod_congr
        intro j
        rw [wallUniformWordIndicator_eq_windowPosition]
  have hscale :
      p ^ s.card *
        ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) =
          ∏ j ∈ s, (p * f j 1 + (1 - p) * f j 0) := by
    calc
      p ^ s.card *
          ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) =
        (∏ j ∈ s, p) *
          ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) := by
            rw [← Finset.prod_const]
      _ = ∏ j ∈ s, p * (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) := by
            rw [Finset.prod_mul_distrib]
      _ = ∏ j ∈ s, (p * f j 1 + (1 - p) * f j 0) := by
            apply Finset.prod_congr rfl
            intro j hj
            dsimp [p]
            have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hpow]
  calc
    (∑ u : Fin n → Fin 2,
      ∏ j ∈ s, f j (wallUniformWordIndicator n k hkn w j u)) =
        ∑ u : Fin n → Fin 2, F (fun x => u (e x)) := by
          apply Finset.sum_congr rfl
          intro u _
          exact hLhs u
    _ = (2 : ℝ) ^ (n - s.card * k) *
          ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) := hcoord
    _ = (2 : ℝ) ^ n *
          ∏ j ∈ s, (p * f j 1 + (1 - p) * f j 0) := by
            rw [hpowSub]
            calc
              (2 : ℝ) ^ n * p ^ s.card *
                  ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0) =
                (2 : ℝ) ^ n *
                  (p ^ s.card *
                    ∏ j ∈ s, (f j 1 + ((2 : ℝ) ^ k - 1) * f j 0)) := by
                      ring
              _ = (2 : ℝ) ^ n *
                    ∏ j ∈ s, (p * f j 1 + (1 - p) * f j 0) := by
                      rw [hscale]

/-- For a uniform binary word, the exponential moment of the centered
indicators of pairwise disjoint length-k windows has the Bernoulli
Hoeffding bound.
Wall (1949), *Normal numbers*, Section 5, independent-window MGF estimate. -/
theorem wallUniform_disjoint_mgf
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (s : Finset (Fin (n - k + 1)))
    (hs : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' →
      j.val + k ≤ j'.val ∨ j'.val + k ≤ j.val)
    (t : ℝ) :
    (∑ u : Fin n → Fin 2,
      Real.exp
        (t * (∑ j ∈ s,
          (wallUniformWordIndicator n k hkn w j u - ((2 : ℝ) ^ k)⁻¹)))) ≤
      (2 : ℝ) ^ n * Real.exp ((s.card : ℝ) * t ^ 2 / 8) := by
  classical
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hp₀ : 0 ≤ p := by
    dsimp [p]
    positivity
  have hp₁ : p ≤ 1 := by
    dsimp [p]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hexp_prod (u : Fin n → Fin 2) :
      (∏ j ∈ s,
        Real.exp
          (t * (wallUniformWordIndicator n k hkn w j u - p))) =
        Real.exp
          (t * (∑ j ∈ s,
            (wallUniformWordIndicator n k hkn w j u - p))) := by
    calc
      (∏ j ∈ s,
        Real.exp
          (t * (wallUniformWordIndicator n k hkn w j u - p))) =
        Real.exp
          (∑ j ∈ s,
            t * (wallUniformWordIndicator n k hkn w j u - p)) :=
        wall_exp_prod s
          (fun j => t * (wallUniformWordIndicator n k hkn w j u - p))
      _ = Real.exp
          (t * (∑ j ∈ s,
            (wallUniformWordIndicator n k hkn w j u - p))) := by
              congr 1
              rw [← Finset.mul_sum]
  have hfactor :
      (∑ u : Fin n → Fin 2,
        ∏ j ∈ s,
          Real.exp
            (t * (wallUniformWordIndicator n k hkn w j u - p))) =
        (2 : ℝ) ^ n *
          ∏ j ∈ s,
            (p * Real.exp (t * (1 - p)) +
              (1 - p) * Real.exp (-t * p)) := by
    simpa [p] using
      (wallUniform_product_factor n k hkn w s hs
        (fun _ x => Real.exp (t * (x - p))))
  have hprod :
      (∏ j ∈ s,
        (p * Real.exp (t * (1 - p)) +
          (1 - p) * Real.exp (-t * p))) ≤
        ∏ j ∈ s, Real.exp (t ^ 2 / 8) := by
    apply Finset.prod_le_prod
    · intro _j _hj
      exact add_nonneg
        (mul_nonneg hp₀ (Real.exp_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hp₁) (Real.exp_nonneg _))
    · intro _j _hj
      exact wallBernoulli_centered_mgf (p := p) (t := t) hp₀ hp₁
  calc
    (∑ u : Fin n → Fin 2,
      Real.exp
        (t * (∑ j ∈ s,
          (wallUniformWordIndicator n k hkn w j u - ((2 : ℝ) ^ k)⁻¹)))) =
        ∑ u : Fin n → Fin 2,
          ∏ j ∈ s,
            Real.exp
              (t * (wallUniformWordIndicator n k hkn w j u - p)) := by
                apply Finset.sum_congr rfl
                intro u _
                exact (hexp_prod u).symm
    _ = (2 : ℝ) ^ n *
          ∏ j ∈ s,
            (p * Real.exp (t * (1 - p)) +
              (1 - p) * Real.exp (-t * p)) := hfactor
    _ ≤ (2 : ℝ) ^ n * ∏ j ∈ s, Real.exp (t ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 : ℝ) ^ n * Real.exp ((s.card : ℝ) * t ^ 2 / 8) := by
      congr 1
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      ring

#print axioms wallUniform_product_factor
#print axioms wallBernoulli_centered_mgf
#print axioms wallUniform_disjoint_mgf

end Agafonov.Wall1949
