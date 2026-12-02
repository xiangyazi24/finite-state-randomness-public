import Agafonov.Algthermo.HardWallDimension
import Agafonov.Algthermo.EquilibriumDimension
import Agafonov.Kamae1973.MarginalProfiles
import Agafonov.Kamae1973.FiniteLawFactorEntropy
import Agafonov.Kamae1973.EmpiricalObservables
import Agafonov.AdaptiveMultihead
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

/-!
# Finite reconstruction of wall marks

Within a window containing a return, the return positions are exactly the
positive-time minima of the relative walk. A window with no return has
constant false marks. Thus one bit in addition to the underlying word
suffices for reconstruction, uniformly in the window length. The same
support restriction holds on stationary empirical limit profiles.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Split a physical word at a specified time. -/
private theorem wallWord_split (x : ℕ → Fin 2) (a n : ℕ) :
    prefixList x (a + n) =
      prefixList x a ++ prefixList (fun j => x (a + j)) n := by
  induction n with
  | zero =>
      simp only [Nat.add_zero]
      change prefixList x a = prefixList x a ++ []
      rw [List.append_nil]
  | succ n ih =>
      rw [show a + (n + 1) = (a + n) + 1 by omega,
        AdaptiveMultiheadGambler.prefixList_snoc', ih,
        AdaptiveMultiheadGambler.prefixList_snoc', List.append_assoc]

private theorem wallHeight_append (u v : List (Fin 2)) (j : ℕ) :
    walkHeight (u ++ v) (u.length + j) =
      walkHeight u u.length + walkHeight v j := by
  unfold walkHeight
  rw [List.take_append, Nat.add_sub_cancel_left,
    List.take_of_length_le (l := u) (Nat.le_add_right u.length j),
    List.take_length, List.map_append, List.sum_append]

/-- Absolute height and relative window height differ by the height
at the beginning of the window, including its two endpoints. -/
theorem wallHeight_window (x : ℕ → Fin 2) (a n j : ℕ) (hj : j ≤ n) :
    walkHeight (prefixList x (a + j)) (a + j) =
      walkHeight (prefixList x a) a +
        walkHeight (prefixList (fun k => x (a + k)) n) j := by
  let y : ℕ → Fin 2 := fun k => x (a + k)
  have hs : prefixList y n = prefixList y j ++
      prefixList (fun k => y (j + k)) (n - j) := by
    have H := wallWord_split y j (n - j)
    rw [show j + (n - j) = n by omega] at H
    exact H
  have ht : walkHeight (prefixList y n) j = walkHeight (prefixList y j) j := by
    rw [hs]
    unfold walkHeight
    rw [List.take_append_of_le_length (by rw [prefix_length])]
  change walkHeight (prefixList x (a + j)) (a + j) =
    walkHeight (prefixList x a) a + walkHeight (prefixList y n) j
  rw [wallWord_split x a j, ht]
  have H := wallHeight_append (prefixList x a) (prefixList y j) j
  rw [prefix_length] at H
  exact H

/-- The positive-time minimum predicate of a finite binary word. -/
def wallMinimumFlag {n : ℕ} (u : Fin n → Fin 2) (i : Fin n) : Bool :=
  decide (∀ j ≤ n, walkHeight (List.ofFn u) (i.val + 1) ≤
    walkHeight (List.ofFn u) j)

/-- Encode a marked block by its projection and the presence of a mark. -/
def wallWordCode {n : ℕ} (w : Fin n → Fin 2 × Bool) :
    (Fin n → Fin 2) × Bool :=
  (fun i => (w i).1, decide (∃ i : Fin n, (w i).2 = true))

/-- Decode a projected word and the bit specifying whether it has marks. -/
def wallWordDecode {n : ℕ} (s : (Fin n → Fin 2) × Bool) :
    Fin n → Fin 2 × Bool :=
  fun i => (s.1 i, if s.2 then wallMinimumFlag s.1 i else false)

/-- Any marked window of a walk above the wall has the exact minimum
pattern, unless there are no returns in the window. -/
theorem wallWindow_reconstruct (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (a n : ℕ) :
    wallWordDecode (wallWordCode (fun i : Fin n => wallLift x (a + i.val))) =
      (fun i : Fin n => wallLift x (a + i.val)) := by
  classical
  let u : Fin n → Fin 2 := fun i => x (a + i.val)
  let H : ℕ → ℤ := fun j => walkHeight (prefixList x j) j
  let v : ℕ → ℤ := fun j => walkHeight (List.ofFn u) j
  have hrel (j : ℕ) (hj : j ≤ n) : H (a + j) = H a + v j :=
    wallHeight_window x a n j hj
  have hflag (i : Fin n) :
      (wallLift x (a + i.val)).2 = true ↔ H (a + (i.val + 1)) = 0 := by
    change (decide (H (a + i.val + 1) = 0) = true) ↔ _
    rw [decide_eq_true_eq, Nat.add_assoc]
  have hmin (i : Fin n) :
      wallMinimumFlag u i = true ↔ ∀ j ≤ n, v (i.val + 1) ≤ v j := by
    unfold wallMinimumFlag
    rw [decide_eq_true_eq]
  by_cases hmark : ∃ i : Fin n, (wallLift x (a + i.val)).2 = true
  · obtain ⟨k, hk⟩ := hmark
    have hkzero := (hflag k).mp hk
    have hkrel := hrel (k.val + 1) (by omega)
    have hkmin (j : ℕ) (hj : j ≤ n) : v (k.val + 1) ≤ v j := by
      have hnon : 0 ≤ H (a + j) := hx (a + j)
      have hr := hrel j hj
      omega
    funext i
    apply Prod.ext
    · rfl
    · change (if decide (∃ j : Fin n,
          (wallLift x (a + j.val)).2 = true) then
          wallMinimumFlag u i else false) = (wallLift x (a + i.val)).2
      have htrue : (∃ j : Fin n, (wallLift x (a + j.val)).2 = true) := ⟨k, hk⟩
      rw [show decide (∃ j : Fin n, (wallLift x (a + j.val)).2 = true) = true from
        decide_eq_true htrue]
      change wallMinimumFlag u i = (wallLift x (a + i.val)).2
      have hiRel := hrel (i.val + 1) (by omega)
      have he : wallMinimumFlag u i = true ↔
          (wallLift x (a + i.val)).2 = true := by
        rw [hmin, hflag]
        constructor
        · intro hi
          have hiMin := hi (k.val + 1) (by omega)
          have hkMin := hkmin (i.val + 1) (by omega)
          omega
        · intro hi j hj
          have hnon : 0 ≤ H (a + j) := hx (a + j)
          have hr := hrel j hj
          omega
      cases h₁ : wallMinimumFlag u i <;>
        cases h₂ : (wallLift x (a + i.val)).2 <;>
        simp_all
  · funext i
    apply Prod.ext
    · rfl
    · change (if decide (∃ j : Fin n,
          (wallLift x (a + j.val)).2 = true) then
          wallMinimumFlag u i else false) = (wallLift x (a + i.val)).2
      have hfalse : (wallLift x (a + i.val)).2 = false := by
        cases h : (wallLift x (a + i.val)).2 with
        | false => rfl
        | true => exact (hmark ⟨i, h⟩).elim
      have hd : decide (∃ j : Fin n,
        (wallLift x (a + j.val)).2 = true) = false := by
        exact decide_eq_false_iff_not.mpr hmark
      rw [hd, hfalse]
      rfl

/-- Every empirical cylinder outside the reconstructible support has
zero mass, with the same sliding-window convention as empiricalLaw. -/
theorem wallEmpirical_invalid_zero (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (N n : ℕ) (w : Fin n → Fin 2 × Bool)
    (hw : wallWordDecode (wallWordCode w) ≠ w) :
    empiricalLaw (wallLift x) N n w = 0 := by
  classical
  have hcount : wordCount (wallLift x) (List.ofFn w) N = 0 := by
    unfold wordCount
    apply List.countP_eq_zero.mpr
    intro a _ ha
    have hl : prefixList (fun j => wallLift x (a + j)) (List.ofFn w).length =
        List.ofFn w := decide_eq_true_eq.mp ha
    rw [List.length_ofFn] at hl
    change List.ofFn (fun i : Fin n => wallLift x (a + i.val)) = List.ofFn w at hl
    have he := List.ofFn_injective hl
    apply hw
    rw [← he]
    exact wallWindow_reconstruct x hx a n
  unfold empiricalLaw
  rw [hcount, Nat.cast_zero, zero_div]

/-- The finite reconstruction restriction survives every empirical
limit, not just an ergodic or positive-return profile. -/
theorem wallProfile_invalid_zero (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) (n : ℕ)
    (w : Fin n → Fin 2 × Bool) (hw : wallWordDecode (wallWordCode w) ≠ w) :
    μ.law n w = 0 := by
  have hne : (atTop ⊓ Filter.principal S).NeBot := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  letI : NeBot (atTop ⊓ Filter.principal S) := hne
  have he : (fun N => empiricalLaw (wallLift x) N n w) = fun _ => (0 : ℝ) :=
    funext fun N => wallEmpirical_invalid_zero x hx N n w hw
  have h := hμ.2 n w
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The projected limit law is a limit profile of the original tape. -/
theorem wallProfile_firstMarginal (x : ℕ → Fin 2)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    IsLimitProfile x S (Kamae1973.firstMarginal μ) := by
  exact (Kamae1973.pair_limit_implies_marginals x
    (fun t => (wallLift x t).2) S μ hμ).1

/-- A finite deterministic recoding can be reversed on the support
of its law. -/
private theorem pushforward_comp {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (f : A → B) (g : B → C) (p : A → ℝ) :
    Kamae1973.finitePushforward g (Kamae1973.finitePushforward f p) =
      Kamae1973.finitePushforward (g ∘ f) p := by
  classical
  funext c
  unfold Kamae1973.finitePushforward
  calc
    _ = ∑ b : B, ∑ a : A,
        if f a = b then (if g b = c then p a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : g b = c <;> simp [h]
    _ = ∑ a : A, ∑ b : B,
        if f a = b then (if g b = c then p a else 0) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp

private theorem pushforward_recover {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A → B) (g : B → A) (p : A → ℝ)
    (h : ∀ a, g (f a) ≠ a → p a = 0) :
    Kamae1973.finitePushforward g (Kamae1973.finitePushforward f p) = p := by
  classical
  rw [pushforward_comp]
  funext a
  unfold Kamae1973.finitePushforward
  calc
    _ = ∑ b : A, if b = a then p b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : g (f b) = b
      · simp only [Function.comp_apply, hb]
      · rw [h b hb]
        simp
    _ = _ := by simp

private theorem pushforward_fst {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] (p : A × B → ℝ) :
    Kamae1973.finitePushforward Prod.fst p = finiteFstMarginal p := by
  classical
  funext a
  unfold Kamae1973.finitePushforward finiteFstMarginal
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ u : A, if u = a then ∑ v : B, p (u, v) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u = a <;> simp [hu]
    _ = _ := by simp

private def wallPairWordEquiv (n : ℕ) :
    ((Fin n → Fin 2) × (Fin n → Bool)) ≃ (Fin n → Fin 2 × Bool) where
  toFun uv i := (uv.1 i, uv.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv uv := by
    rcases uv with ⟨u, v⟩
    rfl
  right_inv w := by
    funext i
    rfl

private theorem wallProjection_law (μ : BlockFamily (Fin 2 × Bool))
    (n : ℕ) :
    Kamae1973.finitePushforward (fun w : Fin n → Fin 2 × Bool =>
      fun i => (w i).1) (μ.law n) = (Kamae1973.firstMarginal μ).law n := by
  classical
  funext u
  unfold Kamae1973.finitePushforward
  let e := wallPairWordEquiv n
  have h := e.sum_comp
    (fun w : Fin n → Fin 2 × Bool => if (fun i => (w i).1) = u then μ.law n w else 0)
  change (∑ p : (Fin n → Fin 2) × (Fin n → Bool),
      if p.1 = u then μ.law n (fun i => (p.1 i, p.2 i)) else 0) = _ at h
  rw [← h, Fintype.sum_prod_type]
  change (∑ a : Fin n → Fin 2, ∑ v : Fin n → Bool,
      if a = u then μ.law n (fun i => (a i, v i)) else 0) =
    ∑ v : Fin n → Bool, μ.law n (fun i => (u i, v i))
  calc
    _ = ∑ a : Fin n → Fin 2,
        if a = u then ∑ v : Fin n → Bool, μ.law n (fun i => (a i, v i)) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = u <;> simp [ha]
    _ = _ := by simp

/-- At every block length the marked law has at most one bit of
additional entropy beyond its binary projection. -/
theorem wallProfile_blockEntropy (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) (n : ℕ) :
    (Kamae1973.firstMarginal μ).blockEntropy n ≤ μ.blockEntropy n ∧
      μ.blockEntropy n ≤ (Kamae1973.firstMarginal μ).blockEntropy n + Real.log 2 := by
  classical
  let p := μ.law n
  let q := Kamae1973.finitePushforward (@wallWordCode n) p
  have hq0 : ∀ s, 0 ≤ q s :=
    Kamae1973.finitePushforward_nonneg _ p (μ.nonneg n)
  have hq1 : ∑ s, q s = 1 :=
    (Kamae1973.finitePushforward_sum _ p).trans (μ.normalized n)
  have hrecover : Kamae1973.finitePushforward (@wallWordDecode n) q = p :=
    pushforward_recover (@wallWordCode n) (@wallWordDecode n) p
      (wallProfile_invalid_zero x hx S μ hμ n)
  have hfst : finiteFstMarginal q = (Kamae1973.firstMarginal μ).law n := by
    rw [← pushforward_fst]
    change Kamae1973.finitePushforward Prod.fst
      (Kamae1973.finitePushforward (@wallWordCode n) p) = _
    rw [pushforward_comp]
    exact wallProjection_law μ n
  have hlow := Kamae1973.finiteLawEntropy_pushforward_le
    (fun w : Fin n → Fin 2 × Bool => fun i => (w i).1) p
      (μ.nonneg n) (μ.normalized n)
  rw [wallProjection_law] at hlow
  refine ⟨hlow, ?_⟩
  have hupper := Kamae1973.finiteLawEntropy_pushforward_le
    (@wallWordDecode n) q hq0 hq1
  rw [hrecover] at hupper
  have hsplit := finiteLawEntropy_le_add_marginals q hq0 hq1
  rw [hfst] at hsplit
  have hbool : finiteLawEntropy (finiteSndMarginal q) ≤ Real.log 2 := by
    have H := finiteGibbsEntropy_bound (finiteSndMarginal q)
      (fun _ : Bool => (1 : ℝ)) (finiteSndMarginal_nonneg q hq0)
      (finiteSndMarginal_sum q hq1) (fun _ => zero_lt_one)
    simpa using H
  exact hupper.trans (hsplit.trans
    (add_le_add (le_refl (finiteLawEntropy ((Kamae1973.firstMarginal μ).law n))) hbool))

/-- The uniform one-bit cost vanishes in the entropy rate. No inducing
or positive recurrence hypothesis is needed for this factor identity. -/
theorem wallProfile_entropyRate (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    μ.entropyRate = (Kamae1973.firstMarginal μ).entropyRate := by
  let ν := Kamae1973.firstMarginal μ
  have hν := Kamae1973.entropyRate_tendsto ν
  have hμt := Kamae1973.entropyRate_tendsto μ
  have hnat : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k : ℕ => Nat.le_succ k)
      tendsto_id)
  have hz : Tendsto (fun k : ℕ => Real.log 2 / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hsum : Tendsto (fun k : ℕ =>
      ν.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ) +
        Real.log 2 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 ν.entropyRate) := by
    simpa only [add_zero] using hν.add hz
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto' hμt hsum
    intro k
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (wallProfile_blockEntropy x hx S μ hμ (k + 1)).2 (Nat.cast_nonneg _)
  · apply le_of_tendsto_of_tendsto' hν hμt
    intro k
    exact div_le_div_of_nonneg_right
      (wallProfile_blockEntropy x hx S μ hμ (k + 1)).1 (Nat.cast_nonneg _)

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.wallHeight_window
#print axioms Agafonov.Algthermo.wallWindow_reconstruct
#print axioms Agafonov.Algthermo.wallEmpirical_invalid_zero
#print axioms Agafonov.Algthermo.wallProfile_invalid_zero
#print axioms Agafonov.Algthermo.wallProfile_firstMarginal
#print axioms Agafonov.Algthermo.wallProfile_blockEntropy
#print axioms Agafonov.Algthermo.wallProfile_entropyRate
