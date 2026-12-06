module
public import Agafonov.Algthermo.Energy.ChannelIncrementVariance
public import Agafonov.Algthermo.Energy.ChannelChebyshev
public import Agafonov.Algthermo.Energy.TupleProbabilities
public import Agafonov.Algthermo.Energy.ReturnTupleUngrouping
public import Agafonov.Algthermo.Energy.ReturnCode
public import Agafonov.Algthermo.Energy.CompleteComponents
@[expose] public section

/-!
# Length concentration and forbidden-window occurrence

This gives the length and forbidden-word estimates for Lemma Rates(c).

Independent return macros have concentrated total letter length. A
specified positive-mass window can also be tested in disjoint groups.
A padded return completion places the common forbidden word in one
such window, so the probability of missing it tends to zero.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem centered_scalar_sq_summable {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (f : Ω → ℝ)
    (h₂ : Summable (fun x => p.mass x * (f x)^2)) (m : ℝ) :
    Summable (fun x => p.mass x * (f x - m)^2) := by
  let G (x : Ω) := 2 * (p.mass x * (f x)^2) + p.mass x * (2 * m^2)
  have hG : Summable G := (h₂.mul_left _).add (p.total.summable.mul_right _)
  apply hG.of_nonneg_of_le (fun x => mul_nonneg (p.nonneg x) (sq_nonneg _))
  intro x
  calc
    _ ≤ p.mass x * (2 * ((f x)^2 + m^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x + m)]) (p.nonneg x)
    _ = _ := by dsimp only [G]; ring

/-- The probability of a linear-scale deviation of an iid scalar sum is
at most its one-step variance divided by the count and squared tolerance. -/
theorem iidScalar_deviation_le {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (f : Ω → ℝ)
    (h₁ : Summable (fun x => p.mass x * f x))
    (h₂ : Summable (fun x => p.mass x * (f x)^2))
    (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    let m := ∑' x, p.mass x * f x
    let V := ∑' x, p.mass x * (f x - m)^2
    tupleProbability p n (fun Y => ε * (n : ℝ) ≤ |(∑ i, f (Y i)) - (n : ℝ) * m|) ≤
      V / (ε^2 * (n : ℝ)) := by
  let m := ∑' x, p.mass x * f x
  let V := ∑' x, p.mass x * (f x - m)^2
  let step : PUnit.{1} → Ω → PUnit.{1} := fun _ _ => PUnit.unit
  let X : PUnit.{1} → Ω → ℝ := fun _ x => f x - m
  have hmean : HasSum (fun x => p.mass x * (f x - m)) 0 := by
    have hmean₁ : HasSum (fun x => p.mass x * f x) m := h₁.hasSum
    simpa only [Pi.sub_apply, mul_sub, one_mul, sub_self] using
      hmean₁.sub (p.total.mul_right m)
  have hsq := centered_scalar_sq_summable p f h₂ m
  obtain ⟨_, hs, hV⟩ := channelIncrementSum_iid_moments p hℓ step X V
    (fun _ => hmean) (fun _ => hsq) (fun _ => le_rfl) n PUnit.unit
  have hwalk (L : List Ω) : channelIncrementSum step X L PUnit.unit =
      (L.map fun x => f x - m).sum := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [channelIncrementSum, step, X, List.map_cons, List.sum_cons, ih]
  have he (Y : Fin n → Ω) : channelIncrementSum step X (List.ofFn Y) PUnit.unit =
      (∑ i, f (Y i)) - (n : ℝ) * m := by
    rw [hwalk, List.map_ofFn, List.sum_ofFn]
    change (∑ i, (f (Y i) - m)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp only [he] at hs hV
  exact channelDeviation_le_inv_count (plantingTupleWeight p)
    (fun Y => (∑ i, f (Y i)) - (n : ℝ) * m)
    (plantingIIDTupleLaw p hℓ n).nonneg hs n hn V ε hε hV

/-- The total length of an iid tuple concentrates about the count times
the mean slot length. -/
theorem tupleProbability_length_deviation_le {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (h₂ : Summable (fun x => p.mass x * (ℓ x)^2))
    (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    tupleProbability p n (fun Y =>
        ε * (n : ℝ) ≤ |(∑ i, ℓ (Y i)) - (n : ℝ) * p.meanLength|) ≤
      (∑' x, p.mass x * (ℓ x - p.meanLength)^2) / (ε^2 * (n : ℝ)) :=
  iidScalar_deviation_le p hℓ ℓ p.moment_summable h₂ n hn ε hε

private theorem eventually_count_div_lt (V η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ V / (n : ℝ) < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (V / η)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop N] with n hn hm
  have hn' : 0 < n := Nat.succ_le_iff.mp hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have hlarge : V / η < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hm)
  exact ⟨hn', (div_lt_iff₀ hnR).2 (by
    simpa only [mul_comm] using (div_lt_iff₀ hη).1 hlarge)⟩

/-- At multiples of any positive window width, the length deviation
probability is eventually below any positive tolerance. -/
theorem tupleProbability_length_deviation_eventually {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (h₂ : Summable (fun x => p.mass x * (ℓ x)^2))
    (k : ℕ) (hk : 0 < k) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      tupleProbability p (n * k) (fun Y =>
        ε * ((n * k : ℕ) : ℝ) ≤ |(∑ i, ℓ (Y i)) - ((n * k : ℕ) : ℝ) * p.meanLength|) < η := by
  let V := ∑' x, p.mass x * (ℓ x - p.meanLength)^2
  filter_upwards [eventually_count_div_lt (V / (ε^2 * (k : ℝ))) η hη] with n hn
  have h := tupleProbability_length_deviation_le p hℓ h₂ (n * k) (Nat.mul_pos hn.1 hk) ε hε
  apply h.trans_lt
  simpa only [V, Nat.cast_mul, div_div, mul_comm, mul_left_comm, mul_assoc] using hn.2

/-- A positive-mass window eventually occurs with probability arbitrarily
close to one among disjoint aligned windows. -/
theorem tupleProbability_missingFixedWindow_eventually {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    {k : ℕ} (W : Fin k → Ω) (hW : 0 < plantingTupleWeight p W)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      tupleProbability p (n * k)
        (fun Y => ∀ i, (returnTupleUngrouping n k).symm Y i ≠ W) < η := by
  classical
  let len (x : Fin k → Ω) := ((List.ofFn x).map ℓ).sum
  let q : PlantingLaw (Fin k → Ω) len := plantingIIDTupleLaw p hℓ k
  let f (x : Fin k → Ω) : ℝ := if x = W then 1 else 0
  let r := q.mass W
  have hr : 0 < r := hW
  have hlen (x : Fin k → Ω) : 0 ≤ len x := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact hℓ y
  have hf : HasSum (fun x => q.mass x * f x) r := by
    have h := hasSum_single (f := fun x => q.mass x * f x) W
      (fun x hx => by simp only [f, ite_eq_right hx, mul_zero])
    simpa only [f, ite_eq_left rfl, mul_one, r] using h
  have hf₂ : Summable (fun x => q.mass x * (f x)^2) := by
    have he (x : Fin k → Ω) : (f x)^2 = f x := by
      by_cases hx : x = W <;> simp [f, hx]
    simpa only [he] using hf.summable
  let V := ∑' x, q.mass x * (f x - r)^2
  filter_upwards [eventually_count_div_lt (V / r^2) η hη] with n hn
  have he : tupleProbability p (n * k) (fun Y => ∀ i, (returnTupleUngrouping n k).symm Y i ≠ W) =
      tupleProbability q n (fun Y => ∀ i, Y i ≠ W) := by
    unfold tupleProbability
    rw [← (returnTupleUngrouping n k).tsum_eq]
    apply tsum_congr
    intro Y
    simp only [Equiv.symm_apply_apply]
    split_ifs
    · exact (returnTupleUngrouping_prod p.mass Y).symm
    · rfl
  rw [he]
  have hdev := iidScalar_deviation_le q hlen f hf.summable hf₂ n hn.1 r hr
  change tupleProbability q n (fun Y =>
    r * (n : ℝ) ≤ |(∑ i, f (Y i)) - (n : ℝ) * (∑' x, q.mass x * f x)|) ≤ _ at hdev
  rw [hf.tsum_eq] at hdev
  calc
    _ ≤ tupleProbability q n (fun Y => r * (n : ℝ) ≤ |(∑ i, f (Y i)) - (n : ℝ) * r|) := by
      apply tupleProbability_mono q hlen n
      intro Y hY
      have hz : (∑ i, f (Y i)) = 0 :=
        Finset.sum_eq_zero (fun i _ => ite_eq_right (hY i))
      rw [hz, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le), mul_comm r]
    _ ≤ V / (r^2 * (n : ℝ)) := hdev
    _ < η := by simpa only [div_div] using hn.2

private theorem encodedWindows_flatten {Ω α : Type*} (encode : Ω → List α)
    (L : List (List Ω)) :
    (L.flatten.map encode).flatten = (L.map fun X => (X.map encode).flatten).flatten := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    simp only [List.flatten_cons, List.map_append, List.flatten_append, List.map_cons, ih]

/-- If a positive-mass window contains a fixed factor, the concatenation
of iid slots eventually misses that factor with arbitrarily small
probability along the multiples of the window width. -/
theorem tupleProbability_missingFactor_eventually {Ω α : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (encode : Ω → List α) (bad : List α) {k : ℕ} (W : Fin k → Ω)
    (hW : 0 < plantingTupleWeight p W)
    (hbad : ∃ u w, ((List.ofFn W).map encode).flatten = u ++ bad ++ w)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      tupleProbability p (n * k) (fun Y => ¬∃ u w,
        ((List.ofFn Y).map encode).flatten = u ++ bad ++ w) < η := by
  classical
  obtain ⟨u, w, hWbad⟩ := hbad
  filter_upwards [tupleProbability_missingFixedWindow_eventually p hℓ W hW η hη] with n hn
  apply lt_of_le_of_lt _ hn
  apply tupleProbability_mono p hℓ (n * k)
  intro Y hY i hi
  let X := (returnTupleUngrouping n k).symm Y
  let L := List.ofFn fun j : Fin n => ((List.ofFn (X j)).map encode).flatten
  have hL : ((List.ofFn Y).map encode).flatten = L.flatten := by
    have hUX : returnTupleUngrouping n k X = Y := (returnTupleUngrouping n k).apply_symm_apply Y
    rw [← hUX, returnTupleUngrouping_ofFn, encodedWindows_flatten, List.map_ofFn]; rfl
  have hm : ((List.ofFn W).map encode).flatten ∈ L := by
    apply List.mem_ofFn.mpr
    exact ⟨i, congrArg (fun Z : Fin k → Ω => ((List.ofFn Z).map encode).flatten) hi⟩
  obtain ⟨a, c, hL'⟩ := List.append_of_mem hm
  apply hY
  refine ⟨a.flatten ++ u, w ++ c.flatten, ?_⟩
  rw [hL, hL', List.flatten_append, List.flatten_cons, hWbad]
  simp only [List.append_assoc]

/-- The letter word read from a macro of first returns. -/
def returnMacroLetterWord {b p : ℕ} {v : List (Fin b)}
    (x : Fin p → {y : List (Fin b) // FirstReturnWord v y}) : List (Fin b) :=
  ((List.ofFn x).map Subtype.val).flatten

private theorem exists_ofFn_at_length {α : Type*} (L : List α) (n : ℕ) (h : L.length = n) :
    ∃ x : Fin n → α, List.ofFn x = L := by
  subst n
  exact ⟨L.get, List.ofFn_get L⟩

/-- Any fixed word occurs in one tuple of equal-size return macros.
Only copies of the marker are added after the return completion. -/
theorem exists_returnMacroWindow_containing {b p : ℕ} {v : List (Fin b)}
    (hv : v ≠ []) (hp : 0 < p) (bad : List (Fin b)) :
    ∃ (k : ℕ) (W : Fin k → Fin p → {y : List (Fin b) // FirstReturnWord v y}),
      0 < k ∧ ∃ u w, ((List.ofFn W).map returnMacroLetterWord).flatten = u ++ bad ++ w := by
  obtain ⟨e, Y, _, _, hY, hfirst, hflat⟩ := firstReturn_bounded_extension hv bad
  let R := {y : List (Fin b) // FirstReturnWord v y}
  let A : List R := Y.attach.map (fun y => ⟨y.val, hfirst y.val y.property⟩)
  have hA : A.map Subtype.val = Y := by
    change (Y.attach.map (fun y => (⟨y.val, hfirst y.val y.property⟩ : R))).map Subtype.val = Y
    rw [List.map_map]
    exact List.attach_map_subtype_val Y
  let k := Y.length
  have hk : 0 < k := List.length_pos_iff.mpr hY
  have hkA : A.length = k := by simpa only [List.length_map] using congrArg List.length hA
  have hle : A.length ≤ k * p := by
    rw [hkA]
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * p := Nat.mul_le_mul_left k (Nat.succ_le_iff.mpr hp)
  let pad : List R := List.replicate (k * p - A.length) ⟨v, firstReturnWord_marker v⟩
  let B := A ++ pad
  have hlen : B.length = k * p := by
    simp only [B, pad, List.length_append, List.length_replicate, Nat.add_sub_of_le hle]
  obtain ⟨Z, hZ⟩ := exists_ofFn_at_length B (k * p) hlen
  let W : Fin k → Fin p → R := (returnTupleUngrouping k p).symm Z
  have hW : returnTupleUngrouping k p W = Z := (returnTupleUngrouping k p).apply_symm_apply Z
  have he := returnTupleUngrouping_word W
  rw [hW] at he
  have hw : ((List.ofFn W).map returnMacroLetterWord).flatten = ((List.ofFn Z).map Subtype.val).flatten := by
    simp only [List.map_ofFn, returnMacroLetterWord, Function.comp_def]
    exact he.symm
  refine ⟨k, W, hk, [], e ++ (pad.map Subtype.val).flatten, ?_⟩
  rw [hw, hZ]
  simp only [B, List.map_append, List.flatten_append, hA, hflat, List.nil_append, List.append_assoc]

/-- For any full-support return-macro law with finite second letter-length
moment, there is one window width on which both coarse-cell estimates
hold eventually: length is close to its mean, and the cell contains a
word forbidden inside every incomplete component. -/
theorem exists_returnMacroLength_and_forbidden_concentration {b d p : ℕ}
    (M : WeightedEdges b d) (hb : 0 < b) {v : List (Fin b)} (hv : v ≠ []) (hp : 0 < p)
    (μ : PlantingLaw (Fin p → {y : List (Fin b) // FirstReturnWord v y})
      (fun x => (returnMacroLetterWord x).length))
    (hfull : ∀ x, 0 < μ.mass x)
    (h₂ : Summable (fun x => μ.mass x * ((returnMacroLetterWord x).length : ℝ)^2)) :
    ∃ (bad : List (Fin b)) (k : ℕ), bad ≠ [] ∧ 0 < k ∧
      (∀ s : Fin d, ¬ M.CompleteComponent (M.tropicalClassStates s) →
        ∀ i j, ¬ M.supports (M.tropicalClassStates s) bad i j) ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n : ℕ in atTop,
        tupleProbability μ (n * k) (fun Y =>
          ε * ((n * k : ℕ) : ℝ) ≤
            |(((List.ofFn Y).map returnMacroLetterWord).flatten.length : ℝ) -
              ((n * k : ℕ) : ℝ) * μ.meanLength|) < η ∧
        tupleProbability μ (n * k) (fun Y => ¬∃ u w,
          ((List.ofFn Y).map returnMacroLetterWord).flatten = u ++ bad ++ w) < η := by
  obtain ⟨bad, hbad, hforbid⟩ := exists_commonComponentForbiddenWord M hb
  obtain ⟨k, W, hk, hWfactor⟩ := exists_returnMacroWindow_containing hv hp bad
  have hWpos : 0 < plantingTupleWeight μ W := Finset.prod_pos fun i _ => hfull (W i)
  have hℓ (x : Fin p → {y : List (Fin b) // FirstReturnWord v y}) :
      0 ≤ ((returnMacroLetterWord x).length : ℝ) := Nat.cast_nonneg _
  refine ⟨bad, k, hbad, hk, hforbid, ?_⟩
  intro ε η hε hη
  have hlength := tupleProbability_length_deviation_eventually μ hℓ h₂ k hk ε η hε hη
  have hfactor := tupleProbability_missingFactor_eventually μ hℓ returnMacroLetterWord
    bad W hWpos hWfactor η hη
  filter_upwards [hlength, hfactor] with n hn hg
  refine ⟨?_, hg⟩
  have he (Y : Fin (n * k) → Fin p → {y : List (Fin b) // FirstReturnWord v y}) :
      (((List.ofFn Y).map returnMacroLetterWord).flatten.length : ℝ) =
        ∑ i, ((returnMacroLetterWord (Y i)).length : ℝ) := by
    rw [List.map_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
    rfl
  simpa only [he] using hn

end
end Agafonov.Algthermo.Energy
