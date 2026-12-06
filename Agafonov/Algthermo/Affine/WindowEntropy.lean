module
public import Agafonov.Algthermo.AffineSelection
public import Agafonov.Algthermo.FiniteWordEmpiricalEntropy
public import Agafonov.Becher.Bch33PrefixCodes
@[expose] public section

/-!
# Empirical entropy of finite windows

The chain rule and changes of sample coordinates used in Theorem A and
Proposition B0 of the affine Kamae–Weiss argument are exact on a finite
sample. The unnormalized formulas also apply to empty activity fibers.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Agafonov.Algthermo.Storage.FiniteWordPieces
open scoped BigOperators

/-- Number of sample indices with the same observation as the given index. -/
noncomputable def observationCount {I A : Type*} (S : Finset I) (x : I → A) (t : I) : ℕ := by
  classical
  exact (S.filter (fun s => x s = x t)).card

private theorem observationCount_pos {I A : Type*} {S : Finset I} (x : I → A)
    {t : I} (ht : t ∈ S) : 0 < observationCount S x t := by
  classical
  unfold observationCount
  exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩

private theorem observationCount_congr {I A B : Type*} {S : Finset I}
    (x : I → A) (y : I → B) {t : I}
    (h : ∀ s ∈ S, x s = x t ↔ y s = y t) :
    observationCount S x t = observationCount S y t := by
  classical
  unfold observationCount
  apply congrArg Finset.card
  ext s
  simp only [Finset.mem_filter]
  exact and_congr_right (h s)

/-- Sum of conditional description lengths in bits over a finite sample. -/
noncomputable def sampleConditionalBitSum {I A C : Type*} (S : Finset I)
    (x : I → A) (c : I → C) : ℝ :=
  ∑ t ∈ S, (Real.logb 2 (observationCount S c t) -
    Real.logb 2 (observationCount S (fun s => (c s, x s)) t))

/-- The unnormalized sum on the affine convention's sample `[1,N]`. -/
theorem sampleConditionalBitSum_Icc {A C : Type*} (x : ℕ → A) (c : ℕ → C) (N : ℕ) :
    sampleConditionalBitSum (Finset.Icc 1 N) x c = (N : ℝ) * conditionalBits x c N := by
  classical
  by_cases hN : N = 0
  · subst N
    simp [sampleConditionalBitSum]
  · let S := Finset.Icc 1 N
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold conditionalBits
    rw [mul_div_cancel₀ _ hN']
    unfold sampleConditionalBitSum
    apply Finset.sum_congr rfl
    intro t ht
    have hc : (observationCount S c t : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (observationCount_pos c ht).ne'
    have hx : (observationCount S (fun s => (c s, x s)) t : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (observationCount_pos (fun s => (c s, x s)) ht).ne'
    have hj : (S.filter (fun s => c s = c t ∧ x s = x t)).card =
        observationCount S (fun s => (c s, x s)) t := by
      unfold observationCount
      apply congrArg Finset.card
      ext s
      simp only [Finset.mem_filter, Prod.mk.injEq]
    change _ = Real.logb 2 ((observationCount S c t : ℝ) /
      ((S.filter fun s => c s = c t ∧ x s = x t).card : ℝ))
    rw [hj, Real.logb_div hc hx]

/-- Recoding the values and the context through the same sample partitions
preserves the empirical conditional description length. -/
theorem sampleConditionalBitSum_congr {I A B C D : Type*} (S : Finset I)
    (x : I → A) (y : I → B) (c : I → C) (d : I → D)
    (hcontext : ∀ s ∈ S, ∀ t ∈ S, c s = c t ↔ d s = d t)
    (hjoint : ∀ s ∈ S, ∀ t ∈ S, (c s, x s) = (c t, x t) ↔ (d s, y s) = (d t, y t)) :
    sampleConditionalBitSum S x c = sampleConditionalBitSum S y d := by
  unfold sampleConditionalBitSum
  apply Finset.sum_congr rfl
  intro t ht
  rw [observationCount_congr c d (fun s hs => hcontext s hs t ht),
    observationCount_congr (fun s => (c s, x s)) (fun s => (d s, y s))
      (fun s hs => hjoint s hs t ht)]

/-- The exact chain rule, with arbitrary observation types and no positivity
condition on the size of the sample. -/
theorem sampleConditionalBitSum_prod {I A B C : Type*} (S : Finset I)
    (x : I → A) (y : I → B) (c : I → C) :
    sampleConditionalBitSum S (fun t => (x t, y t)) c =
      sampleConditionalBitSum S x c + sampleConditionalBitSum S y (fun t => (c t, x t)) := by
  unfold sampleConditionalBitSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [observationCount_congr (fun s => (c s, x s, y s)) (fun s => ((c s, x s), y s))
    (fun s _ => by simp only [Prod.mk.injEq, and_assoc])]
  ring

/-- The chain rule for an ordered window conditions each coordinate on exactly
its predecessors and the initial context. -/
theorem sampleConditionalBitSum_vector {I A C : Type*} (S : Finset I)
    {m : ℕ} (x : I → Fin m → A) (c : I → C) :
    sampleConditionalBitSum S x c = ∑ i : Fin m,
      sampleConditionalBitSum S (fun t => x t i)
        (fun t => (c t, fun j : Fin i.val => x t ⟨j.val, j.isLt.trans i.isLt⟩)) := by
  induction m with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      unfold sampleConditionalBitSum
      apply Finset.sum_eq_zero
      intro t _
      rw [observationCount_congr c (fun s => (c s, x s)) (fun s _ => by
        have heq : x s = x t := funext (fun i => Fin.elim0 i)
        simp only [Prod.mk.injEq, heq, and_true]), sub_self]
  | succ m ih =>
      let initial (t : I) (j : Fin m) := x t j.castSucc
      let last (t : I) := x t (Fin.last m)
      have hvec (u t : I) : x u = x t ↔ (initial u, last u) = (initial t, last t) := by
        constructor
        · intro h
          exact Prod.ext (congrArg (fun w j => w (Fin.castSucc j)) h)
            (congrFun h (Fin.last m))
        · intro h
          funext j
          refine Fin.lastCases (congrArg Prod.snd h) (fun k => ?_) j
          exact congrFun (congrArg Prod.fst h) k
      have h := sampleConditionalBitSum_congr S x (fun t => (initial t, last t)) c c
        (fun _ _ _ _ => Iff.rfl) (fun u _ t _ => by
          constructor
          · intro heq
            obtain ⟨hc, hx⟩ := Prod.mk.inj heq
            exact Prod.ext hc ((hvec u t).mp hx)
          · intro heq
            obtain ⟨hc, hx⟩ := Prod.mk.inj heq
            exact Prod.ext hc ((hvec u t).mpr hx))
      rw [h, sampleConditionalBitSum_prod, ih initial, Fin.sum_univ_castSucc]
      rfl

/-- A value determined by the conditioning context contributes zero length. -/
theorem sampleConditionalBitSum_zero_of_determined {I A C : Type*} (S : Finset I)
    (x : I → A) (c : I → C)
    (h : ∀ u ∈ S, ∀ t ∈ S, c u = c t → x u = x t) :
    sampleConditionalBitSum S x c = 0 := by
  unfold sampleConditionalBitSum
  apply Finset.sum_eq_zero
  intro t ht
  rw [observationCount_congr c (fun u => (c u, x u)) (fun u hu => by
    simp only [Prod.mk.injEq]
    exact ⟨fun hc => ⟨hc, h u hu t ht hc⟩, And.left⟩), sub_self]

private theorem observationCount_map {I J B : Type*} (S : Finset I) (f : I ↪ J)
    (d : J → B) (t : I) : observationCount (S.map f) d (f t) = observationCount S (d ∘ f) t := by
  classical
  unfold observationCount
  have h : ((S.map f).filter fun s => d s = d (f t)) =
      (S.filter fun s => d (f s) = d (f t)).map f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hd⟩
      exact ⟨i, ⟨hi, hd⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hd⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hd⟩
  rw [h, Finset.card_map]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Function.comp_apply]

/-- Reindexing the sample along an embedding preserves its conditional entropy sum. -/
theorem sampleConditionalBitSum_map {I J A C : Type*} (S : Finset I) (f : I ↪ J)
    (x : J → A) (c : J → C) :
    sampleConditionalBitSum (S.map f) x c = sampleConditionalBitSum S (x ∘ f) (c ∘ f) := by
  unfold sampleConditionalBitSum
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro t _
  simp only [observationCount_map, Function.comp_def]

/-- A conditioning phase splits the description length into the sums on its fibers. -/
theorem sampleConditionalBitSum_split {I A C D : Type*} [DecidableEq D] (S : Finset I)
    (x : I → A) (c : I → C) (phase : I → D) :
    sampleConditionalBitSum S x (fun t => (phase t, c t)) =
      ∑ a ∈ S.image phase, sampleConditionalBitSum (S.filter fun t => phase t = a) x c := by
  classical
  let score (t : I) := Real.logb 2 (observationCount S (fun s => (phase s, c s)) t) -
    Real.logb 2 (observationCount S (fun s => ((phase s, c s), x s)) t)
  calc
    _ = ∑ t ∈ S, score t := rfl
    _ = ∑ a ∈ S.image phase, ∑ t ∈ S.filter (fun t => phase t = a), score t :=
      (Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image phase)
        (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩) score).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      unfold sampleConditionalBitSum
      apply Finset.sum_congr rfl
      intro t ht
      have ha := (Finset.mem_filter.mp ht).2
      have hc : observationCount S (fun s => (phase s, c s)) t =
          observationCount (S.filter fun s => phase s = a) c t := by
        unfold observationCount
        apply congrArg Finset.card
        ext s
        simp only [Finset.mem_filter, Prod.mk.injEq, ha, and_assoc]
      have hx : observationCount S (fun s => ((phase s, c s), x s)) t =
          observationCount (S.filter fun s => phase s = a) (fun s => (c s, x s)) t := by
        unfold observationCount
        apply congrArg Finset.card
        ext s
        simp only [Finset.mem_filter, Prod.mk.injEq, ha, and_assoc]
      simp only [score, hc, hx]

/-- A union of context fibers can be kept in isolation if the outcome is
already determined on the omitted fibers. -/
theorem sampleConditionalBitSum_filter_eq {I A C : Type*} (S : Finset I)
    (x : I → A) (c : I → C) (good : I → Prop) [DecidablePred good]
    (hsaturated : ∀ s ∈ S, ∀ t ∈ S, c s = c t → (good s ↔ good t))
    (hdet : ∀ s ∈ S, ∀ t ∈ S, ¬ good t → c s = c t → x s = x t) :
    sampleConditionalBitSum S x c = sampleConditionalBitSum (S.filter good) x c := by
  classical
  unfold sampleConditionalBitSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hgood : good t
  · have hcount : observationCount S c t = observationCount (S.filter good) c t := by
      unfold observationCount
      apply congrArg Finset.card
      ext s
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hs, he⟩
        exact ⟨⟨hs, (hsaturated s hs t ht he).mpr hgood⟩, he⟩
      · rintro ⟨⟨hs, _⟩, he⟩
        exact ⟨hs, he⟩
    have hjoint : observationCount S (fun s => (c s, x s)) t =
        observationCount (S.filter good) (fun s => (c s, x s)) t := by
      unfold observationCount
      apply congrArg Finset.card
      ext s
      simp only [Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨hs, hc, hx⟩
        exact ⟨⟨hs, (hsaturated s hs t ht hc).mpr hgood⟩, hc, hx⟩
      · rintro ⟨⟨hs, _⟩, hc, hx⟩
        exact ⟨hs, hc, hx⟩
    rw [ite_eq_left hgood, hcount, hjoint]
  · rw [ite_eq_right hgood, observationCount_congr c (fun s => (c s, x s)) (fun s hs => by
      simp only [Prod.mk.injEq]
      exact ⟨fun hc => ⟨hc, hdet s hs t ht hgood hc⟩, And.left⟩), sub_self]

/-- The active positions for a positive dilation form an initial interval. -/
theorem activeSample_eq {a N : ℕ} (ha : 0 < a) :
    ((Finset.Icc 1 N).filter fun t => a * t ≤ N) = Finset.Icc 1 (N / a) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have h : t ≤ N / a ↔ a * t ≤ N := by
    simpa only [Nat.mul_comm t a] using (Nat.le_div_iff_mul_le ha : t ≤ N / a ↔ t * a ≤ N)
  constructor
  · rintro ⟨⟨hpos, _⟩, ht⟩
    exact ⟨hpos, h.mpr ht⟩
  · rintro ⟨hpos, ht⟩
    have hmul := h.mp ht
    refine ⟨⟨hpos, ?_⟩, hmul⟩
    calc
      t = 1 * t := (one_mul t).symm
      _ ≤ a * t := Nat.mul_le_mul_right t ha
      _ ≤ N := hmul

/-- A single active affine coordinate is a full residue class on its shifted
physical interval. The endpoint is the original cutoff plus the fixed offset. -/
theorem activeAffineSample_eq {a N : ℕ} (ha : 0 < a) (c : ℕ) :
    (Finset.Icc 1 (N / a)).image (fun t => a * t + c) =
      (Finset.Ioc c (N + c)).filter (fun t => a ∣ t - c) := by
  ext t
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨j, ⟨hj, hN⟩, rfl⟩
    have hjN : a * j ≤ N := by
      simpa only [Nat.mul_comm j a] using (Nat.le_div_iff_mul_le ha).mp hN
    have hjpos := Nat.mul_pos ha hj
    exact ⟨⟨by omega, by omega⟩, j, by omega⟩
  · rintro ⟨⟨htc, htN⟩, j, hj⟩
    have hsum : a * j + c = t := by omega
    refine ⟨j, ⟨?_, ?_⟩, hsum⟩
    · by_contra! h
      have hz : j = 0 := by omega
      simp only [hz, Nat.mul_zero, zero_add] at hsum
      omega
    · apply (Nat.le_div_iff_mul_le ha).mpr
      rw [Nat.mul_comm j a]
      omega

/-- Conditional empirical entropy is bounded by the logarithm of the alphabet size. -/
theorem conditionalBits_le_log_card_div_log {A C : Type*} [Fintype A]
    (x : ℕ → A) (c : ℕ → C) (N : ℕ) :
    conditionalBits x c N ≤ Real.log (Fintype.card A : ℝ) / Real.log 2 := by
  classical
  let S := Finset.Icc 1 N
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let : Nonempty A := ⟨x 0⟩
  have hcardPos : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  by_cases hN : N = 0
  · subst N
    simp [conditionalBits, div_nonneg (Real.log_nonneg hcardPos) hlog.le]
  have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hN⟩⟩
  have h := empiricalBits_factor x c (fun _ => ()) N
  change conditionalBits x c N ≤ conditionalBits x (fun _ => ()) N at h
  refine h.trans ?_
  have hconst : conditionalBits x (fun _ => ()) N = empiricalSurprisal S x := by
    simp [conditionalBits, empiricalSurprisal, S, Agafonov.Algthermo.Storage.logBits, Real.logb]
  rw [hconst, empiricalSurprisal_eq_finite_entropy S hS x]
  apply div_le_div_of_nonneg_right _ hlog.le
  simpa only [Real.negMulLog_eq_neg, Finset.sum_neg_distrib] using
    Agafonov.Becher.entropy_le_log_card _ (sampleLaw_nonneg S x) (sampleLaw_sum S hS x)

/-- A coarse entropy bound sufficient for boundedness of empirical sequences. -/
theorem conditionalBits_le_card_div_log {A C : Type*} [Fintype A]
    (x : ℕ → A) (c : ℕ → C) (N : ℕ) :
    conditionalBits x c N ≤ (Fintype.card A : ℝ) / Real.log 2 := by
  let : Nonempty A := ⟨x 0⟩
  have hcardPos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  refine (conditionalBits_le_log_card_div_log x c N).trans
    (div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num)))
  exact (Real.log_le_sub_one_of_pos hcardPos).trans (sub_le_self _ zero_le_one)

/-- Recoding a window with unchanged fibers preserves the normalized entropy. -/
theorem conditionalBits_congr_observations {A B C : Type*} (x : ℕ → A) (y : ℕ → B)
    (c : ℕ → C) (N : ℕ) (h : ∀ s t, x s = x t ↔ y s = y t) :
    conditionalBits x c N = conditionalBits y c N := by
  by_cases hN : N = 0
  · simp [hN, conditionalBits]
  · have H := sampleConditionalBitSum_congr (Finset.Icc 1 N) x y c c
      (fun _ _ _ _ => Iff.rfl) (fun s _ t _ => by
        simp only [Prod.mk.injEq, h s t])
    rw [sampleConditionalBitSum_Icc, sampleConditionalBitSum_Icc] at H
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN) H

end Agafonov.Algthermo.Affine
