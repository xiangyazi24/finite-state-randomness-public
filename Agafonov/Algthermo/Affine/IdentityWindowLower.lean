module
public import Agafonov.Algthermo.Affine.IdentityWindowCoordinates
@[expose] public section

/-!
# Lower entropy bound for identity windows

Theorem A compares the actual window entropy with the empirical entropy
under a common finite past context.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

noncomputable def windowCoordinateForm (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (i : Fin (identityWindowKeys D R).card) : AffineForm :=
  ⟨(identityWindowIndex D R i).1, hD _ (identityWindowIndex_mem D R i).1,
    (identityWindowIndex D R i).2⟩

private theorem windowCoordinateForm_cell (D : Finset ℕ) (R : ℕ) (hD : ∀ a ∈ D, 0 < a)
    (i : Fin (identityWindowKeys D R).card) (n : ℕ) :
    (windowCoordinateForm D R hD i).cell n = identityWindowAddress D R i n := by
  simp only [windowCoordinateForm, AffineForm.cell, identityWindowAddress,
    ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

/-- The fixed past form that reads a preceding coordinate from a later one. -/
noncomputable def identityWindowPredecessor (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (i : Fin (identityWindowKeys D R).card) (j : Fin i.val) : PastForm :=
  lowerPastForm (windowCoordinateForm D R hD ⟨j.val, j.isLt.trans i.isLt⟩)
    (windowCoordinateForm D R hD i) (by
      have h := identityWindowIndex_lt (show (⟨j.val, j.isLt.trans i.isLt⟩ : Fin _) < i from j.isLt)
      rcases h with h | ⟨hs, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨hs, Int.ofNat_lt.mpr hc⟩)

/-- All predecessor reads are valid simultaneously for sufficiently large parameters. -/
theorem eventually_identityWindowPredecessor {A : Type*} (z : ℕ → A) (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) : ∀ᶠ n in atTop, ∀ (i : Fin (identityWindowKeys D R).card) (j : Fin i.val),
      pastRead z (identityWindowPredecessor D R hD i j) (identityWindowAddress D R i n) =
        some (z (identityWindowAddress D R ⟨j.val, j.isLt.trans i.isLt⟩ n)) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let f := windowCoordinateForm D R hD ⟨j.val, j.isLt.trans i.isLt⟩
  let g := windowCoordinateForm D R hD i
  have ho : f.slope < g.slope ∨ f.slope = g.slope ∧ f.offset < g.offset := by
    have h := identityWindowIndex_lt (show (⟨j.val, j.isLt.trans i.isLt⟩ : Fin _) < i from j.isLt)
    rcases h with h | ⟨hs, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨hs, Int.ofNat_lt.mpr hc⟩
  filter_upwards [eventually_lowerPastForm_address ho, eventually_integerAddress_lt ho,
    eventually_cell_cast f, eventually_cell_cast g] with n ha hlt hf hg
  have hcell : f.cell n < g.cell n := by
    rw [← hf, ← hg] at hlt
    exact_mod_cast hlt
  rw [← windowCoordinateForm_cell D R hD i n, ← windowCoordinateForm_cell D R hD _ n]
  exact pastRead_eq_some_of_address z _ hcell ha

/-- The exact common context of the identity lower bound. Its nominal form
forgets the fixed offsets on the activity cuts. -/
noncomputable def identityWindowCommonContext (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) : AffinePastPartition := by
  classical
  exact
    { forms := (List.ofFn fun i : Fin (identityWindowKeys D R).card =>
          List.ofFn (identityWindowPredecessor D R hD i)).flatten
      modulus := ∏ a ∈ D, a
      positive := Finset.prod_pos hD
      pairs := (Finset.univ : Finset (Fin (identityWindowKeys D R).card)).biUnion fun i =>
        D.image fun b : ℕ =>
          (((identityWindowIndex D R i).1 : ℝ) / (b : ℝ), ((identityWindowIndex D R i).2 : ℝ)) }

/-- The common modulus recovers the residue for every dilation. -/
theorem identityWindowCommonContext_modulus_dvd {D : Finset ℕ} (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) {a : ℕ} (ha : a ∈ D) :
    a ∣ (identityWindowCommonContext D R hD).nominal.modulus :=
  Finset.dvd_prod_of_mem (fun b => b) ha

/-- The displacements of the exact activity cuts have a single bound
depending only on the original window. -/
theorem identityWindowCommonContext_shift_bound (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) {q : ℝ × ℝ}
    (hq : q ∈ (identityWindowCommonContext D R hD).pairs) :
    |q.2| ≤ ((D.sup id * R : ℕ) : ℝ) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
  rw [abs_of_nonneg (Nat.cast_nonneg (identityWindowIndex D R i).2 : (0 : ℝ) ≤ _)]
  have hm := identityWindowIndex_mem D R i
  have ha : (identityWindowIndex D R i).1 ≤ D.sup id := Finset.le_sup (f := id) hm.1
  exact_mod_cast hm.2.le.trans (Nat.mul_le_mul_right R ha)

/-- The exact activity cut for any given slope is present in the common context. -/
theorem identityWindowCommonContext_cut_mem (D : Finset ℕ) (R N : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (i : Fin (identityWindowKeys D R).card) {b : ℕ} (hb : b ∈ D) :
    ((identityWindowIndex D R i).1 : ℝ) / b * N + (identityWindowIndex D R i).2 ∈
      exactPhaseCuts (identityWindowCommonContext D R hD).pairs N := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(((identityWindowIndex D R i).1 : ℝ) / b, (identityWindowIndex D R i).2), ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
  · exact congrArg (fun x : ℝ => x + (identityWindowIndex D R i).2) (mul_comm _ _)

private theorem identityWindowActivity_iff_le_cut (D : Finset ℕ) (R N n : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (i : Fin (identityWindowKeys D R).card) {b : ℕ} (hb : b ∈ D) :
    ((identityWindowAddress D R i n : ℕ) : ℝ) ≤
      ((identityWindowIndex D R i).1 : ℝ) / b * N + (identityWindowIndex D R i).2 ↔ b * n ≤ N := by
  let a := (identityWindowIndex D R i).1
  have ha : (0 : ℝ) < a := by exact_mod_cast hD a (identityWindowIndex_mem D R i).1
  have hb' : (0 : ℝ) < b := by exact_mod_cast hD b hb
  simp only [identityWindowAddress, Nat.cast_add, Nat.cast_mul, add_le_add_iff_right]
  change (a : ℝ) * n ≤ (a : ℝ) / b * N ↔ b * n ≤ N
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  have h : (a : ℝ) * n * b = (a : ℝ) * ((b : ℝ) * n) := by ring
  rw [h, mul_le_mul_iff_of_pos_left ha]
  exact_mod_cast (Iff.rfl : b * n ≤ N ↔ b * n ≤ N)

/-- The exact common context determines activity, even at the displaced cuts. -/
theorem identityWindowCommonContext_activity {A : Type*} (z : ℕ → A) (D : Finset ℕ)
    (R N s t : ℕ) (hD : ∀ a ∈ D, 0 < a) (i : Fin (identityWindowKeys D R).card)
    (he : (identityWindowCommonContext D R hD).observe z N (identityWindowAddress D R i s) =
      (identityWindowCommonContext D R hD).observe z N (identityWindowAddress D R i t)) :
    identityActivity D N s = identityActivity D N t := by
  have hphase := congrArg (fun v => v.2.1) he
  have hcut := (cutTrace_eq_iff _ _ _).mp hphase
  ext b
  simp only [identityActivity, Finset.mem_filter]
  refine and_congr_right fun hb => ?_
  have h := hcut _ (identityWindowCommonContext_cut_mem D R N hD i hb)
  rwa [identityWindowActivity_iff_le_cut D R N s hD i hb,
    identityWindowActivity_iff_le_cut D R N t hD i hb] at h

private theorem identityWindowPredecessor_mem (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (i : Fin (identityWindowKeys D R).card) (j : Fin i.val) :
    identityWindowPredecessor D R hD i j ∈ (identityWindowCommonContext D R hD).forms := by
  apply List.mem_flatten.mpr
  exact ⟨List.ofFn (identityWindowPredecessor D R hD i), List.mem_ofFn.mpr ⟨i,rfl⟩,
    List.mem_ofFn.mpr ⟨j,rfl⟩⟩

/-- For large starts, the common past context at each physical coordinate
refines the actual activity and all its preceding window values. -/
theorem identityWindowCommonContext_refines {A : Type*} (z : ℕ → A) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) :
    ∃ M : ℕ, ∀ N s t, M ≤ s → M ≤ t → ∀ (i : Fin (identityWindowKeys D R).card),
      (identityWindowCommonContext D R hD).observe z N (identityWindowAddress D R i s) =
        (identityWindowCommonContext D R hD).observe z N (identityWindowAddress D R i t) →
      identityActivity D N s = identityActivity D N t ∧
        ∀ j : Fin i.val, identityWindowLetter z D R N s ⟨j.val, j.isLt.trans i.isLt⟩ =
          identityWindowLetter z D R N t ⟨j.val, j.isLt.trans i.isLt⟩ := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_identityWindowPredecessor z D R hD)
  refine ⟨M, fun N s t hs ht i he => ?_⟩
  have hact := identityWindowCommonContext_activity z D R N s t hD i he
  refine ⟨hact, fun j => ?_⟩
  have hs' := hM s hs i j
  have ht' := hM t ht i j
  have hreads := congrArg (fun v => v.2.2) he
  have hread := (list_map_eq_iff_on_mem _ _ _).mp hreads _ (identityWindowPredecessor_mem D R hD i j)
  rw [hs', ht'] at hread
  let k : Fin (identityWindowKeys D R).card := ⟨j.val, j.isLt.trans i.isLt⟩
  have hk := (identityWindowIndex_mem D R k).1
  have hm := Finset.ext_iff.mp hact (identityWindowIndex D R k).1
  simp only [identityActivity, Finset.mem_filter, hk, true_and] at hm
  have hval : some (z (identityWindowAddress D R k s)) = some (z (identityWindowAddress D R k t)) := hread
  change identityWindowLetter z D R N s k = identityWindowLetter z D R N t k
  by_cases hactive : (identityWindowIndex D R k).1 * t ≤ N
  · simpa only [identityWindowLetter, ite_eq_left hactive, ite_eq_left (hm.mpr hactive)] using hval
  · simp only [identityWindowLetter, ite_eq_right hactive, ite_eq_right (mt hm.mp hactive)]

/-- The partition keeps the finitely many early starts in singleton cells,
and uses the actual past observation at every later physical address. -/
noncomputable def guardedIdentityWindowContext {A : Type*} (z : ℕ → A) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) (M N : ℕ) (i : Fin (identityWindowKeys D R).card)
    (t : ℕ) : ℕ ⊕ (ℕ × Finset ℝ × List (Option A)) :=
  if M ≤ t then Sum.inr ((identityWindowCommonContext D R hD).observe z N
    (identityWindowAddress D R i t)) else Sum.inl t

/-- The actual finite identity-window entropy dominates the sum of the
individual physical-address entropies under the common exact past context. -/
theorem identityWindow_guarded_lower_bound {A : Type*} (z : ℕ → A) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) : ∃ M : ℕ, ∀ N : ℕ,
    (∑ i : Fin (identityWindowKeys D R).card,
      sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
        (guardedIdentityWindowContext z D R hD M N i)) ≤
      (N : ℝ) * conditionalBits (identityWindowRows z D R N) (identityActivity D N) N := by
  obtain ⟨M, hM⟩ := identityWindowCommonContext_refines z D R hD
  refine ⟨M, fun N => ?_⟩
  rw [identityWindow_chain]
  apply Finset.sum_le_sum
  intro i _
  rw [sampleConditionalBitSum_Icc, sampleConditionalBitSum_Icc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply conditionalBits_antitone_of_refines
  intro s t he
  unfold guardedIdentityWindowContext at he
  by_cases hs : M ≤ s <;> by_cases ht : M ≤ t
  · simp only [ite_eq_left hs, ite_eq_left ht, Sum.inr.injEq] at he
    obtain ⟨ha,hp⟩ := hM N s t hs ht i he
    exact Prod.ext ha (funext hp)
  · simp only [ite_eq_left hs, ite_eq_right ht] at he
    cases he
  · simp only [ite_eq_right hs, ite_eq_left ht] at he
    cases he
  · simp only [ite_eq_right hs, ite_eq_right ht, Sum.inl.injEq] at he
    subst t
    rfl

/-- The guarded entropy of one coordinate is exactly the empirical entropy
on its active, shifted residue sample in physical coordinates. -/
theorem identityWindow_guarded_coordinate_eq {A : Type*} (z : ℕ → A) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) (M N : ℕ) (i : Fin (identityWindowKeys D R).card) :
    sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
      (guardedIdentityWindowContext z D R hD M N i) =
    sampleConditionalBitSum (identityWindowPhysicalSample D R hD M N i) z
      ((identityWindowCommonContext D R hD).observe z N) := by
  let a := (identityWindowIndex D R i).1
  let good (t : ℕ) := M ≤ t ∧ a * t ≤ N
  let fine := guardedIdentityWindowContext z D R hD M N i
  let v (t : ℕ) := identityWindowLetter z D R N t i
  have haD : a ∈ D := (identityWindowIndex_mem D R i).1
  have ha := hD a haD
  have hfiber (s t : ℕ) (h : fine s = fine t) :
      s = t ∨ (M ≤ s ∧ M ≤ t ∧ (a * s ≤ N ↔ a * t ≤ N)) := by
    unfold fine guardedIdentityWindowContext at h
    by_cases hs : M ≤ s <;> by_cases ht : M ≤ t
    · simp only [ite_eq_left hs, ite_eq_left ht, Sum.inr.injEq] at h
      have hact := identityWindowCommonContext_activity z D R N s t hD i h
      have hm := Finset.ext_iff.mp hact a
      simp only [identityActivity, Finset.mem_filter, haD, true_and] at hm
      exact Or.inr ⟨hs,ht,hm⟩
    · simp only [ite_eq_left hs, ite_eq_right ht] at h
      cases h
    · simp only [ite_eq_right hs, ite_eq_left ht] at h
      cases h
    · simp only [ite_eq_right hs, ite_eq_right ht, Sum.inl.injEq] at h
      exact Or.inl h
  have hsat (s t : ℕ) (h : fine s = fine t) : good s ↔ good t := by
    rcases hfiber s t h with rfl | ⟨hs,ht,ha⟩
    · rfl
    · simpa only [good, hs, ht, true_and] using ha
  have hdet (s t : ℕ) (ht : ¬ good t) (h : fine s = fine t) : v s = v t := by
    rcases hfiber s t h with rfl | ⟨hMs,hMt,ha⟩
    · rfl
    · have ht' : ¬ a * t ≤ N := fun hz => ht ⟨hMt,hz⟩
      have hs' : ¬ a * s ≤ N := fun hz => ht' (ha.mp hz)
      change (if a * s ≤ N then _ else _) = (if a * t ≤ N then _ else _)
      rw [ite_eq_right hs', ite_eq_right ht']
  have hS : (Finset.Icc 1 N).filter good =
      (Finset.Icc 1 (N / a)).filter (fun t => M ≤ t) := by
    rw [← activeSample_eq ha]
    ext t
    simp only [Finset.mem_filter, good]
    constructor
    · rintro ⟨hI,hM,hA⟩
      exact ⟨⟨hI,hA⟩,hM⟩
    · rintro ⟨⟨hI,hA⟩,hM⟩
      exact ⟨hI,hM,hA⟩
  have hsamp (t : ℕ) (ht : t ∈ (Finset.Icc 1 N).filter good) :
      v t = some (z (identityWindowAddress D R i t)) ∧ fine t =
        Sum.inr ((identityWindowCommonContext D R hD).observe z N (identityWindowAddress D R i t)) := by
    obtain ⟨hM,hN⟩ := (Finset.mem_filter.mp ht).2
    exact ⟨ite_eq_left hN, ite_eq_left hM⟩
  change sampleConditionalBitSum (Finset.Icc 1 N) v fine = _
  rw [sampleConditionalBitSum_filter_eq _ v fine good (fun s _ t _ => hsat s t)
    (fun s _ t _ => hdet s t)]
  rw [sampleConditionalBitSum_congr ((Finset.Icc 1 N).filter good) v
    (fun t => z (identityWindowAddress D R i t)) fine
    (fun t => (identityWindowCommonContext D R hD).observe z N (identityWindowAddress D R i t))
    (fun s hs t ht => by rw [(hsamp s hs).2, (hsamp t ht).2, Sum.inr.injEq])
    (fun s hs t ht => by
      rw [(hsamp s hs).1, (hsamp s hs).2, (hsamp t ht).1, (hsamp t ht).2]
      simp only [Prod.mk.injEq, Sum.inr.injEq, Option.some.injEq])]
  rw [hS]
  exact (sampleConditionalBitSum_map _ (identityWindowEmbedding D R hD i) z _).symm

/-- The endpoint and cut error for one lower-bound coordinate. -/
theorem identityWindow_coordinate_nominal_error {A : Type*} (z : ℕ → A)
    (D : Finset ℕ) (R : ℕ) (hD : ∀ a ∈ D, 0 < a) (M N : ℕ)
    (i : Fin (identityWindowKeys D R).card) :
    let C := identityWindowCommonContext D R hD
    let a := (identityWindowIndex D R i).1
    let c := (identityWindowIndex D R i).2
    let B := D.sup id * R
    let Q := insert (0 : ℝ) (insert 1 C.nominal.cuts)
    |sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
        (guardedIdentityWindowContext z D R hD M N i) -
      sampleConditionalBitSum ((Finset.Icc 1 N).filter fun t => t % a = c % a)
        z (C.nominal.observe z N)| ≤
      ((a * M + 2 * c + 2 * Q.card * (2 * B + 1) : ℕ) : ℝ) *
        ((Real.log ((N : ℝ) + c + 1) + 1) / Real.log 2) := by
  dsimp only
  rw [identityWindow_guarded_coordinate_eq]
  exact identityWindow_physical_nominal_error z D R hD M N i (identityWindowCommonContext D R hD)
    (D.sup id * R) (fun _ hq => identityWindowCommonContext_shift_bound D R hD hq)

/-- The finite lower inequality of Theorem A, with an explicit vanishing
normalized error for each fixed choice of dilations and window length. -/
theorem identityWindow_finite_lower_bound {A : Type*} (z : ℕ → A) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) :
    ∃ K B : ℕ, ∀ N : ℕ,
      ((R : ℝ) * D.card) * ((N : ℝ) * conditionalBits z
        ((identityWindowCommonContext D R hD).nominal.observe z N) N) ≤
      (N : ℝ) * conditionalBits (identityWindowRows z D R N) (identityActivity D N) N +
        (K : ℝ) * ((Real.log ((N : ℝ) + B + 1) + 1) / Real.log 2) := by
  classical
  obtain ⟨M,hM⟩ := identityWindow_guarded_lower_bound z D R hD
  let C := (identityWindowCommonContext D R hD).nominal
  let B := D.sup id * R
  let Q := insert (0 : ℝ) (insert 1 C.cuts)
  let cost (i : Fin (identityWindowKeys D R).card) :=
    (identityWindowIndex D R i).1 * M + 2 * (identityWindowIndex D R i).2 +
      2 * Q.card * (2 * B + 1)
  refine ⟨∑ i, cost i, B, fun N => ?_⟩
  let g (p : ℕ × ℕ) := sampleConditionalBitSum
    ((Finset.Icc 1 N).filter fun t => t % p.1 = p.2 % p.1) z (C.observe z N)
  let err := (Real.log ((N : ℝ) + B + 1) + 1) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpoint (i : Fin (identityWindowKeys D R).card) :
      g (identityWindowIndex D R i) ≤
        sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
          (guardedIdentityWindowContext z D R hD M N i) + (cost i : ℝ) * err := by
    have h := (abs_le.mp (identityWindow_coordinate_nominal_error z D R hD M N i)).1
    have hi := identityWindowIndex_mem D R i
    have hs : (identityWindowIndex D R i).1 ≤ D.sup id := Finset.le_sup (f := id) hi.1
    have hc : (identityWindowIndex D R i).2 ≤ B := hi.2.le.trans (Nat.mul_le_mul_right _ hs)
    have hmono : (Real.log ((N : ℝ) + (identityWindowIndex D R i).2 + 1) + 1) / Real.log 2 ≤ err := by
      apply div_le_div_of_nonneg_right _ hlog.le
      apply add_le_add_left
      apply Real.log_le_log (by positivity)
      have hc' : ((identityWindowIndex D R i).2 : ℝ) ≤ B := by exact_mod_cast hc
      linarith only [hc']
    have hedge := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (cost i))
    change -((cost i : ℝ) *
      ((Real.log ((N : ℝ) + (identityWindowIndex D R i).2 + 1) + 1) / Real.log 2)) ≤
        sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
          (guardedIdentityWindowContext z D R hD M N i) - g (identityWindowIndex D R i) at h
    linarith only [h, hedge]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum] at hsum
  have htotal : (∑ i, g (identityWindowIndex D R i)) =
      (R : ℝ) * D.card * sampleConditionalBitSum (Finset.Icc 1 N) z (C.observe z N) := by
    rw [sum_identityWindowIndex]
    calc
      _ = ∑ a ∈ D, (R : ℝ) * sampleConditionalBitSum (Finset.Icc 1 N) z (C.observe z N) := by
        apply Finset.sum_congr rfl
        intro a ha
        let E (r : ℕ) := sampleConditionalBitSum ((Finset.Icc 1 N).filter fun t => t % a = r)
          z (C.observe z N)
        change (∑ c ∈ Finset.range (a*R), E (c%a)) = _
        rw [sum_identityWindow_offset_residues a R E]
        exact congrArg ((R : ℝ) * ·) (sampleConditionalBitSum_residue_split z C _ N (hD a ha)
          (identityWindowCommonContext_modulus_dvd R hD ha))
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [htotal, sampleConditionalBitSum_Icc] at hsum
  exact hsum.trans (add_le_add (hM N) le_rfl)

/-- The lower half of the identity-window formula, Theorem A. -/
theorem pastEntropy_le_truncatedIdentity {A : Type*} [Fintype A] (z : ℕ → A) :
    pastEntropy z ≤ truncatedEntropy z [⟨1, Nat.zero_lt_one, 0⟩] := by
  classical
  unfold truncatedEntropy
  apply le_csInf
  · refine ⟨_, {1}, by simp, by simp, 1, Nat.zero_lt_one, rfl⟩
  · rintro v ⟨D,hDne,hD,R,hR,rfl⟩
    let C := (identityWindowCommonContext D R hD).nominal
    let a : ℝ := (R : ℝ) * D.card
    let f (N : ℕ) := conditionalBits z (C.observe z N) N
    let g (N : ℕ) := conditionalBits (identityWindowRows z D R N) (identityActivity D N) N
    change pastEntropy z ≤ limsup g atTop / a
    have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hR) (Nat.cast_pos.mpr hDne.card_pos)
    obtain ⟨K,B,hK⟩ := identityWindow_finite_lower_bound z D R hD
    let e (N : ℕ) := (K : ℝ) * ((Real.log ((N : ℝ) + B + 1) + 1) / Real.log 2) / N
    have hpoint : ∀ᶠ N in atTop, a * f N ≤ g N + e N := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      apply (mul_le_mul_iff_of_pos_left hp).mp
      unfold e
      rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_left_comm (N : ℝ) a]
      exact hK N
    have hbelow : atTop.IsBoundedUnder (· ≥ ·) f :=
      isBoundedUnder_of ⟨0, fun N => conditionalBits_nonnegative z (C.observe z N) N⟩
    have habove : atTop.IsBoundedUnder (· ≤ ·) g := by
      apply isBoundedUnder_of
      refine ⟨(Fintype.card (Fin (identityWindowKeys D R).card → Option A) : ℝ) / Real.log 2,
        fun N => ?_⟩
      change conditionalBits (identityWindowRows z D R N) (identityActivity D N) N ≤ _
      rw [conditionalBits_congr_observations (identityWindowRows z D R N)
        (fun t i => identityWindowLetter z D R N t i) _ N (identityWindowRows_eq_iff z D R N)]
      exact conditionalBits_le_card_div_log _ _ N
    have hlim : a * limsup f atTop ≤ limsup g atTop :=
      mul_limsup_le_limsup_of_eventually_le_add f g e ha hbelow habove
        (tendsto_sampleEntropyEditBound K B) hpoint
    have hpos (D' : PastContext) :
        0 ≤ limsup (fun N => conditionalBits z (D'.observe z N) N) atTop :=
      le_limsup_of_frequently_le
        (Eventually.of_forall (fun N => conditionalBits_nonnegative z (D'.observe z N) N)).frequently
        (isBoundedUnder_of ⟨_, fun N => conditionalBits_le_card_div_log z (D'.observe z N) N⟩)
    have hmin : pastEntropy z ≤ limsup f atTop := by
      unfold pastEntropy
      have hb : BddBelow (Set.range (fun D' : PastContext =>
          limsup (fun N => conditionalBits z (D'.observe z N) N) atTop)) := by
        refine ⟨0,?_⟩
        rintro _ ⟨D',rfl⟩
        exact hpos D'
      exact ciInf_le hb C
    exact hmin.trans ((le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hlim))

end Agafonov.Algthermo.Affine
