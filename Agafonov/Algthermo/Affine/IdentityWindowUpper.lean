module
public import Agafonov.Algthermo.Affine.IdentityWindowCoordinates
public import Agafonov.Algthermo.Affine.IndicatorEntropy
public import Mathlib.Data.Rat.Defs
@[expose] public section

/-!
# Interior coordinates for the identity-window upper bound

In Proposition B0, a positive dilation that is closed under the past slopes
can read the entire past context from preceding coordinates. A finite phase
refinement recovers the activity and the displaced phase; the start residue
is fixed by the modulus divisor and the offset of the coordinate.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Agafonov.Algthermo.Storage.FiniteWordPieces
open scoped BigOperators

/-- An interior dilation is divisible by the context modulus and carries
every context slope to another available positive dilation. -/
def IdentityUpperDilation (C : PastContext) (D : Finset ℕ) (a : ℕ) : Prop :=
  C.modulus ∣ a ∧ ∀ p ∈ C.forms, ∃ b ∈ D, (b : ℚ) = p.slope * (a : ℚ)

/-- One fixed offset bound works for all reads of a context. -/
theorem exists_identityUpperOffsetBound (C : PastContext) :
    ∃ B : ℕ, ∀ p ∈ C.forms, |p.offset| ≤ p.slope * (B : ℚ) := by
  suffices ∀ L : List PastForm, ∃ B : ℕ, ∀ p ∈ L, |p.offset| ≤ p.slope * (B : ℚ) from this C.forms
  intro L
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons p L ih =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨H,hH⟩ := exists_nat_gt (|p.offset| / p.slope)
      have hp := (div_lt_iff₀ p.positive).mp hH
      refine ⟨max B H, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with he | hq
      · subst q
        calc
          _ ≤ (H : ℚ) * p.slope := hp.le
          _ = p.slope * H := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right B H) p.positive.le
      · exact (hB q hq).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast le_max_left B H) q.positive.le)

/-- Pull all original phase cuts back to the window parameter, adding the
activity thresholds. -/
noncomputable def identityUpperPhaseCuts (C : PastContext) (D : Finset ℕ) : Finset ℝ := by
  classical
  exact D.biUnion fun a => insert (1 / (a : ℝ)) (C.cuts.image fun p => p / (a : ℝ))

/-- The refined source phase has at most one cut per phase edge and activity
threshold for each dilation. -/
theorem identityUpperPhaseCuts_card (C : PastContext) (D : Finset ℕ) :
    (identityUpperPhaseCuts C D).card ≤ D.card * (C.cuts.card + 1) := by
  classical
  unfold identityUpperPhaseCuts
  calc
    _ ≤ ∑ a ∈ D, (insert (1 / (a : ℝ)) (C.cuts.image fun p => p / (a : ℝ))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ D, (C.cuts.card + 1) := by
      apply Finset.sum_le_sum
      intro a _
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    _ = _ := by simp

/-- Refined cut trace at a parameter of the original `[1,N]` experiment. -/
noncomputable def identityUpperPhase (C : PastContext) (D : Finset ℕ) (N t : ℕ) : Finset ℝ :=
  cutTrace (exactPhaseCuts ((identityUpperPhaseCuts C D).image fun p => (p, 0)) N) t

private theorem identityUpperPhase_cut {C : PastContext} {D : Finset ℕ} {q : ℝ}
    (hq : q ∈ identityUpperPhaseCuts C D) (N : ℕ) :
    (N : ℝ) * q ∈ exactPhaseCuts ((identityUpperPhaseCuts C D).image fun p => (p, 0)) N := by
  classical
  exact Finset.mem_image.mpr ⟨(q,0),Finset.mem_image.mpr ⟨q,hq,rfl⟩,add_zero _⟩

/-- The refined source phase determines the entire original activity set. -/
theorem identityUpperPhase_activity (C : PastContext) (D : Finset ℕ)
    (hD : ∀ a ∈ D, 0 < a) (N s t : ℕ)
    (h : identityUpperPhase C D N s = identityUpperPhase C D N t) :
    identityActivity D N s = identityActivity D N t := by
  classical
  have hcuts := (cutTrace_eq_iff _ _ _).mp h
  ext a
  simp only [identityActivity, Finset.mem_filter]
  refine and_congr_right fun ha => ?_
  have ha' : (0 : ℝ) < a := by exact_mod_cast hD a ha
  have hmem : 1 / (a : ℝ) ∈ identityUpperPhaseCuts C D :=
    Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_insert_self _ _⟩
  have H := hcuts _ (identityUpperPhase_cut hmem N)
  rw [mul_one_div, le_div_iff₀ ha', le_div_iff₀ ha'] at H
  have H' : s * a ≤ N ↔ t * a ≤ N := by exact_mod_cast H
  simpa only [Nat.mul_comm s a, Nat.mul_comm t a] using H'

private theorem index_lt_of_lex {D : Finset ℕ} {R : ℕ}
    {j i : Fin (identityWindowKeys D R).card}
    (h : (identityWindowIndex D R j).1 < (identityWindowIndex D R i).1 ∨
      (identityWindowIndex D R j).1 = (identityWindowIndex D R i).1 ∧
        (identityWindowIndex D R j).2 < (identityWindowIndex D R i).2) : j < i := by
  have hlex : toLex (identityWindowIndex D R j) < toLex (identityWindowIndex D R i) :=
    Prod.Lex.toLex_lt_toLex.mpr h
  rcases lt_trichotomy j i with hj | rfl | hi
  · exact hj
  · exact (lt_irrefl _ hlex).elim
  · have hrev : toLex (identityWindowIndex D R i) < toLex (identityWindowIndex D R j) :=
      Prod.Lex.toLex_lt_toLex.mpr (identityWindowIndex_lt hi)
    exact (not_lt_of_ge hrev.le hlex).elim

private theorem address_lt_of_large {D : Finset ℕ} {R n : ℕ}
    {j i : Fin (identityWindowKeys D R).card} (h : j < i) (hn : D.sup id * R ≤ n) :
    identityWindowAddress D R j n < identityWindowAddress D R i n := by
  obtain hlt | ⟨he, ho⟩ := identityWindowIndex_lt h
  · have hm := identityWindowIndex_mem D R j
    have hd : (identityWindowIndex D R j).1 ≤ D.sup id := Finset.le_sup (f := id) hm.1
    have hc : (identityWindowIndex D R j).2 < n :=
      hm.2.trans_le ((Nat.mul_le_mul_right R hd).trans hn)
    have hp := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hp
    unfold identityWindowAddress
    omega
  · unfold identityWindowAddress
    rw [he]
    exact Nat.add_lt_add_left ho _

private theorem translated_base_den_ne_one {p : PastForm} {a b c n : ℕ}
    (hb : (b : ℚ) = p.slope * (a : ℚ)) (h : (p.slope * (c : ℚ) + p.offset).den ≠ 1) :
    (p.slope * ((a*n+c : ℕ) : ℚ) + p.offset).den ≠ 1 := by
  let q := p.slope * ((a*n+c : ℕ) : ℚ) + p.offset
  intro hq
  have hcast : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hq
  have he : p.slope * (c : ℚ) + p.offset = ((q.num - (b*n : ℕ) : ℤ) : ℚ) := by
    push_cast
    rw [hcast]
    dsimp [q]
    push_cast
    rw [hb]
    ring
  exact h (by rw [he, Rat.den_intCast])

/-- Every past read of a good coordinate is either always missing or
is recovered at a fixed preceding window slot. -/
theorem identityUpper_pastRead_previous {A : Type*} (z : ℕ → A) (C : PastContext)
    (D : Finset ℕ) (R B : ℕ) (i : Fin (identityWindowKeys D R).card)
    (hInterior : IdentityUpperDilation C D (identityWindowIndex D R i).1)
    (hB : ∀ p ∈ C.forms, |p.offset| ≤ p.slope * (B : ℚ))
    (hleft : B ≤ (identityWindowIndex D R i).2)
    (hright : (identityWindowIndex D R i).2 + B < (identityWindowIndex D R i).1 * R)
    {p : PastForm} (hp : p ∈ C.forms) :
    (∀ n, pastRead z p (identityWindowAddress D R i n) = none) ∨
      ∃ j : Fin (identityWindowKeys D R).card, j < i ∧ ∀ N n,
        D.sup id * R ≤ n → (identityWindowIndex D R i).1 * n ≤ N →
        pastRead z p (identityWindowAddress D R i n) = identityWindowLetter z D R N n j := by
  let a := (identityWindowIndex D R i).1
  let c := (identityWindowIndex D R i).2
  let q := p.slope * (c : ℚ) + p.offset
  obtain ⟨b, hbD, hb⟩ := hInterior.2 p hp
  by_cases hq : q.den = 1
  · let k := q.num.toNat
    have hnum : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hq
    obtain ⟨hBlo,hBhi⟩ := abs_le.mp (hB p hp)
    have hcl : (B : ℚ) ≤ c := by exact_mod_cast hleft
    have hcH : (c : ℚ) + B < (a : ℚ) * R := by exact_mod_cast hright
    have hnon : 0 ≤ q := by
      dsimp [q]
      linarith only [hBlo,mul_le_mul_of_nonneg_left hcl p.positive.le]
    have hqk : (k : ℚ) = q := by
      have hnon' : 0 ≤ q.num := by exact_mod_cast (show (0 : ℚ) ≤ q.num by rwa [hnum])
      have hk : (k : ℤ) = q.num := Int.toNat_of_nonneg hnon'
      calc
        (k : ℚ) = (q.num : ℚ) := by exact_mod_cast hk
        _ = q := hnum
    have hqhi : q < (b : ℚ) * R := by
      have hmul := mul_lt_mul_of_pos_left hcH p.positive
      rw [mul_add, ← mul_assoc, ← hb] at hmul
      dsimp [q]
      linarith only [hmul,hBhi]
    have hkb : k < b*R := by exact_mod_cast (show (k : ℚ) < (b : ℚ) * R by rwa [hqk])
    obtain ⟨j, hj⟩ := identityWindowIndex_surj (R := R) hbD hkb
    have horder : b < a ∨ b = a ∧ k < c := by
      rcases p.below with h | ⟨h,h'⟩
      · left
        have haa : 0 < (a : ℚ) := by
          have hpos : 0 < a := by
            apply Nat.pos_of_ne_zero
            intro hz
            change c + B < a * R at hright
            rw [hz, zero_mul] at hright
            omega
          exact_mod_cast hpos
        have hba : (b : ℚ) < a := by
          calc
            _ = p.slope * (a : ℚ) := hb
            _ < 1 * (a : ℚ) := mul_lt_mul_of_pos_right h haa
            _ = _ := one_mul _
        exact_mod_cast hba
      · right
        have hba : (b : ℚ) = a := by simpa only [h, one_mul] using hb
        refine ⟨by exact_mod_cast hba, ?_⟩
        have hkc : (k : ℚ) < c := by rw [hqk]; dsimp [q]; rw [h, one_mul]; linarith only [h']
        exact_mod_cast hkc
    have hij : j < i := index_lt_of_lex (by rw [hj]; exact horder)
    refine Or.inr ⟨j,hij,fun N n hn haN => ?_⟩
    have he : p.slope * (identityWindowAddress D R i n : ℚ) + p.offset =
        (identityWindowAddress D R j n : ℚ) := by
      unfold identityWindowAddress
      rw [hj]
      change p.slope * ((a*n+c : ℕ) : ℚ) + p.offset = ((b*n+k : ℕ) : ℚ)
      push_cast
      rw [hqk, hb]
      dsimp [q]
      ring
    have hjN : (identityWindowIndex D R j).1 * n ≤ N := by
      rw [hj]
      exact (Nat.mul_le_mul_right n (horder.elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1))).trans haN
    rw [identityWindowLetter, ite_eq_left hjN, pastRead_eq_some_of_address z p (address_lt_of_large hij hn) he]
  · refine Or.inl (fun n => ?_)
    have hd : (p.slope * (identityWindowAddress D R i n : ℚ) + p.offset).den ≠ 1 :=
      translated_base_den_ne_one (n := n) hb hq
    unfold pastRead
    simp only [hd, false_and, ite_false]

/-- The phase can be coded by the number of cuts to the left of the parameter. -/
noncomputable def identityUpperPhaseCode (C : PastContext) (D : Finset ℕ) (N t : ℕ) :
    Fin ((identityUpperPhaseCuts C D).card + 1) := by
  refine ⟨(identityUpperPhase C D N t).card, Nat.lt_succ_of_le ?_⟩
  unfold identityUpperPhase exactPhaseCuts cutTrace
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans Finset.card_image_le)

/-- The phase code has at most one value per cut plus its initial cell. -/
theorem identityUpperPhaseCode_card (C : PastContext) (D : Finset ℕ) :
    Fintype.card (Fin ((identityUpperPhaseCuts C D).card + 1)) ≤
      D.card * (C.cuts.card + 1) + 1 := by
  rw [Fintype.card_fin]
  exact Nat.add_le_add_right (identityUpperPhaseCuts_card C D) 1

/-- No activity or past phase distinction is lost by numbering the cells. -/
theorem identityUpperPhaseCode_eq_iff (C : PastContext) (D : Finset ℕ) (N s t : ℕ) :
    identityUpperPhaseCode C D N s = identityUpperPhaseCode C D N t ↔
      identityUpperPhase C D N s = identityUpperPhase C D N t := by
  exact ⟨fun h => (cutTrace_card_eq_iff _ _ _).mp (congrArg Fin.val h),
    fun h => Fin.ext ((cutTrace_card_eq_iff _ _ _).mpr h)⟩

/-- Adjoining the refined phase costs at most the logarithm of the number of
phase cells. The row observation here is the frozen identity window. -/
theorem identityUpper_phase_refinement_bound {A : Type*} (z : ℕ → A) (C : PastContext)
    (D : Finset ℕ) (R N : ℕ) :
    conditionalBits (identityWindowRows z D R N) (identityActivity D N) N ≤
      Real.log ((D.card * (C.cuts.card + 1) + 1 : ℕ) : ℝ) / Real.log 2 +
      conditionalBits (identityWindowRows z D R N) (identityUpperPhaseCode C D N) N := by
  let W := identityWindowRows z D R N
  let Z := identityActivity D N
  let Q := identityUpperPhaseCode C D N
  have hswap : conditionalBits (fun t => (W t,Q t)) Z N =
      conditionalBits (fun t => (Q t,W t)) Z N := by
    apply conditionalBits_congr_observations
    intro s t
    simp only [Prod.mk.injEq, and_comm]
  have hp : conditionalBits Q Z N ≤ Real.log ((D.card * (C.cuts.card + 1) + 1 : ℕ) : ℝ) / Real.log 2 := by
    refine (conditionalBits_le_log_card_div_log Q Z N).trans ?_
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    apply Real.log_le_log
    · simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      positivity
    · exact_mod_cast identityUpperPhaseCode_card C D
  calc
    _ ≤ conditionalBits (fun t => (W t,Q t)) Z N := by
      rw [conditionalBits_pair_chain]
      exact le_add_of_nonneg_right (conditionalBits_nonnegative Q (fun t => (Z t,W t)) N)
    _ = conditionalBits Q Z N + conditionalBits W (fun t => (Z t,Q t)) N := by
      rw [hswap, conditionalBits_pair_chain]
    _ ≤ _ := add_le_add hp (empiricalBits_factor W (fun t => (Z t,Q t)) Prod.snd N)

/-- The physical past observation with its phase cuts displaced by the fixed
coordinate offset. Its read addresses and residue are the original ones. -/
noncomputable def identityUpperDisplacedContext {A : Type*} (C : PastContext)
    (z : ℕ → A) (c N t : ℕ) : ℕ × Finset ℝ × List (Option A) := by
  classical
  exact exactPastObservation C (C.cuts.image fun p => (p, (c : ℝ))) z N t

private theorem identityUpperPhase_displaced_phase (C : PastContext) (D : Finset ℕ)
    {a : ℕ} (haD : a ∈ D) (ha : 0 < a) (c N s t : ℕ)
    (h : identityUpperPhase C D N s = identityUpperPhase C D N t) :
    phaseCutAgreement (exactPhaseCuts (C.cuts.image fun p => (p, (c : ℝ))) N)
      (a * s + c : ℕ) (a * t + c : ℕ) := by
  classical
  have hcuts := (cutTrace_eq_iff _ _ _).mp h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  intro r hr
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hmem : p / (a : ℝ) ∈ identityUpperPhaseCuts C D :=
    Finset.mem_biUnion.mpr ⟨a,haD,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,rfl⟩)⟩
  have H := hcuts _ (identityUpperPhase_cut hmem N)
  change ((s : ℝ) ≤ (N : ℝ) * (p / a) ↔ (t : ℝ) ≤ (N : ℝ) * (p / a)) at H
  rw [← mul_div_assoc, le_div_iff₀ ha', le_div_iff₀ ha'] at H
  simpa only [Nat.cast_add, Nat.cast_mul, add_le_add_iff_right,
    mul_comm (a : ℝ)] using H

/-- On an active good coordinate beyond the fixed initial segment, the
refined phase and the preceding window letters determine the displaced
past context. This is the deterministic conditioning step of B0. -/
theorem identityUpper_previous_determines_context {A : Type*} (z : ℕ → A) (C : PastContext)
    (D : Finset ℕ) (R B N s t : ℕ) (i : Fin (identityWindowKeys D R).card)
    (hInterior : IdentityUpperDilation C D (identityWindowIndex D R i).1)
    (hB : ∀ p ∈ C.forms, |p.offset| ≤ p.slope * (B : ℚ))
    (hleft : B ≤ (identityWindowIndex D R i).2)
    (hright : (identityWindowIndex D R i).2 + B < (identityWindowIndex D R i).1 * R)
    (hs : D.sup id * R ≤ s) (ht : D.sup id * R ≤ t)
    (hsN : (identityWindowIndex D R i).1 * s ≤ N) (htN : (identityWindowIndex D R i).1 * t ≤ N)
    (hphase : identityUpperPhaseCode C D N s = identityUpperPhaseCode C D N t)
    (hprevious : ∀ j : Fin (identityWindowKeys D R).card, j < i →
      identityWindowLetter z D R N s j = identityWindowLetter z D R N t j) :
    identityUpperDisplacedContext C z (identityWindowIndex D R i).2 N (identityWindowAddress D R i s) =
      identityUpperDisplacedContext C z (identityWindowIndex D R i).2 N (identityWindowAddress D R i t) := by
  classical
  let a := (identityWindowIndex D R i).1
  let c := (identityWindowIndex D R i).2
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    change c + B < a * R at hright
    rw [hz, zero_mul] at hright
    omega
  have hmod (n : ℕ) : (a * n + c) % C.modulus = c % C.modulus := by
    have hdiv := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hInterior.1 n)
    rw [Nat.add_mod, hdiv, zero_add, Nat.mod_mod]
  unfold identityUpperDisplacedContext exactPastObservation
  simp only [Prod.mk.injEq]
  refine ⟨(hmod s).trans (hmod t).symm, ?_, ?_⟩
  · apply (cutTrace_eq_iff _ _ _).mpr
    exact identityUpperPhase_displaced_phase C D (identityWindowIndex_mem D R i).1 ha c N s t
      ((identityUpperPhaseCode_eq_iff C D N s t).mp hphase)
  · apply List.map_congr_left
    intro p hp
    rcases identityUpper_pastRead_previous z C D R B i hInterior hB hleft hright hp with
      hnone | ⟨j,hj,hread⟩
    · rw [hnone, hnone]
    · rw [hread N s hs hsN, hread N t ht htN]
      exact hprevious j hj

private theorem sampleConditionalBitSum_guard {A C : Type*} (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (x : ℕ → A) (c : ℕ → C) :
    sampleConditionalBitSum (Finset.Icc 1 N) x
      (fun t => if t ∈ S then (Sum.inr (c t) : ℕ ⊕ C) else Sum.inl t) =
        sampleConditionalBitSum S x c := by
  let G (t : ℕ) : ℕ ⊕ C := if t ∈ S then Sum.inr (c t) else Sum.inl t
  have hpartition (s t : ℕ) (he : G s = G t) : (s ∈ S ↔ t ∈ S) ∧ (t ∉ S → s = t) := by
    unfold G at he
    by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
    · simp [hs,ht]
    · simp [hs,ht] at he
    · simp [hs,ht] at he
    · simp only [ite_eq_right hs, ite_eq_right ht, Sum.inl.injEq] at he
      exact ⟨by simp [hs,ht],fun _ => he⟩
  have hfilter : (Finset.Icc 1 N).filter (· ∈ S) = S := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun ht => ⟨hS ht,ht⟩⟩
  change sampleConditionalBitSum (Finset.Icc 1 N) x G = _
  rw [sampleConditionalBitSum_filter_eq _ x G (· ∈ S)
    (fun s _ t _ he => (hpartition s t he).1)
    (fun s _ t _ ht he => congrArg x ((hpartition s t he).2 ht)), hfilter]
  apply sampleConditionalBitSum_congr S x x G c
  · intro s hs t ht
    simp only [G, hs, ht, ite_true, Sum.inr.injEq]
  · intro s hs t ht
    simp only [G, hs, ht, ite_true, Prod.mk.injEq, Sum.inr.injEq]

private theorem sampleConditionalBitSum_refines_on {A C D : Type*} (N : ℕ)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (x : ℕ → A) (fine : ℕ → C) (coarse : ℕ → D)
    (h : ∀ s ∈ S, ∀ t ∈ S, fine s = fine t → coarse s = coarse t) :
    sampleConditionalBitSum S x fine ≤ sampleConditionalBitSum S x coarse := by
  rw [← sampleConditionalBitSum_guard N S hS x fine, ← sampleConditionalBitSum_guard N S hS x coarse,
    sampleConditionalBitSum_Icc, sampleConditionalBitSum_Icc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply conditionalBits_antitone_of_refines
  intro s t he
  by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
  · simp only [hs, ht, ite_true, Sum.inr.injEq] at he ⊢
    exact h s hs t ht he
  · simp only [hs, ht, ite_true, ite_false] at he
    cases he
  · simp only [hs, ht, ite_true, ite_false] at he
    cases he
  · simp only [hs, ht, ite_false, Sum.inl.injEq] at he ⊢
    exact he

/-- Conditioning for the upper chain rule: refined source phase and the
ordered window values preceding the current coordinate. -/
noncomputable def identityUpperPreceding {A : Type*} (z : ℕ → A) (C : PastContext)
    (D : Finset ℕ) (R N : ℕ) (i : Fin (identityWindowKeys D R).card) (t : ℕ) :=
  (identityUpperPhaseCode C D N t, fun j : Fin i.val =>
    identityWindowLetter z D R N t ⟨j.val, j.isLt.trans i.isLt⟩)

/-- After adjoining the refined phase, the entropy is exactly the sum of
the preceding-letter conditional contributions. -/
theorem identityUpper_chain {A : Type*} (z : ℕ → A) (C : PastContext) (D : Finset ℕ) (R N : ℕ) :
    (N : ℝ) * conditionalBits (identityWindowRows z D R N) (identityUpperPhaseCode C D N) N =
      ∑ i : Fin (identityWindowKeys D R).card,
        sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
          (identityUpperPreceding z C D R N i) := by
  rw [conditionalBits_congr_observations (identityWindowRows z D R N)
    (fun t i => identityWindowLetter z D R N t i) _ N (identityWindowRows_eq_iff z D R N),
    ← sampleConditionalBitSum_Icc, sampleConditionalBitSum_vector]
  rfl

/-- The entropy contribution of a good coordinate is bounded by the
displaced past entropy on its physical sample, plus the early-start error. -/
theorem identityUpper_goodCoordinate_le {A : Type*} (z : ℕ → A) (C : PastContext)
    (D : Finset ℕ) (R B N : ℕ) (i : Fin (identityWindowKeys D R).card) (hD : ∀ a ∈ D, 0 < a)
    (hInterior : IdentityUpperDilation C D (identityWindowIndex D R i).1)
    (hB : ∀ p ∈ C.forms, |p.offset| ≤ p.slope * (B : ℚ))
    (hleft : B ≤ (identityWindowIndex D R i).2)
    (hright : (identityWindowIndex D R i).2 + B < (identityWindowIndex D R i).1 * R) :
    let M := D.sup id * R
    sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
        (identityUpperPreceding z C D R N i) ≤
      sampleConditionalBitSum (identityWindowPhysicalSample D R hD M N i) z
        (identityUpperDisplacedContext C z (identityWindowIndex D R i).2 N) +
      (M : ℝ) * ((Real.log ((N : ℝ) + 1) + 1) / Real.log 2) := by
  classical
  let M := D.sup id * R
  let a := (identityWindowIndex D R i).1
  let c := (identityWindowIndex D R i).2
  let S := Finset.Icc 1 N
  let T := S.filter (fun n => M ≤ n)
  let U := T.filter (fun n => a * n ≤ N)
  let x (n : ℕ) := identityWindowLetter z D R N n i
  let f := identityUpperPreceding z C D R N i
  let d (n : ℕ) := identityUpperDisplacedContext C z c N (identityWindowAddress D R i n)
  let ε := (Real.log ((N : ℝ) + 1) + 1) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 ≤ ε := div_nonneg (by
    have H := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + 1 by
      linarith only [Nat.cast_nonneg (α := ℝ) N])
    linarith) hlog.le
  have haD : a ∈ D := (identityWindowIndex_mem D R i).1
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hUS : U ⊆ S := (Finset.filter_subset _ _).trans hTS
  have hSc : S.card = N := by simp [S]
  have hcut : S \ T ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨hs,hT⟩ := Finset.mem_sdiff.mp hn
    have hM : ¬ M ≤ n := fun h => hT (Finset.mem_filter.mpr ⟨hs,h⟩)
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,by omega⟩
  have hcutSize : (S \ T).card ≤ M := (Finset.card_le_card hcut).trans_eq (by simp)
  have hpert := abs_sampleConditionalBitSum_compare S T T hTS (Finset.Subset.refl _) x x f f N
    hSc.le ((Finset.card_le_card hTS).trans hSc.le) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
  have hearly : sampleConditionalBitSum S x f ≤ sampleConditionalBitSum T x f + (M : ℝ) * ε := by
    have H := (abs_le.mp hpert).2
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero] at H
    change _ - _ ≤ ((S \ T).card : ℝ) * ε at H
    have hd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcutSize) hε
    linarith only [H,hd]
  have hactive (s t : ℕ) (h : f s = f t) : (a * s ≤ N ↔ a * t ≤ N) := by
    have hc := (identityUpperPhaseCode_eq_iff C D N s t).mp (congrArg Prod.fst h)
    have H := identityUpperPhase_activity C D hD N s t hc
    have ha := Finset.ext_iff.mp H a
    simpa only [identityActivity, Finset.mem_filter, haD, true_and] using ha
  have hfilter : sampleConditionalBitSum T x f = sampleConditionalBitSum U x f := by
    apply sampleConditionalBitSum_filter_eq T x f (fun n => a * n ≤ N)
    · intro s _ t _ he
      exact hactive s t he
    · intro s _ t _ ht he
      have hs := mt (hactive s t he).mp ht
      change (if a * s ≤ N then _ else _) = (if a * t ≤ N then _ else _)
      rw [ite_eq_right hs, ite_eq_right ht]
  have hcond : sampleConditionalBitSum U x f ≤ sampleConditionalBitSum U x d := by
    apply sampleConditionalBitSum_refines_on N U hUS x f d
    intro s hs t ht h
    obtain ⟨hs,hsN⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht,htN⟩ := Finset.mem_filter.mp ht
    exact identityUpper_previous_determines_context z C D R B N s t i hInterior hB hleft hright
      (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2 hsN htN (congrArg Prod.fst h)
      (fun j hj => congrFun (congrArg Prod.snd h) ⟨j.val,hj⟩)
  have hrep : sampleConditionalBitSum U x d =
      sampleConditionalBitSum U (fun n => z (identityWindowAddress D R i n)) d := by
    apply sampleConditionalBitSum_congr U x _ d d (fun _ _ _ _ => Iff.rfl)
    intro s hs t ht
    have hs' : (identityWindowIndex D R i).1 * s ≤ N := (Finset.mem_filter.mp hs).2
    have ht' : (identityWindowIndex D R i).1 * t ≤ N := (Finset.mem_filter.mp ht).2
    simp only [x, identityWindowLetter, ite_eq_left hs', ite_eq_left ht', Prod.mk.injEq, Option.some.injEq]
  have hreindex : U = (Finset.Icc 1 (N/a)).filter (fun n => M ≤ n) := by
    rw [← activeSample_eq (hD a haD)]
    ext n
    simp only [U, T, S, Finset.mem_filter]
    exact ⟨fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨⟨h₁,h₃⟩,h₂⟩, fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨⟨h₁,h₃⟩,h₂⟩⟩
  have hmap : sampleConditionalBitSum U (fun n => z (identityWindowAddress D R i n)) d =
      sampleConditionalBitSum (identityWindowPhysicalSample D R hD M N i) z
        (identityUpperDisplacedContext C z c N) := by
    rw [hreindex]
    exact (sampleConditionalBitSum_map _ (identityWindowEmbedding D R hD i) _ _).symm
  rw [hfilter] at hearly
  rw [hrep, hmap] at hcond
  exact hearly.trans (add_le_add hcond le_rfl)

private noncomputable def identityUpperDisplacedPartition (C : PastContext) (c : ℕ) :
    AffinePastPartition := by
  classical
  exact ⟨C.forms,C.modulus,C.positive,C.cuts.image fun p => (p,(c : ℝ))⟩

private theorem identityUpperDisplacedPartition_nominal (C : PastContext) (c : ℕ) :
    (identityUpperDisplacedPartition C c).nominal = C := by
  classical
  have hcuts : nominalPhaseCuts ((identityUpperDisplacedPartition C c).pairs) = C.cuts := by
    unfold nominalPhaseCuts identityUpperDisplacedPartition
    rw [Finset.image_image]
    change (C.cuts.image id).filter (fun p => 0 < p ∧ p < 1) = C.cuts
    simp only [Finset.image_id]
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.left,fun hp => ⟨hp,C.interior p hp⟩⟩
  cases C
  simp only [identityUpperDisplacedPartition, AffinePastPartition.nominal] at hcuts ⊢
  congr

/-- The good-coordinate contribution is at most the nominal conditional
entropy on its ordinary residue class, up to the two finite edit errors. -/
theorem identityUpper_goodCoordinate_nominal_le {A : Type*} (z : ℕ → A) (C : PastContext)
    (D : Finset ℕ) (R B N : ℕ) (i : Fin (identityWindowKeys D R).card) (hD : ∀ a ∈ D, 0 < a)
    (hInterior : IdentityUpperDilation C D (identityWindowIndex D R i).1)
    (hB : ∀ p ∈ C.forms, |p.offset| ≤ p.slope * (B : ℚ))
    (hleft : B ≤ (identityWindowIndex D R i).2)
    (hright : (identityWindowIndex D R i).2 + B < (identityWindowIndex D R i).1 * R) :
    let M := D.sup id * R
    let a := (identityWindowIndex D R i).1
    let c := (identityWindowIndex D R i).2
    let Q := insert (0 : ℝ) (insert 1 C.cuts)
    sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
        (identityUpperPreceding z C D R N i) ≤
      sampleConditionalBitSum ((Finset.Icc 1 N).filter fun t => t % a = c % a) z (C.observe z N) +
      ((a * M + 2 * c + 2 * Q.card * (2 * c + 1) : ℕ) : ℝ) *
        ((Real.log ((N : ℝ) + c + 1) + 1) / Real.log 2) +
      (M : ℝ) * ((Real.log ((N : ℝ) + 1) + 1) / Real.log 2) := by
  classical
  let c := (identityWindowIndex D R i).2
  let P := identityUpperDisplacedPartition C c
  have hδ : ∀ q ∈ P.pairs, |q.2| ≤ (c : ℝ) := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact le_of_eq (abs_of_nonneg (Nat.cast_nonneg c))
  have hpert := (abs_le.mp (identityWindow_physical_nominal_error z D R hD (D.sup id * R)
    N i P c hδ)).2
  have hnom : P.nominal = C := identityUpperDisplacedPartition_nominal C c
  have hobs : P.observe z N = identityUpperDisplacedContext C z c N := rfl
  rw [hnom,hobs] at hpert
  have hbound := identityUpper_goodCoordinate_le z C D R B N i hD hInterior hB hleft hright
  exact hbound.trans (add_le_add ((sub_le_iff_le_add.mp hpert).trans_eq (add_comm _ _)) le_rfl)

private theorem sampleConditionalBitSum_le_log_card {A C : Type*} [Fintype A]
    (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (x : ℕ → A) (c : ℕ → C) :
    sampleConditionalBitSum S x c ≤ (S.card : ℝ) * (Real.log (Fintype.card A : ℝ) / Real.log 2) := by
  classical
  refine (sampleConditionalBitSum_refines_on N S hS x c (fun _ => ()) (fun _ _ _ _ _ => rfl)).trans ?_
  rcases S.eq_empty_or_nonempty with h | hne
  · simp [h, sampleConditionalBitSum]
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
  have hjoint (t : ℕ) : observationCount S (fun s => ((), x s)) t = observationCount S x t := by
    unfold observationCount
    apply congrArg Finset.card
    ext s
    simp only [Finset.mem_filter, Prod.mk.injEq, true_and]
  have hconst (t : ℕ) : observationCount S (fun _ => ()) t = S.card := by
    simp [observationCount]
  have hterm (t : ℕ) (ht : t ∈ S) :
      Real.logb 2 (S.card : ℝ) - Real.logb 2 (observationCount S x t) =
        Real.logb 2 ((S.card : ℝ) / (observationCount S x t : ℝ)) := by
    have hx : (observationCount S x t : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr
        ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩ : 0 < observationCount S x t).ne'
    rw [Real.logb_div hSc.ne' hx]
  have he : sampleConditionalBitSum S x (fun _ => ()) = (S.card : ℝ) * empiricalSurprisal S x := by
    unfold sampleConditionalBitSum empiricalSurprisal
    rw [mul_div_cancel₀ _ hSc.ne']
    apply Finset.sum_congr rfl
    intro t ht
    rw [hconst, hjoint, hterm t ht]
    rfl
  rw [he, empiricalSurprisal_eq_finite_entropy S hne x]
  apply mul_le_mul_of_nonneg_left _ hSc.le
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  simpa only [Real.negMulLog_eq_neg, Finset.sum_neg_distrib] using
    Agafonov.Becher.entropy_le_log_card _ (sampleLaw_nonneg S x) (sampleLaw_sum S hne x)

/-- Every coordinate, including a boundary or noninterior coordinate, costs
at most one alphabet entropy per active start. -/
theorem identityUpper_coordinate_le {A : Type*} [Fintype A] (z : ℕ → A) (C : PastContext)
    (D : Finset ℕ) (R N : ℕ) (i : Fin (identityWindowKeys D R).card) (hD : ∀ a ∈ D, 0 < a) :
    sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
        (identityUpperPreceding z C D R N i) ≤
      ((N / (identityWindowIndex D R i).1 : ℕ) : ℝ) * (Real.log (Fintype.card A : ℝ) / Real.log 2) := by
  classical
  let a := (identityWindowIndex D R i).1
  let S := Finset.Icc 1 N
  let T := S.filter (fun n => a * n ≤ N)
  let x (n : ℕ) := identityWindowLetter z D R N n i
  let f := identityUpperPreceding z C D R N i
  have haD : a ∈ D := (identityWindowIndex_mem D R i).1
  have hactive (s t : ℕ) (h : f s = f t) : (a * s ≤ N ↔ a * t ≤ N) := by
    have hc := (identityUpperPhaseCode_eq_iff C D N s t).mp (congrArg Prod.fst h)
    have H := identityUpperPhase_activity C D hD N s t hc
    have ha := Finset.ext_iff.mp H a
    simpa only [identityActivity, Finset.mem_filter, haD, true_and] using ha
  have hfilter : sampleConditionalBitSum S x f = sampleConditionalBitSum T x f := by
    apply sampleConditionalBitSum_filter_eq S x f (fun n => a * n ≤ N)
    · intro s _ t _ he
      exact hactive s t he
    · intro s _ t _ ht he
      have hs := mt (hactive s t he).mp ht
      change (if a * s ≤ N then _ else _) = (if a * t ≤ N then _ else _)
      rw [ite_eq_right hs, ite_eq_right ht]
  have hrep : sampleConditionalBitSum T x f =
      sampleConditionalBitSum T (fun n => z (identityWindowAddress D R i n)) f := by
    apply sampleConditionalBitSum_congr T x _ f f (fun _ _ _ _ => Iff.rfl)
    intro s hs t ht
    have hs' : (identityWindowIndex D R i).1 * s ≤ N := (Finset.mem_filter.mp hs).2
    have ht' : (identityWindowIndex D R i).1 * t ≤ N := (Finset.mem_filter.mp ht).2
    simp only [x, identityWindowLetter, ite_eq_left hs', ite_eq_left ht', Prod.mk.injEq, Option.some.injEq]
  have hcard : T.card = N / a := by
    change ((Finset.Icc 1 N).filter (fun n => a * n ≤ N)).card = N / a
    rw [activeSample_eq (hD a haD)]
    simp
  change sampleConditionalBitSum S x f ≤ _
  rw [hfilter,hrep,← hcard]
  exact sampleConditionalBitSum_le_log_card N T (Finset.filter_subset _ _) _ _

/-- Removing the offset margins loses at most `2B` slots per interior dilation. -/
theorem identityUpper_badOffsets_card (a R B : ℕ) :
    ((Finset.range (a*R)).filter fun c => ¬ (B ≤ c ∧ c+B < a*R)).card ≤ 2*B := by
  have hsub : ((Finset.range (a*R)).filter fun c => ¬ (B ≤ c ∧ c+B < a*R)) ⊆
      Finset.range B ∪ Finset.Ico (a*R-B) (a*R) := by
    intro c hc
    obtain ⟨hr,hbad⟩ := Finset.mem_filter.mp hc
    have hr' := Finset.mem_range.mp hr
    apply Finset.mem_union.mpr
    by_cases h : c < B
    · exact Or.inl (Finset.mem_range.mpr h)
    · exact Or.inr (Finset.mem_Ico.mpr ⟨by omega,hr'⟩)
  have H := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range,Nat.card_Ico] at H
  omega

/-- The unnormalized conditional entropy is nonnegative on any subinterval sample. -/
theorem sampleConditionalBitSum_nonneg_on {A C : Type*} (N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (x : ℕ → A) (c : ℕ → C) :
    0 ≤ sampleConditionalBitSum S x c := by
  rw [← sampleConditionalBitSum_guard N S hS x c, sampleConditionalBitSum_Icc]
  exact mul_nonneg (Nat.cast_nonneg _) (conditionalBits_nonnegative _ _ _)


end Agafonov.Algthermo.Affine
