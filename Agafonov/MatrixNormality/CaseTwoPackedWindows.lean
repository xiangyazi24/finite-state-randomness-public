module
public import Agafonov.MatrixNormality.CaseTwoLiveDecay
public import Agafonov.MatrixNormality.BottomVisitDensity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Packed windows and stable-capital bounds for Case 2

Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2,
Claims 5--9. The mathematical packing step discards unfinished
windows and accounts for overlap. `BottomVisitDensity` supplies the
joint support-and-future-word frequency. The probability statement of
Claim 5 and the Case 2 conclusion are not yet in this module.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators Classical

/-- The support/future-word event in Proposition 22 and the
packing part of Proposition 30, Claim 5. -/
def caseTwoEligibleStart {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q))
    (x : ℕ → Fin q) (i : Fin m) (n : ℕ) : Prop :=
  (supportSelector M).run {i} (prefixList x n) = F ∧
    ∀ j : Fin w.length, x (n + j.val) = w.get j

/-- At least one residue class modulo a positive length L
contains at least a 1/L share of any finite set of starts.
Its length-L windows are pairwise disjoint.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_pack_finite
    (L : ℕ) (hL : 0 < L) (E : Finset ℕ) :
    ∃ S : Finset ℕ,
      S ⊆ E ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b) ∧
      E.card ≤ L * S.card := by
  classical
  let C : Fin L → Finset ℕ :=
    fun s => E.filter (fun n => n % L = s.val)
  have hcover :
      E ⊆ (Finset.univ : Finset (Fin L)).biUnion C := by
    intro n hn
    apply Finset.mem_biUnion.mpr
    let s : Fin L := ⟨n % L, Nat.mod_lt n hL⟩
    refine ⟨s, Finset.mem_univ s, ?_⟩
    exact Finset.mem_filter.mpr ⟨hn, rfl⟩
  obtain ⟨s, _hs, hsmax⟩ :=
    Finset.exists_max_image
      (Finset.univ : Finset (Fin L))
      (fun t => (C t).card)
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hcount : E.card ≤ L * (C s).card := by
    calc
      E.card ≤
          ((Finset.univ : Finset (Fin L)).biUnion C).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ t : Fin L, (C t).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin L, (C s).card := by
        apply Finset.sum_le_sum
        intro t _
        exact hsmax t (Finset.mem_univ t)
      _ = L * (C s).card := by simp
  have hsep : ∀ a ∈ C s, ∀ b ∈ C s,
      a < b → a + L ≤ b := by
    intro a ha b hb hab
    have haMod : a % L = s.val :=
      (Finset.mem_filter.mp ha).2
    have hbMod : b % L = s.val :=
      (Finset.mem_filter.mp hb).2
    have hmod : a ≡ b [MOD L] :=
      haMod.trans hbMod.symm
    obtain ⟨d, hd⟩ :=
      (Nat.modEq_iff_dvd' hab.le).mp hmod
    have hdpos : 1 ≤ d := by
      by_contra hn
      have hd0 : d = 0 := by omega
      have hzero : b - a = 0 := by
        simpa [hd0] using hd
      omega
    have hgap : L ≤ b - a := by
      calc
        L = L * 1 := by omega
        _ ≤ L * d := Nat.mul_le_mul_left L hdpos
        _ = b - a := hd.symm
    omega
  exact ⟨C s, Finset.filter_subset _ _, hsep, hcount⟩

/-- Only starts strictly before N-L are used, so all selected
length-L windows are completed by time N.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_pack_completed
    (L : ℕ) (hL : 0 < L) (P : ℕ → Prop) (N : ℕ) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, P n ∧ n + L ≤ N) ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b) ∧
      ((Finset.range (N - L)).filter P).card ≤ L * S.card := by
  classical
  obtain ⟨S, hs, hsep, hcard⟩ :=
    caseTwo_pack_finite L hL ((Finset.range (N - L)).filter P)
  refine ⟨S, ?_, hsep, hcard⟩
  intro n hn
  obtain ⟨hnrange, hnP⟩ := Finset.mem_filter.mp (hs hn)
  have hlt : n < N - L := Finset.mem_range.mp hnrange
  exact ⟨hnP, by omega⟩

/-- Removing terminal starts whose windows have not finished
loses at most L candidates, including the case N<L.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
private theorem caseTwo_completed_count_bounds
    (P : ℕ → Prop) (L N : ℕ) :
    ((Finset.range (N - L)).filter P).card ≤
      ((Finset.range N).filter P).card ∧
    ((Finset.range N).filter P).card ≤
      ((Finset.range (N - L)).filter P).card + L := by
  classical
  let E : Finset ℕ := (Finset.range N).filter P
  let C : Finset ℕ := (Finset.range (N - L)).filter P
  have hsub : C ⊆ E := by
    intro n hn
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.sub_le N L)), hp⟩
  have htail : E \ C ⊆ Finset.Ico (N - L) N := by
    intro n hn
    obtain ⟨hnE, hnC⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hnE
    have hnN : n < N := Finset.mem_range.mp hr
    have hnLower : N - L ≤ n := by
      by_contra hnLess
      have hIn : n ∈ C :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hp⟩
      exact hnC hIn
    exact Finset.mem_Ico.mpr ⟨hnLower, hnN⟩
  have hgap : (E \ C).card ≤ L := by
    calc
      (E \ C).card ≤ (Finset.Ico (N - L) N).card :=
        Finset.card_le_card htail
      _ = N - (N - L) := by simp
      _ ≤ L := by omega
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  constructor
  · exact Finset.card_le_card hsub
  · dsimp [E, C] at *
    omega

/-- Every positive-density event produces separated completed
windows with lower asymptotic density at least rho/L in the
epsilon/liminf sense; the selected sets need not converge.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_pack_density
    (L : ℕ) (hL : 0 < L) (P : ℕ → Prop)
    (rho : ℝ)
    (hfreq : Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
      atTop (𝓝 rho)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N : ℕ in atTop,
        ∃ S : Finset ℕ,
          (∀ n ∈ S, P n ∧ n + L ≤ N) ∧
          (∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b) ∧
          rho / (L : ℝ) - epsilon ≤ (S.card : ℝ) / (N : ℝ) := by
  classical
  have htail : Tendsto
      (fun N : ℕ => (L : ℝ) / (N : ℝ))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)
  have hlow : Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
          (L : ℝ) / (N : ℝ))
      atTop (𝓝 rho) := by
    simpa only [sub_zero] using hfreq.sub htail
  have hLower (N : ℕ) :
      (((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
          (L : ℝ) / (N : ℝ) ≤
        (((Finset.range (N - L)).filter P).card : ℝ) /
          (N : ℝ) := by
    have hcard := (caseTwo_completed_count_bounds P L N).2
    have hcardR :
        (((Finset.range N).filter P).card : ℝ) ≤
          (((Finset.range (N - L)).filter P).card : ℝ) +
            (L : ℝ) := by exact_mod_cast hcard
    have hsub :
        (((Finset.range N).filter P).card : ℝ) - (L : ℝ) ≤
          (((Finset.range (N - L)).filter P).card : ℝ) := by
      linarith
    calc
      (((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
          (L : ℝ) / (N : ℝ) =
          ((((Finset.range N).filter P).card : ℝ) - (L : ℝ)) /
            (N : ℝ) := by ring
      _ ≤
          (((Finset.range (N - L)).filter P).card : ℝ) /
            (N : ℝ) :=
        div_le_div_of_nonneg_right hsub (Nat.cast_nonneg N)
  have hUpper (N : ℕ) :
      (((Finset.range (N - L)).filter P).card : ℝ) /
          (N : ℝ) ≤
        (((Finset.range N).filter P).card : ℝ) / (N : ℝ) := by
    have hcardR :
        (((Finset.range (N - L)).filter P).card : ℝ) ≤
          (((Finset.range N).filter P).card : ℝ) := by
      exact_mod_cast (caseTwo_completed_count_bounds P L N).1
    exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg N)
  have hcomplete : Tendsto
      (fun N : ℕ =>
        (((Finset.range (N - L)).filter P).card : ℝ) / (N : ℝ))
      atTop (𝓝 rho) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hlow hfreq (Eventually.of_forall hLower)
      (Eventually.of_forall hUpper)
  intro epsilon hepsilon
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hlt : rho - epsilon * (L : ℝ) < rho := by
    nlinarith [mul_pos hepsilon hLR]
  have hevent :
      ∀ᶠ N : ℕ in atTop,
        rho - epsilon * (L : ℝ) <
          (((Finset.range (N - L)).filter P).card : ℝ) /
            (N : ℝ) :=
    hcomplete.eventually (eventually_gt_nhds hlt)
  filter_upwards [hevent, eventually_gt_atTop (0 : ℕ)]
    with N hNlim hNpos
  obtain ⟨S, hS, hsep, hcard⟩ :=
    caseTwo_pack_completed L hL P N
  refine ⟨S, hS, hsep, ?_⟩
  have hcardR :
      (((Finset.range (N - L)).filter P).card : ℝ) ≤
        (L : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hcard
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hquot :
      (((Finset.range (N - L)).filter P).card : ℝ) /
          (N : ℝ) ≤
        (L : ℝ) * ((S.card : ℝ) / (N : ℝ)) := by
    calc
      (((Finset.range (N - L)).filter P).card : ℝ) /
          (N : ℝ) ≤
          ((L : ℝ) * (S.card : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcardR hNR.le
      _ = (L : ℝ) * ((S.card : ℝ) / (N : ℝ)) := by ring
  have hmain :
      rho - epsilon * (L : ℝ) ≤
        (L : ℝ) * ((S.card : ℝ) / (N : ℝ)) :=
    le_trans (le_of_lt hNlim) hquot
  have hdiv :
      rho / (L : ℝ) ≤ (S.card : ℝ) / (N : ℝ) + epsilon := by
    apply (div_le_iff₀ hLR).2
    nlinarith [hmain]
  linarith

/-- The positive-density branch of BottomVisitOrExtinct
implies the packed completed-window estimate on a trajectory
that is not eventually extinct.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_packedSupportWindows {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q))
    (x : ℕ → Fin q) (i : Fin m)
    (hw : 0 < w.length)
    (hvisit : BottomVisitOrExtinct M F w x i)
    (hnotExtinct : ¬ ∃ t : ℕ,
      (supportSelector M).run {i} (prefixList x t) = ∅ ∧
        ∀ n : ℕ, t ≤ n →
          (supportSelector M).run {i} (prefixList x n) = ∅) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        ∀ᶠ N : ℕ in atTop,
          ∃ S : Finset ℕ,
            (∀ n ∈ S,
              caseTwoEligibleStart M F w x i n ∧
                n + w.length ≤ N) ∧
            (∀ a ∈ S, ∀ b ∈ S,
              a < b → a + w.length ≤ b) ∧
            rho / (w.length : ℝ) - epsilon ≤
              (S.card : ℝ) / (N : ℝ) := by
  classical
  rcases hvisit with hdead | ⟨rho, hrho, hfreq⟩
  · exact (hnotExtinct hdead).elim
  · refine ⟨rho, hrho, ?_⟩
    have hfreq' :
        Tendsto
          (fun N : ℕ =>
            (((Finset.range N).filter
              (caseTwoEligibleStart M F w x i)).card : ℝ) / (N : ℝ))
          atTop (𝓝 rho) := by
      have hfilter (N : ℕ) :
          (Finset.range N).filter (caseTwoEligibleStart M F w x i) =
            (Finset.range N).filter (fun n =>
              (supportSelector M).run {i} (prefixList x n) = F ∧
                ∀ j : Fin w.length, x (n + j.val) = w.get j) := by
        ext n
        constructor
        · intro hn
          obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨hr, by simpa only [caseTwoEligibleStart] using hc⟩
        · intro hn
          obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨hr, by simpa only [caseTwoEligibleStart] using hc⟩
      have he :
          (fun N : ℕ => (((Finset.range N).filter
              (caseTwoEligibleStart M F w x i)).card : ℝ) / (N : ℝ)) =
          (fun N : ℕ => (((Finset.range N).filter (fun n =>
              (supportSelector M).run {i} (prefixList x n) = F ∧
                ∀ j : Fin w.length, x (n + j.val) = w.get j)).card : ℝ) / (N : ℝ)) := by
        funext N
        rw [hfilter N]
      rw [he]
      simpa only [Finset.sum_boole] using hfreq
    exact caseTwo_pack_density w.length hw
      (caseTwoEligibleStart M F w x i) rho hfreq'

/-- The empty word cannot pseudo-mix a nonempty nonsingleton
support: it fixes every singleton.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 5. -/
theorem caseTwo_emptyPseudoMixer_singleton {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (hpseudo : ListPseudoMixes M F []) :
    ∃ i : Fin m, F = {i} := by
  classical
  obtain ⟨i, hi⟩ := hF
  rcases hpseudo.2 i hi with hsame | hdead
  · refine ⟨i, ?_⟩
    simpa only [Selector.run_nil] using hsame.symm
  · have hfalse : ({i} : Finset (Fin m)) = ∅ := by
      simpa only [Selector.run_nil] using hdead
    simp at hfalse

/-- Live is subadditive across finite sums of nonnegative rows.
This is the finite-basis consequence of Proposition 32(b,c). -/
private theorem caseTwo_live_finset_sum_le
    {q m : ℕ} {ι : Type*} [DecidableEq ι]
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Finset ι) (f : ι → Fin m → ℝ)
    (hf : ∀ i, NonnegRow (f i)) :
    rowLive M (fun j => ∑ i ∈ s, f i j) ≤
      ∑ i ∈ s, rowLive M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hz : rowLive M (fun _ : Fin m => (0 : ℝ)) = 0 :=
        (rowLive_eq_zero_iff M _ (fun _ => le_rfl)).mpr
          (stableRow_zero M)
      simpa only [Finset.sum_empty] using (le_of_eq hz)
  | @insert a s ha ih =>
      have hrest :
          NonnegRow (fun j : Fin m => ∑ i ∈ s, f i j) := by
        intro j
        exact Finset.sum_nonneg (fun i _ => hf i j)
      calc
        rowLive M (fun j => ∑ i ∈ insert a s, f i j) =
            rowLive M (fun j => f a j + ∑ i ∈ s, f i j) := by
              congr 1
              funext j
              rw [Finset.sum_insert ha]
        _ ≤ rowLive M (f a) +
              rowLive M (fun j => ∑ i ∈ s, f i j) :=
          rowLive_subadditive M (f a)
            (fun j => ∑ i ∈ s, f i j) (hf a) hrest
        _ ≤ rowLive M (f a) + ∑ i ∈ s, rowLive M (f i) :=
          add_le_add le_rfl ih
        _ = ∑ i ∈ insert a s, rowLive M (f i) := by
          rw [Finset.sum_insert ha]

/-- Claim 8: a common bound on the Live capital of every
nonnegative matrix row extends to all nonnegative inputs.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 8. -/
theorem caseTwo_claimEight_basisToAll {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (C : ℝ)
    (hbasis : ∀ i : Fin m, rowLive M (W i) ≤ C) :
    ∀ v : Fin m → ℝ, NonnegRow v →
      rowLive M (Matrix.vecMul v W) ≤ C * RowMass v := by
  intro v hv
  change rowLive M (fun j => ∑ i : Fin m, v i * W i j) ≤
    C * ∑ i : Fin m, v i
  have hrows :
      ∀ i : Fin m,
        NonnegRow (fun j : Fin m => v i * W i j) :=
    fun i j => mul_nonneg (hv i) (hW i j)
  calc
    rowLive M (fun j => ∑ i : Fin m, v i * W i j) ≤
        ∑ i : Fin m, rowLive M (fun j => v i * W i j) :=
      caseTwo_live_finset_sum_le M Finset.univ
        (fun i j => v i * W i j) hrows
    _ = ∑ i : Fin m, v i * rowLive M (W i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact rowLive_homogeneous M (W i) (hW i) (v i) (hv i)
    _ ≤ ∑ i : Fin m, v i * C := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hbasis i) (hv i)
    _ = C * ∑ i : Fin m, v i := by
      rw [← Finset.sum_mul]
      ring

/-- Claim 9: using the compiled exact good-word equivalence,
a Claim 8 bound on the basis rows converts to a Live-to-Live
bound for the same word without a new failure event.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 9. -/
theorem caseTwo_claimNine_of_basis {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : ℝ) (hC : 0 ≤ C) (z : Fin N → Fin q)
    (hbasis : ∀ i : Fin m,
      rowLive M ((wordMatrix M z) i) ≤ C) :
    ∀ v : Fin m → ℝ, NonnegRow v →
      rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
        C * rowLive M v := by
  have hW : ∀ i j, 0 ≤ wordMatrix M z i j :=
    wordMatrix_nonneg M hM z
  have hweak := caseTwo_claimEight_basisToAll M
    (wordMatrix M z) hW C hbasis
  exact (rowLive_goodWord_iff M hM C hC z).mp hweak

end Agafonov
