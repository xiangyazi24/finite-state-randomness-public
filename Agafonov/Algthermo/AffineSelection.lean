import Agafonov.Algthermo.EmpiricalContextEntropy
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Agafonov.Algthermo.AffineNormality
import Agafonov.Kamae1973.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Point selection for joint affine normality

In the affine Kamae–Weiss theorems the selector is a strictly increasing
enumeration. Contexts for affine past entropy are fixed before the sample size.
-/

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

/-- Positive-slope integer affine forms. -/
structure AffineForm where
  slope : ℕ
  positive : 0 < slope
  offset : ℤ
  deriving DecidableEq

/-- Negative starts affect only finitely many parameters on any fixed form. -/
def AffineForm.cell (a : AffineForm) (n : ℕ) : ℕ := (a.slope * (n : ℤ) + a.offset).toNat

/-- A rational affine map that is eventually strictly below the diagonal. -/
structure PastForm where
  slope : ℚ
  offset : ℚ
  positive : 0 < slope
  below : slope < 1 ∨ (slope = 1 ∧ offset < 0)

/-- Read a past symbol precisely at integral, nonnegative, strictly earlier addresses. -/
def pastRead {α : Type*} (z : ℕ → α) (a : PastForm) (t : ℕ) : Option α :=
  let u := a.slope * t + a.offset
  if u.den = 1 ∧ 0 ≤ u ∧ u < t then some (z u.num.toNat) else none

/-- Residue and macroscopic phase accompany the finite family of past coordinates. -/
structure PastContext where
  forms : List PastForm
  modulus : ℕ
  positive : 0 < modulus
  cuts : Finset ℝ
  interior : ∀ p ∈ cuts, 0 < p ∧ p < 1

/-- A cut belongs to the interval on its left. -/
def PastContext.observe {α : Type*} (C : PastContext) (z : ℕ → α) (N t : ℕ) :=
  (t % C.modulus, (C.cuts.filter (fun p => p < (t : ℝ) / N)).card,
    C.forms.map (fun a => pastRead z a t))

/-- Empirical conditional entropy in bits, sampling t uniformly from 1 through N. -/
def conditionalBits {α β : Type*} (v : ℕ → α) (c : ℕ → β) (N : ℕ) : ℝ := by
  classical
  let I := Finset.Icc 1 N
  exact (∑ t ∈ I, Real.logb 2
    (((I.filter (fun u => c u = c t)).card : ℝ) /
      (I.filter (fun u => c u = c t ∧ v u = v t)).card)) / N

/-- Infimum over contexts of their upper limiting conditional entropy. -/
def pastEntropy {α : Type*} (z : ℕ → α) : ℝ :=
  ⨅ C : PastContext, limsup (fun N => conditionalBits z (C.observe z N) N) atTop

/-- Upper-density approximation of scaled ranks by finitely many affine equations. -/
def ComparableRanks (e : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ F : Finset (ℕ × ℕ × ℤ),
    (∀ v ∈ F, 0 < v.1 ∧ 0 < v.2.1) ∧
    limsup (frequency (fun t => ∀ v ∈ F,
      (v.1 : ℤ) * e (q * t) - v.2.1 * (e t : ℤ) ≠ v.2.2)) atTop < ε

/-- Orthogonality of centered uniform-product source tests to finite mask traces. -/
def AffineOrthogonal {α : Type*} (z : ℕ → α) : Prop :=
  ∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x →
    ∀ r s (f : Fin r → AffineForm) (g : Fin s → AffineForm),
    Function.Injective f → ∀ (u : (Fin r → Fin b) → ℝ) (v : (Fin s → α) → ℝ),
    (∑ w, u w) = 0 → Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, u (fun i => x ((f i).cell n)) *
        v (fun j => z ((g j).cell n))) / N) atTop (𝓝 0)

/-- Entropy orthogonality for a finite mask alphabet. -/
def AffineEntropyStatement : Prop :=
  ∀ k (z : ℕ → Fin k), AffineOrthogonal z ↔ pastEntropy z = 0

/-- Truncated window entropy conditional on scale-dependent activity. -/
def truncatedEntropy {α : Type*} (z : ℕ → α) (F : List AffineForm) : ℝ :=
  sInf {v | ∃ D : Finset ℕ, D.Nonempty ∧ (∀ a ∈ D, 0 < a) ∧ ∃ R : ℕ, 0 < R ∧
    v = (limsup (fun N : ℕ =>
      let active := fun t => D.filter (fun a => a * t ≤ N)
      let rows := fun t => D.toList.map (fun a =>
        (List.range (a*R)).map (fun c => F.map (fun f =>
          if a*t ≤ N then some (z (f.cell (a*t+c))) else none)))
      conditionalBits rows active N) atTop) / (R * (D.card : ℝ))}

/-- Entropy of the unit form and the finite-family entropy estimate. -/
def TruncatedEntropyStatement : Prop :=
  ∀ k (z : ℕ → Fin k),
    truncatedEntropy z [⟨1, by decide, 0⟩] = pastEntropy z ∧
    (∀ F, truncatedEntropy z F ≤ ((F.map AffineForm.slope).sum : ℝ) * pastEntropy z) ∧
    ((∀ F, truncatedEntropy z F = 0) ↔ AffineOrthogonal z)

/-- Refining a context decreases its empirical conditional entropy. -/
def PastRefinementStatement : Prop :=
  ∀ k (z : ℕ → Fin k) (C D : PastContext), C.forms ⊆ D.forms →
    C.modulus ∣ D.modulus → C.cuts ⊆ D.cuts → ∀ N,
    conditionalBits z (D.observe z N) N ≤ conditionalBits z (C.observe z N) N

/-- A mask of positive entropy induces an output letter bias over every alphabet. -/
def EntropicBiasStatement : Prop :=
  ∀ e : ℕ → ℕ, StrictMono e →
    let η := pastEntropy (Kamae1973.rangeIndicator e)
    0 < η → ∀ b, 2 ≤ b → ∃ x : ℕ → Fin b, JointAll x ∧ ∃ a,
      1 / (b : ℝ) + η ^ 2 / (16 * b) ≤ limsup (frequency (fun t => x (e t) = a)) atTop

/-- The mask entropy detects ordinary normality of the output without a geometric premise. -/
def NormalOutputStatement : Prop :=
  ∀ e : ℕ → ℕ, StrictMono e → Kamae1973.HasLinearGrowth e →
    ((∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x → IsNormal (x ∘ e)) ↔
      pastEntropy (Kamae1973.rangeIndicator e) = 0)

/-- The infinite-order point-selection theorem. -/
def InfiniteOrderSelectionStatement : Prop :=
  ∀ e : ℕ → ℕ, StrictMono e → Kamae1973.HasLinearGrowth e →
    ((∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointAll x → JointAll (x ∘ e)) ↔
      ComparableRanks e ∧ pastEntropy (Kamae1973.rangeIndicator e) = 0)

/-- The finite-order point-selection theorem with classical complete determinism. -/
def FiniteOrderSelectionStatement : Prop :=
  ∀ e : ℕ → ℕ, StrictMono e → Kamae1973.HasLinearGrowth e → ∀ h, 2 ≤ h →
    ((∀ b, 2 ≤ b → ∀ x : ℕ → Fin b, JointNormal h x → JointNormal h (x ∘ e)) ↔
      Kamae1973.ConditionFour e ∧ ComparableRanks e)

/-- Complete determinism implies zero affine past entropy. -/
def DeterministicPastStatement : Prop :=
  ∀ z : ℕ → Bool, IsCompletelyDeterministic z → pastEntropy z = 0

/-- Orthogonality of finite-order tests to a finite-valued completely deterministic mask. -/
def FiniteOrthogonalityStatement : Prop :=
  ∀ {b h}, 2 ≤ b → 0 < h → ∀ x : ℕ → Fin b, JointNormal h x →
    ∀ k (z : ℕ → Fin k), (∀ S μ, IsLimitProfile z S μ → μ.entropyRate = 0) →
    ∀ r (f : Fin r → AffineForm), Function.Injective f →
    (Finset.univ.image (fun i => (f i).slope)).card ≤ h →
    ∀ (u : (Fin r → Fin b) → ℝ) (v : Fin k → ℝ), (∑ w, u w) = 0 →
      Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N,
        u (fun i => x ((f i).cell t)) * v (z t)) / N) atTop (𝓝 0)

/-- A full arithmetic progression satisfies every affine comparability test. -/
def ProgressionRanksStatement : Prop :=
  ∀ d c : ℕ, 0 < d → ComparableRanks (fun n => d * n + c)

/-- The exact affine rank relation for a dilation of an arithmetic progression. -/
private theorem affineDilationRankEquation (d c q t : ℕ) :
    (1 : ℤ) * ((d * (q * t) + c : ℕ) : ℤ) -
      (q : ℤ) * ((d * t + c : ℕ) : ℤ) =
        ((1 : ℤ) - (q : ℤ)) * (c : ℤ) := by
  simp only [Nat.cast_add, Nat.cast_mul]
  ring

/-- Arithmetic progressions satisfy every affine comparability condition.
The witness for dilation q is the single equation
e(q*t) - q*e(t) = (1-q)*c. -/
theorem progressionRanks : ProgressionRanksStatement := by
  classical
  intro d c _ q hq ε hε
  let e : ℕ → ℕ := fun n => d * n + c
  let rankOffset : ℤ := ((1 : ℤ) - (q : ℤ)) * (c : ℤ)
  let F : Finset (ℕ × ℕ × ℤ) := {(1, q, rankOffset)}
  let bad : ℕ → Prop := fun t =>
    ∀ v ∈ F, (v.1 : ℤ) * (e (q * t) : ℤ) -
      v.2.1 * (e t : ℤ) ≠ v.2.2
  have hbad : ∀ t, ¬ bad t := by
    intro t hb
    have hv : (1, q, rankOffset) ∈ F := by simp [F]
    have hne := hb (1, q, rankOffset) hv
    change
      (1 : ℤ) * ((d * (q * t) + c : ℕ) : ℤ) -
        (q : ℤ) * ((d * t + c : ℕ) : ℤ) ≠
          ((1 : ℤ) - (q : ℤ)) * (c : ℤ) at hne
    rw [affineDilationRankEquation] at hne
    exact hne rfl
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    simp only [F, Finset.mem_singleton] at hv
    rcases hv with rfl
    change 0 < (1 : ℕ) ∧ 0 < q
    exact ⟨Nat.zero_lt_one, Nat.lt_of_lt_of_le (by decide : 0 < 2) hq⟩
  · change limsup (frequency bad) atTop < ε
    have hfreq : ∀ N, frequency bad N = 0 := by
      intro N
      unfold frequency
      simp
      exact Or.inl (fun {_} _ => hbad _)
    have hzero : frequency bad = fun _ => (0 : ℝ) := by
      funext N
      exact hfreq N
    rw [hzero]
    simpa using hε


/-- Initial members of a sorted list lying below a strict phase boundary. -/
private noncomputable def initialSegment (x : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: l => if a < x then a :: initialSegment x l else []

private theorem initialSegment_subset (x : ℝ) :
    ∀ {l : List ℝ} {a : ℝ}, a ∈ initialSegment x l → a ∈ l := by
  intro l
  induction l with
  | nil =>
      intro a ha
      simp [initialSegment] at ha
  | cons b bs ih =>
      intro a ha
      by_cases hb : b < x
      · simp only [initialSegment, if_pos hb, List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp
        · exact List.mem_cons_of_mem b (ih ha)
      · simp [initialSegment, hb] at ha

private theorem initialSegment_nodup (x : ℝ) :
    ∀ (l : List ℝ), l.Nodup → (initialSegment x l).Nodup := by
  intro l
  induction l with
  | nil =>
      intro _
      simp [initialSegment]
  | cons a l ih =>
      intro h
      rcases List.nodup_cons.mp h with ⟨ha, hl⟩
      by_cases hax : a < x
      · simp only [initialSegment, if_pos hax, List.nodup_cons]
        exact ⟨fun hm => ha (initialSegment_subset x hm), ih hl⟩
      · simp [initialSegment, hax]

private theorem toFinset_card_eq_length :
    ∀ (l : List ℝ), l.Nodup → l.toFinset.card = l.length := by
  intro l hl
  exact (congrArg Finset.card (List.toFinset_eq hl)).symm

private theorem initialSegment_toFinset (x : ℝ) :
    ∀ (l : List ℝ), l.Pairwise (· ≤ ·) →
      (initialSegment x l).toFinset =
        l.toFinset.filter (fun a => a < x) := by
  intro l
  induction l with
  | nil =>
      intro _
      simp [initialSegment]
  | cons a l ih =>
      intro h
      have hpair := List.pairwise_cons.mp h
      have hrel : ∀ b ∈ l, a ≤ b := hpair.1
      have htail : l.Pairwise (· ≤ ·) := hpair.2
      by_cases hax : a < x
      · ext p
        have hpTail : p ∈ initialSegment x l ↔ p ∈ l ∧ p < x := by
          have hm : p ∈ (initialSegment x l).toFinset ↔
              p ∈ l.toFinset.filter (fun b => b < x) := by
            rw [ih htail]
          simpa only [List.mem_toFinset, Finset.mem_filter] using hm
        simp only [initialSegment, if_pos hax, List.mem_toFinset,
          Finset.mem_filter, List.mem_cons, hpTail]
        constructor
        · rintro (rfl | ⟨hp, hpx⟩)
          · exact ⟨Or.inl rfl, hax⟩
          · exact ⟨Or.inr hp, hpx⟩
        · rintro ⟨hp, hpx⟩
          rcases hp with hp | hp
          · exact Or.inl hp
          · exact Or.inr ⟨hp, hpx⟩
      · ext p
        constructor
        · intro hp
          simp [initialSegment, hax] at hp
        · intro hp
          obtain ⟨hmem, hpx⟩ := Finset.mem_filter.mp hp
          have hp' : p = a ∨ p ∈ l :=
            List.mem_cons.mp (List.mem_toFinset.mp hmem)
          rcases hp' with rfl | hp'
          · exact False.elim (hax hpx)
          · exact False.elim
              ((not_lt_of_ge (le_trans (le_of_not_gt hax) (hrel p hp'))) hpx)

private theorem take_initialSegment (x : ℝ) :
    ∀ (l : List ℝ),
      l.take (initialSegment x l).length = initialSegment x l := by
  intro l
  induction l with
  | nil =>
      simp [initialSegment]
  | cons a l ih =>
      by_cases hax : a < x
      · have hseg : initialSegment x (a :: l) = a :: initialSegment x l := by
          simp only [initialSegment, if_pos hax]
        rw [hseg, List.length_cons, List.take_succ_cons, ih]
      · simp [initialSegment, hax]

private theorem initialSegment_length (s : Finset ℝ) (x : ℝ) :
    (initialSegment x (s.sort (· ≤ ·))).length =
      (s.filter (fun p => p < x)).card := by
  classical
  have hnd :
      (initialSegment x (s.sort (· ≤ ·))).Nodup :=
    initialSegment_nodup x _ (Finset.sort_nodup (s := s) (· ≤ ·))
  calc
    _ = (initialSegment x (s.sort (· ≤ ·))).toFinset.card :=
      (toFinset_card_eq_length _ hnd).symm
    _ = ((s.sort (· ≤ ·)).toFinset.filter (fun p => p < x)).card :=
      congrArg Finset.card
        (initialSegment_toFinset x _
          (Finset.pairwise_sort (s := s) (· ≤ ·)))
    _ = _ := by simp only [Finset.sort_toFinset]

private theorem sortedTakeFilter (s : Finset ℝ) (x : ℝ) :
    ((s.sort (· ≤ ·)).take ((s.filter (fun p => p < x)).card)).toFinset =
      s.filter (fun p => p < x) := by
  classical
  rw [← initialSegment_length s x]
  rw [take_initialSegment]
  simpa only [Finset.sort_toFinset] using
    initialSegment_toFinset x _ (Finset.pairwise_sort (s := s) (· ≤ ·))

private noncomputable def lookupPastRead {α : Type*} (a : PastForm) :
    List PastForm → List (Option α) → Option α
  | [], _ => none
  | _ :: _, [] => none
  | b :: bs, x :: xs => by
      classical
      exact if a = b then x else lookupPastRead a bs xs

private theorem lookupPastRead_map {α : Type*} (a : PastForm)
    (forms : List PastForm) (f : PastForm → Option α)
    (ha : a ∈ forms) :
    lookupPastRead a forms (forms.map f) = f a := by
  classical
  induction forms with
  | nil =>
      simp at ha
  | cons b bs ih =>
      by_cases hab : a = b
      · subst b
        simp [lookupPastRead]
      · have htail : a ∈ bs :=
          (List.mem_cons.mp ha).resolve_left hab
        simpa only [List.map_cons, lookupPastRead, if_neg hab] using ih htail

/-- Project a refined observation to the coarser context. The phase coordinate
is recovered by counting the coarse cuts among the first refined cuts. -/
noncomputable def PastContext.projectObservation {α : Type*}
    (C D : PastContext) (o : ℕ × ℕ × List (Option α)) :
    ℕ × ℕ × List (Option α) := by
  classical
  exact
    (o.1 % C.modulus,
      (C.cuts.filter (fun p =>
        p ∈ ((D.cuts.sort (· ≤ ·)).take o.2.1).toFinset)).card,
      C.forms.map (fun a => lookupPastRead a D.forms o.2.2))

/-- A refined observation determines the coarse observation. The strict
comparison in the phase count preserves the half-open cell convention. -/
theorem pastObservationProjection {α : Type*} (C D : PastContext)
    (hforms : C.forms ⊆ D.forms)
    (hmod : C.modulus ∣ D.modulus)
    (hcuts : C.cuts ⊆ D.cuts)
    (z : ℕ → α) (N t : ℕ) :
    C.projectObservation D (D.observe z N t) = C.observe z N t := by
  classical
  have hsorted := sortedTakeFilter D.cuts ((t : ℝ) / N)
  have hphaseSet :
      C.cuts.filter (fun p =>
        p ∈ ((D.cuts.sort (· ≤ ·)).take
          ((D.cuts.filter (fun p => p < (t : ℝ) / N)).card)).toFinset) =
      C.cuts.filter (fun p => p < (t : ℝ) / N) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpC, hpRank⟩
      have hpD : p ∈ D.cuts.filter (fun q => q < (t : ℝ) / N) := by
        rw [← hsorted]
        exact hpRank
      exact ⟨hpC, (Finset.mem_filter.mp hpD).2⟩
    · rintro ⟨hpC, hpt⟩
      have hpD : p ∈ D.cuts.filter (fun q => q < (t : ℝ) / N) :=
        Finset.mem_filter.mpr ⟨hcuts hpC, hpt⟩
      refine ⟨hpC, ?_⟩
      rw [hsorted]
      exact hpD
  have hphase := congrArg Finset.card hphaseSet
  have hmod' : (t % D.modulus) % C.modulus = t % C.modulus :=
    Nat.mod_mod_of_dvd t hmod
  have hreads :
      C.forms.map (fun a =>
        lookupPastRead a D.forms (D.forms.map (fun b => pastRead z b t))) =
      C.forms.map (fun a => pastRead z a t) := by
    apply List.map_congr_left
    intro a ha
    exact lookupPastRead_map a D.forms (fun b => pastRead z b t) (hforms ha)
  dsimp only [PastContext.projectObservation, PastContext.observe]
  rw [hmod', hphase, hreads]

/-- Refining a finite past context decreases empirical conditional entropy. -/
theorem pastRefinement : PastRefinementStatement := by
  intro k z C D hforms hmod hcuts N
  have hprojection :
      (fun t => C.projectObservation D (D.observe z N t)) =
        C.observe z N := by
    funext t
    exact pastObservationProjection C D hforms hmod hcuts z N t
  change empiricalContextBits z (D.observe z N) N ≤
    empiricalContextBits z (C.observe z N) N
  calc
    empiricalContextBits z (D.observe z N) N ≤
        empiricalContextBits z
          (fun t => C.projectObservation D (D.observe z N t)) N :=
      empiricalBits_factor z (D.observe z N) (C.projectObservation D) N
    _ = empiricalContextBits z (C.observe z N) N := by
      rw [hprojection]

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.progressionRanks
#print axioms Agafonov.Algthermo.pastObservationProjection
#print axioms Agafonov.Algthermo.pastRefinement
