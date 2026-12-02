import Agafonov.Algthermo.FiniteTurnSnapshots
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Uniform entropy of consumed segments

For a finite sample whose entries have bounded word length, the
support cardinal is bounded by a finite word encoding. Grouping the
surprisal sum over that support gives a uniform entropy bound.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical
noncomputable section

private theorem segment_count_indices {A : Type} [DecidableEq A]
    [BEq A] [LawfulBEq A]
    (bs : List A) (a : A) :
    bs.count a = ∑ i ∈ Finset.range bs.length,
      if bs[i]? = some a then 1 else 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      rw [List.length_cons,Finset.sum_range_succ']
      change (b::bs).count a =
        (∑ i ∈ Finset.range bs.length, if bs[i]? = some a then 1 else 0) +
          (if some b = some a then 1 else 0)
      rw [← ih]
      by_cases h : b = a
      · subst b
        simp [List.count_cons_self]
      · simp [List.count_cons_of_ne h,h]

/-- A bounded family of words can be encoded by its length and a
padded vector; padding never identifies words of unequal lengths. -/
theorem bounded_word_support_card {A : Type} [Fintype A] [DecidableEq A]
    (z : A) (B : ℕ) (S : Finset (List A))
    (hS : ∀ u ∈ S, u.length ≤ B) :
    S.card ≤ (B+1)*(Fintype.card A)^(B+1) := by
  let code : List A → Fin (B+1) × (Fin (B+1) → A) :=
    fun u => (⟨u.length%(B+1),Nat.mod_lt _ (Nat.succ_pos B)⟩,
      fun i => u[i.val]?.getD z)
  have hinj : Set.InjOn code (↑S : Set (List A)) := by
    intro u hu v hv E
    have hul := hS u hu
    have hvl := hS v hv
    have len : u.length = v.length := by
      have H := congrArg (fun p : Fin (B+1) × (Fin (B+1) → A) =>
        p.1.val) E
      change u.length%(B+1) = v.length%(B+1) at H
      rw [Nat.mod_eq_of_lt (by omega : u.length < B+1),
        Nat.mod_eq_of_lt (by omega : v.length < B+1)] at H
      exact H
    apply List.ext_getElem len
    intro i hi hj
    have him : i < B+1 := by omega
    have digit := congrArg
      (fun p : Fin (B+1) × (Fin (B+1) → A) => p.2 ⟨i,him⟩) E
    simpa only [code,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.getD_some] using digit
  have hc : S.card ≤
      (Finset.univ : Finset (Fin (B+1) × (Fin (B+1) → A))).card :=
    Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _) hinj
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    using hc

/-- The empirical surprisal sum of a finite sample is bounded by
its observed support cardinal divided by the logarithm of two.
This coarse bound suffices when the support is independent of
both the block size and the horizon. -/
private theorem sample_surprisal_le_support_lawful {A : Type} [DecidableEq A]
    [BEq A] [LawfulBEq A]
    (f : ℕ → A) (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ Finset.range N,
        logBits ((N : ℝ)/((List.range N).map f).count (f i))) / N ≤
      (((Finset.range N).image f).card : ℝ)/Real.log 2 := by
  let I := Finset.range N
  let S := I.image f
  let bs := (List.range N).map f
  let C (a : A) := (I.filter fun i => f i = a).card
  have count_eq (a : A) : bs.count a = C a := by
    rw [segment_count_indices]
    change (∑ i ∈ Finset.range bs.length,
      if bs[i]? = some a then 1 else 0) =
        ((Finset.range N).filter fun i => f i = a).card
    have hlen : bs.length = N := by simp [bs]
    rw [hlen]
    calc
      _ = ∑ i ∈ Finset.range N, if f i = a then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [bs, List.getElem?_map, List.getElem?_range hi',
          Option.map_some, Option.some.injEq]
      _ = ∑ _i ∈ (Finset.range N).filter (fun i => f i = a), (1 : ℕ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp
  have hCpos (a : A) (ha : a ∈ S) : 0 < C a := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hgroup :
      (∑ i ∈ I, logBits ((N : ℝ)/bs.count (f i))) =
        ∑ a ∈ S, (C a : ℝ)*logBits ((N : ℝ)/C a) := by
    calc
      _ = ∑ a ∈ S, ∑ i ∈ I.filter (fun i => f i = a),
          logBits ((N : ℝ)/bs.count (f i)) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (s := I) (t := S) (g := f)
          (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩)
          (fun i => logBits ((N : ℝ)/bs.count (f i)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = ∑ _i ∈ I.filter (fun i => f i = a),
              logBits ((N : ℝ)/C a) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [(Finset.mem_filter.mp hi).2,count_eq]
          _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hterm (a : A) (ha : a ∈ S) :
      (C a : ℝ)*logBits ((N : ℝ)/C a) ≤ N/Real.log 2 := by
    have hc : (0 : ℝ) < C a := by exact_mod_cast hCpos a ha
    unfold logBits
    have H := Real.log_le_sub_one_of_pos (div_pos hNR hc)
    calc
      _ = ((C a : ℝ)*Real.log ((N : ℝ)/C a))/Real.log 2 := by ring
      _ ≤ (N : ℝ)/Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hlog.le
        calc
          _ ≤ (C a : ℝ)*((N : ℝ)/C a-1) :=
            mul_le_mul_of_nonneg_left H hc.le
          _ = (N : ℝ)-(C a : ℝ) := by
            rw [mul_sub, mul_one, mul_comm (C a : ℝ) ((N : ℝ)/C a),
              div_mul_cancel₀ _ hc.ne']
          _ ≤ N := sub_le_self _ hc.le
  change (∑ i ∈ I, logBits ((N : ℝ)/bs.count (f i))) / N ≤
    (S.card : ℝ)/Real.log 2
  rw [hgroup]
  apply (div_le_iff₀ hNR).mpr
  calc
    _ ≤ ∑ _a ∈ S, (N : ℝ)/Real.log 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ)/Real.log 2*(N : ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

/-- The empirical surprisal bound with equality on the sample values. -/
theorem sample_surprisal_le_support {A : Type} [DecidableEq A]
    (f : ℕ → A) (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ Finset.range N,
        logBits ((N : ℝ)/((List.range N).map f).count (f i))) / N ≤
      (((Finset.range N).image f).card : ℝ)/Real.log 2 :=
  sample_surprisal_le_support_lawful f N hN

/-- A uniform length bound for the segment words yields an entropy
bound independent of the block count. -/
theorem segmentEntropy_le_of_length_bound (G : PushdownGambler)
    (w : Word) (k N B : ℕ) (hN : 0 < N)
    (h : ∀ i < N, (consumedSegment G w k i).length ≤ B) :
    segmentEntropy G w k N ≤
      (((B+1)*G.symbols^(B+1) : ℕ) : ℝ)/Real.log 2 := by
  let f := consumedSegment G w k
  let S := (Finset.range N).image f
  have hS : ∀ u ∈ S, u.length ≤ B := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact h i (Finset.mem_range.mp hi)
  have hc := bounded_word_support_card G.start.top B S hS
  rw [Fintype.card_fin] at hc
  have hcR : (S.card : ℝ) ≤ (((B+1)*G.symbols^(B+1) : ℕ) : ℝ) := by
    exact_mod_cast hc
  unfold segmentEntropy
  change (∑ i ∈ Finset.range N,
      logBits ((N : ℝ)/((List.range N).map f).count (f i))) / N ≤
    (((B+1)*G.symbols^(B+1) : ℕ) : ℝ)/Real.log 2
  exact (sample_surprisal_le_support_lawful f N hN).trans
    (div_le_div_of_nonneg_right hcR (Real.log_pos (by norm_num)).le)

/-- On a successful finite-turn tape, empirical segment entropy is
bounded by one constant for all block sizes and all positive
horizons. No bound on the silent-step count is used. -/
theorem finiteTurns_segmentEntropy_uniform
    (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool)
    (hfinite : finiteTurns G.toPushdown x)
    (hsuccess : succeeds strong G.wordMass s x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ, 0 < N →
      segmentEntropy G (prefixList x (N*k)) k N ≤ C := by
  obtain ⟨B,_,hB⟩ := finiteTurns_consumedSegment_uniform_length
    G x s strong hfinite hsuccess
  refine ⟨(((B+1)*G.symbols^(B+1) : ℕ) : ℝ)/Real.log 2,
    div_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le,?_⟩
  intro k N hN
  exact segmentEntropy_le_of_length_bound G _ k N B hN
    (fun i hi => hB k N i hi)

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.bounded_word_support_card
#print axioms Agafonov.Algthermo.Storage.sample_surprisal_le_support
#print axioms Agafonov.Algthermo.Storage.segmentEntropy_le_of_length_bound
#print axioms Agafonov.Algthermo.Storage.finiteTurns_segmentEntropy_uniform
