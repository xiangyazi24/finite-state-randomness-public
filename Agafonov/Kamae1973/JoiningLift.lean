import Agafonov.Kamae1973.JoiningLiftPairCount
import Agafonov.Kamae1973.JoiningLiftAverage

/-!
# The fixed-accuracy joining lift

Kamae (1973), proof of Theorem 2, §4.1 of the proof plan: for a joining `ν`
whose second marginal is the limit profile of `β` along `S`, and for fixed
`r` and `ε`, there is a first coordinate `α` such that all pair-block
frequencies of `(α, β)` of length at most `r` are eventually `ε`-close to `ν`
along `S`.

The first coordinate is the painted sequence of `JoiningLiftPainting` for a
balanced choice of superblock outcomes. Up to the uncontrolled starts of each
superblock, the pair count of a word `w` of length `m + 1` is the controlled
count; balancing replaces the controlled count by its expectation, which is
the average of the conditional expected internal counts; and that average
tends to `(L - m) ν(w)` by `expectedPairWordCount_average_tendsto`.
-/

namespace Agafonov.Kamae1973

open Filter Topology Classical

private theorem card_filter_Ico_split'' {P : ℕ → Prop} [DecidablePred P]
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter P).card =
      ((Finset.Ico a b).filter P).card + ((Finset.Ico b c).filter P).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]

/-- A filtered count below `Q H` is the sum of the counts over the first `Q`
superblocks. -/
private theorem card_filter_superblocks (P : ℕ → Prop) [DecidablePred P]
    (H Q : ℕ) :
    ((Finset.Ico 0 (Q * H)).filter P).card =
      ∑ q ∈ Finset.range Q, ((Finset.Ico (q * H) ((q + 1) * H)).filter P).card := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ← ih,
      card_filter_Ico_split'' (Nat.zero_le (Q * H))
        (Nat.mul_le_mul_right H (Nat.le_succ Q))]

/-- A sum below `Q H` is the sum of the sums over the first `Q` superblocks. -/
private theorem sum_superblocks (f : ℕ → ℝ) (H Q : ℕ) :
    ∑ i ∈ Finset.Ico 0 (Q * H), f i =
      ∑ q ∈ Finset.range Q, ∑ i ∈ Finset.Ico (q * H) ((q + 1) * H), f i := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ico_consecutive _ (Nat.zero_le (Q * H))
        (Nat.mul_le_mul_right H (Nat.le_succ Q))]

private theorem abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    |v t| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ t)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- The starts of a superblock that are not admissible number at most `L`. -/
private theorem card_nonadmissible_le (q H L : ℕ) :
    ((Finset.Ico (q * H) ((q + 1) * H)).filter
      (fun i => ¬ i + L ≤ (q + 1) * H)).card ≤ L := by
  calc _ ≤ (Finset.Ico ((q + 1) * H - L) ((q + 1) * H)).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter, Finset.mem_Ico] at hi
        rw [Finset.mem_Ico]
        omega
    _ ≤ L := by rw [Nat.card_Ico]; omega

/-- The finite global estimate: the pair count of a word of length `m + 1`
below `N` is within `Q (m H / L + 3 L) + 2 R √Q + 2 H` of the averaged
conditional expected count, where `Q = N / H`. -/
private theorem joiningLift_global_count_bound
    {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (ν : BlockFamily (A × C)) (β : ℕ → C) (L H r : ℕ) (hL : 0 < L) (hH : 0 < H)
    (choice : ℕ → JoiningLiftOutcome A L H) (filler : A)
    (hchoice : ∀ Q : ℕ,
      ‖∑ q ∈ Finset.range Q,
        (joiningLiftCountVector β L H r q (choice q) -
          weightedMean (fun ω => joiningLiftOutcomeWeight ν β L H q ω)
            (fun ω => joiningLiftCountVector β L H r q ω))‖ ≤
        2 * ((Fintype.card (JoiningLiftWordIndex A C r) : ℝ) * (H : ℝ) * (L : ℝ)) *
          Real.sqrt (Q : ℝ))
    (m : ℕ) (hm : m < r) (w : Fin (m + 1) → A × C)
    (hJC : ∀ q : ℕ,
      (∑ j : Fin H,
          if joiningLiftBlockValid H L (choice q).1 j then
            (pairWordInternalCount L ((choice q).2 j)
              (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
          else 0) ≤
        ((((Finset.Ico (q * H) ((q + 1) * H)).filter (fun i =>
            wordAt (fun n => (joiningLiftSequence L H hL choice filler n, β n)) i (m + 1) =
              w)).card : ℕ) : ℝ) ∧
      ((((Finset.Ico (q * H) ((q + 1) * H)).filter (fun i =>
            wordAt (fun n => (joiningLiftSequence L H hL choice filler n, β n)) i (m + 1) =
              w)).card : ℕ) : ℝ) ≤
        (∑ j : Fin H,
          if joiningLiftBlockValid H L (choice q).1 j then
            (pairWordInternalCount L ((choice q).2 j)
              (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
          else 0) + (m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ))
    (N : ℕ) :
    |(wordCount (fun n => (joiningLiftSequence L H hL choice filler n, β n))
        (List.ofFn w) N : ℝ) -
      (L : ℝ)⁻¹ * ∑ i ∈ Finset.range N, expectedPairWordCount ν L (wordAt β i L) w| ≤
      ((N / H : ℕ) : ℝ) * ((m : ℝ) * (H : ℝ) / (L : ℝ) + 3 * (L : ℝ)) +
        2 * ((Fintype.card (JoiningLiftWordIndex A C r) : ℝ) * (H : ℝ) * (L : ℝ)) *
          Real.sqrt ((N / H : ℕ) : ℝ) + 2 * (H : ℝ) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N / H := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨x, hx⟩ : ∃ x : ℕ → A × C,
      x = fun n => (joiningLiftSequence L H hL choice filler n, β n) := ⟨_, rfl⟩
  rw [← hx]
  rw [← hx] at hJC
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun i => expectedPairWordCount ν L (wordAt β i L) w :=
    ⟨_, rfl⟩
  have he' : ∀ i, expectedPairWordCount ν L (wordAt β i L) w = e i := fun i => by rw [he]
  simp only [he']
  have hQH : Q * H ≤ N := by rw [hQ]; exact Nat.div_mul_le_self N H
  have hNQ : N < Q * H + H := by
    rw [hQ]
    have h1 := Nat.mod_add_div N H
    have h2 := Nat.mod_lt N hH
    have h3 : H * (N / H) = N / H * H := Nat.mul_comm _ _
    omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have he0 : ∀ i, 0 ≤ e i := fun i => by rw [he]; exact expectedPairWordCount_nonneg _ _ _ _
  have heL : ∀ i, e i ≤ L := fun i => by
    rw [he]; exact expectedPairWordCount_le_of_pos _ _ _ (Nat.succ_pos m) _
  -- the count split
  have hcount : (wordCount x (List.ofFn w) N : ℝ) =
      (∑ q ∈ Finset.range Q, ((((Finset.Ico (q * H) ((q + 1) * H)).filter
          (fun i => wordAt x i (m + 1) = w)).card : ℕ) : ℝ)) +
      ((((Finset.Ico (Q * H) N).filter (fun i => wordAt x i (m + 1) = w)).card : ℕ) : ℝ) := by
    rw [wordCount_ofFn_eq_card, Finset.range_eq_Ico,
      card_filter_Ico_split'' (Nat.zero_le (Q * H)) hQH, card_filter_superblocks]
    push_cast
    ring
  have htail0 : (0 : ℝ) ≤ ((((Finset.Ico (Q * H) N).filter
      (fun i => wordAt x i (m + 1) = w)).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have htail1 : ((((Finset.Ico (Q * H) N).filter
      (fun i => wordAt x i (m + 1) = w)).card : ℕ) : ℝ) ≤ (H : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Ico (Q * H) N) (fun i => wordAt x i (m + 1) = w)
    rw [Nat.card_Ico] at h1
    have : (((Finset.Ico (Q * H) N).filter (fun i => wordAt x i (m + 1) = w)).card) ≤ H := by
      omega
    exact_mod_cast this
  -- controlled sums
  obtain ⟨ctl, hctl⟩ : ∃ ctl : ℕ → ℝ, ctl = fun q => ∑ j : Fin H,
      if joiningLiftBlockValid H L (choice q).1 j then
        (pairWordInternalCount L ((choice q).2 j)
          (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
      else 0 := ⟨_, rfl⟩
  have hctl' : ∀ q, (∑ j : Fin H,
      if joiningLiftBlockValid H L (choice q).1 j then
        (pairWordInternalCount L ((choice q).2 j)
          (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
      else 0) = ctl q := fun q => by rw [hctl]
  simp only [hctl'] at hJC
  have hsum_lo : (∑ q ∈ Finset.range Q, ctl q) ≤
      ∑ q ∈ Finset.range Q, ((((Finset.Ico (q * H) ((q + 1) * H)).filter
          (fun i => wordAt x i (m + 1) = w)).card : ℕ) : ℝ) :=
    Finset.sum_le_sum (fun q _ => (hJC q).1)
  have hsum_hi : (∑ q ∈ Finset.range Q, ((((Finset.Ico (q * H) ((q + 1) * H)).filter
          (fun i => wordAt x i (m + 1) = w)).card : ℕ) : ℝ)) ≤
      (∑ q ∈ Finset.range Q, ctl q) +
        (Q : ℝ) * ((m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ)) := by
    calc _ ≤ ∑ q ∈ Finset.range Q,
          (ctl q + ((m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ))) :=
        Finset.sum_le_sum (fun q _ => by have := (hJC q).2; linarith)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
  -- balancing, coordinatewise
  have hctlv : ∀ q, ctl q = joiningLiftCountVector β L H r q (choice q)
      (joiningLiftWordIndexFin r ⟨m, hm⟩ w) := fun q => by
    rw [joiningLiftCountVector_wordIndex, hctl]
  have hmean : ∀ q, (weightedMean (fun ω => joiningLiftOutcomeWeight ν β L H q ω)
      (fun ω => joiningLiftCountVector β L H r q ω)) (joiningLiftWordIndexFin r ⟨m, hm⟩ w) =
      (L : ℝ)⁻¹ * ∑ i ∈ joiningLiftAdmissibleStarts q H L, e i := fun q => by
    have h := joiningLiftExpectedCount_eq_admissible_sum ν β L H r q hL ⟨m, hm⟩ w
    unfold joiningLiftExpectedCount at h
    unfold weightedMean
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [h, he]
  have hbal : |(∑ q ∈ Finset.range Q, ctl q) -
      ∑ q ∈ Finset.range Q, (L : ℝ)⁻¹ * ∑ i ∈ joiningLiftAdmissibleStarts q H L, e i| ≤
      2 * ((Fintype.card (JoiningLiftWordIndex A C r) : ℝ) * (H : ℝ) * (L : ℝ)) *
        Real.sqrt (Q : ℝ) := by
    refine le_trans (le_of_eq ?_) ((abs_coord_le_norm _
      (joiningLiftWordIndexFin r ⟨m, hm⟩ w)).trans (hchoice Q))
    rw [← Finset.sum_sub_distrib]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_sub, Finset.sum_apply, Pi.sub_apply]
    congr 1
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [hctlv q, hmean q]
  -- admissible starts against all starts
  have hadm : ∀ q, (∑ i ∈ joiningLiftAdmissibleStarts q H L, e i) ≤
      ∑ i ∈ Finset.Ico (q * H) ((q + 1) * H), e i ∧
      ∑ i ∈ Finset.Ico (q * H) ((q + 1) * H), e i ≤
        (∑ i ∈ joiningLiftAdmissibleStarts q H L, e i) + (L : ℝ) * (L : ℝ) := by
    intro q
    unfold joiningLiftAdmissibleStarts
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (q * H) ((q + 1) * H))
      (fun i => i + L ≤ (q + 1) * H) e]
    have h0 : 0 ≤ ∑ i ∈ (Finset.Ico (q * H) ((q + 1) * H)).filter
        (fun i => ¬ i + L ≤ (q + 1) * H), e i := Finset.sum_nonneg (fun i _ => he0 i)
    have h1 : ∑ i ∈ (Finset.Ico (q * H) ((q + 1) * H)).filter
        (fun i => ¬ i + L ≤ (q + 1) * H), e i ≤ (L : ℝ) * (L : ℝ) := by
      calc _ ≤ ∑ _i ∈ (Finset.Ico (q * H) ((q + 1) * H)).filter
            (fun i => ¬ i + L ≤ (q + 1) * H), (L : ℝ) :=
          Finset.sum_le_sum (fun i _ => heL i)
        _ = (((Finset.Ico (q * H) ((q + 1) * H)).filter
            (fun i => ¬ i + L ≤ (q + 1) * H)).card : ℝ) * (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (L : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hLpos.le
          exact_mod_cast card_nonadmissible_le q H L
    constructor <;> linarith
  have hall : ∑ i ∈ Finset.range N, e i =
      (∑ q ∈ Finset.range Q, ∑ i ∈ Finset.Ico (q * H) ((q + 1) * H), e i) +
        ∑ i ∈ Finset.Ico (Q * H) N, e i := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (Q * H)) hQH,
      sum_superblocks]
  have htailE0 : 0 ≤ ∑ i ∈ Finset.Ico (Q * H) N, e i := Finset.sum_nonneg (fun i _ => he0 i)
  have htailE1 : ∑ i ∈ Finset.Ico (Q * H) N, e i ≤ (H : ℝ) * (L : ℝ) := by
    calc _ ≤ ∑ _i ∈ Finset.Ico (Q * H) N, (L : ℝ) := Finset.sum_le_sum (fun i _ => heL i)
      _ = ((N - Q * H : ℕ) : ℝ) * (L : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      _ ≤ (H : ℝ) * (L : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hLpos.le
        exact_mod_cast (by omega : N - Q * H ≤ H)
  have hsumadm_lo : (∑ q ∈ Finset.range Q, ∑ i ∈ joiningLiftAdmissibleStarts q H L, e i) ≤
      ∑ q ∈ Finset.range Q, ∑ i ∈ Finset.Ico (q * H) ((q + 1) * H), e i :=
    Finset.sum_le_sum (fun q _ => (hadm q).1)
  have hsumadm_hi : (∑ q ∈ Finset.range Q, ∑ i ∈ Finset.Ico (q * H) ((q + 1) * H), e i) ≤
      (∑ q ∈ Finset.range Q, ∑ i ∈ joiningLiftAdmissibleStarts q H L, e i) +
        (Q : ℝ) * ((L : ℝ) * (L : ℝ)) := by
    calc _ ≤ ∑ q ∈ Finset.range Q,
          ((∑ i ∈ joiningLiftAdmissibleStarts q H L, e i) + (L : ℝ) * (L : ℝ)) :=
        Finset.sum_le_sum (fun q _ => (hadm q).2)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
  rw [← Finset.mul_sum] at hbal
  -- scale by 1 / L
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ q ∈ Finset.range Q,
      ∑ i ∈ joiningLiftAdmissibleStarts q H L, e i := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G =
      ∑ q ∈ Finset.range Q, ∑ i ∈ Finset.Ico (q * H) ((q + 1) * H), e i := ⟨_, rfl⟩
  rw [← hD] at hbal hsumadm_lo hsumadm_hi
  rw [← hG] at hsumadm_lo hsumadm_hi hall
  have hinvL : (L : ℝ)⁻¹ * ((L : ℝ) * (L : ℝ)) = (L : ℝ) := by
    field_simp
  have hinvHL : (L : ℝ)⁻¹ * ((H : ℝ) * (L : ℝ)) = (H : ℝ) := by
    field_simp
  have hLinv0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hLpos.le
  have k1 : (L : ℝ)⁻¹ * D ≤ (L : ℝ)⁻¹ * G := mul_le_mul_of_nonneg_left hsumadm_lo hLinv0
  have k2 : (L : ℝ)⁻¹ * G ≤ (L : ℝ)⁻¹ * D + (Q : ℝ) * (L : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsumadm_hi hLinv0
    rw [mul_add, show (L : ℝ)⁻¹ * ((Q : ℝ) * ((L : ℝ) * (L : ℝ))) =
      (Q : ℝ) * ((L : ℝ)⁻¹ * ((L : ℝ) * (L : ℝ))) by ring, hinvL] at this
    exact this
  have k3 : 0 ≤ (L : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (Q * H) N, e i := mul_nonneg hLinv0 htailE0
  have k4 : (L : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (Q * H) N, e i ≤ (H : ℝ) := by
    have := mul_le_mul_of_nonneg_left htailE1 hLinv0
    rwa [hinvHL] at this
  rw [hcount, hall, mul_add]
  have hsq : 0 ≤ 2 * ((Fintype.card (JoiningLiftWordIndex A C r) : ℝ) * (H : ℝ) * (L : ℝ)) *
      Real.sqrt (Q : ℝ) := by positivity
  rw [abs_le] at hbal ⊢
  have hQm : (Q : ℝ) * ((m : ℝ) * (H : ℝ) / (L : ℝ) + 3 * (L : ℝ)) =
      (Q : ℝ) * ((m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ)) + (Q : ℝ) * (L : ℝ) := by ring
  constructor <;> linarith

/-- A block family on `A × C` forces `A` to be inhabited. -/
private theorem nonempty_fst_of_blockFamily {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) : Nonempty A := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hn := ν.normalized 1
  have : IsEmpty (Fin 1 → A × C) := by
    refine ⟨fun f => ?_⟩
    exact h.false (f 0).1
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hn
  norm_num at hn

/-- The length-zero empirical law is one at every positive cutoff, as is the
length-zero block mass. -/
private theorem empiricalLaw_zero_sub {D : Type*} [Fintype D] [DecidableEq D]
    (x : ℕ → D) (ν : BlockFamily D) (N : ℕ) (hN : 0 < N) (w : Fin 0 → D) :
    empiricalLaw x N 0 w - ν.law 0 w = 0 := by
  have hlaw : ν.law 0 w = 1 := by
    have := ν.normalized 0
    rwa [Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → D) w] at this
  have hcount : wordCount x (List.ofFn w) N = N := by
    unfold wordCount
    rw [List.countP_eq_length.2 (fun i _ => ?_), List.length_range]
    simp [prefixList]
  unfold empiricalLaw
  rw [hcount, hlaw, div_self (by exact_mod_cast hN.ne'), sub_self]

/-- The fixed-accuracy joining lift from the per-superblock pair-count
estimate (Kamae 1973, Theorem 2, §4.1, p. 129). -/
private theorem exists_fixed_accuracy_joining_lift_of_superblock
    {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (hJCall : ∀ (β : ℕ → C) (L H : ℕ) (hL : 0 < L)
      (choice : ℕ → JoiningLiftOutcome A L H) (filler : A)
      (q m : ℕ) (w : Fin (m + 1) → A × C),
      (∑ j : Fin H,
          if joiningLiftBlockValid H L (choice q).1 j then
            (pairWordInternalCount L ((choice q).2 j)
              (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
          else 0) ≤
        ((((Finset.Ico (q * H) ((q + 1) * H)).filter (fun i =>
            wordAt (fun n => (joiningLiftSequence L H hL choice filler n, β n)) i (m + 1) =
              w)).card : ℕ) : ℝ) ∧
      ((((Finset.Ico (q * H) ((q + 1) * H)).filter (fun i =>
            wordAt (fun n => (joiningLiftSequence L H hL choice filler n, β n)) i (m + 1) =
              w)).card : ℕ) : ℝ) ≤
        (∑ j : Fin H,
          if joiningLiftBlockValid H L (choice q).1 j then
            (pairWordInternalCount L ((choice q).2 j)
              (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
          else 0) + (m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ))
    (ν : BlockFamily (A × C)) (β : ℕ → C) (S : Set ℕ)
    (hβ : IsLimitProfile β S (secondMarginal ν))
    (r : ℕ) (ε : ℝ) (_hr : 0 < r) (hε : 0 < ε) :
    Nonempty (FixedAccuracyJoiningLift ν β S r ε) := by
  obtain ⟨M1, hM1⟩ := exists_nat_gt (8 * (r : ℝ) / ε)
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = M1 + r + 1 := ⟨_, rfl⟩
  have hL : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hrL : (r : ℝ) / (L : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ hε] at hM1
    have : (M1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : M1 ≤ L)
    have := mul_le_mul_of_nonneg_left this hε.le
    linarith
  obtain ⟨H0, hH0⟩ := exists_nat_gt (32 * (L : ℝ) / ε)
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = H0 + 1 := ⟨_, rfl⟩
  have hH : 0 < H := by omega
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hLH : 3 * (L : ℝ) / (H : ℝ) ≤ 3 * ε / 32 := by
    rw [div_le_iff₀ hHpos]
    rw [div_lt_iff₀ hε] at hH0
    have : (H0 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : H0 ≤ H)
    have := mul_le_mul_of_nonneg_left this hε.le
    nlinarith
  obtain ⟨choice, hchoice⟩ := joiningLiftBalancedChoice ν β L H r hL
  obtain ⟨filler⟩ := nonempty_fst_of_blockFamily ν
  refine ⟨⟨joiningLiftSequence L H hL choice filler, ?_⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R =
      (Fintype.card (JoiningLiftWordIndex A C r) : ℝ) * (H : ℝ) * (L : ℝ) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, N1 = ⌈(16 * R / ε) ^ 2⌉₊ + ⌈16 * (H : ℝ) / ε⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hev : ∀ᶠ N : ℕ in atTop ⊓ 𝓟 S, N1 ≤ N :=
    (eventually_ge_atTop N1).filter_mono inf_le_left
  have hword : ∀ k ∈ Finset.range (r + 1), ∀ᶠ N : ℕ in atTop ⊓ 𝓟 S,
      ∀ w : Fin k → A × C,
        |empiricalLaw (fun i => (joiningLiftSequence L H hL choice filler i, β i)) N k w -
          ν.law k w| < ε := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    cases k with
    | zero =>
      filter_upwards [hev] with N hN w
      rw [empiricalLaw_zero_sub _ ν N (by omega) w, abs_zero]
      exact hε
    | succ m =>
      have hm : m < r := by omega
      have hmL : m + 1 ≤ L := by omega
      refine Filter.eventually_all.2 (fun w => ?_)
      have hA := expectedPairWordCount_average_tendsto ν β S hβ L hmL w
      have hA' := (Metric.tendsto_nhds.1 hA) ((L : ℝ) * ε / 8) (by positivity)
      filter_upwards [hA', hev] with N hAN hN
      rw [Real.dist_eq] at hAN
      have hNpos : 0 < N := by omega
      have hn : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hglob := joiningLift_global_count_bound ν β L H r hL hH choice filler hchoice
        m hm w (hJCall β L H hL choice filler · m w) N
      rw [← hR] at hglob
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (wordCount
          (fun n => (joiningLiftSequence L H hL choice filler n, β n)) (List.ofFn w) N : ℝ) :=
        ⟨_, rfl⟩
      obtain ⟨E, hE⟩ : ∃ E : ℝ, E =
          ∑ i ∈ Finset.range N, expectedPairWordCount ν L (wordAt β i L) w := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N / H := ⟨_, rfl⟩
      rw [← hX, ← hE, ← hQ] at hglob
      rw [← hE] at hAN
      have hQH : (Q : ℝ) * (H : ℝ) ≤ (N : ℝ) := by
        rw [hQ]; exact_mod_cast Nat.div_mul_le_self N H
      have hQN : (Q : ℝ) ≤ (N : ℝ) := by
        rw [hQ]; exact_mod_cast Nat.div_le_self N H
      -- the fixed error terms
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hmLr : (m : ℝ) / (L : ℝ) < ε / 8 := lt_of_le_of_lt
        (div_le_div_of_nonneg_right (by exact_mod_cast hm.le) hLpos.le) hrL
      have hB1 : (Q : ℝ) * ((m : ℝ) * (H : ℝ) / (L : ℝ) + 3 * (L : ℝ)) ≤
          (N : ℝ) * ((m : ℝ) / (L : ℝ) + 3 * (L : ℝ) / (H : ℝ)) := by
        have heq : (Q : ℝ) * ((m : ℝ) * (H : ℝ) / (L : ℝ) + 3 * (L : ℝ)) =
            ((Q : ℝ) * (H : ℝ)) * ((m : ℝ) / (L : ℝ) + 3 * (L : ℝ) / (H : ℝ)) := by
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_right hQH (by positivity)
      -- the vanishing terms
      have hNR : (16 * R / ε) ^ 2 ≤ (N : ℝ) := by
        have h1 : (16 * R / ε) ^ 2 ≤ (⌈(16 * R / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2' : ⌈(16 * R / ε) ^ 2⌉₊ ≤ N := by omega
        have h2 : (⌈(16 * R / ε) ^ 2⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2'
        linarith
      have hNH : 16 * (H : ℝ) / ε ≤ (N : ℝ) := by
        have h1 : 16 * (H : ℝ) / ε ≤ (⌈16 * (H : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2' : ⌈16 * (H : ℝ) / ε⌉₊ ≤ N := by omega
        have h2 : (⌈16 * (H : ℝ) / ε⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2'
        linarith
      have hsqrtN : 16 * R / ε ≤ Real.sqrt (N : ℝ) :=
        Real.le_sqrt_of_sq_le hNR
      have hsq0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hNsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hB2 : 2 * R * Real.sqrt (Q : ℝ) ≤ (N : ℝ) * (ε / 8) := by
        have h1 : 2 * R * Real.sqrt (Q : ℝ) ≤ 2 * R * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQN) (by positivity)
        have h2 : 2 * R ≤ ε / 8 * Real.sqrt (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsqrtN (by positivity : (0 : ℝ) ≤ ε / 8)
          have heq : ε / 8 * (16 * R / ε) = 2 * R := by field_simp; ring
          linarith
        have h3 : 2 * R * Real.sqrt (N : ℝ) ≤ (ε / 8 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hsq0
        have h4 : (ε / 8 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = (N : ℝ) * (ε / 8) := by
          rw [mul_assoc, hNsq]; ring
        linarith
      have hB3 : 2 * (H : ℝ) ≤ (N : ℝ) * (ε / 8) := by
        rw [div_le_iff₀ hε] at hNH
        linarith
      -- the average term
      have hcast : (((L + 1 - (m + 1) : ℕ) : ℝ)) = (L : ℝ) - (m : ℝ) := by
        rw [show L + 1 - (m + 1) = L - m by omega, Nat.cast_sub (by omega)]
      rw [hcast] at hAN
      have hlaw0 := ν.nonneg (m + 1) w
      have hlaw1 : ν.law (m + 1) w ≤ 1 := by
        rw [← ν.normalized (m + 1)]
        exact Finset.single_le_sum (fun v _ => ν.nonneg (m + 1) v) (Finset.mem_univ w)
      have hT2 : |(L : ℝ)⁻¹ * E - (N : ℝ) * (((L : ℝ) - (m : ℝ)) * ν.law (m + 1) w) /
          (L : ℝ)| ≤ (N : ℝ) * (ε / 8) := by
        have heq : (L : ℝ)⁻¹ * E - (N : ℝ) * (((L : ℝ) - (m : ℝ)) * ν.law (m + 1) w) /
            (L : ℝ) = ((N : ℝ) / (L : ℝ)) *
              (E / (N : ℝ) - ((L : ℝ) - (m : ℝ)) * ν.law (m + 1) w) := by
          field_simp
        rw [heq, abs_mul, abs_of_pos (by positivity)]
        calc (N : ℝ) / (L : ℝ) * |E / (N : ℝ) - ((L : ℝ) - (m : ℝ)) * ν.law (m + 1) w| ≤
            (N : ℝ) / (L : ℝ) * ((L : ℝ) * ε / 8) :=
              mul_le_mul_of_nonneg_left hAN.le (by positivity)
          _ = (N : ℝ) * (ε / 8) := by field_simp
      have hT3 : |(N : ℝ) * (((L : ℝ) - (m : ℝ)) * ν.law (m + 1) w) / (L : ℝ) -
          (N : ℝ) * ν.law (m + 1) w| ≤ (N : ℝ) * ((m : ℝ) / (L : ℝ)) := by
        have heq : (N : ℝ) * (((L : ℝ) - (m : ℝ)) * ν.law (m + 1) w) / (L : ℝ) -
            (N : ℝ) * ν.law (m + 1) w =
              -((N : ℝ) * ((m : ℝ) / (L : ℝ)) * ν.law (m + 1) w) := by
          field_simp
          ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        calc (N : ℝ) * ((m : ℝ) / (L : ℝ)) * ν.law (m + 1) w ≤
            (N : ℝ) * ((m : ℝ) / (L : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hlaw1 (by positivity)
          _ = _ := mul_one _
      have hfin1 : (N : ℝ) * ((m : ℝ) / (L : ℝ)) < (N : ℝ) * (ε / 8) :=
        mul_lt_mul_of_pos_left hmLr hn
      have hfin2 : (N : ℝ) * (3 * (L : ℝ) / (H : ℝ)) ≤ (N : ℝ) * (3 * ε / 32) :=
        mul_le_mul_of_nonneg_left hLH hn.le
      have hgoal : |X - (N : ℝ) * ν.law (m + 1) w| < (N : ℝ) * ε := by
        have r1 : (N : ℝ) * ((m : ℝ) / (L : ℝ) + 3 * (L : ℝ) / (H : ℝ)) =
            (N : ℝ) * ((m : ℝ) / (L : ℝ)) + (N : ℝ) * (3 * (L : ℝ) / (H : ℝ)) := by ring
        have r2 : (N : ℝ) * (ε / 8) = (N : ℝ) * ε / 8 := by ring
        have r3 : (N : ℝ) * (3 * ε / 32) = 3 * ((N : ℝ) * ε) / 32 := by ring
        rw [abs_le] at hglob hT2 hT3
        rw [abs_lt]
        constructor <;> linarith
      have hemp : empiricalLaw (fun i => (joiningLiftSequence L H hL choice filler i, β i))
          N (m + 1) w - ν.law (m + 1) w = (X - (N : ℝ) * ν.law (m + 1) w) / (N : ℝ) := by
        rw [sub_div, mul_div_cancel_left₀ _ hn.ne', hX]
        rfl
      rw [hemp, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
      linarith
  have hall := (Filter.eventually_all_finset (Finset.range (r + 1))).2 hword
  filter_upwards [hall] with N hN k hk w
  exact hN k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) w

/-- The fixed-accuracy joining lift (Kamae 1973, Theorem 2, §4.1, p. 129):
for every `r > 0` and `ε > 0` there is a first coordinate whose pair-block
frequencies of length at most `r` with `β` are eventually `ε`-close to `ν`
along `S`. -/
theorem exists_fixed_accuracy_joining_lift
    {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (ν : BlockFamily (A × C)) (β : ℕ → C) (S : Set ℕ)
    (hβ : IsLimitProfile β S (secondMarginal ν))
    (r : ℕ) (ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    Nonempty (FixedAccuracyJoiningLift ν β S r ε) :=
  exists_fixed_accuracy_joining_lift_of_superblock
    (fun β L H hL choice filler q m w =>
      joiningLift_superblock_pair_count β L H hL choice filler q m w)
    ν β S hβ r ε hr hε

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.exists_fixed_accuracy_joining_lift
