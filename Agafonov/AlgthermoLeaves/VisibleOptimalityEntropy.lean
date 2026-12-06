module
public import Agafonov.AlgthermoLeaves.VisibleOptimalityDecodedEntropy
@[expose] public section

/-!
# Aligned entropy of the visible witness

For Theorem 7.9 of *Pushdown dimension is at least half of finite-state dimension*,
normality of the mirror source and the decoded block-entropy bound give
the one-third lower bound on finite-state dimension.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Topology

/-- Normality of the lexicographic source gives maximal fixed-width entropy. -/
private theorem visible_entropyBits_le_logCard {b : ℕ}
    (P : LetterDistribution b) (hb : 0 < b) :
    P.entropyBits ≤ logBits (b : ℝ) := by
  let U : LetterDistribution b := LetterDistribution.uniform b hb
  have hUpos (a : Fin b) : 0 < U.prob a := by
    change 0 < (b : ℝ)⁻¹
    positivity
  have hcross := logScore_le_empirical P.prob U.prob
    P.nonneg U.nonneg P.sum_eq_one U.sum_eq_one.le
    (fun a _ => hUpos a)
  have hleft :
      (∑ a : Fin b, P.prob a * Real.log (U.prob a)) =
        -Real.log (b : ℝ) := by
    change (∑ a : Fin b, P.prob a * Real.log ((b : ℝ)⁻¹)) = _
    rw [← Finset.sum_mul, P.sum_eq_one, one_mul, Real.log_inv]
  have hcross' :
      -Real.log (b : ℝ) ≤ ∑ a : Fin b, P.prob a * Real.log (P.prob a) := by
    rw [← hleft]
    exact hcross
  have hnum :
      -(∑ a : Fin b, P.prob a * Real.log (P.prob a)) ≤ Real.log (b : ℝ) := by
    linarith
  change
    -(∑ a : Fin b, P.prob a * Real.log (P.prob a)) / Real.log 2 ≤
      Real.log (b : ℝ) / Real.log 2
  exact div_le_div_of_nonneg_right hnum (Real.log_pos (by norm_num)).le

private theorem visible_empirical_entropy_le (x : Tape) (k n : ℕ) :
    (empiricalBlockLaw x k n).entropyBits ≤ (k : ℝ) := by
  have hb : 0 < Fintype.card (Fin k → Bit) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have h := visible_entropyBits_le_logCard (empiricalBlockLaw x k n) hb
  have hcard : Fintype.card (Fin k → Bit) = 2 ^ k := by
    simp [Fintype.card_fin, Bit]
  have hlog : logBits (Fintype.card (Fin k → Bit) : ℝ) = (k : ℝ) := by
    rw [hcard, Nat.cast_pow]
    unfold logBits
    rw [Real.log_pow]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
      (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]; ring_nf
  exact h.trans_eq hlog

private theorem visible_liminf_tail_lower {f g : ℕ → ℝ} {c : ℝ}
    (hfg : ∀ n, f (n + 1) = g n)
    (hlim : c ≤ liminf f atTop)
    (hfBound : atTop.IsBoundedUnder (· ≥ ·) f)
    (hgBound : atTop.IsBoundedUnder (· ≤ ·) g) :
    c ≤ liminf g atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a : ℝ := c - ε
  have ha : a < liminf f atTop := by
    dsimp [a]
    linarith
  have hEvent : ∀ᶠ n : ℕ in atTop, a < f (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually
      (eventually_lt_of_lt_liminf ha hfBound)
  have hevent : ∀ᶠ n : ℕ in atTop, a ≤ g n := by
    filter_upwards [hEvent] with n hn
    rw [hfg n] at hn
    exact hn.le
  have hle := le_liminf_of_le hgBound.isCobounded_flip hevent
  dsimp [a] at hle
  linarith

/-- The normal lexicographic tape has maximal limiting aligned entropy. -/
theorem lexTape_alignedEntropy_tendsto (l : ℕ) (hl : 0 < l) :
    Tendsto
      (fun N : ℕ =>
        alignedEntropy (prefixList lexTape (N * l)) l N)
      atTop (𝓝 (l : ℝ)) := by
  let f : ℕ → ℝ := fun N =>
    alignedEntropy (prefixList lexTape (N * l)) l N
  let g : ℕ → ℝ := fun n =>
    (empiricalBlockLaw lexTape l n).entropyBits
  have hnormal : IsNormal lexTape := lexTape_isNormal
  have hfs : fsDim false lexTape = 1 := by
    change finiteStateDimension fairLaw lexTape = 1
    exact (finiteStateDimension_binary_eq_one_iff_normal lexTape).2 hnormal
  have hdim : fsDim false lexTape ≤ Agafonov.lowerBlockEntropy lexTape l :=
    (alignedEntropyDimension lexTape l (by omega)).1
  rw [hfs] at hdim
  have hliminf : (l : ℝ) ≤ liminf g atTop := by
    have hdim' : (1 : ℝ) ≤ (liminf g atTop) / (l : ℝ) := by
      simpa [Agafonov.lowerBlockEntropy, g] using hdim
    simpa only [one_mul] using
      (le_div_iff₀ (Nat.cast_pos.mpr hl)).mp hdim'
  have hgLower : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n =>
        (empiricalBlockLaw lexTape l n).entropyBits_nonneg)
  have hgUpper : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n =>
        visible_empirical_entropy_le lexTape l n)
  have hlimsup : limsup g atTop ≤ (l : ℝ) :=
    limsup_le_of_le hgLower.isCobounded_flip
      (Eventually.of_forall fun n =>
        visible_empirical_entropy_le lexTape l n)
  have htendsto : Tendsto g atTop (𝓝 (l : ℝ)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact eventually_lt_of_lt_liminf
        (lt_of_lt_of_le ha hliminf) hgLower
    · intro b hb
      exact eventually_lt_of_limsup_lt
        (lt_of_le_of_lt hlimsup hb) hgUpper
  have hfg (n : ℕ) : f (n + 1) = g n := by
    dsimp [f, g]
    simpa using alignedEntropy_prefix lexTape l n
  have hshift : Tendsto (fun n : ℕ => f (n + 1)) atTop (𝓝 (l : ℝ)) := by
    simpa only [hfg] using htendsto
  change Tendsto f atTop (𝓝 (l : ℝ))
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

private theorem normalTape_alignedEntropy_tendsto
    (x : Tape) (hx : IsNormal x) (l : ℕ) (hl : 0 < l) :
    Tendsto
      (fun N : ℕ => alignedEntropy (prefixList x (N * l)) l N)
      atTop (𝓝 (l : ℝ)) := by
  let f : ℕ → ℝ := fun N =>
    alignedEntropy (prefixList x (N * l)) l N
  let g : ℕ → ℝ := fun n =>
    (empiricalBlockLaw x l n).entropyBits
  have hfs : fsDim false x = 1 := normal_fsDim_one x hx
  have hdim : fsDim false x ≤ Agafonov.lowerBlockEntropy x l :=
    (alignedEntropyDimension x l (by omega)).1
  rw [hfs] at hdim
  have hliminf : (l : ℝ) ≤ liminf g atTop := by
    have hdim' : (1 : ℝ) ≤ (liminf g atTop) / (l : ℝ) := by
      simpa [Agafonov.lowerBlockEntropy, g] using hdim
    simpa only [one_mul] using
      (le_div_iff₀ (Nat.cast_pos.mpr hl)).mp hdim'
  have hgLower : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n =>
        (empiricalBlockLaw x l n).entropyBits_nonneg)
  have hgUpper : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n =>
        visible_empirical_entropy_le x l n)
  have hlimsup : limsup g atTop ≤ (l : ℝ) :=
    limsup_le_of_le hgLower.isCobounded_flip
      (Eventually.of_forall fun n =>
        visible_empirical_entropy_le x l n)
  have htendsto : Tendsto g atTop (𝓝 (l : ℝ)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact eventually_lt_of_lt_liminf
        (lt_of_lt_of_le ha hliminf) hgLower
    · intro b hb
      exact eventually_lt_of_limsup_lt
        (lt_of_le_of_lt hlimsup hb) hgUpper
  have hfg (n : ℕ) : f (n + 1) = g n := by
    dsimp [f, g]
    simpa using alignedEntropy_prefix x l n
  have hshift : Tendsto (fun n : ℕ => f (n + 1)) atTop (𝓝 (l : ℝ)) := by
    simpa only [hfg] using htendsto
  change Tendsto f atTop (𝓝 (l : ℝ))
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

private theorem mirrorTape_empirical_entropy_tendsto
    (l : ℕ) (hl : 0 < l) :
    Tendsto (fun n : ℕ =>
      (empiricalBlockLaw mirrorTape l n).entropyBits)
      atTop (𝓝 (l : ℝ)) := by
  have h := normalTape_alignedEntropy_tendsto mirrorTape mirrorTape_isNormal l hl
  have hshift :
      Tendsto
        (fun n : ℕ =>
          alignedEntropy (prefixList mirrorTape ((n + 1) * l)) l (n + 1))
        atTop (𝓝 (l : ℝ)) := by
    simpa only [Function.comp_def] using
      h.comp (tendsto_add_atTop_nat 1)
  have heq :
      (fun n : ℕ =>
        alignedEntropy (prefixList mirrorTape ((n + 1) * l)) l (n + 1)) =
      (fun n : ℕ => (empiricalBlockLaw mirrorTape l n).entropyBits) := by
    funext n
    exact alignedEntropy_prefix mirrorTape l n
  simpa only [heq] using hshift

/-- The entropy of aligned visible blocks is at least the source-bit entropy. -/
theorem visibleWitness_alignedEntropy_lower (l : ℕ) (hl : 0 < l) :
    (l : ℝ) ≤
      Filter.liminf
        (fun N : ℕ =>
          alignedEntropy
            (prefixList visibleWitnessTape (N * (3 * l))) (3 * l) N)
        atTop := by
  let f : ℕ → ℝ := fun N =>
    alignedEntropy
      (prefixList visibleWitnessTape (N * (3 * l))) (3 * l) N
  let g : ℕ → ℝ := fun n =>
    (empiricalBlockLaw visibleWitnessTape (3 * l) n).entropyBits
  let source : ℕ → ℝ :=
    fun n => (empiricalBlockLaw mirrorTape l n).entropyBits
  have hsource : Tendsto source atTop (𝓝 (l : ℝ)) :=
    mirrorTape_empirical_entropy_tendsto l hl
  have hcmp : ∀ n, source n ≤ g n :=
    visibleEmpirical_entropy_ge_mirror l
  have hfBound : atTop.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (a := (3 * l : ℝ))
      (Eventually.of_forall fun N => by
        dsimp [f, alignedEntropy]
        simpa [Nat.cast_mul] using
          (visible_empirical_entropy_le
            (fun i => (prefixList visibleWitnessTape (N * (3 * l)))[i]?.getD 0)
            (3 * l) (N - 1)))
  have hfg (n : ℕ) : f (n + 1) = g n := by
    dsimp [f, g]
    simpa using alignedEntropy_prefix visibleWitnessTape (3 * l) n
  apply le_of_forall_pos_le_add
  intro ε hε
  have hsourceEvent : ∀ᶠ n : ℕ in atTop, (l : ℝ) - ε < source n :=
    hsource.eventually
      (Ioi_mem_nhds (show (l : ℝ) - ε < (l : ℝ) by linarith))
  have hgevent : ∀ᶠ n : ℕ in atTop, (l : ℝ) - ε ≤ g n :=
    hsourceEvent.mono fun n hn => (hn.trans_le (hcmp n)).le
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hgevent
  have hfevent : ∀ᶠ N : ℕ in atTop, (l : ℝ) - ε ≤ f N := by
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    have hNm1 : N0 ≤ N - 1 := by omega
    have hEq : f N = g (N - 1) := by
      have hh := hfg (N - 1)
      have hsucc : (N - 1) + 1 = N := by omega
      simpa [hsucc] using hh
    rw [hEq]
    exact hN0 (N - 1) hNm1
  have hlim := le_liminf_of_le hfBound.isCoboundedUnder_ge hfevent
  change (l : ℝ) ≤ liminf f atTop + ε
  linarith

/-- Normalize the three-bit block entropy to obtain the one-third rate. -/
theorem visibleWitness_lowerBlockEntropy_multiple (l : ℕ) (hl : 0 < l) :
    (1 / 3 : ℝ) ≤
      Agafonov.lowerBlockEntropy visibleWitnessTape (3 * l) := by
  let k : ℕ := 3 * l
  let f : ℕ → ℝ := fun N =>
    alignedEntropy (prefixList visibleWitnessTape (N * k)) k N
  let g : ℕ → ℝ := fun n =>
    (empiricalBlockLaw visibleWitnessTape k n).entropyBits
  have hfg (n : ℕ) : f (n + 1) = g n := by
    dsimp [f, g, k]
    simpa using alignedEntropy_prefix visibleWitnessTape (3 * l) n
  have hfLower : atTop.IsBoundedUnder (· ≥ ·) f :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n => by
        dsimp [f, k, alignedEntropy]
        exact (empiricalBlockLaw _ _ _).entropyBits_nonneg)
  have hgUpper : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => by
        dsimp [g, k]
        exact visible_empirical_entropy_le visibleWitnessTape (3 * l) n)
  have hlim := visibleWitness_alignedEntropy_lower l hl
  have hlow := visible_liminf_tail_lower hfg hlim hfLower hgUpper
  have hden : (0 : ℝ) < ((3 * l : ℕ) : ℝ) := by positivity
  have hmul : (1 / 3 : ℝ) * ((3 * l : ℕ) : ℝ) = (l : ℝ) := by
    push_cast
    ring
  have htarget :
      (1 / 3 : ℝ) ≤ (liminf g atTop) / ((3 * l : ℕ) : ℝ) := by
    apply (le_div_iff₀ hden).2
    rw [hmul]
    exact hlow
  simpa [Agafonov.lowerBlockEntropy, g, k] using htarget

/-- The threefold block estimate implies the lower bound at every block width. -/
theorem visibleWitness_lowerEntropy :
    (1 / 3 : ℝ) ≤ Agafonov.lowerEntropy visibleWitnessTape := by
  let S : ℕ → Bool := fun n =>
    Agafonov.FSD.BHV.bitEquiv.symm (visibleWitnessTape n)
  have hencode : (fun n : ℕ => Agafonov.FSD.encodeBit (S n)) = visibleWitnessTape := by
    funext n
    exact Agafonov.FSD.BHV.bitEquiv.apply_symm_apply (visibleWitnessTape n)
  change (1 / 3 : ℝ) ≤
    ⨅ k : ℕ, Agafonov.lowerBlockEntropy visibleWitnessTape (k + 1)
  refine le_ciInf
    (f := fun k : ℕ => Agafonov.lowerBlockEntropy visibleWitnessTape (k + 1)) ?_
  intro k
  have hmul0 :=
    (Agafonov.FSD.BHV.blockEntropyMultiples_holds S 3 (k + 1)
      (by norm_num) (by omega)).1
  change Agafonov.lowerBlockEntropy
      (fun n : ℕ => Agafonov.FSD.encodeBit (S n)) (3 * (k + 1)) ≤
    Agafonov.lowerBlockEntropy
      (fun n : ℕ => Agafonov.FSD.encodeBit (S n)) (k + 1) at hmul0
  rw [hencode] at hmul0
  exact (visibleWitness_lowerBlockEntropy_multiple (k + 1) (by omega)).trans hmul0

/-
The storage finite-state dimension is connected to the BHV aligned
entropy expression by the existing declarations
Agafonov.FSD.uniformDimension_holds,
Agafonov.FSD.BHV.logLossDimension_holds, and
Agafonov.FSD.BHV.dimensionBlockEntropy_holds. The block-multiple step is
Agafonov.FSD.BHV.blockEntropyMultiples_holds; no new FSD
characterization is needed.
-/
/-- The entropy lower bound transfers to the storage finite-state dimension. -/
theorem visibleWitness_fsDim_lower :
    (1 / 3 : ℝ) ≤ fsDim false visibleWitnessTape := by
  let S : ℕ → Bool := fun n =>
    Agafonov.FSD.BHV.bitEquiv.symm (visibleWitnessTape n)
  have hencode : (fun n : ℕ => Agafonov.FSD.encodeBit (S n)) = visibleWitnessTape := by
    funext n
    exact Agafonov.FSD.BHV.bitEquiv.apply_symm_apply (visibleWitnessTape n)
  have huni := Agafonov.FSD.uniformDimension_holds S
  change Agafonov.FSD.paperDim {S} =
    finiteStateDimension fairLaw (fun n : ℕ => Agafonov.FSD.encodeBit (S n)) at huni
  rw [hencode] at huni
  have hlog := Agafonov.FSD.BHV.logLossDimension_holds ({S} : Set (ℕ → Bool))
  have hblock := Agafonov.FSD.BHV.dimensionBlockEntropy_holds S
  change Agafonov.FSD.BHV.dimension ({S} : Set (ℕ → Bool)) =
    Agafonov.lowerEntropy (fun n : ℕ => Agafonov.FSD.encodeBit (S n)) at hblock
  rw [hencode] at hblock
  have heq : fsDim false visibleWitnessTape =
      Agafonov.lowerEntropy visibleWitnessTape := by
    change finiteStateDimension fairLaw visibleWitnessTape = _
    calc
      _ = Agafonov.FSD.paperDim {S} := huni.symm
      _ = Agafonov.FSD.BHV.dimension ({S} : Set (ℕ → Bool)) := hlog.symm
      _ = Agafonov.lowerEntropy visibleWitnessTape := hblock
  rw [heq]
  exact visibleWitness_lowerEntropy

end Agafonov.Algthermo.Storage
