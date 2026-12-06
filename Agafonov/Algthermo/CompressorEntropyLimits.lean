module
public import Agafonov.Algthermo.CompressorEntropyBounds
public import Agafonov.Algthermo.AlignedEntropyDimension
@[expose] public section

/-! Bounded output increments, aligned subsequence rates, and lower
and strong finite-state dimension inequalities. -/

namespace Agafonov.Algthermo.Storage

open scoped Topology

open Filter
open scoped BigOperators Classical

noncomputable section

def compressorOutputRate (C : Compressor) (x : Tape) (n : ℕ) : ℝ :=
  ((C.output (prefixList x n)).length : ℝ) / n

theorem compressor_rate_bounds (C : Compressor) (x : Tape) (n : ℕ) :
    0 ≤ compressorOutputRate C x n ∧
      compressorOutputRate C x n ≤ (C.emissionBound : ℝ) := by
  have hlen : ((C.output (prefixList x n)).length : ℝ) ≤
      (n : ℝ) * (C.emissionBound : ℝ) := by
    have h := C.output_length_le_bound (prefixList x n)
    have hn : (prefixList x n).length = n := by simp [prefixList]
    rw [hn] at h
    exact_mod_cast h
  have hE : (0 : ℝ) ≤ C.emissionBound := Nat.cast_nonneg _
  unfold compressorOutputRate
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases hn : n = 0
  · simp [hn, hE]
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact (div_le_iff₀ hnR).mpr (hlen.trans_eq (mul_comm _ _))

theorem compressor_prefix_output_growth (C : Compressor) (x : Tape)
    (a b : ℕ) (hab : a ≤ b) :
    (C.output (prefixList x a)).length ≤ (C.output (prefixList x b)).length ∧
      (C.output (prefixList x b)).length ≤
        (C.output (prefixList x a)).length+(b-a)*C.emissionBound := by
  have he : a+(b-a) = b := Nat.add_sub_of_le hab
  have hw : prefixList x b =
      prefixList x a ++ prefixList (fun j => x (a+j)) (b-a) := by
    calc
      prefixList x b = prefixList x (a+(b-a)) := congrArg (prefixList x) he.symm
      _ = _ := prefix_add x a (b-a)
  have H := C.output_length_growth (prefixList x a)
    (prefixList (fun j => x (a+j)) (b-a))
  have hl : (prefixList (fun j => x (a+j)) (b-a)).length = b-a := by
    simp [prefixList]
  rw [hl, ← hw] at H
  exact H

theorem compressor_rate_aligned_error (C : Compressor) (x : Tape)
    (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    |compressorOutputRate C x n -
      compressorOutputRate C x ((n/k)*k)| ≤
        2 * (C.emissionBound : ℝ) * k / n := by
  let m := (n/k)*k
  let A : ℝ := (C.output (prefixList x n)).length
  let B : ℝ := (C.output (prefixList x m)).length
  let E : ℝ := C.emissionBound
  have hk0 : 0 < k := by omega
  have hmn : m ≤ n := Nat.div_mul_le_self n k
  have hq : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk0).mpr (by simpa using hn)
  have hm0 : 0 < m := Nat.mul_pos (show 0 < n/k by omega) hk0
  have hn0 : 0 < n := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hmod : n % k + m = n := by
    change n % k + (n/k)*k = n
    rw [Nat.mul_comm (n/k) k]
    exact Nat.mod_add_div n k
  have hrem : n-m < k := by
    have H := Nat.mod_lt n hk0
    omega
  have hd : ((n-m : ℕ) : ℝ) = (n : ℝ)-(m : ℝ) := Nat.cast_sub hmn
  have hdelta : (n : ℝ)-(m : ℝ) ≤ (k : ℝ) := by
    rw [← hd]
    exact_mod_cast hrem.le
  have hdelta0 : 0 ≤ (n : ℝ)-(m : ℝ) := by
    rw [← hd]
    exact Nat.cast_nonneg _
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hg := compressor_prefix_output_growth C x m n hmn
  have hAB : B ≤ A := by
    change ((C.output (prefixList x m)).length : ℝ) ≤
      ((C.output (prefixList x n)).length : ℝ)
    exact_mod_cast hg.1
  have hinc : A ≤ B + ((n-m : ℕ) : ℝ)*E := by
    change ((C.output (prefixList x n)).length : ℝ) ≤
      ((C.output (prefixList x m)).length : ℝ) +
        ((n-m : ℕ) : ℝ)*(C.emissionBound : ℝ)
    exact_mod_cast hg.2
  have hinc' : A-B ≤ E*(k : ℝ) := by
    have H := mul_le_mul_of_nonneg_right hdelta hE
    rw [hd] at hinc
    nlinarith only [hinc,H]
  have hBrate : B/(m : ℝ) ≤ E := (compressor_rate_bounds C x m).2
  have ht : 0 ≤ B/(m : ℝ)*((n : ℝ)-(m : ℝ)) :=
    mul_nonneg (div_nonneg hB hmR.le) hdelta0
  have ht' : B/(m : ℝ)*((n : ℝ)-(m : ℝ)) ≤ E*(k : ℝ) :=
    mul_le_mul hBrate hdelta hdelta0 hE
  have hfrac : A/(n : ℝ)-B/(m : ℝ) =
      ((A-B)-B/(m : ℝ)*((n : ℝ)-(m : ℝ)))/(n : ℝ) := by
    field_simp [hnR.ne', hmR.ne']
    ring
  change |A/(n : ℝ)-B/(m : ℝ)| ≤ 2*E*(k : ℝ)/(n : ℝ)
  rw [hfrac,abs_div,abs_of_pos hnR]
  apply div_le_div_of_nonneg_right _ hnR.le
  apply abs_le.mpr
  constructor <;> nlinarith only [hAB,hinc',ht,ht',mul_nonneg hE (Nat.cast_nonneg k)]

private theorem compressor_limits_bdd (f : ℕ → ℝ) (a b : ℝ)
    (h : ∀ n, a ≤ f n ∧ f n ≤ b) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f ∧
      (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) f := by
  constructor
  · apply Filter.isBoundedUnder_of
    exact ⟨a,fun n => (h n).1⟩
  · apply Filter.isBoundedUnder_of
    exact ⟨b,fun n => (h n).2⟩

private theorem compressor_limits_aligned_eventually (k : ℕ) (hk : 1 ≤ k)
    (P : ℕ → Prop) (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ n in atTop, P ((n+1)*k) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨A,?_⟩
  intro n hn
  have H : n+1 ≤ (n+1)*k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n+1) hk
  exact hA _ (hn.trans ((Nat.le_succ n).trans H))

private theorem compressor_limits_floor_eventually (k : ℕ) (hk : 1 ≤ k)
    (P : ℕ → Prop) (h : ∀ᶠ j in atTop, P ((j+1)*k)) :
    ∀ᶠ n in atTop, P ((n/k)*k) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop ((A+1)*k)] with n hn
  have hq : A+1 ≤ n/k :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hn
  have he : n/k-1+1 = n/k := Nat.sub_add_cancel (by omega)
  have H := hA (n/k-1) (by omega)
  rw [he] at H
  exact H

private theorem compressor_limits_error_eventually (C : Compressor)
    (x : Tape) (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |compressorOutputRate C x n -
      compressorOutputRate C x ((n/k)*k)| < ε := by
  have ht : Tendsto (fun n : ℕ => 2*(C.emissionBound : ℝ)*k/n)
      atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [eventually_ge_atTop k, ht.eventually (gt_mem_nhds hε)] with n hn hsmall
  exact (compressor_rate_aligned_error C x k n hk hn).trans_lt hsmall

theorem compressor_rate_liminf_aligned (C : Compressor) (x : Tape)
    (k : ℕ) (hk : 1 ≤ k) :
    liminf (fun n : ℕ => compressorOutputRate C x ((n+1)*k)) atTop =
      liminf (compressorOutputRate C x) atTop := by
  let f := compressorOutputRate C x
  let g (n : ℕ) := f ((n+1)*k)
  have hf := compressor_limits_bdd f 0 (C.emissionBound : ℝ)
    (fun n => compressor_rate_bounds C x n)
  have hg := compressor_limits_bdd g 0 (C.emissionBound : ℝ)
    (fun n => compressor_rate_bounds C x ((n+1)*k))
  change liminf g atTop = liminf f atTop
  apply le_antisymm
  · apply (le_liminf_iff hf.2.isCobounded_flip hf.1).mpr
    intro b hb
    let a := (b + liminf g atTop)/2
    have hba : b < a := by dsimp [a]; linarith
    have ha : a < liminf g atTop := by dsimp [a]; linarith
    have he : ∀ᶠ n : ℕ in atTop, a < f ((n/k)*k) :=
      compressor_limits_floor_eventually k hk (fun n => a < f n)
        (eventually_lt_of_lt_liminf ha hg.1)
    have herr := compressor_limits_error_eventually C x k hk (sub_pos.mpr hba)
    filter_upwards [he,herr] with n hn hclose
    change |f n-f ((n/k)*k)| < a-b at hclose
    have H := (abs_lt.mp hclose).1
    linarith
  · apply (le_liminf_iff hg.2.isCobounded_flip hg.1).mpr
    intro b hb
    exact compressor_limits_aligned_eventually k hk (fun n => b < f n)
      (eventually_lt_of_lt_liminf hb hf.1)

theorem compressor_rate_limsup_aligned (C : Compressor) (x : Tape)
    (k : ℕ) (hk : 1 ≤ k) :
    limsup (fun n : ℕ => compressorOutputRate C x ((n+1)*k)) atTop =
      limsup (compressorOutputRate C x) atTop := by
  let f := compressorOutputRate C x
  let g (n : ℕ) := f ((n+1)*k)
  have hf := compressor_limits_bdd f 0 (C.emissionBound : ℝ)
    (fun n => compressor_rate_bounds C x n)
  have hg := compressor_limits_bdd g 0 (C.emissionBound : ℝ)
    (fun n => compressor_rate_bounds C x ((n+1)*k))
  change limsup g atTop = limsup f atTop
  apply le_antisymm
  · apply (limsup_le_iff hg.1.isCobounded_flip hg.2).mpr
    intro b hb
    exact compressor_limits_aligned_eventually k hk (fun n => f n < b)
      (eventually_lt_of_limsup_lt hb hf.2)
  · apply (limsup_le_iff hf.1.isCobounded_flip hf.2).mpr
    intro b hb
    let a := (b + limsup g atTop)/2
    have hab : a < b := by dsimp [a]; linarith
    have ha : limsup g atTop < a := by dsimp [a]; linarith
    have he : ∀ᶠ n : ℕ in atTop, f ((n/k)*k) < a :=
      compressor_limits_floor_eventually k hk (fun n => f n < a)
        (eventually_lt_of_limsup_lt ha hg.2)
    have herr := compressor_limits_error_eventually C x k hk (sub_pos.mpr hab)
    filter_upwards [he,herr] with n hn hclose
    change |f n-f ((n/k)*k)| < b-a at hclose
    have H := (abs_lt.mp hclose).2
    linarith

private theorem compressor_limits_affine_liminf (f g : ℕ → ℝ) (a b : ℝ)
    (ha : 0 < a)
    (hf₁ : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f)
    (hf₂ : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) f)
    (_hg₁ : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) g)
    (hg₂ : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) g)
    (h : ∀ n, f n ≤ a*g n+b) :
    liminf f atTop ≤ a*liminf g atTop+b := by
  apply (liminf_le_iff hf₂.isCobounded_flip hf₁).mpr
  intro z hz
  have ht : liminf g atTop < (z-b)/a := by
    apply (lt_div_iff₀ ha).mpr
    linarith [mul_comm a (liminf g atTop)]
  apply (frequently_lt_of_liminf_lt hg₂.isCobounded_flip ht).mono
  intro n hn
  have H := (lt_div_iff₀ ha).mp hn
  exact (h n).trans_lt (by linarith [mul_comm a (g n)])

private theorem compressor_limits_affine_limsup (f g : ℕ → ℝ) (a b : ℝ)
    (ha : 0 < a)
    (hf₁ : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f)
    (hf₂ : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) f)
    (_hg₁ : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) g)
    (hg₂ : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) g)
    (h : ∀ n, f n ≤ a*g n+b) :
    limsup f atTop ≤ a*limsup g atTop+b := by
  apply (limsup_le_iff hf₁.isCobounded_flip hf₂).mpr
  intro z hz
  have ht : limsup g atTop < (z-b)/a := by
    apply (lt_div_iff₀ ha).mpr
    linarith [mul_comm a (limsup g atTop)]
  apply (eventually_lt_of_limsup_lt ht hg₂).mono
  intro n hn
  have H := (lt_div_iff₀ ha).mp hn
  exact (h n).trans_lt (by linarith [mul_comm a (g n)])

private theorem compressor_limits_entropy_point (C : Compressor) (x : Tape)
    (k : ℕ) (hk : 2 ≤ k) (c : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n →
      alignedEntropy (prefixList x (n*k)) k n ≤
        (2 : ℝ)/n * (C.output (prefixList x (n*k))).length +
          c * logBits k) (n : ℕ) :
    (empiricalBlockLaw x k n).entropyBits ≤
      2*(k : ℝ)*compressorOutputRate C x ((n+1)*k)+c*logBits k := by
  have H := h (n+1) (Nat.succ_pos n)
  rw [alignedEntropy_prefix] at H
  have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have he : (2 : ℝ)/((n+1 : ℕ) : ℝ) *
      ((C.output (prefixList x ((n+1)*k))).length : ℝ) =
        2*(k : ℝ)*compressorOutputRate C x ((n+1)*k) := by
    unfold compressorOutputRate
    rw [Nat.cast_mul]
    field_simp [hn.ne', hkR.ne']
  rw [he] at H
  exact H

theorem compressor_aligned_entropy_lower (C : Compressor) (x : Tape)
    (k : ℕ) (hk : 2 ≤ k) (c : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n →
      alignedEntropy (prefixList x (n*k)) k n ≤
        (2 : ℝ)/n * (C.output (prefixList x (n*k))).length +
          c * logBits k) :
    lowerBlockEntropy x k ≤
      2 * liminf (compressorOutputRate C x) atTop + c * logBits k / k := by
  let f (n : ℕ) := (empiricalBlockLaw x k n).entropyBits
  let g (n : ℕ) := compressorOutputRate C x ((n+1)*k)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hK : 0 < 2*(k : ℝ) := by positivity
  have hpoint : ∀ n, f n ≤ 2*(k : ℝ)*g n+c*logBits k :=
    compressor_limits_entropy_point C x k hk c h
  have hg := compressor_limits_bdd g 0 (C.emissionBound : ℝ)
    (fun n => compressor_rate_bounds C x ((n+1)*k))
  have hf := compressor_limits_bdd f 0
    (2*(k : ℝ)*(C.emissionBound : ℝ)+c*logBits k) (fun n =>
      ⟨(empiricalBlockLaw x k n).entropyBits_nonneg,
        (hpoint n).trans (add_le_add
          (mul_le_mul_of_nonneg_left
            (compressor_rate_bounds C x ((n+1)*k)).2 hK.le) (le_refl (c*logBits k)))⟩)
  have H := compressor_limits_affine_liminf f g (2*(k : ℝ)) (c*logBits k)
    hK hf.1 hf.2 hg.1 hg.2 hpoint
  change liminf f atTop / (k : ℝ) ≤ _
  calc
    _ ≤ (2*(k : ℝ)*liminf g atTop+c*logBits k)/(k : ℝ) :=
      div_le_div_of_nonneg_right H hkR.le
    _ = _ := by
      change (2*(k : ℝ)*liminf (fun n : ℕ =>
        compressorOutputRate C x ((n+1)*k)) atTop+c*logBits k)/(k : ℝ) = _
      rw [compressor_rate_liminf_aligned C x k (by omega)]
      field_simp [hkR.ne']

theorem compressor_aligned_entropy_upper (C : Compressor) (x : Tape)
    (k : ℕ) (hk : 2 ≤ k) (c : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n →
      alignedEntropy (prefixList x (n*k)) k n ≤
        (2 : ℝ)/n * (C.output (prefixList x (n*k))).length +
          c * logBits k) :
    upperBlockEntropy x k ≤
      2 * limsup (compressorOutputRate C x) atTop + c * logBits k / k := by
  let f (n : ℕ) := (empiricalBlockLaw x k n).entropyBits
  let g (n : ℕ) := compressorOutputRate C x ((n+1)*k)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hK : 0 < 2*(k : ℝ) := by positivity
  have hpoint : ∀ n, f n ≤ 2*(k : ℝ)*g n+c*logBits k :=
    compressor_limits_entropy_point C x k hk c h
  have hg := compressor_limits_bdd g 0 (C.emissionBound : ℝ)
    (fun n => compressor_rate_bounds C x ((n+1)*k))
  have hf := compressor_limits_bdd f 0
    (2*(k : ℝ)*(C.emissionBound : ℝ)+c*logBits k) (fun n =>
      ⟨(empiricalBlockLaw x k n).entropyBits_nonneg,
        (hpoint n).trans (add_le_add
          (mul_le_mul_of_nonneg_left
            (compressor_rate_bounds C x ((n+1)*k)).2 hK.le) (le_refl (c*logBits k)))⟩)
  have H := compressor_limits_affine_limsup f g (2*(k : ℝ)) (c*logBits k)
    hK hf.1 hf.2 hg.1 hg.2 hpoint
  change limsup f atTop / (k : ℝ) ≤ _
  calc
    _ ≤ (2*(k : ℝ)*limsup g atTop+c*logBits k)/(k : ℝ) :=
      div_le_div_of_nonneg_right H hkR.le
    _ = _ := by
      change (2*(k : ℝ)*limsup (fun n : ℕ =>
        compressorOutputRate C x ((n+1)*k)) atTop+c*logBits k)/(k : ℝ) = _
      rw [compressor_rate_limsup_aligned C x k (by omega)]
      field_simp [hkR.ne']

theorem compressor_logarithmic_rate_zero :
    Tendsto (fun k : ℕ => logBits (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hnat : Tendsto (fun k : ℕ => Real.log (k : ℝ)/(k : ℝ)) atTop (𝓝 0) :=
    hreal.comp tendsto_natCast_atTop_atTop
  have hdiv := hnat.div_const (Real.log 2)
  have hfun : (fun k : ℕ => logBits (k : ℝ)/(k : ℝ)) =
      (fun k : ℕ => (Real.log (k : ℝ)/(k : ℝ))/Real.log 2) := by
    funext k
    unfold logBits
    exact div_right_comm _ _ _
  rw [hfun]
  simpa only [zero_div] using hdiv

theorem compressor_remove_rate_overhead (a b c : ℝ)
    (h : ∀ k : ℕ, 2 ≤ k → a ≤ b + c * logBits k / k) : a ≤ b := by
  have hlim : Tendsto (fun k : ℕ => b+c*logBits k/k) atTop (𝓝 b) := by
    have H := (tendsto_const_nhds (x := b)).add
      (compressor_logarithmic_rate_zero.const_mul c)
    simpa only [mul_zero,add_zero,mul_div_assoc] using H
  have he : (fun _ : ℕ => a) ≤ᶠ[atTop] (fun k : ℕ => b+c*logBits k/k) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact h k hk
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim he

theorem compressor_entropy_dimension (C : Compressor) (hC : C.Lossless)
    (x : Tape) :
    fsDim false x ≤ 2 * liminf (compressorOutputRate C x) atTop ∧
      fsDim true x ≤ 2 * limsup (compressorOutputRate C x) atTop := by
  obtain ⟨c,_,hc⟩ := compressor_entropy_finite C hC
  have hf (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
      alignedEntropy (prefixList x (n*k)) k n ≤
        (2 : ℝ)/n*(C.output (prefixList x (n*k))).length+c*logBits k :=
    hc k n (prefixList x (n*k)) hk hn (by simp [prefixList])
  constructor
  · apply compressor_remove_rate_overhead (fsDim false x)
      (2*liminf (compressorOutputRate C x) atTop) c
    intro k hk
    exact (alignedEntropyDimension x k (by omega)).1.trans
      (compressor_aligned_entropy_lower C x k hk c (hf k hk))
  · apply compressor_remove_rate_overhead (fsDim true x)
      (2*limsup (compressorOutputRate C x) atTop) c
    intro k hk
    exact (alignedEntropyDimension x k (by omega)).2.trans
      (compressor_aligned_entropy_upper C x k hk c (hf k hk))

theorem compressorEntropy_holds : compressorEntropyStatement := by
  intro C hC
  exact ⟨compressor_entropy_finite C hC,fun x => compressor_entropy_dimension C hC x⟩

end
end Agafonov.Algthermo.Storage
