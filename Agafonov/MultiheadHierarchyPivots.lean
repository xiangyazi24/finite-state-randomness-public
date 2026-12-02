import Agafonov.MultiheadPrimeArithmetic
import Agafonov.MultiheadSequenceMap
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Theorem 5.1 and Lemma 5.5 of *Multi-Head Finite-State Dimension*
(Huang, Li, Lutz, Lutz, arXiv:2509.22912v2): finite eligible counts
and separated positive pivot indices from p-adic decompositions. -/
namespace Agafonov.MultiheadHierarchyPivots
open scoped BigOperators
open MultiheadRepairedMachine
def eligibleBlock (p d b n : ℕ) : Finset ℕ :=
  (Finset.Icc b n).filter (fun m => ¬ p ^ (d + 1) ∣ m)
def ineligibleBlock (p d b n : ℕ) : Finset ℕ :=
  (Finset.Icc b n).filter (fun m => p ^ (d + 1) ∣ m)
private theorem ineligible_eq_sdiff (q b n : ℕ) (hb : 1 ≤ b) :
    (Finset.Icc b n).filter (fun m => q ∣ m) =
      MultiheadPrimeArithmetic.multiplesUpTo q n \
        MultiheadPrimeArithmetic.multiplesUpTo q (b - 1) := by
  ext m
  simp only [MultiheadPrimeArithmetic.multiplesUpTo,
    Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hdiv⟩
    refine ⟨⟨⟨by omega, hhi⟩, hdiv⟩, ?_⟩
    intro hm
    omega
  · rintro ⟨⟨⟨hlo, hhi⟩, hdiv⟩, hnot⟩
    have hbnd : b ≤ m := by
      by_contra hn
      exact hnot ⟨⟨hlo, by omega⟩, hdiv⟩
    exact ⟨⟨hbnd, hhi⟩, hdiv⟩
/-- Signed item 1.3: M+B=L, exact B, and B ≤ L/q+1 over ℝ. -/
theorem cardEligibleBlock (p d b n : ℕ)
    (hp : 2 ≤ p) (hb : 1 ≤ b) (hbn : b ≤ n) :
    (eligibleBlock p d b n).card +
        (ineligibleBlock p d b n).card = n + 1 - b ∧
      (ineligibleBlock p d b n).card =
        n / p ^ (d + 1) - (b - 1) / p ^ (d + 1) ∧
      ((ineligibleBlock p d b n).card : ℝ) ≤
        ((n + 1 - b : ℕ) : ℝ) / ((p ^ (d + 1) : ℕ) : ℝ) + 1 := by
  classical
  let q := p ^ (d + 1)
  have hq : 0 < q := pow_pos (by omega) _
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsubset :
      MultiheadPrimeArithmetic.multiplesUpTo q (b - 1) ⊆
        MultiheadPrimeArithmetic.multiplesUpTo q n := by
    intro m hm
    simp only [MultiheadPrimeArithmetic.multiplesUpTo,
      Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
  have hcount :
      (ineligibleBlock p d b n).card = n / q - (b - 1) / q := by
    change ((Finset.Icc b n).filter (fun m => q ∣ m)).card = _
    rw [ineligible_eq_sdiff q b n hb,
      Finset.card_sdiff_of_subset hsubset,
      MultiheadPrimeArithmetic.multiplesUpTo_card q n hq,
      MultiheadPrimeArithmetic.multiplesUpTo_card q (b - 1) hq]
  have hpart :
      (eligibleBlock p d b n).card +
        (ineligibleBlock p d b n).card = n + 1 - b := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc b n) (p := fun m : ℕ => q ∣ m)
    change ((Finset.Icc b n).filter (fun m => ¬ q ∣ m)).card +
        ((Finset.Icc b n).filter (fun m => q ∣ m)).card = _
    rw [add_comm, h, Nat.card_Icc]
  have hdivord : (b - 1) / q ≤ n / q :=
    Nat.div_le_div_right (by omega)
  have hloNat := MultiheadPrimeArithmetic.primeDivision_lower q n
  have hloReal : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hqr).2
    exact_mod_cast hloNat
  have hhiNat := MultiheadPrimeArithmetic.primeDivision_upper q (b - 1) hq
  have hhiReal :
      ((b - 1 : ℕ) : ℝ) / (q : ℝ) <
        (((b - 1) / q : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hqr).2
    exact_mod_cast hhiNat
  have hlenReal :
      ((n + 1 - b : ℕ) : ℝ) = (n : ℝ) - ((b - 1 : ℕ) : ℝ) := by
    have hsum : (n + 1 - b) + (b - 1) = n := by omega
    have hcast : ((n + 1 - b : ℕ) : ℝ) +
        ((b - 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsum
    linarith
  have hbound :
      ((ineligibleBlock p d b n).card : ℝ) ≤
        ((n + 1 - b : ℕ) : ℝ) / (q : ℝ) + 1 := by
    calc
      ((ineligibleBlock p d b n).card : ℝ) =
          ((n / q : ℕ) : ℝ) - (((b - 1) / q : ℕ) : ℝ) := by
        rw [hcount, Nat.cast_sub hdivord]
      _ ≤ (n : ℝ) / (q : ℝ) -
          ((b - 1 : ℕ) : ℝ) / (q : ℝ) + 1 := by linarith
      _ = ((n + 1 - b : ℕ) : ℝ) / (q : ℝ) + 1 := by
        rw [hlenReal, sub_div]
  exact ⟨hpart, hcount, hbound⟩
/-- The p-prime eligibility test is exactly the valuation cutoff. -/
theorem memEligibleBlock_iff_factorization (p d b n m : ℕ)
    (hp : Nat.Prime p) (hb : 1 ≤ b) :
    m ∈ eligibleBlock p d b n ↔
      m ∈ Finset.Icc b n ∧ m.factorization p ≤ d := by
  simp only [eligibleBlock, Finset.mem_filter]
  constructor
  · rintro ⟨hm, hnot⟩
    have hmpos : 0 < m := by
      have hbm := (Finset.mem_Icc.mp hm).1
      omega
    have hbound := Nat.Prime.pow_dvd_iff_le_factorization (k := d + 1)
      hp (Nat.ne_of_gt hmpos)
    refine ⟨hm, ?_⟩
    by_contra h
    exact hnot (hbound.2 (by omega))
  · rintro ⟨hm, hval⟩
    have hmpos : 0 < m := by
      have hbm := (Finset.mem_Icc.mp hm).1
      omega
    refine ⟨hm, ?_⟩
    intro hdvd
    have hv := (Nat.Prime.pow_dvd_iff_le_factorization
      hp (Nat.ne_of_gt hmpos)).1 hdvd
    omega
private theorem canonicalCofactor (p m : ℕ) (hp : Nat.Prime p)
    (hm : 0 < m) :
    ∃ s e : ℕ, 0 < s ∧ ¬ p ∣ s ∧
      m = s * p ^ e ∧ e = m.factorization p := by
  let e := m.factorization p
  have hdiv : p ^ e ∣ m :=
    (Nat.Prime.pow_dvd_iff_le_factorization
      hp (Nat.ne_of_gt hm)).2 le_rfl
  have hpow : 0 < p ^ e := pow_pos hp.pos _
  let s := m / p ^ e
  have hprod : s * p ^ e = m := Nat.div_mul_cancel hdiv
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd hm hdiv) hpow
  have hnot : ¬ p ∣ s := by
    rintro ⟨v, hv⟩
    have hmore : p ^ (e + 1) ∣ m := by
      refine ⟨v, ?_⟩
      calc
        m = s * p ^ e := hprod.symm
        _ = (p * v) * p ^ e := by rw [hv]
        _ = p ^ (e + 1) * v := by rw [pow_succ]; ring
    have hval := (Nat.Prime.pow_dvd_iff_le_factorization
      hp (Nat.ne_of_gt hm)).1 hmore
    change e + 1 ≤ e at hval
    omega
  exact ⟨s, e, hs, hnot, hprod.symm, rfl⟩
private theorem exponentOfRepresentation (p s e : ℕ)
    (hp : Nat.Prime p) (hs : 0 < s) (hnot : ¬ p ∣ s) :
    (s * p ^ e).factorization p = e := by
  have h := congrArg (fun f : ℕ →₀ ℕ => f p)
    (Nat.factorization_mul (a := s) (b := p ^ e)
      (Nat.ne_of_gt hs) (Nat.ne_of_gt (pow_pos hp.pos e)))
  change (s * p ^ e).factorization p =
    s.factorization p + (p ^ e).factorization p at h
  rw [Nat.factorization_eq_zero_of_not_dvd hnot,
    Nat.factorization_pow_self hp] at h
  simpa using h
def pivotValue {h : ℕ} (A : Schedule h) (j : Fin h) (m : ℕ) : ℕ :=
  (m / A.period ^ m.factorization A.period) *
    A.rate j ^ m.factorization A.period
private theorem pivotValue_of_rep {h : ℕ} (A : Schedule h)
    (hp : Nat.Prime A.period) (j : Fin h) (m s e : ℕ)
    (hs : 0 < s) (hnot : ¬ A.period ∣ s)
    (hm : m = s * A.period ^ e) :
    pivotValue A j m = s * A.rate j ^ e := by
  unfold pivotValue
  rw [hm, exponentOfRepresentation A.period s e hp hs hnot]
  have hquot : (s * A.period ^ e) / A.period ^ e = s := by
    rw [Nat.mul_comm s (A.period ^ e)]
    exact Nat.mul_div_cancel_left s (pow_pos A.period_pos e)
  rw [hquot]
def pivotBand {h : ℕ} (A : Schedule h) (j : Fin h)
    (gamma : ℚ) (n e : ℕ) : Set ℚ :=
  Set.Ioc
    (((A.rate j : ℚ) / (A.period : ℚ)) ^ e * gamma * (n : ℚ))
    (((A.rate j : ℚ) / (A.period : ℚ)) ^ e * (n : ℚ))
/-- Distinct exponent bands J_e and J_f do not meet. -/
theorem pivotBands_disjoint {h : ℕ} (A : Schedule h) (j : Fin h)
    (gamma : ℚ)
    (hgamma : (A.rate j : ℚ) / (A.period : ℚ) < gamma)
    (n : ℕ) (hn : 0 < n) {e f : ℕ} (hef : e < f)
    (x : ℚ) :
    x ∈ pivotBand A j gamma n e →
      x ∉ pivotBand A j gamma n f := by
  let r : ℚ := (A.rate j : ℚ) / (A.period : ℚ)
  have hperiod : (0 : ℚ) < (A.period : ℚ) := by exact_mod_cast A.period_pos
  have hrate : (0 : ℚ) < (A.rate j : ℚ) := by exact_mod_cast A.rate_pos j
  have hrpos : 0 < r := div_pos hrate hperiod
  have hrle : r ≤ 1 :=
    (div_le_one hperiod).2 (by exact_mod_cast (A.rate_lt j).le)
  have hpow : r ^ f ≤ r ^ (e + 1) :=
    pow_le_pow_of_le_one hrpos.le hrle (Nat.succ_le_of_lt hef)
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hsep : r ^ f * (n : ℚ) < r ^ e * gamma * (n : ℚ) := by
    calc
      r ^ f * (n : ℚ) ≤ r ^ (e + 1) * (n : ℚ) :=
        mul_le_mul_of_nonneg_right hpow hnq.le
      _ = (r ^ e * r) * (n : ℚ) := by rw [pow_succ]
      _ < (r ^ e * gamma) * (n : ℚ) :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hgamma (pow_pos hrpos _)) hnq
  intro he hf
  change r ^ e * gamma * (n : ℚ) < x ∧
    x ≤ r ^ e * (n : ℚ) at he
  change r ^ f * gamma * (n : ℚ) < x ∧
    x ≤ r ^ f * (n : ℚ) at hf
  exact (not_lt_of_ge hf.2) (lt_trans hsep he.1)
private theorem eligiblePivotFacts {h : ℕ}
    (A : Schedule h) (hp : Nat.Prime A.period)
    (j : Fin h) (d b n : ℕ) (hb : 1 ≤ b)
    (gamma : ℚ) (hfloor : gamma * (n : ℚ) < (b : ℚ))
    (m : ℕ) (hm : m ∈ eligibleBlock A.period d b n) :
    m.factorization A.period ≤ d ∧
      ((pivotValue A j m : ℕ) : ℚ) ∈
        pivotBand A j gamma n (m.factorization A.period) ∧
      0 < pivotValue A j m ∧
      ¬ A.period ∣ pivotValue A j m := by
  have hinterval := (Finset.mem_filter.mp hm).1
  obtain ⟨hbm, hmn⟩ := Finset.mem_Icc.mp hinterval
  have hmpos : 0 < m := by omega
  obtain ⟨s, e, hs, hsnot, hmrep, he⟩ :=
    canonicalCofactor A.period m hp hmpos
  have hval : pivotValue A j m = s * A.rate j ^ e :=
    pivotValue_of_rep A hp j m s e hs hsnot hmrep
  have hperiod : (0 : ℚ) < (A.period : ℚ) := by exact_mod_cast A.period_pos
  have hrate : (0 : ℚ) < (A.rate j : ℚ) := by exact_mod_cast A.rate_pos j
  let r : ℚ := (A.rate j : ℚ) / (A.period : ℚ)
  have hrpos : 0 < r := div_pos hrate hperiod
  have hpne : (A.period : ℚ) ≠ 0 := ne_of_gt hperiod
  have hrpow : r ^ e * (A.period : ℚ) ^ e =
      (A.rate j : ℚ) ^ e := by
    dsimp [r]
    rw [div_pow]
    field_simp [hpne]
  have hcastm : (m : ℚ) = (s : ℚ) * (A.period : ℚ) ^ e := by exact_mod_cast hmrep
  have hcastv : ((pivotValue A j m : ℕ) : ℚ) =
      (s : ℚ) * (A.rate j : ℚ) ^ e := by exact_mod_cast hval
  have hidentity :
      ((pivotValue A j m : ℕ) : ℚ) = r ^ e * (m : ℚ) := by
    calc
      _ = (s : ℚ) * (A.rate j : ℚ) ^ e := hcastv
      _ = r ^ e * ((s : ℚ) * (A.period : ℚ) ^ e) := by
        rw [← hrpow]
        ring
      _ = r ^ e * (m : ℚ) := by rw [hcastm]
  have hband :
      ((pivotValue A j m : ℕ) : ℚ) ∈ pivotBand A j gamma n e := by
    change r ^ e * gamma * (n : ℚ) <
      ((pivotValue A j m : ℕ) : ℚ) ∧
      ((pivotValue A j m : ℕ) : ℚ) ≤ r ^ e * (n : ℚ)
    rw [hidentity]
    constructor
    · calc
        r ^ e * gamma * (n : ℚ) =
            r ^ e * (gamma * (n : ℚ)) := by ring
        _ < r ^ e * (m : ℚ) :=
          mul_lt_mul_of_pos_left
            (hfloor.trans_le (by exact_mod_cast hbm)) (pow_pos hrpos _)
    · exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast hmn) (pow_pos hrpos _).le
  have hrateNot : ¬ A.period ∣ A.rate j :=
    Nat.not_dvd_of_pos_of_lt (A.rate_pos j) (A.rate_lt j)
  have hpowNot : ¬ A.period ∣ A.rate j ^ e :=
    fun hh => hrateNot (hp.dvd_of_dvd_pow hh)
  have hnot : ¬ A.period ∣ pivotValue A j m := by
    rw [hval]
    exact hp.not_dvd_mul hsnot hpowNot
  refine ⟨(memEligibleBlock_iff_factorization A.period d b n m hp hb).mp hm |>.2,
    ?_, ?_, hnot⟩
  · simpa [he] using hband
  · rw [hval]
    exact Nat.mul_pos hs (pow_pos (A.rate_pos j) _)
theorem pivotInjectiveOn {h : ℕ} (A : Schedule h)
    (hp : Nat.Prime A.period) (j : Fin h) (b n d : ℕ)
    (hb : 1 ≤ b) (hsep : n * A.rate j < b * A.period) :
    Set.InjOn (pivotValue A j) (eligibleBlock A.period d b n : Set ℕ) := by
  intro m hm m' hm' heq
  have hmpos : 0 < m := by
    have hbm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    omega
  have hmpos' : 0 < m' := by
    have hbm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
    omega
  obtain ⟨s, e, hs, hnot, hrep, _⟩ :=
    canonicalCofactor A.period m hp hmpos
  obtain ⟨t, f, ht, hnot', hrep', _⟩ :=
    canonicalCofactor A.period m' hp hmpos'
  have hinterval := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hinterval' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
  have hpair : s = t ∧ e = f :=
    MultiheadSequenceMap.pivot_pair_injective A j b n hsep
      ⟨by rw [← hrep]; exact hinterval.1,
        by rw [← hrep]; exact hinterval.2⟩
      ⟨by rw [← hrep']; exact hinterval'.1,
        by rw [← hrep']; exact hinterval'.2⟩
      (by
        calc
          s * A.rate j ^ e = pivotValue A j m :=
            (pivotValue_of_rep A hp j m s e hs hnot hrep).symm
          _ = pivotValue A j m' := heq
          _ = t * A.rate j ^ f :=
            pivotValue_of_rep A hp j m' t f ht hnot' hrep')
  calc
    m = s * A.period ^ e := hrep
    _ = t * A.period ^ f := by rw [hpair.1, hpair.2]
    _ = m' := hrep'.symm
def pivotFinset {h : ℕ} (A : Schedule h) (j : Fin h)
    (b n d : ℕ) : Finset ℕ :=
  (eligibleBlock A.period d b n).image (pivotValue A j)
theorem pivotFinset_eq_pivots {h : ℕ} (A : Schedule h)
    (hp : Nat.Prime A.period) (j : Fin h)
    (b n d : ℕ) (hb : 1 ≤ b) :
    (pivotFinset A j b n d : Set ℕ) =
      MultiheadSequenceMap.pivots A j b n d := by
  ext r
  change r ∈ pivotFinset A j b n d ↔
    r ∈ MultiheadSequenceMap.pivots A j b n d
  constructor
  · intro hr
    obtain ⟨m, hm, hmr⟩ := Finset.mem_image.mp hr
    have hmpos : 0 < m := by
      have hbm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      omega
    obtain ⟨s, e, hs, hnot, hmrep, he⟩ :=
      canonicalCofactor A.period m hp hmpos
    have hbound :=
      ((memEligibleBlock_iff_factorization A.period d b n m hp hb).mp hm).2
    obtain ⟨hbm, hmn⟩ :=
      Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    apply (MultiheadSequenceMap.mem_pivots_iff A j b n d r).2
    refine ⟨s, e, hs, hnot, ?_, ?_, ?_, ?_⟩
    · rw [he]
      exact hbound
    · rw [← hmrep]
      exact hbm
    · rw [← hmrep]
      exact hmn
    · calc
        r = pivotValue A j m := hmr.symm
        _ = s * A.rate j ^ e :=
          pivotValue_of_rep A hp j m s e hs hnot hmrep
  · intro hr
    obtain ⟨s, e, hs, hnot, hed, hlo, hhi, rfl⟩ :=
      (MultiheadSequenceMap.mem_pivots_iff A j b n d r).1 hr
    let m := s * A.period ^ e
    have hm : m ∈ eligibleBlock A.period d b n := by
      apply (memEligibleBlock_iff_factorization A.period d b n m hp hb).2
      refine ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
      change (s * A.period ^ e).factorization A.period ≤ d
      rw [exponentOfRepresentation A.period s e hp hs hnot]
      exact hed
    apply Finset.mem_image.mpr
    refine ⟨m, hm, ?_⟩
    exact pivotValue_of_rep A hp j m s e hs hnot rfl
def blockStart (gamma : ℚ) (n : ℕ) : ℕ :=
  ⌊gamma * (n : ℚ)⌋₊ + 1
private theorem blockStart_bounds (gamma : ℚ)
    (hzero : 0 ≤ gamma) (hone : gamma < 1)
    (n : ℕ) (hn : 0 < n) :
    1 ≤ blockStart gamma n ∧
      blockStart gamma n ≤ n ∧
      gamma * (n : ℚ) < (blockStart gamma n : ℚ) := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ gamma * (n : ℚ) :=
    mul_nonneg hzero hnq.le
  have hfloor := Nat.lt_floor_add_one (gamma * (n : ℚ))
  have hsmall : gamma * (n : ℚ) < (n : ℚ) := by
    calc
      gamma * (n : ℚ) < 1 * (n : ℚ) :=
        mul_lt_mul_of_pos_right hone hnq
      _ = (n : ℚ) := one_mul _
  have hbnd : blockStart gamma n ≤ n := by
    by_contra hnot
    have hle : n ≤ ⌊gamma * (n : ℚ)⌋₊ := by
      dsimp [blockStart] at hnot
      omega
    have hbad := (Nat.le_floor_iff hnonneg).1 hle
    exact (not_lt_of_ge hbad) hsmall
  exact ⟨by dsimp [blockStart]; omega, hbnd,
    by simpa only [blockStart, Nat.cast_add, Nat.cast_one] using hfloor⟩
private theorem blockStart_separation {h : ℕ}
    (A : Schedule h) (j : Fin h) (gamma : ℚ)
    (hgamma : (A.rate j : ℚ) / (A.period : ℚ) < gamma)
    (n : ℕ) (hn : 0 < n) :
    n * A.rate j < blockStart gamma n * A.period := by
  have hperiod : (0 : ℚ) < (A.period : ℚ) := by exact_mod_cast A.period_pos
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hratio : (A.rate j : ℚ) < gamma * (A.period : ℚ) :=
    (div_lt_iff₀ hperiod).1 hgamma
  have hfloor : gamma * (n : ℚ) <
      (blockStart gamma n : ℚ) := by
    simpa [blockStart, Nat.cast_add] using
      Nat.lt_floor_add_one (gamma * (n : ℚ))
  have hreal : (n : ℚ) * (A.rate j : ℚ) <
      (blockStart gamma n : ℚ) * (A.period : ℚ) := by
    calc
      (n : ℚ) * (A.rate j : ℚ) <
          (n : ℚ) * (gamma * (A.period : ℚ)) :=
        mul_lt_mul_of_pos_left hratio hnq
      _ = (gamma * (n : ℚ)) * (A.period : ℚ) := by ring
      _ < (blockStart gamma n : ℚ) * (A.period : ℚ) :=
        mul_lt_mul_of_pos_right hfloor hperiod
  exact_mod_cast hreal
/-- Signed item 1.4, including correspondence with committed pivots. -/
theorem pivotBlockFacts {h : ℕ} (A : Schedule h)
    (hp : Nat.Prime A.period) (j : Fin h) (gamma : ℚ)
    (hgamma : (A.rate j : ℚ) / (A.period : ℚ) < gamma)
    (hgammaOne : gamma < 1) (d n : ℕ) (hn : 0 < n) :
    let b := blockStart gamma n
    1 ≤ b ∧ b ≤ n ∧
      (∀ e f : ℕ, e < f → ∀ x : ℚ,
        x ∈ pivotBand A j gamma n e →
          x ∉ pivotBand A j gamma n f) ∧
      (∀ m ∈ eligibleBlock A.period d b n,
        m.factorization A.period ≤ d ∧
          ((pivotValue A j m : ℕ) : ℚ) ∈
            pivotBand A j gamma n (m.factorization A.period) ∧
          0 < pivotValue A j m ∧
          ¬ A.period ∣ pivotValue A j m) ∧
      (pivotFinset A j b n d).card =
        (eligibleBlock A.period d b n).card ∧
      (pivotFinset A j b n d : Set ℕ) =
        MultiheadSequenceMap.pivots A j b n d := by
  dsimp only
  have hrate : (0 : ℚ) < (A.rate j : ℚ) := by exact_mod_cast A.rate_pos j
  have hperiod : (0 : ℚ) < (A.period : ℚ) := by exact_mod_cast A.period_pos
  have hgamma0 : 0 ≤ gamma :=
    (div_pos hrate hperiod).trans hgamma |>.le
  obtain ⟨hb, hbn, hfloor⟩ :=
    blockStart_bounds gamma hgamma0 hgammaOne n hn
  have hsep := blockStart_separation A j gamma hgamma n hn
  refine ⟨hb, hbn, ?_, ?_, ?_, ?_⟩
  · intro e f hef x
    exact pivotBands_disjoint A j gamma hgamma n hn hef x
  · intro m hm
    exact eligiblePivotFacts A hp j d (blockStart gamma n) n hb gamma hfloor m hm
  · unfold pivotFinset
    exact Finset.card_image_of_injOn
      (pivotInjectiveOn A hp j (blockStart gamma n) n d hb hsep)
  · exact pivotFinset_eq_pivots A hp j (blockStart gamma n) n d hb
end Agafonov.MultiheadHierarchyPivots
#print axioms Agafonov.MultiheadHierarchyPivots.cardEligibleBlock
#print axioms Agafonov.MultiheadHierarchyPivots.memEligibleBlock_iff_factorization
#print axioms Agafonov.MultiheadHierarchyPivots.pivotBands_disjoint
#print axioms Agafonov.MultiheadHierarchyPivots.pivotInjectiveOn
#print axioms Agafonov.MultiheadHierarchyPivots.pivotFinset_eq_pivots
#print axioms Agafonov.MultiheadHierarchyPivots.pivotBlockFacts
