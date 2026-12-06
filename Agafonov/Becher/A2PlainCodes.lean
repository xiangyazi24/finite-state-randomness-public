module
public import Agafonov.Becher.A2PlainRecords
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Prefix codes from witnessed block records

Becher and Heiber, TCS 477 (2013), Section 2.2, compatibility D8.
For each observed block choose a shortest witnessed record, with both
endpoint states. The record law chooses both states and the length
uniformly, then a word uniformly at that length. An independent half
of the mass is reserved for blocks absent from the reference stream.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

private abbrev PlainRecord (b q N : ℕ) :=
  Fin q × (Fin q × ShortWords b N)

private def plainShortMass {b N : ℕ} (w : ShortWords b N) : ℝ :=
  ((N : ℝ)*(b : ℝ)^w.1.val)⁻¹

private theorem plain_short_pos {b N : ℕ} (hb : 0 < b) (hN : 0 < N)
    (w : ShortWords b N) : 0 < plainShortMass w :=
  inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) (pow_pos (Nat.cast_pos.mpr hb) _))

private theorem plain_short_sum {b N : ℕ} (hb : 0 < b) (hN : 0 < N) :
    ∑ w : ShortWords b N, plainShortMass w = 1 := by
  classical
  have hrow (j : Fin N) :
      (∑ v : Fin j.val → Fin b, plainShortMass (⟨j,v⟩ : ShortWords b N)) =
        (N : ℝ)⁻¹ := by
    change (∑ _ : Fin j.val → Fin b, ((N : ℝ)*(b : ℝ)^j.val)⁻¹) = _
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    field_simp [Nat.cast_ne_zero.mpr hb.ne',Nat.cast_ne_zero.mpr hN.ne']
  change (∑ w : Σ j : Fin N, Fin j → Fin b, plainShortMass w) = 1
  rw [Fintype.sum_sigma]
  simp_rw [hrow]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

private theorem plain_prod_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (g : κ → ℝ) :
    (∑ r : ι × κ, f r.1 * g r.2) = (∑ i, f i)*(∑ j, g j) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

private def plainRecordMass {b q N : ℕ} (z : PlainRecord b q N) : ℝ :=
  (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * plainShortMass z.2.2)

private theorem plain_record_pos {b q N : ℕ}
    (hb : 0 < b) (hq : 0 < q) (hN : 0 < N)
    (z : PlainRecord b q N) : 0 < plainRecordMass z := by
  have hp : 0 < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hq)
  exact mul_pos hp (mul_pos hp (plain_short_pos hb hN z.2.2))

private theorem plain_record_sum {b q N : ℕ}
    (hb : 0 < b) (hq : 0 < q) (hN : 0 < N) :
    ∑ z : PlainRecord b q N, plainRecordMass z = 1 := by
  classical
  have hqsum : (∑ _ : Fin q, (q : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
  change (∑ z : Fin q × (Fin q × ShortWords b N),
    (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * plainShortMass z.2.2)) = 1
  rw [plain_prod_sum (fun _ : Fin q => (q : ℝ)⁻¹)
      (fun z : Fin q × ShortWords b N => (q : ℝ)⁻¹*plainShortMass z.2),
    plain_prod_sum (fun _ : Fin q => (q : ℝ)⁻¹) plainShortMass,
    hqsum,plain_short_sum hb hN]
  norm_num

private def plainMass {b q N : ℕ} {I : Type} [Fintype I] :
    PlainRecord b q N ⊕ I → ℝ
  | .inl z => plainRecordMass z/2
  | .inr _ => ((Fintype.card I : ℝ)⁻¹)/2

private theorem plain_mass_pos {b q N : ℕ} {I : Type} [Fintype I]
    (hb : 0 < b) (hq : 0 < q) (hN : 0 < N) (hI : 0 < Fintype.card I)
    (z : PlainRecord b q N ⊕ I) : 0 < plainMass z := by
  cases z with
  | inl z => exact div_pos (plain_record_pos hb hq hN z) (by norm_num)
  | inr _ => exact div_pos (inv_pos.mpr (Nat.cast_pos.mpr hI)) (by norm_num)

private theorem plain_mass_sum {b q N : ℕ} {I : Type} [Fintype I]
    (hb : 0 < b) (hq : 0 < q) (hN : 0 < N) (hI : 0 < Fintype.card I) :
    ∑ z : PlainRecord b q N ⊕ I, plainMass z = 1 := by
  classical
  have hright : (∑ _ : I, (Fintype.card I : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hI.ne')
  rw [Fintype.sum_sum_type]
  change (∑ z : PlainRecord b q N, plainRecordMass z/2) +
    (∑ _ : I, (Fintype.card I : ℝ)⁻¹/2) = 1
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [plain_record_sum hb hq hN,hright]
  norm_num

private def plainHeader (c q N : ℕ) : ℝ :=
  Real.log 2 + 2*Real.log (q : ℝ) + Real.log (N : ℝ) + Real.log (c : ℝ)

private theorem plain_mass_charge {b q N : ℕ}
    (hb : 0 < b) (hq : 0 < q) (hN : 0 < N)
    (z : PlainRecord b q N) :
    -Real.log (plainRecordMass z/2) =
      Real.log 2+2*Real.log (q : ℝ)+Real.log (N : ℝ)+
        (z.2.2.1.val : ℝ)*Real.log (b : ℝ) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hshort : 0 < plainShortMass z.2.2 := plain_short_pos hb hN _
  have hs : Real.log (plainShortMass z.2.2) =
      -(Real.log (N : ℝ)+(z.2.2.1.val : ℝ)*Real.log (b : ℝ)) := by
    unfold plainShortMass
    rw [Real.log_inv,Real.log_mul (Nat.cast_ne_zero.mpr hN.ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb.ne')),Real.log_pow]
  rw [Real.log_div (plain_record_pos hb hq hN z).ne' (by norm_num)]
  unfold plainRecordMass
  rw [Real.log_mul (inv_ne_zero hqR) (mul_ne_zero (inv_ne_zero hqR) hshort.ne'),
    Real.log_mul (inv_ne_zero hqR) hshort.ne',hs]
  simp only [Real.log_inv]
  ring

/-- D8: shortest witnessed records give a single prefix code on all
input blocks, with only logarithmic state and length overhead. -/
private theorem plain_record_code {a b c q r N : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hq : 0 < q) (hr : 0 < r) (hN : 0 < N) (x : ℕ → Fin a)
    (R : ℕ → PlainRecord b q N)
    (hR : ∀ j k, R j = R k → blockAt r x j = blockAt r x k) :
    ∃ code : (Fin r → Fin a) → List (Fin c),
      PrefixFree code ∧ (∀ w, code w ≠ []) ∧
      ∀ j, ((code (blockAt r x j)).length : ℝ)*Real.log (c : ℝ) ≤
        ((R j).2.2.1.val : ℝ)*Real.log (b : ℝ)+plainHeader c q N := by
  classical
  let I := Fin r → Fin a
  let seen (w : I) := ∃ j, blockAt r x j = w
  let P (w : I) (m : ℕ) := ∃ j, blockAt r x j = w ∧ (R j).2.2.1.val = m
  have hex (w : I) (h : seen w) : ∃ m, P w m := by
    obtain ⟨j,hj⟩ := h
    exact ⟨_,j,hj,rfl⟩
  let pick (w : I) (h : seen w) := Classical.choose (Nat.find_spec (hex w h))
  have hpick (w : I) (h : seen w) :
      blockAt r x (pick w h) = w ∧
      (R (pick w h)).2.2.1.val = Nat.find (hex w h) :=
    Classical.choose_spec (Nat.find_spec (hex w h))
  let f (w : I) : PlainRecord b q N ⊕ I :=
    if h : seen w then .inl (R (pick w h)) else .inr w
  have hinj : Function.Injective f := by
    intro w v he
    by_cases hw : seen w
    · by_cases hv : seen v
      · have hh : R (pick w hw) = R (pick v hv) := by
          change f w = f v at he
          simpa only [f,dite_eq_left hw,dite_eq_left hv,Sum.inl.injEq] using he
        exact (hpick w hw).1.symm.trans ((hR _ _ hh).trans (hpick v hv).1)
      · simp [f,hw,hv] at he
    · by_cases hv : seen v
      · simp [f,hw,hv] at he
      · simpa only [f,dite_eq_right hw,dite_eq_right hv,Sum.inr.injEq] using he
  have hcard : 2 ≤ Fintype.card I := groupedCard_ge_two a r ha hr
  have hI : 0 < Fintype.card I := by omega
  let mass : PlainRecord b q N ⊕ I → ℝ := plainMass
  have hm (z : PlainRecord b q N ⊕ I) : 0 < mass z :=
    plain_mass_pos (by omega : 0 < b) hq hN hI z
  have hs : (∑ w : I, mass (f w)) ≤ 1 := by
    calc
      _ = ∑ z ∈ (Finset.univ : Finset I).image f, mass z := by
        symm
        exact Finset.sum_image (fun i _ j _ he => hinj he)
      _ ≤ ∑ z : PlainRecord b q N ⊕ I, mass z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun z _ _ => (hm z).le)
      _ = 1 := plain_mass_sum (by omega : 0 < b) hq hN hI
  obtain ⟨code,hfree,hne,hlen⟩ := exists_prefix_code_of_weights c hc hcard
    (fun w => mass (f w)) (fun w => hm (f w)) hs
  refine ⟨code,hfree,hne,?_⟩
  intro j
  let w := blockAt r x j
  have hw : seen w := ⟨j,rfl⟩
  let z := R (pick w hw)
  have hmval : mass (f w) = plainRecordMass z/2 := by
    change plainMass (f w) = _
    change plainMass (f w) = plainRecordMass (R (pick w hw))/2
    simp only [f,dite_eq_left hw,plainMass]
  have hmin : z.2.2.1.val ≤ (R j).2.2.1.val := by
    change (R (pick w hw)).2.2.1.val ≤ _
    rw [(hpick w hw).2]
    exact Nat.find_min' (hex w hw) ⟨j,rfl,rfl⟩
  have hcLog : 0 < Real.log (c : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < c by omega))
  have hbLog : 0 ≤ Real.log (b : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have hcode := mul_lt_mul_of_pos_right (hlen w) hcLog
  change ((code w).length : ℝ)*Real.log (c : ℝ) <
    (1-Real.log (mass (f w))/Real.log (c : ℝ))*Real.log (c : ℝ) at hcode
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hcLog.ne',hmval] at hcode
  have hmul := mul_le_mul_of_nonneg_right
    (show (z.2.2.1.val : ℝ) ≤ ((R j).2.2.1.val : ℝ) by exact_mod_cast hmin) hbLog
  have hcharge := plain_mass_charge (by omega : 0 < b) hq hN z
  change ((code w).length : ℝ)*Real.log (c : ℝ) ≤
    ((R j).2.2.1.val : ℝ)*Real.log (b : ℝ)+
      (Real.log 2+2*Real.log (q : ℝ)+Real.log (N : ℝ)+Real.log (c : ℝ))
  linarith only [hcode,hmul,hcharge]

private theorem plain_header_small {a c q B : ℕ}
    (ha : 2 ≤ a) (hc : 2 ≤ c) (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ plainHeader c q (B*r+1) ≤ ε*(r : ℝ)*Real.log (a : ℝ) := by
  have haLog : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  let A := Real.log 2+2*Real.log (q : ℝ)+Real.log ((B+1 : ℕ) : ℝ)+Real.log (c : ℝ)
  let δ := ε*Real.log (a : ℝ)
  have hδ : 0 < δ := mul_pos hε haLog
  have hA : 0 ≤ A := by
    have hqLog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have hcLog : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega))
    have hBLog : 0 ≤ Real.log ((B+1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ B+1 by omega))
    have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    change 0 ≤ Real.log 2+2*Real.log (q : ℝ)+Real.log ((B+1 : ℕ) : ℝ)+Real.log (c : ℝ)
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((A+2)/δ))
  have hkone : (1 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hkpos : 0 < (k : ℝ) := zero_lt_one.trans hkone
  have hkNat : 0 < k := Nat.cast_pos.mp hkpos
  have hksq : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith [sq_nonneg ((k : ℝ)-1)]
  let r := k*k
  have hcast : (r : ℝ) = (k : ℝ)^2 := by simp [r,pow_two]
  have hbound : ((B*r+1 : ℕ) : ℝ) ≤ ((B+1 : ℕ) : ℝ)*(k : ℝ)^2 := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,hcast]
    nlinarith only [hksq]
  have hlog : Real.log ((B*r+1 : ℕ) : ℝ) ≤
      Real.log ((B+1 : ℕ) : ℝ)+2*Real.log (k : ℝ) := by
    have h := (Real.log_le_log_iff (by positivity : 0 < ((B*r+1 : ℕ) : ℝ))
      (by positivity : 0 < ((B+1 : ℕ) : ℝ)*(k : ℝ)^2)).mpr hbound
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hkpos.ne'),Real.log_pow] at h
    simpa using h
  have hlogk := Real.log_le_sub_one_of_pos hkpos
  have hheader : plainHeader c q (B*r+1) ≤ A+2*(k : ℝ) := by
    change Real.log 2+2*Real.log (q : ℝ)+Real.log ((B*r+1 : ℕ) : ℝ)+Real.log (c : ℝ) ≤
      (Real.log 2+2*Real.log (q : ℝ)+Real.log ((B+1 : ℕ) : ℝ)+Real.log (c : ℝ))+2*(k : ℝ)
    linarith only [hlog,hlogk]
  have hlinear : A+2*(k : ℝ) ≤ (A+2)*(k : ℝ) := by
    have h := mul_nonneg hA (sub_nonneg.mpr hkone.le)
    nlinarith only [h]
  have hkδ : A+2 < (k : ℝ)*δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hk)
  have hmul := mul_lt_mul_of_pos_right hkδ hkpos
  have hlarge : (A+2)*(k : ℝ) < ε*(r : ℝ)*Real.log (a : ℝ) := by
    rw [hcast]
    change (A+2)*(k : ℝ) < (k : ℝ)*(ε*Real.log (a : ℝ))*(k : ℝ) at hmul
    nlinarith only [hmul]
  exact ⟨r,Nat.mul_pos hkNat hkNat,hheader.trans (hlinear.trans hlarge.le)⟩

private theorem plain_run_length {a b q : ℕ} (C : SequentialTable a b 1 q)
    (B : ℕ) (hB : ∀ p c, ((C.step p c).2 0).length ≤ B)
    (p : Fin q) (u : List (Fin a)) :
    ((C.runFrom p u).2 0).length ≤ B*u.length := by
  induction u generalizing p with
  | nil => simp
  | cons c u ih =>
      change ((C.step p c).2 0 ++ (C.runFrom (C.step p c).1 u).2 0).length ≤
        B*(u.length+1)
      rw [List.length_append,Nat.mul_succ]
      calc
        _ ≤ B+B*u.length := Nat.add_le_add (hB p c) (ih (C.step p c).1)
        _ = _ := Nat.add_comm _ _

private theorem plain_total_append {a b q : ℕ} (C : SequentialTable a b 1 q)
    (u v : List (Fin a)) :
    C.totalLength (u++v) = C.totalLength u + ((C.runFrom (C.endState u) v).2 0).length := by
  unfold SequentialTable.totalLength SequentialTable.output SequentialTable.endState
    SequentialTable.record
  rw [Fin.sum_univ_one,Fin.sum_univ_one,C.runFrom_append,List.length_append]

private theorem plain_sum_records {a b q : ℕ} (C : SequentialTable a b 1 q)
    (x : ℕ → Fin a) (r n : ℕ) :
    (∑ j ∈ Finset.range n, (plainBlockRecord C x r j).2.2.length) =
      C.totalLength (prefixList x (n*r)) := by
  induction n with
  | zero => simp [SequentialTable.totalLength]
  | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.succ_mul,prefix_add,plain_total_append]
      rfl

/-- Total length of the encoded first n complete input blocks. -/
def plainCodedLength {a c r : ℕ} (code : (Fin r → Fin a) → List (Fin c))
    (x : ℕ → Fin a) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (code (blockAt r x j)).length

private theorem plain_log_ratio {a b m L : ℕ}
    (_ha : 2 ≤ a) (_hb : 2 ≤ b) (_hm : 0 < m) :
    (L : ℝ)/((m : ℝ)*informationUnit a b) =
      (L : ℝ)*Real.log (b : ℝ)/((m : ℝ)*Real.log (a : ℝ)) := by
  unfold informationUnit Real.logb
  rw [← mul_div_assoc,div_div_eq_mul_div]

private theorem plain_cast_ratio {a b m L : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 0 < m) :
    ENNReal.ofReal ((L : ℝ)/((m : ℝ)*informationUnit a b)) =
      (L : ℝ≥0∞)/((m : ℝ≥0∞)*ENNReal.ofReal (informationUnit a b)) := by
  have h := informationUnit_pos ha hb
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [ENNReal.ofReal_div_of_pos (mul_pos hmR h),ENNReal.ofReal_mul hmR.le,
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]

/-- D8: an accepting-run record collision property suffices to obtain
a prefix code whose complete-block normalized rate is at most the
source's rate at those cutoffs plus any prescribed positive error. -/
theorem plain_code_approximation {a b c q : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (C : SequentialTable a b 1 q) (x : ℕ → Fin a)
    (hinj : ∀ r j k, plainBlockRecord C x r j = plainBlockRecord C x r k →
      blockAt r x j = blockAt r x k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ) (_hr : 0 < r) (code : (Fin r → Fin a) → List (Fin c)),
      PrefixFree code ∧ (∀ w, code w ≠ []) ∧
      ∀ n : ℕ, 0 < n →
        (plainCodedLength code x n : ℝ≥0∞)/
          (((n*r : ℕ) : ℝ≥0∞)*ENNReal.ofReal (informationUnit a c)) ≤
        C.prefixRatio ha hb x (n*r)+ENNReal.ofReal ε := by
  classical
  obtain ⟨B,hB,_,_,_⟩ := boundedEmissionStatement_holds a b 1 q ha hb Nat.one_pos C
  have hB' (p : Fin q) (z : Fin a) : ((C.step p z).2 0).length ≤ B := by
    simpa only [Fin.sum_univ_one] using hB p z
  have hq : 0 < q := by
    have h := C.start.isLt
    omega
  obtain ⟨r,hr,hheader⟩ := plain_header_small (B := B) ha hc hq hε
  let N := B*r+1
  have hN : 0 < N := by change 0 < B*r+1; omega
  have hshort (j : ℕ) : (plainBlockRecord C x r j).2.2.length < N := by
    have h := plain_run_length C B hB' (C.endState (prefixList x (j*r)))
      (List.ofFn (blockAt r x j))
    rw [List.length_ofFn] at h
    change _ < B*r+1
    exact Nat.lt_succ_of_le h
  let R (j : ℕ) : PlainRecord b q N :=
    ((plainBlockRecord C x r j).1,(plainBlockRecord C x r j).2.1,
      encodeShortOutput ⟨(plainBlockRecord C x r j).2.2,hshort j⟩)
  have hR (j k : ℕ) (h : R j = R k) : blockAt r x j = blockAt r x k := by
    apply hinj r j k
    have hs := congrArg Prod.fst h
    have ht := congrArg (fun z => z.2.1) h
    have ho := congrArg (fun z => decodeShortOutput z.2.2) h
    exact Prod.ext hs (Prod.ext ht (by simpa only [R,decodeShortOutput_encodeShortOutput] using ho))
  obtain ⟨code,hfree,hne,hcost⟩ := plain_record_code ha hb hc hq hr hN x R hR
  refine ⟨r,hr,code,hfree,hne,?_⟩
  intro n hn
  have hsum : ((plainCodedLength code x n : ℕ) : ℝ)*Real.log (c : ℝ) ≤
      (C.totalLength (prefixList x (n*r)) : ℝ)*Real.log (b : ℝ)+
        (n : ℝ)*(ε*(r : ℝ)*Real.log (a : ℝ)) := by
    have hh := Finset.sum_le_sum (s := Finset.range n) (fun j _ => hcost j)
    change (∑ j ∈ Finset.range n, ((code (blockAt r x j)).length : ℝ)*Real.log (c : ℝ)) ≤
      ∑ j ∈ Finset.range n, (((plainBlockRecord C x r j).2.2.length : ℝ)*
        Real.log (b : ℝ)+plainHeader c q N) at hh
    rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum,
      plain_sum_records C x r n] at hh
    change ((plainCodedLength code x n : ℕ) : ℝ)*Real.log (c : ℝ) ≤
      (C.totalLength (prefixList x (n*r)) : ℝ)*Real.log (b : ℝ)+(n : ℝ)*plainHeader c q N at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hheader (Nat.cast_nonneg n)))
  have hm : 0 < n*r := Nat.mul_pos hn hr
  have hden : 0 < ((n*r : ℕ) : ℝ)*Real.log (a : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hm)
      (Real.log_pos (by exact_mod_cast (show 1 < a by omega)))
  let L := plainCodedLength code x n
  let T := C.totalLength (prefixList x (n*r))
  have hreal : (L : ℝ)/(((n*r : ℕ) : ℝ)*informationUnit a c) ≤
      (T : ℝ)/(((n*r : ℕ) : ℝ)*informationUnit a b)+ε := by
    rw [plain_log_ratio ha hc hm,plain_log_ratio ha hb hm]
    have hh : (L : ℝ)*Real.log (c : ℝ) ≤
        (T : ℝ)*Real.log (b : ℝ)+ε*(((n*r : ℕ) : ℝ)*Real.log (a : ℝ)) := by
      have he : (n : ℝ)*(ε*(r : ℝ)*Real.log (a : ℝ)) =
          ε*(((n*r : ℕ) : ℝ)*Real.log (a : ℝ)) := by
        rw [Nat.cast_mul]
        ring
      rw [← he]
      exact hsum
    calc
      _ ≤ ((T : ℝ)*Real.log (b : ℝ)+ε*(((n*r : ℕ) : ℝ)*Real.log (a : ℝ)))/
          (((n*r : ℕ) : ℝ)*Real.log (a : ℝ)) :=
        div_le_div_of_nonneg_right hh hden.le
      _ = _ := by rw [add_div,mul_div_cancel_right₀ _ hden.ne']
  have hquot := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add
    (div_nonneg (Nat.cast_nonneg T) (mul_nonneg (Nat.cast_nonneg _) (informationUnit_pos ha hb).le))
    hε.le,plain_cast_ratio ha hc hm,plain_cast_ratio ha hb hm] at hquot
  rw [SequentialTable.prefixRatio,ite_eq_right hm.ne']
  exact hquot

end

end Agafonov.Becher.A2
