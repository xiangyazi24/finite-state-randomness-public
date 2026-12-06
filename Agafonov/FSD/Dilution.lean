module
public import Agafonov.FSD.DilutionSlots
public import Agafonov.FSD.DilutionMachines
public import Agafonov.FSD.SetDimension
public import Agafonov.FSD.UniformGambler
public import Agafonov.ADSDDimensionCounterexample
@[expose] public section

/-!
# Dilution scales finite-state dimension

Dai, Lathrop, Lutz and Mayordomo (2004), Lemma 6.5.
Multipliers transport at aligned boundaries. The upper bound on extension
growth transfers unbounded capital to those same boundaries.
-/

namespace Agafonov.FSD

open scoped BigOperators

private theorem pref_length (S : Sequence) (n : ℕ) : (pref S n).length = n :=
  List.length_ofFn

private theorem pref_add (S : Sequence) (n m : ℕ) :
    pref S (n + m) = pref S n ++ pref (fun i => S (n + i)) m :=
  prefix_add S n m

private theorem padded_prefix_block (a b : ℕ) (hab : a ≤ b) (S : Sequence) (t : ℕ) :
    pref (diluteBlocks a b S) (b * (t + 1)) =
      pref (diluteBlocks a b S) (b * t) ++
        (pref (fun i => S (a * t + i)) a ++ List.replicate (b - a) false) := by
  rw [Nat.mul_succ, pref_add]
  congr 1
  apply List.ext_getElem
  · simp only [pref_length, List.length_append, List.length_replicate]
    omega
  · intro i hi hj
    have hib : i < b := by simpa only [pref_length] using hi
    have he : (pref (fun j => diluteBlocks a b S (b * t + j)) b)[i] =
        diluteBlocks a b S (b * t + i) := by simp [pref]
    rw [he, diluteBlocks_slot a b S t i hib]
    by_cases h : i < a
    · have hi' : i < (pref (fun j => S (a * t + j)) a).length := by simpa only [pref_length]
      rw [ite_eq_left h, List.getElem_append_left hi']
      simp [pref]
    · have hi' : (pref (fun j => S (a * t + j)) a).length ≤ i := by
        simpa only [pref_length] using Nat.le_of_not_gt h
      rw [ite_eq_right h, List.getElem_append_right hi', List.getElem_replicate]

private theorem source_prefix_block (a : ℕ) (S : Sequence) (t : ℕ) :
    pref S (a * (t + 1)) = pref S (a * t) ++ pref (fun i => S (a * t + i)) a := by
  rw [Nat.mul_succ, pref_add]

private theorem padded_capital (G : Gambler) (a b : ℕ) (hab : a < b) (S : Sequence) :
    ∃ H : Gambler, ∀ t : ℕ,
      H.capital (pref (diluteBlocks a b S) (b * t)) =
        G.capital (pref S (a * t)) * (2 : ℚ) ^ ((b - a) * t) := by
  obtain ⟨H, e, f, hstart, hseed, hstep⟩ := exists_paddedMachine G a b hab
  let p (t : ℕ) := pref S (a * t)
  let q (t : ℕ) := pref (diluteBlocks a b S) (b * t)
  have h (t : ℕ) : H.runFrom H.start (q t) = e (G.runFrom G.start (p t)) ∧
      ∀ j, H.multiplier j H.start (q t) =
        G.multiplier (f j) G.start (p t) * 2 ^ ((b - a) * t) := by
    induction t with
    | zero => simpa [p, q, pref, Gambler.runFrom, Gambler.multiplier] using hstart
    | succ t ih =>
        let w := pref (fun i => S (a * t + i)) a
        have hp : p (t + 1) = p t ++ w := source_prefix_block a S t
        have hq : q (t + 1) = q t ++ (w ++ List.replicate (b - a) false) :=
          padded_prefix_block a b hab.le S t
        have hw : w.length = a := pref_length _ _
        constructor
        · rw [hp, hq, Gambler.runFrom_append H H.start (q t),
            Gambler.runFrom_append G G.start (p t), ih.1]
          exact (hstep _ ⟨0, H.positive⟩ _ hw).1
        · intro j
          rw [hp, hq, Gambler.multiplier_append H j H.start (q t),
            Gambler.multiplier_append G (f j) G.start (p t), ih.1, ih.2,
            (hstep _ j _ hw).2, Nat.mul_succ, pow_add]
          ring
  refine ⟨H, fun t => ?_⟩
  change H.capital (q t) = G.capital (p t) * _
  rw [Gambler.capital, Gambler.capital, Finset.sum_mul]
  refine Fintype.sum_equiv f _ _ (fun j => ?_)
  rw [hseed, (h t).2]
  ring

private theorem compressed_capital (G : Gambler) (a b : ℕ) (ha : 0 < a)
    (hab : a ≤ b) (S : Sequence) :
    ∃ H : Gambler, ∀ t : ℕ,
      G.capital (pref (diluteBlocks a b S) (b * t)) ≤
        H.capital (pref S (a * t)) * (2 : ℚ) ^ ((b - a) * t) := by
  obtain ⟨H, e, f, hstart, hseed, hstep⟩ := exists_compressedMachine G a b ha
  let p (t : ℕ) := pref S (a * t)
  let q (t : ℕ) := pref (diluteBlocks a b S) (b * t)
  have h (t : ℕ) : H.runFrom H.start (p t) = e (G.runFrom G.start (q t)) ∧
      ∀ j, G.multiplier (f j) G.start (q t) ≤
        H.multiplier j H.start (p t) * 2 ^ ((b - a) * t) := by
    induction t with
    | zero => simpa [p, q, pref, Gambler.runFrom, Gambler.multiplier] using hstart
    | succ t ih =>
        let w := pref (fun i => S (a * t + i)) a
        have hp : p (t + 1) = p t ++ w := source_prefix_block a S t
        have hq : q (t + 1) = q t ++ (w ++ List.replicate (b - a) false) :=
          padded_prefix_block a b hab S t
        have hw : w.length = a := pref_length _ _
        constructor
        · rw [hp, hq, Gambler.runFrom_append H H.start (p t),
            Gambler.runFrom_append G G.start (q t), ih.1]
          exact (hstep _ ⟨0, H.positive⟩ _ hw).1
        · intro j
          rw [hp, hq, Gambler.multiplier_append G (f j) G.start (q t),
            Gambler.multiplier_append H j H.start (p t), ih.1, Nat.mul_succ, pow_add]
          calc
            _ ≤ (H.multiplier j H.start (p t) * 2 ^ ((b - a) * t)) *
                (H.multiplier j (e (G.runFrom G.start (q t))) w * 2 ^ (b - a)) :=
              mul_le_mul (ih.2 j) (hstep _ j _ hw).2 (G.multiplier_nonneg _ _ _)
                (mul_nonneg (H.multiplier_nonneg _ _ _) (by positivity))
            _ = _ := by ring
  refine ⟨H, fun t => ?_⟩
  change G.capital (q t) ≤ H.capital (p t) * _
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin H.accounts)))
    (fun j _ => mul_le_mul_of_nonneg_left ((h t).2 j) (H.seed_nonneg j))
  have hindex := Fintype.sum_equiv f
    (fun j => G.seed (f j) * G.multiplier (f j) G.start (q t))
    (fun j => G.seed j * G.multiplier j G.start (q t)) (fun _ => rfl)
  rw [Gambler.capital, Gambler.capital, Finset.sum_mul, ← hindex]
  simpa only [hseed, mul_assoc] using hsum

private def AlignedSuccess (G : Gambler) (s : ℝ) (S : Sequence) (b : ℕ) : Prop :=
  ∀ M : ℝ, ∀ N : ℕ, ∃ t ≥ N, M < G.gale s (pref S (b * t))

private theorem succeeds_aligned (G : Gambler) (s : ℝ) (hs : 0 ≤ s)
    (S : Sequence) (b : ℕ) (hb : 0 < b) :
    Succeeds (G.gale s) S ↔ AlignedSuccess G s S b := by
  constructor
  · intro h M N
    let C := (2 : ℝ) ^ (s * b)
    have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
    obtain ⟨n, hn, hval⟩ := h (C * M) (b * N)
    let t := n / b
    let d := n % b
    have hsplit : b * t + d = n := by
      simpa only [Nat.add_comm] using Nat.mod_add_div n b
    have hd : d < b := Nat.mod_lt n hb
    have ht : N ≤ t := by
      apply (Nat.le_div_iff_mul_le hb).mpr
      simpa only [Nat.mul_comm] using hn
    refine ⟨t, ht, (lt_of_mul_lt_mul_left ?_ hC.le)⟩
    have hg := G.isGale hs
    have hgrow := extensionBound_holds s (G.gale s) hg
      (pref S (b * t)) (pref (fun i => S (b * t + i)) d)
    rw [← pref_add, hsplit, pref_length] at hgrow
    have hpow : (2 : ℝ) ^ (s * (d : ℝ)) ≤ C := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd.le) hs
    exact hval.trans_le (hgrow.trans (mul_le_mul_of_nonneg_right hpow (hg.2.1 _)))
  · intro h M N
    obtain ⟨t, ht, hval⟩ := h M N
    refine ⟨b * t, ht.trans ?_, hval⟩
    have h : 1 * t ≤ b * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hb)
    rwa [Nat.one_mul] at h

private theorem dilution_exponent_scale (a b t : ℕ) (hab : a ≤ b) (hb : 0 < b) (s : ℝ) :
    (2 : ℝ) ^ (((a : ℝ) / (b : ℝ) * s - 1) * (b * t : ℕ)) *
      (2 : ℝ) ^ ((b - a) * t) = (2 : ℝ) ^ ((s - 1) * (a * t : ℕ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast [Nat.cast_sub hab]
  have hbr : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  field_simp
  ring

private theorem dilution_exponents (a b : ℕ) (ha : 0 < a) (hab : a < b) (S : Sequence)
    (s : ℝ) (hs : 0 ≤ s) :
    s ∈ exponents {S} ↔ ((a : ℝ) / (b : ℝ) * s) ∈ exponents {diluteBlocks a b S} := by
  have hb : 0 < b := by omega
  let D := diluteBlocks a b S
  let v := (a : ℝ) / (b : ℝ)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  change s ∈ exponents {S} ↔ (v * s) ∈ exponents {D}
  constructor
  · rintro ⟨_, G, hG⟩
    obtain ⟨H, hH⟩ := padded_capital G a b hab S
    refine ⟨mul_nonneg hv hs, H, fun x hx => ?_⟩
    have he : x = D := Set.mem_singleton_iff.mp hx
    subst x
    apply (succeeds_aligned H (v * s) (mul_nonneg hv hs) D b hb).mpr
    intro M N
    obtain ⟨t, ht, hg⟩ := (succeeds_aligned G s hs S a ha).mp (hG S (by simp)) M N
    refine ⟨t, ht, hg.trans_le (le_of_eq ?_)⟩
    unfold Gambler.gale
    rw [hH, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, pref_length, pref_length,
      mul_comm (G.capital (pref S (a * t)) : ℝ), ← mul_assoc,
      dilution_exponent_scale a b t hab.le hb s]
  · rintro ⟨_, G, hG⟩
    obtain ⟨H, hH⟩ := compressed_capital G a b ha hab.le S
    refine ⟨hs, H, fun x hx => ?_⟩
    have he : x = S := Set.mem_singleton_iff.mp hx
    subst x
    apply (succeeds_aligned H s hs S a ha).mpr
    intro M N
    obtain ⟨t, ht, hg⟩ := (succeeds_aligned G (v * s) (mul_nonneg hv hs) D b hb).mp
      (hG D (by simp)) M N
    refine ⟨t, ht, hg.trans_le ?_⟩
    have hc : (G.capital (pref D (b * t)) : ℝ) ≤
        (H.capital (pref S (a * t)) : ℝ) * (2 : ℝ) ^ ((b - a) * t) := by
      exact_mod_cast hH t
    simp only [Gambler.gale, pref_length]
    calc
      _ ≤ (2 : ℝ) ^ ((v * s - 1) * (b * t : ℕ)) *
          ((H.capital (pref S (a * t)) : ℝ) * (2 : ℝ) ^ ((b - a) * t)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by
        rw [mul_comm (H.capital _ : ℝ), ← mul_assoc, dilution_exponent_scale a b t hab.le hb s]

private theorem dilution_dim_interior (a b : ℕ) (ha : 0 < a) (hab : a < b) (S : Sequence) :
    paperDim {diluteBlocks a b S} = (a : ℝ) / (b : ℝ) * paperDim {S} := by
  let v := (a : ℝ) / (b : ℝ)
  let D := diluteBlocks a b S
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have hv : 0 < v := div_pos haR hbR
  change paperDim {D} = v * paperDim {S}
  apply le_antisymm
  · by_contra! h
    have hh : paperDim {S} < paperDim {D} / v := by
      apply (lt_div_iff₀ hv).mpr
      rwa [mul_comm]
    obtain ⟨s, hs, hs'⟩ := exists_between hh
    have hm := mem_exponents_of_dim_lt hs
    have hmul := (dilution_exponents a b ha hab S s hm.1).mp hm
    have hle : paperDim {D} ≤ v * s := paperDim_le_of_mem hmul
    have hlt := (lt_div_iff₀ hv).mp hs'
    linarith only [hle, show v * s < paperDim {D} by simpa only [mul_comm] using hlt]
  · by_contra! h
    obtain ⟨t, ht, ht'⟩ := exists_between h
    have hm := mem_exponents_of_dim_lt ht
    have hs : 0 ≤ t / v := div_nonneg hm.1 hv.le
    have he : v * (t / v) = t := by field_simp [hv.ne']
    have hmul : v * (t / v) ∈ exponents {D} := he.symm ▸ hm
    have hle := paperDim_le_of_mem ((dilution_exponents a b ha hab S (t / v) hs).mpr hmul)
    have hlt : t / v < paperDim {S} := by
      apply (div_lt_iff₀ hv).mpr
      rwa [mul_comm]
    exact hlt.not_ge hle

/-- The rational dilution theorem, including the endpoint streams. -/
theorem dilutionDimension_holds : dilutionDimensionStatement := by
  intro r S hr h₁
  let a := r.num.natAbs
  let b := r.den
  have hb : 0 < b := r.den_pos
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have he : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hn)
    rw [Int.cast_natCast] at hh
    change _ = (r.num.natAbs : ℝ) / (r.den : ℝ)
    rw [Rat.cast_def, hh]
  have hab : a ≤ b := by
    have hR : (r : ℝ) ≤ 1 := by exact_mod_cast h₁
    rw [he] at hR
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have h := (div_le_iff₀ hbR).mp hR
    exact_mod_cast (show (a : ℝ) ≤ b by simpa only [one_mul] using h)
  change paperDim {diluteBlocks a b S} = (r : ℝ) * paperDim {S}
  rw [he]
  by_cases ha : a = 0
  · have hzero : diluteBlocks a b S = fun _ => false := by
      funext n
      simp [diluteBlocks, ha]
    rw [hzero, uniformDimension_holds, ha, Nat.cast_zero, zero_div, zero_mul]
    exact ADSDDimensionCounterexample.zeroStream_dimension
  · rcases eq_or_lt_of_le hab with heq | hlt
    · have hsame : diluteBlocks a b S = S := by
        funext n
        unfold diluteBlocks
        rw [heq, ite_eq_left (Nat.mod_lt n hb), Nat.add_comm, Nat.mod_add_div]
      rw [hsame, heq, div_self (show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne'), one_mul]
    · exact dilution_dim_interior a b (Nat.pos_of_ne_zero ha) hlt S

end Agafonov.FSD
