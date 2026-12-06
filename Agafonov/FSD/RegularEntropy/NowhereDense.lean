module
public import Agafonov.FSD.RegularEntropy.BlockCovers
@[expose] public section

/-!
# Regular entropy and finite-state nowhere density

Bourke, Hitchcock and Vinodchandran (2005), Theorem 4.3 and Corollaries
4.4–4.6. Low language growth gives a missing extension at every
reachable state. In the other direction one forbidden word per block
yields a regular cover of entropy strictly below one.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV Filter

noncomputable section

private theorem count_le_at_extension {A : Set Word} (w : Word) (l : ℕ)
    (h : ∀ u : Word, u.length = l → w ++ u ∈ A) :
    2 ^ l ≤ languageCount A (w.length + l) := by
  let f (x : Fin l → Bool) : WordLayer A (w.length + l) :=
    ⟨⟨w ++ List.ofFn x, h (List.ofFn x) List.length_ofFn⟩, by simp⟩
  have hi : Function.Injective f := by
    intro x y he
    exact List.ofFn_inj.mp (List.append_cancel_left
      (congrArg (fun v : WordLayer A (w.length + l) => v.val.val) he))
  simpa only [card_wordLayer, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    using Fintype.card_le_of_injective f hi

private theorem exists_missing_extension {A : Set Word} (hA : languageEntropy A < 1)
    (w : Word) : ∃ u : Word, w ++ u ∉ A := by
  obtain ⟨s, hs, hs1⟩ := exists_between hA
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_count_le_rpow hs)
  obtain ⟨l, hl⟩ := exists_nat_gt (s * w.length / (1 - s))
  let k := max N l
  have hkl : (l : ℝ) ≤ k := by exact_mod_cast le_max_right N l
  have h₁ : s * (w.length : ℝ) < (k : ℝ) * (1 - s) :=
    ((div_lt_iff₀ (sub_pos.mpr hs1)).mp hl).trans_le
      (mul_le_mul_of_nonneg_right hkl (sub_nonneg.mpr hs1.le))
  have h₂ : s * ((w.length + k : ℕ) : ℝ) < k := by
    push_cast
    nlinarith only [h₁]
  by_contra! h
  have hc := count_le_at_extension w k (fun u _ => h u)
  have hp : (2 : ℝ) ^ k ≤ (languageCount A (w.length + k) : ℝ) := by exact_mod_cast hc
  have hq := hN (w.length + k) ((le_max_left N l).trans (Nat.le_add_left _ _))
  have hr := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h₂
  rw [Real.rpow_natCast] at hr
  exact not_lt_of_ge (hp.trans hq) hr

/-- A regular everywhere cover with entropy below one gives a finite-state missing extension
above every input word (BHV Theorem 4.3). -/
theorem nowhereDense_of_regular_everywhere {A : Set Word} {X : Set Sequence}
    (hreg : IsRegular A) (hX : X ⊆ everywhereClass A) (hA : languageEntropy A < 1) :
    BHV.IsNowhereDense X := by
  classical
  obtain ⟨M, hM⟩ := hreg
  have he (q : Fin M.states) (hq : ∃ w : Word, w.foldl M.step M.start = q) :
      ∃ u : Word, M.label (u.foldl M.step q) ≠ true := by
    obtain ⟨w, hw⟩ := hq
    obtain ⟨u, hu⟩ := exists_missing_extension hA w
    exact ⟨u, by simpa only [hM, Readout.eval, List.foldl_append, hw] using hu⟩
  let out (q : Fin M.states) : Word :=
    if hq : ∃ w : Word, w.foldl M.step M.start = q then (he q hq).choose else []
  let P : Readout Bool Word := ⟨M.states, M.start, M.step, out⟩
  refine ⟨P, fun w S hS heq => ?_⟩
  let q := w.foldl M.step M.start
  have hq : ∃ v : Word, v.foldl M.step M.start = q := ⟨w, rfl⟩
  have hno : M.label ((out q).foldl M.step q) ≠ true := by
    simpa only [out, dite_eq_left hq] using (he q hq).choose_spec
  have hmem : w ++ P.eval w ∈ A := heq ▸ hX hS _
  apply hno
  simpa only [Readout.eval, List.foldl_append, P, q] using (hM _).mp hmem

private theorem padded_extension {X : Set Sequence} (hX : BHV.IsNowhereDense X) :
    ∃ (k : ℕ) (M : Readout Bool Word), 0 < k ∧
      (∀ q, (M.label q).length = k) ∧
      ∀ (w : Word) (S : Sequence), S ∈ X →
        pref S (w ++ M.eval w).length ≠ w ++ M.eval w := by
  obtain ⟨M, hM⟩ := hX
  let k := (Finset.univ.sup fun q => (M.label q).length) + 1
  have hk (q : Fin M.states) : (M.label q).length ≤ k :=
    (Finset.le_sup (f := fun r => (M.label r).length) (Finset.mem_univ q)).trans (Nat.le_succ _)
  let out (q : Fin M.states) := M.label q ++ List.replicate (k - (M.label q).length) false
  let R : Readout Bool Word := ⟨M.states, M.start, M.step, out⟩
  have hR (q : Fin R.states) : (R.label q).length = k := by
    change (out q).length = k
    simp only [out, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (hk q)
  refine ⟨k, R, Nat.succ_pos _, hR, ?_⟩
  intro w S hS he
  let q := w.foldl M.step M.start
  let v := List.replicate (k - (M.label q).length) false
  have h : pref S ((w ++ M.eval w).length + v.length) = (w ++ M.eval w) ++ v := by
    simpa only [R, out, Readout.eval, q, v, List.append_assoc, List.length_append,
      Nat.add_assoc] using he
  rw [pref_add_window] at h
  have h' := congrArg (List.take (w ++ M.eval w).length) h
  apply hM w S hS
  have hxlen : (pref S (w ++ M.eval w).length).length = (w ++ M.eval w).length := by
    simp [pref]
  rwa [List.take_left' hxlen, List.take_left] at h'

private theorem count_excluding_word (u : Word) {k : ℕ} (hu : u.length = k) :
    languageCount {v : Word | v ≠ u} k = 2 ^ k - 1 := by
  classical
  let f : Fin k → Bool := fun i => u.get ⟨i.val, by simpa only [hu] using i.isLt⟩
  have hf : List.ofFn f = u := by
    subst k
    exact List.ofFn_get u
  calc
    languageCount {v : Word | v ≠ u} k = (Finset.univ.erase f).card := by
      unfold languageCount
      congr 1
      apply Finset.ext
      intro x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
        Set.mem_ofPred_eq]
      constructor
      · intro h hx
        exact h (congrArg List.ofFn hx |>.trans hf)
      · intro h hx
        exact h (List.ofFn_inj.mp (hx.trans hf.symm))
    _ = 2 ^ k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ f)]
      simp

private theorem window_avoids_padded {X : Set Sequence} {S : Sequence} (hS : S ∈ X)
    (k : ℕ) (M : Readout Bool Word) (hlen : ∀ q, (M.label q).length = k)
    (hM : ∀ (w : Word) (S : Sequence), S ∈ X →
      pref S (w ++ M.eval w).length ≠ w ++ M.eval w) (i : ℕ) :
    window S i k ≠ M.eval (pref S i) := by
  intro h
  have he : (pref S i ++ M.eval (pref S i)).length = i + k := by
    simp only [List.length_append, pref, List.length_ofFn]
    exact congrArg (i + ·) (hlen ((pref S i).foldl M.step M.start))
  apply hM (pref S i) S hS
  rw [he, pref_add_window, h]

private theorem windows_mem_avoiding_language {X : Set Sequence} {S : Sequence} (hS : S ∈ X)
    (k : ℕ) (hk : 0 < k) (M : Readout Bool Word) (hlen : ∀ q, (M.label q).length = k)
    (hM : ∀ (w : Word) (S : Sequence), S ∈ X →
      pref S (w ++ M.eval w).length ≠ w ++ M.eval w) (m r i : ℕ) (hr : r < k) :
    window S i (k * m + r) ∈ blockLanguage hk (fun q => {v : Word | v ≠ M.label q})
      (fun q w => w.foldl M.step q) true ((pref S i).foldl M.step M.start) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.mul_zero, zero_add, mem_blockLanguage_short _ _ _ _ _ _ (by simpa [window] using hr)]
    exact Or.inl rfl
  | succ m ih =>
    rw [show k * (m + 1) + r = k + (k * m + r) by rw [Nat.mul_succ]; omega, window_add,
      append_mem_blockLanguage _ _ _ _ _ _ _ (by simp [window])]
    refine ⟨window_avoids_padded hS k M hlen hM i, ?_⟩
    simpa only [pref_add_window S i k, List.foldl_append] using ih (i + k)

/-- A nowhere dense class has a regular cover whose exponential growth is strictly below
binary growth (BHV Theorem 4.3). -/
theorem regularEntropy_lt_one_of_nowhereDense {X : Set Sequence} (hX : BHV.IsNowhereDense X) :
    regularEntropy X < 1 := by
  obtain ⟨k, M, hk, hlen, hM⟩ := padded_extension hX
  let allowed (q : Fin M.states) : Set Word := {v | v ≠ M.label q}
  let next (q : Fin M.states) (u : Word) := u.foldl M.step q
  let A := blockLanguage hk allowed next true M.start
  have hcover : X ⊆ infinitelyOftenClass A := by
    intro S hS n
    refine ⟨n, le_rfl, ?_⟩
    have h := windows_mem_avoiding_language hS k hk M hlen hM (n / k) (n % k) 0
      (Nat.mod_lt n hk)
    rwa [Nat.div_add_mod, show pref S 0 = [] by simp [pref], List.foldl_nil,
      show window S 0 n = pref S n by simp [window, pref]] at h
  have hcounts (q : Fin M.states) : languageCount (allowed q) k = 2 ^ k - 1 :=
    count_excluding_word (M.label q) (hlen q)
  have hk2 : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hpos : 0 < 2 ^ k - 1 := Nat.sub_pos_of_lt hk2
  have hbound := entropy_blockLanguage_le hk allowed next true (2 ^ k - 1) hpos
    (fun q => (hcounts q).le) M.start
  refine ((regularEntropy_le_of_cover (isRegular_blockLanguage hk allowed next true M.start)
    hcover).trans hbound).trans_lt ?_
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hpos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ))
    (by exact_mod_cast Nat.sub_lt (by omega : 0 < 2 ^ k) (by decide : 0 < 1) :
      ((2 ^ k - 1 : ℕ) : ℝ) < (2 : ℝ) ^ k)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact (div_lt_one (by exact_mod_cast hk)).mpr hlog


end
end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- Regular entropy below one is equivalent to finite-state nowhere density (BHV Theorem 4.3). -/
theorem regularEntropyNowhereDense_holds : regularEntropyNowhereDenseStatement := by
  intro X
  refine ⟨fun h => ?_, regularEntropy_lt_one_of_nowhereDense⟩
  obtain ⟨A, hreg, hX, hA⟩ := exists_regular_cover_of_entropy_lt h
  apply nowhereDense_of_regular_everywhere (isRegular_prefixClosure hreg)
    (hX.trans (infinitelyOften_subset_everywhere_prefixClosure A))
  simpa only [← regularPrefixEntropy_holds A hreg] using hA

/-- A single sequence is generic exactly at regular entropy one (BHV Corollary 4.4). -/
theorem genericRegularEntropy_holds : genericRegularEntropyStatement := by
  intro S
  have he := genericAvoidsNowhereDense_holds S
  have hreg := regularEntropyNowhereDense_holds {S}
  constructor
  · intro h
    apply le_antisymm (regularEntropy_bounds {S}).2
    exact le_of_not_gt (fun hn => (he.mp h {S} (hreg.mp hn)) rfl)
  · intro h
    apply he.mpr
    intro X hX hS
    have hle := regularEntropy_mono (Set.singleton_subset_iff.mpr hS)
    rw [h] at hle
    exact (not_lt_of_ge hle) ((regularEntropyNowhereDense_holds X).mpr hX)

/-- A class containing a generic sequence has regular entropy one (BHV Corollary 4.5). -/
theorem classGenericRegularEntropy_holds : classGenericRegularEntropyStatement := by
  rintro X ⟨S, hS, hg⟩
  apply le_antisymm (regularEntropy_bounds X).2
  rw [← (genericRegularEntropy_holds S).mp hg]
  exact regularEntropy_mono (Set.singleton_subset_iff.mpr hS)

/-- Saturation is equivalent to regular entropy one (BHV Corollary 4.6). -/
theorem saturatedRegularEntropy_holds : saturatedRegularEntropyStatement := by
  intro S
  exact (genericRegularEntropy_holds S).symm.trans (generic_iff_saturated S)


end Agafonov.FSD.BHV
