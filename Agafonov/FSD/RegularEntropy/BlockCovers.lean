module
public import Agafonov.FSD.RegularEntropy.RegularCovers
@[expose] public section

/-!
# Regular covers specified by consecutive blocks

A finite buffer recognizes constraints on complete blocks. The counting
estimate gives the cover used in Bourke, Hitchcock and Vinodchandran
(2005), Theorem 4.3 and Lemma 6.4.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV Filter Topology
open scoped Classical

noncomputable section

/-- The control after a block decision, with a buffer for the unfinished block (BHV §4). -/
def BlockState (Q : Type) (k : ℕ) := Option (Q × {w : Word // w.length < k})

noncomputable local instance bufferFintype (k : ℕ) :
    Fintype {w : Word // w.length < k} := by
  let f (w : {w : Word // w.length < k}) : Σ n : Fin k, Fin n.val → Bool :=
    ⟨⟨w.val.length, w.property⟩, w.val.get⟩
  exact Fintype.ofInjective f (by
    intro w v h
    apply Subtype.ext
    have he := congrArg (fun x : Σ n : Fin k, Fin n.val → Bool => List.ofFn x.2) h
    simpa only [f, List.ofFn_get] using he)

/-- The block control is finite when its boundary state is finite (BHV §4). -/
noncomputable instance {Q : Type} [Fintype Q] (k : ℕ) : Fintype (BlockState Q k) :=
  inferInstanceAs (Fintype (Option (Q × {w : Word // w.length < k})))

/-- Starting a block preserves the control and empties the buffer (BHV §4). -/
def blockStart {Q : Type} {k : ℕ} (hk : 0 < k) (q : Q) : BlockState Q k :=
  some (q, ⟨[], hk⟩)

/-- A block readout tests a completed block before selecting the next control (BHV §4). -/
def blockStep {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) :
    BlockState Q k → Bool → BlockState Q k
  | none, _ => none
  | some (q, w), b =>
    let u := w.val ++ [b]
    if h : u.length < k then some (q, ⟨u, h⟩)
    else if u ∈ allowed q then blockStart hk (next q u) else none

/-- The language accepted from a block boundary with control `q` (BHV §4). -/
def blockLanguage {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (partialOK : Bool)
    (q : Q) : Set Word :=
  {w | (w.foldl (blockStep hk allowed next) (blockStart hk q)).elim false
    (fun p => partialOK || p.2.val.isEmpty) = true}

private theorem fold_blockStep_short {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (q : Q)
    (u : {w : Word // w.length < k}) (v : Word) (h : (u.val ++ v).length < k) :
    v.foldl (blockStep hk allowed next) (some (q, u)) = some (q, ⟨u.val ++ v, h⟩) := by
  induction v generalizing u with
  | nil =>
    change some (q, u) = some (q, ⟨u.val ++ [], h⟩)
    simp
  | cons b v ih =>
    have h' : (u.val ++ [b]).length < k := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega
    change v.foldl (blockStep hk allowed next) (blockStep hk allowed next (some (q, u)) b) = _
    have hs : blockStep hk allowed next (some (q, u)) b = some (q, ⟨u.val ++ [b], h'⟩) := by
      unfold blockStep
      exact dite_eq_left h'
    rw [hs]
    simpa only [List.append_assoc, List.singleton_append] using
      ih ⟨u.val ++ [b], h'⟩ (by simpa only [List.append_assoc, List.singleton_append] using h)

private theorem fold_blockStep_complete {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (q : Q)
    (u : Word) (hu : u.length = k) :
    u.foldl (blockStep hk allowed next) (blockStart hk q) =
      if u ∈ allowed q then blockStart hk (next q u) else none := by
  induction u using List.reverseRecOn with
  | nil => simp at hu; omega
  | append_singleton u b _ =>
    have h : u.length < k := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hu
      omega
    rw [List.foldl_append]
    have he := fold_blockStep_short hk allowed next q ⟨[], hk⟩ u
      (by simpa only [List.nil_append] using h)
    rw [show blockStart hk q = some (q, ⟨[], hk⟩) from rfl, he]
    change blockStep hk allowed next (some (q, ⟨u, h⟩)) b = _
    unfold blockStep
    exact dite_eq_right (show ¬ (u ++ [b]).length < k by omega)

private theorem fold_blockStep_none {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (w : Word) :
    w.foldl (blockStep hk allowed next) none = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

/-- Acceptance of a whole block followed by a word decomposes at the boundary (BHV §4). -/
theorem append_mem_blockLanguage {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (partialOK : Bool) (q : Q)
    (u v : Word) (hu : u.length = k) :
    u ++ v ∈ blockLanguage hk allowed next partialOK q ↔
      u ∈ allowed q ∧ v ∈ blockLanguage hk allowed next partialOK (next q u) := by
  simp only [blockLanguage, Set.mem_ofPred_eq, List.foldl_append,
    fold_blockStep_complete hk allowed next q u hu]
  by_cases h : u ∈ allowed q
  · simp [h]
  · simp [h, fold_blockStep_none]

/-- An unfinished block is accepted when incomplete blocks are allowed (BHV §4). -/
theorem mem_blockLanguage_short {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (partialOK : Bool) (q : Q)
    (u : Word) (hu : u.length < k) :
    u ∈ blockLanguage hk allowed next partialOK q ↔ partialOK = true ∨ u = [] := by
  have he := fold_blockStep_short hk allowed next q ⟨[], hk⟩ u
    (by simpa only [List.nil_append] using hu)
  simp [blockLanguage, blockStart, he]

/-- A finite-state condition on complete consecutive blocks is regular (BHV §4). -/
theorem isRegular_blockLanguage {Q : Type} [Fintype Q] {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (partialOK : Bool) (q : Q) :
    IsRegular (blockLanguage hk allowed next partialOK q) :=
  ⟨numberedReadout (blockStart hk q) (blockStep hk allowed next)
      (fun p => p.elim false (fun x => partialOK || x.2.val.isEmpty)),
    fun w => by rw [numberedReadout_eval]; rfl⟩

private theorem count_step {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (partialOK : Bool) (q : Q)
    (n B : ℕ) (hB : ∀ u : WordLayer (allowed q) k,
      languageCount (blockLanguage hk allowed next partialOK (next q u.val.val)) n ≤ B) :
    languageCount (blockLanguage hk allowed next partialOK q) (k + n) ≤
      languageCount (allowed q) k * B := by
  let L (r : Q) := blockLanguage hk allowed next partialOK r
  let f (w : WordLayer (L q) (k + n)) :
      Σ u : WordLayer (allowed q) k, WordLayer (L (next q u.val.val)) n := by
    let u := w.val.val.take k
    let v := w.val.val.drop k
    have hw : w.val.val.length = k + n := w.property
    have hu : u.length = k := by simp [u, List.length_take, hw]
    have hv : v.length = n := by simp [v, List.length_drop, hw]
    have hm : u ++ v ∈ L q := by
      simpa only [u, v, List.take_append_drop] using w.val.property
    have hsplit := (append_mem_blockLanguage hk allowed next partialOK q u v hu).mp hm
    exact ⟨⟨⟨u, hsplit.1⟩, hu⟩, ⟨⟨v, hsplit.2⟩, hv⟩⟩
  have hf : Function.Injective f := by
    intro w v h
    have he := congrArg
      (fun s : Σ u : WordLayer (allowed q) k, WordLayer (L (next q u.val.val)) n =>
        s.1.val.val ++ s.2.val.val) h
    exact Subtype.ext (Subtype.ext (by
      simpa only [f, List.take_append_drop] using he))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma, card_wordLayer] at hc
  refine hc.trans ?_
  calc
    _ ≤ ∑ _ : WordLayer (allowed q) k, B :=
      Finset.sum_le_sum fun u _ => by simpa only [card_wordLayer] using hB u
    _ = _ := by simp [card_wordLayer]

/-- Each consecutive complete block multiplies the possible word count by at most `B`
(BHV Theorem 4.3 and Lemma 6.4). -/
theorem count_blockLanguage {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (partialOK : Bool)
    (B : ℕ) (hB : ∀ q, languageCount (allowed q) k ≤ B) (m r : ℕ) (q : Q) :
    languageCount (blockLanguage hk allowed next partialOK q) (k * m + r) ≤
      B ^ m * 2 ^ r := by
  induction m generalizing q with
  | zero => simpa only [Nat.mul_zero, zero_add, pow_zero, one_mul] using
      languageCount_le_full (blockLanguage hk allowed next partialOK q) r
  | succ m ih =>
    rw [show k * (m + 1) + r = k + (k * m + r) by rw [Nat.mul_succ]; omega]
    calc
      _ ≤ languageCount (allowed q) k * (B ^ m * 2 ^ r) :=
        count_step hk allowed next partialOK q _ _ (fun u => ih (next q u.val.val))
      _ ≤ B ^ (m + 1) * 2 ^ r := by
        rw [pow_succ, mul_comm (B ^ m) B, mul_assoc]
        exact Nat.mul_le_mul_right _ (hB q)

/-- A uniform complete-block count yields the corresponding entropy bound when the cover
accepts only complete words; allowing the unfinished block changes the count by a bounded
factor (BHV Theorem 4.3 and Lemma 6.4). -/
theorem entropy_blockLanguage_le {Q : Type} {k : ℕ} (hk : 0 < k)
    (allowed : Q → Set Word) (next : Q → Word → Q) (partialOK : Bool)
    (B : ℕ) (hBpos : 0 < B) (hB : ∀ q, languageCount (allowed q) k ≤ B) (q : Q) :
    languageEntropy (blockLanguage hk allowed next partialOK q) ≤
      Real.logb 2 (B : ℝ) / (k : ℝ) := by
  let L := blockLanguage hk allowed next partialOK q
  have hlogB : 0 ≤ Real.logb 2 (B : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hBpos)
  have hv (n : ℕ) (hn : 0 < n) :
      Real.logb 2 (languageCount L n : ℝ) / (n : ℝ) ≤
        Real.logb 2 (B : ℝ) / (k : ℝ) + (k : ℝ) / (n : ℝ) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let m := n / k
    let r := n % k
    have hr : r < k := Nat.mod_lt _ hk
    have he : k * m + r = n := Nat.div_add_mod n k
    have hc := count_blockLanguage hk allowed next partialOK B hB m r q
    change languageCount L (k * m + r) ≤ _ at hc
    rw [he] at hc
    by_cases hz : languageCount L n = 0
    · simp only [hz, Nat.cast_zero, Real.logb_zero, zero_div]
      positivity
    have hp : (0 : ℝ) < languageCount L n := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp (by
      exact_mod_cast hc : (languageCount L n : ℝ) ≤ (B : ℝ) ^ m * (2 : ℝ) ^ r)
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hm : (m : ℝ) * k ≤ n := by
      exact_mod_cast (show m * k ≤ n by rw [Nat.mul_comm, ← he]; omega)
    have hlog' := mul_le_mul_of_nonneg_right hm hlogB
    have hr' : (r : ℝ) ≤ k := by exact_mod_cast hr.le
    apply (div_le_iff₀ hn').mpr
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    have hmain : (m : ℝ) * Real.logb 2 (B : ℝ) ≤ Real.logb 2 (B : ℝ) / k * n := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hk').mpr
      nlinarith only [hlog']
    linarith
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have heps : 0 < t - Real.logb 2 (B : ℝ) / k := sub_pos.mpr ht
  have htend : Tendsto (fun n : ℕ => (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hnat
  apply languageEntropy_le_of_eventual_logCount
  filter_upwards [htend.eventually (eventually_lt_nhds heps)] with n hn
  have hh := hv (n + 1) (Nat.succ_pos _)
  push_cast at hh
  linarith


end
end Agafonov.FSD.RegularEntropy
