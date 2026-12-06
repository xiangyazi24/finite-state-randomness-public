module
public import Agafonov.Algthermo.AffineSelection
public import Agafonov.Algthermo.AffineTupleUniform
public import Agafonov.Algthermo.VectorInformation
public import Agafonov.Kamae1973.MarginalProfiles
public import Agafonov.Kamae1973.FiniteEntropy
public import Agafonov.Algthermo.AffineNormality
public import Agafonov.Kamae1973.Statements
public import Mathlib.Analysis.SpecialFunctions.Log.Base
@[expose] public section

/-!
# Finite affine orthogonality against deterministic masks

The finite context and information arguments follow Kamae–Weiss, Lemma O and the
compactness characterization of complete determinism.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators
noncomputable section

private def translatedForm (a : AffineForm) (j : ℕ) : AffineForm :=
  ⟨a.slope, a.positive, (a.slope : ℤ) * (j : ℤ) + a.offset⟩

private theorem translated_cell (a : AffineForm) (j t : ℕ) :
    (translatedForm a j).cell t = a.cell (t + j) := by
  simp only [AffineForm.cell, translatedForm, Int.natCast_add, Int.mul_add, Int.add_assoc]

private theorem translatedForm_injective (a : AffineForm) :
    Function.Injective (translatedForm a) := by
  intro j k H
  have E := congrArg AffineForm.offset H
  change (a.slope : ℤ) * (j : ℤ) + a.offset =
      (a.slope : ℤ) * (k : ℤ) + a.offset at E
  have hp : (a.slope : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt a.positive
  apply Int.ofNat_inj.mp
  apply (Int.mul_eq_mul_left_iff hp).mp
  omega

private def mergedForms {r L : ℕ} (f : Fin r → AffineForm) :
    Finset AffineForm :=
  Finset.univ.image fun ij : Fin r × Fin L => translatedForm (f ij.1) ij.2

private theorem mergedForms_slope {r L : ℕ} (f : Fin r → AffineForm) :
    ((mergedForms (L := L) f).image AffineForm.slope).card ≤
      (Finset.univ.image (fun i => (f i).slope)).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_image.mpr ⟨ij.1, Finset.mem_univ _, rfl⟩

private theorem mergedForms_usage {r L : ℕ} (f : Fin r → AffineForm)
    (g : AffineForm) :
    ((Finset.univ.filter fun ij : Fin r × Fin L =>
      translatedForm (f ij.1) ij.2 = g).image Prod.snd).card ≤ r := by
  classical
  let T := Finset.univ.filter fun ij : Fin r × Fin L =>
      translatedForm (f ij.1) ij.2 = g
  have hs : (T.image Prod.snd).card ≤ T.card := Finset.card_image_le
  have hf : T.card ≤ (Finset.univ : Finset (Fin r)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro ij _
      exact Finset.mem_univ _
    · intro ij hi kl hk F
      have h₁ := (Finset.mem_filter.mp (show ij ∈ T from hi)).2
      have h₂ := (Finset.mem_filter.mp (show kl ∈ T from hk)).2
      have H := h₁.trans h₂.symm
      rw [F] at H
      exact Prod.ext F (Fin.ext (translatedForm_injective (f kl.1) H))
  exact hs.trans (by simpa using hf)


private theorem translated_family_injective {r : ℕ}
    (f : Fin r → AffineForm) (hf : Function.Injective f) (j : ℕ) :
    Function.Injective (fun i => translatedForm (f i) j) := by
  intro i k e
  apply hf
  have hs : (f i).slope = (f k).slope := by
    have H := congrArg AffineForm.slope e
    exact H
  have ho := congrArg AffineForm.offset e
  change ((f i).slope : ℤ) * (j : ℤ) + (f i).offset =
    ((f k).slope : ℤ) * (j : ℤ) + (f k).offset at ho
  rw [hs] at ho
  have hd := Int.add_left_cancel ho
  cases fi : f i
  cases fk : f k
  simp only [fi, fk] at hs hd
  cases hs
  cases hd
  rfl

private def mergedIndex {r L : ℕ} (f : Fin r → AffineForm)
    (j : Fin L) (i : Fin r) : (mergedForms (L := L) f : Type) :=
  ⟨translatedForm (f i) j, Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

private theorem mergedIndex_injective {r L : ℕ} (f : Fin r → AffineForm)
    (hf : Function.Injective f) (j : Fin L) :
    Function.Injective (mergedIndex f j) := by
  intro i k e
  exact translated_family_injective f hf j (congrArg Subtype.val e)

private theorem mergedIndex_evaluation {r L b : ℕ} (f : Fin r → AffineForm)
    (x : ℕ → Fin b) (j : Fin L) (t : ℕ) :
    (fun i => x ((mergedIndex f j i).val.cell t)) =
      (fun i => x ((f i).cell (t + j))) := by
  funext i
  exact congrArg x (translated_cell (f i) j t)


private theorem product_law_centered_sum {A C : Type*} [Fintype A] [Fintype C]
    (p : A × C → ℝ) (q : C → ℝ) (d : ℝ)
    (u : A → ℝ) (v : C → ℝ)
    (prod_law : ∀ a c, p (a,c) = d * q c)
    (centered : ∑ a, u a = 0) :
    (∑ a, ∑ c, p (a,c) * (u a * v c)) = 0 := by
  calc
    (∑ a, ∑ c, p (a,c) * (u a * v c)) =
      ∑ a, u a * (d * ∑ c, q c * v c) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        rw [prod_law]
        ac_rfl
    _ = (∑ a, u a) * (d * ∑ c, q c * v c) := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [centered, zero_mul]


/-- Numbering the merged forms does not change the per-coordinate
use bound across translated windows. -/
private theorem numbered_merged_overlap {r L m : ℕ}
    (f : Fin r → AffineForm) (e : Fin m ≃ (mergedForms (L := L) f : Type))
    (a : Fin m) :
    ((Finset.univ : Finset (Fin L)).filter fun j =>
      a ∈ (Finset.univ : Finset (Fin r)).image
        (fun i => e.symm (mergedIndex f j i))).card ≤ r := by
  classical
  apply (Finset.card_le_card ?_).trans (mergedForms_usage f (e a).val)
  intro j hj
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
  have E : translatedForm (f i) j = (e a).val := by
    have F : mergedIndex f j i = e a := (e.symm_apply_eq.mp hi)
    exact congrArg Subtype.val F
  exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,E⟩, rfl⟩

/-- Every numbered merged form is an actual queried coordinate at
some offset in the window, with exact all-time address equality. -/
private theorem numbered_merged_representative {r L m b : ℕ}
    (f : Fin r → AffineForm) (e : Fin m ≃ (mergedForms (L := L) f : Type))
    (x : ℕ → Fin b) :
    ∃ rep : Fin m → Fin L × Fin r,
      ∀ t a, x ((e a).val.cell t) = x ((f (rep a).2).cell (t + (rep a).1.val)) := by
  classical
  have covers (a : Fin m) : ∃ ij : Fin r × Fin L, translatedForm (f ij.1) ij.2 = (e a).val := by
    obtain ⟨ij, _, H⟩ := Finset.mem_image.mp (e a).2
    exact ⟨ij,H⟩
  refine ⟨fun a => (Classical.choose (covers a)).swap, ?_⟩
  intro t a
  let ij := Classical.choose (covers a)
  have H : translatedForm (f ij.1) ij.2 = (e a).val := Classical.choose_spec (covers a)
  change x ((e a).val.cell t) = x ((f ij.1).cell (t + ij.2.val))
  rw [← H, translated_cell]

open Filter Topology
open scoped BigOperators

/-- The actual affine-window information bound on a common pinned limit profile. -/
private theorem affine_profile_window_bound
    {b h r : ℕ} (hb : 0 < b) (hr : 0 < r) (x : ℕ → Fin b)
    (joint : JointNormal h x) (f : Fin r → AffineForm)
    (hf : Function.Injective f)
    (hslope : (Finset.univ.image (fun i => (f i).slope)).card ≤ h)
    {B : Type*} [Fintype B] [DecidableEq B] (z : ℕ → B) (S : Set ℕ)
    (μ : BlockFamily ((Fin r → Fin b) × B))
    (hμ : IsLimitProfile (fun t => ((fun i => x ((f i).cell t)), z t)) S μ)
    (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (
      logarithmic_entropy (projected_law (fun c => μ.law 1 (fun _ => c)) Prod.fst) +
      logarithmic_entropy (projected_law (fun c => μ.law 1 (fun _ => c)) Prod.snd) -
      logarithmic_entropy (fun c => μ.law 1 (fun _ => c))) ≤
    (r : ℝ) * logarithmic_entropy (fun v : Fin (n + 1) → B =>
      ∑ u : Fin (n + 1) → (Fin r → Fin b), μ.law (n + 1) (fun j => (u j,v j))) := by
  classical
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let A := (mergedForms (L := n + 1) f : Type)
  let m := Fintype.card A
  let e : Fin m ≃ A := (Fintype.equivFin A).symm
  let : Nonempty (Fin m) := ⟨e.symm (mergedIndex f 0 ⟨0,hr⟩)⟩
  obtain ⟨rep, Rep⟩ := numbered_merged_representative f e x
  let u (t : ℕ) (i : Fin r) := x ((f i).cell t)
  let g (w : Fin (n + 1) → (Fin r → Fin b) × B) (a : Fin m) :=
    (w (rep a).1).1 (rep a).2
  let l : Filter ℕ := atTop ⊓ Filter.principal S
  let : l.NeBot := by
    dsimp [l]
    exact Nat.cofinite_eq_atTop ▸ hμ.1.cofinite_inf_principal_neBot
  have P (w : Fin (n + 1) → (Fin r → Fin b) × B) :
      Tendsto (frequency fun t =>
        (fun j : Fin (n + 1) => (u (t + j.val), z (t + j.val))) = w)
        l (𝓝 (μ.law (n + 1) w)) := by
    have E : (fun N => empiricalLaw (fun t => (u t,z t)) N (n + 1) w) =
        frequency (fun t =>
          (fun j : Fin (n + 1) => (u (t + j.val),z (t + j.val))) = w) :=
      funext fun N => sliding_empirical_eq_frequency (fun t => (u t,z t)) N (n + 1) w
    rw [← E]
    exact hμ.2 (n + 1) w
  have G (t : ℕ) :
      g (fun j : Fin (n + 1) => (u (t + j.val), z (t + j.val))) =
        fun a : Fin m => x ((e a).val.cell t) :=
    funext fun a => (Rep t a).symm
  have slopeCount :
      ((Finset.univ : Finset (Fin m)).image fun a => (e a).val.slope).card ≤ h := by
    apply le_trans _ ((mergedForms_slope (L := n + 1) f).trans hslope)
    apply Finset.card_le_card
    intro s hs
    obtain ⟨a, _, H⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨(e a).val, (e a).2, H⟩
  have forms : Function.Injective (fun a : Fin m => ((e a).val.slope,(e a).val.offset)) := by
    intro a a' H
    apply e.injective
    apply Subtype.ext
    have form_ext (p q : AffineForm) (hs : p.slope = q.slope) (ho : p.offset = q.offset) : p = q := by
      cases p
      cases q
      simp only at hs ho
      cases hs
      cases ho
      rfl
    exact form_ext _ _ (congrArg Prod.fst H) (congrArg Prod.snd H)
  have laws (w : Fin m → Fin b) :
      Tendsto (frequency fun t =>
        g (fun j : Fin (n + 1) => (u (t + j.val), z (t + j.val))) = w)
        atTop (𝓝 (1 / (Fintype.card (Fin b) : ℝ) ^ m)) := by
    simp only [G]
    simpa only [AffineForm.cell, Fintype.card_fin, one_div] using
      affine_tuple_uniform_of_grouped_words hb x joint (fun a : Fin m => (e a).val.slope)
        (fun a => (e a).val.offset) (fun a => (e a).val.positive) forms slopeCount w
  let embed (j : Fin (n + 1)) (i : Fin r) := e.symm (mergedIndex f j i)
  have emb (j : Fin (n + 1)) : Function.Injective (embed j) :=
    e.symm.injective.comp (mergedIndex_injective f hf j)
  have agree (t : ℕ) (j : Fin (n + 1)) :
      (fun i => g (fun k : Fin (n + 1) => (u (t + k.val), z (t + k.val))) (embed j i)) =
        u (t + j.val) := by
    rw [G]
    funext i
    change x ((e (e.symm (mergedIndex f j i))).val.cell t) = x ((f i).cell (t + j.val))
    rw [e.apply_symm_apply]
    exact congrFun (mergedIndex_evaluation f x j t) i
  have E := paired_sample_window_information_bound u z μ.law μ.prefix_consistent μ.shift_invariant
    (μ.nonneg _) (μ.normalized _) g l inf_le_left P laws embed emb (numbered_merged_overlap f e) agree
  have mask : samplePushforward (μ.law (n + 1)) (fun w j => (w j).2) =
      (fun v : Fin (n + 1) → B =>
        ∑ u' : Fin (n + 1) → (Fin r → Fin b), μ.law (n + 1) (fun j => (u' j,v j))) :=
    funext fun v => samplePushforward_block_snd _ _ v
  rw [mask] at E
  exact E

open Filter Topology
open scoped BigOperators

private theorem sample_average_eq_frequency_sum {C : Type*} [Fintype C]
    (y : ℕ → C) (g : C → ℝ) (N : ℕ) :
    ((∑ t ∈ Finset.range N, g (y t)) / (N : ℝ)) =
    ∑ a, g a * frequency (fun t => y t = a) N := by
  classical
  simp only [event_frequency_eq_sum, div_eq_mul_inv]
  simp only [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (y t)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem one_block_freq {C : Type*} [DecidableEq C] (y : ℕ → C) (a : C) (N : ℕ) :
    empiricalLaw y N 1 (fun _ => a) = frequency (fun t => y t = a) N := by
  have E := sliding_empirical_eq_frequency y N 1 (fun _ => a)
  change empiricalLaw y N 1 (fun _ => a) =
    frequency (fun t => (fun j : Fin 1 => y (t + j.val)) = fun _ => a) N at E
  rw [E]
  congr 1
  funext t
  apply propext
  constructor
  · intro H
    simpa using congrFun H (0 : Fin 1)
  · intro H
    funext j
    rw [Fin.eq_zero j]
    simpa using H

private theorem singleton_letter_sum {C : Type*} [Fintype C]
    (p : (Fin 1 → C) → ℝ) :
    (∑ a : C, p (fun _ => a)) = ∑ w, p w := by
  let e : C ≃ (Fin 1 → C) :=
    ⟨fun a _ => a, fun w => w 0, fun _ => rfl,
      fun w => funext fun j => congrArg w (Fin.eq_zero j).symm⟩
  exact e.sum_comp p

private theorem law_entropy_formula {C : Type*} [Fintype C] (p : C → ℝ) :
    logarithmic_entropy p = finiteLawEntropy p := by
  rw [logarithmic_entropy_eq_sum]
  rfl

private theorem fst_law_formula {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    projected_law p Prod.fst = finiteFstMarginal p := by
  classical
  funext a
  unfold projected_law finiteFstMarginal
  rw [Fintype.sum_prod_type]
  have E (a' : A) :
      (∑ b, if a' = a then p (a',b) else 0) =
      if a' = a then ∑ b, p (a',b) else 0 := by
    by_cases H : a' = a <;> simp [H]
  simp only [E, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem snd_law_formula {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    projected_law p Prod.snd = finiteSndMarginal p := by
  classical
  funext b
  unfold projected_law finiteSndMarginal
  rw [Fintype.sum_prod_type]
  simp

private theorem finiteOrthogonality_of_profile_facts
    (extract : ∀ {C : Type} [Fintype C] [DecidableEq C] (y : ℕ → C) (S : Set ℕ),
      S.Infinite → ∃ T : Set ℕ, T ⊆ S ∧ ∃ μ : BlockFamily C, IsLimitProfile y T μ)
    (mask_profile : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (x : ℕ → A) (z : ℕ → B) (T : Set ℕ) (μ : BlockFamily (A × B)),
      IsLimitProfile (fun t => (x t,z t)) T μ →
      ∃ ν : BlockFamily B, IsLimitProfile z T ν ∧
        ∀ n (v : Fin n → B), ν.law n v = ∑ u : Fin n → A, μ.law n (fun j => (u j,v j)))
    (nonneg_info : ∀ {A B : Type} [Fintype A] [Fintype B] (p : A × B → ℝ),
      (∀ c, 0 ≤ p c) → (∑ c, p c = 1) → 0 ≤ finiteMutualInformation p)
    (zero_info : ∀ {A B : Type} [Fintype A] [Fintype B] (p : A × B → ℝ),
      (∀ c, 0 ≤ p c) → (∑ c, p c = 1) → (finiteMutualInformation p = 0 ↔
        ∀ a b, p (a,b) = finiteFstMarginal p a * finiteSndMarginal p b)) :
    FiniteOrthogonalityStatement := by
  classical
  intro b h hb hh x joint k z hz r f hf slopeCount u v centered
  by_cases hr : r = 0
  · subst r
    have zero (w : Fin 0 → Fin b) : u w = 0 := by
      have H : u (default : Fin 0 → Fin b) = 0 := by simpa only [Fintype.sum_unique] using centered
      exact (congrArg u (Subsingleton.elim w default)).trans H
    simp only [zero, zero_mul, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds
  have rpos : 0 < r := Nat.pos_of_ne_zero hr
  have bpos : 0 < b := by omega
  let letter (t : ℕ) (i : Fin r) := x ((f i).cell t)
  let y (t : ℕ) := (letter t,z t)
  let obs (c : (Fin r → Fin b) × Fin k) := u c.1 * v c.2
  change Tendsto (fun N => (∑ t ∈ Finset.range N, obs (y t)) / (N : ℝ)) atTop (𝓝 0)
  apply tendsto_of_infinite_refinement
  intro S hS
  obtain ⟨T, TS, μ, hμ⟩ := extract y S hS
  obtain ⟨ν, hν, mask⟩ := mask_profile letter z T μ hμ
  let l : Filter ℕ := atTop ⊓ Filter.principal T
  let : l.NeBot := by
    dsimp [l]
    exact Nat.cofinite_eq_atTop ▸ hμ.1.cofinite_inf_principal_neBot
  let p (c : (Fin r → Fin b) × Fin k) := μ.law 1 (fun _ => c)
  have pn (c : (Fin r → Fin b) × Fin k) : 0 ≤ p c := μ.nonneg _ _
  have pm : ∑ c, p c = 1 := by
    change (∑ c, μ.law 1 (fun _ => c)) = 1
    rw [singleton_letter_sum]
    exact μ.normalized 1
  have bound (n : ℕ) : ((n + 1 : ℕ) : ℝ) * finiteMutualInformation p ≤
      (r : ℝ) * ν.blockEntropy (n + 1) := by
    have B := affine_profile_window_bound bpos rpos x joint f hf slopeCount z T μ hμ n
    change ((n + 1 : ℕ) : ℝ) *
      (logarithmic_entropy (projected_law p Prod.fst) +
        logarithmic_entropy (projected_law p Prod.snd) - logarithmic_entropy p) ≤ _ at B
    simp only [law_entropy_formula, fst_law_formula, snd_law_formula] at B
    have M : (fun w => ∑ a : Fin (n + 1) → Fin r → Fin b,
        μ.law (n + 1) (fun j => (a j, w j))) = ν.law (n + 1) :=
      funext fun w => (mask (n + 1) w).symm
    rw [M] at B
    exact B
  have Iz : finiteMutualInformation p = 0 := by
    apply le_antisymm _ (nonneg_info p pn pm)
    have R : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr rpos
    have le (n : ℕ) :
        finiteMutualInformation p / (r : ℝ) ≤ ν.blockEntropy (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      apply (div_le_div_iff₀ R (Nat.cast_pos.mpr (Nat.succ_pos n))).2
      simpa only [mul_comm] using bound n
    have H : finiteMutualInformation p / (r : ℝ) ≤ ν.entropyRate := le_ciInf le
    rw [hz T ν hν] at H
    exact (div_le_iff₀ R).mp H |>.trans_eq (zero_mul _)
  have prod := (zero_info p pn pm).mp Iz
  have prof (c : (Fin r → Fin b) × Fin k) :
      Tendsto (frequency fun t => y t = c) l (𝓝 (p c)) := by
    have F : (fun N => empiricalLaw y N 1 (fun _ => c)) =
        frequency (fun t => y t = c) := funext (one_block_freq y c)
    rw [← F]
    exact hμ.2 1 _
  have tuple_uniform (a : Fin r → Fin b) :
      Tendsto (frequency fun t => letter t = a) atTop
        (𝓝 ((1 : ℝ) / (b : ℝ) ^ r)) := by
    let : Nonempty (Fin r) := ⟨⟨0,rpos⟩⟩
    have inj : Function.Injective (fun i => ((f i).slope,(f i).offset)) := by
      intro i j H
      apply hf
      have form_ext (p q : AffineForm) (hs : p.slope = q.slope) (ho : p.offset = q.offset) : p = q := by
        cases p
        cases q
        simp only at hs ho
        cases hs
        cases ho
        rfl
      exact form_ext _ _ (congrArg Prod.fst H) (congrArg Prod.snd H)
    simpa only [letter, AffineForm.cell, Fintype.card_fin, one_div] using
      affine_tuple_uniform_of_grouped_words bpos x joint (fun i => (f i).slope)
        (fun i => (f i).offset) (fun i => (f i).positive) inj slopeCount a
  have uniform (a : Fin r → Fin b) : finiteFstMarginal p a = (1 : ℝ) / (b : ℝ)^r := by
    have L := tendsto_observed_profile y Prod.fst a l p prof
    have H : samplePushforward p Prod.fst a = finiteFstMarginal p a :=
      congrFun (fst_law_formula p) a
    rw [H] at L
    exact tendsto_nhds_unique L ((tuple_uniform a).mono_left (show l ≤ atTop from inf_le_left))
  have sumzero : (∑ c, obs c * p c) = 0 := by
    rw [Fintype.sum_prod_type]
    simpa only [obs, mul_comm] using
      product_law_centered_sum p (finiteSndMarginal p) ((1 : ℝ) / (b : ℝ)^r) u v
        (fun a c => by rw [prod, uniform]) centered
  refine ⟨T, TS, hμ.1, ?_⟩
  have E : (fun N => (∑ t ∈ Finset.range N, obs (y t)) / (N : ℝ)) =
      (fun N => ∑ c, obs c * frequency (fun t => y t = c) N) :=
    funext (sample_average_eq_frequency_sum y obs)
  rw [E, ← sumzero]
  exact tendsto_finite_correlation obs prof

/-- Finite-order affine tests have vanishing centered correlation with
every finite-valued completely deterministic mask. -/
theorem finiteOrthogonality : FiniteOrthogonalityStatement := by
  classical
  apply finiteOrthogonality_of_profile_facts
  · intro C _ _ y S hS
    exact Agafonov.exists_isLimitProfile_subset y S hS
  · intro A B _ _ _ _ x z T μ hμ
    refine ⟨Kamae1973.secondMarginal μ,
      (Kamae1973.pair_limit_implies_marginals x z T μ hμ).2, ?_⟩
    intro n v
    exact Kamae1973.secondMarginal_law μ n v
  · intro A B _ _ p h0 h1
    exact Agafonov.finiteMutualInformation_nonneg p h0 h1
  · intro A B _ _ p h0 h1
    exact Agafonov.finiteMutualInformation_eq_zero_iff p h0 h1

end

end Agafonov.Algthermo
