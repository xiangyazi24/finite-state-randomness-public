module
public import Agafonov.Algthermo.Affine.IdentityWindowLimits
public import Agafonov.Algthermo.Affine.WindowVectors
@[expose] public section

/-!
# Rescaling affine windows

The affine-family entropy bound uses one interior dilation family for each
form after changing its clock, translating the sample and enlarging the
window by its fixed offset margin.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- The finite joint entropy of a family of affine windows is bounded by the
sum of the entropies of its singleton form windows on the same sample. -/
theorem conditionalBits_affineWindowRows_le_forms {A : Type*} (z : ℕ → A)
    (F : List AffineForm) (D : Finset ℕ) (R N : ℕ) :
    conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N ≤
      ∑ j : Fin F.length,
        conditionalBits (affineWindowRows z [F.get j] D R N) (affineWindowActivity D N) N := by
  let v (t : ℕ) (j : Fin F.length) (s : WindowSlot D R) := affineWindowVector z F D R N t (s,j)
  have hjoint (s t : ℕ) : affineWindowRows z F D R N s = affineWindowRows z F D R N t ↔ v s = v t := by
    rw [affineWindowRows_eq_iff_vector]
    constructor
    · intro h
      exact funext (fun j => funext (fun k => congrFun h (k,j)))
    · intro h
      funext p
      rcases p with ⟨k,j⟩
      exact congrFun (congrFun h j) k
  have hone (j : Fin F.length) (s t : ℕ) : v s j = v t j ↔
      affineWindowRows z [F.get j] D R N s = affineWindowRows z [F.get j] D R N t := by
    rw [affineWindowRows_eq_iff_vector]
    constructor
    · intro h
      funext p
      rcases p with ⟨k,l⟩
      obtain rfl : l = 0 := by
        apply Fin.ext
        have hl := l.isLt
        change l.val < 1 at hl
        change l.val = 0
        omega
      exact congrFun h k
    · intro h
      funext k
      exact congrFun h (k,0)
  rw [conditionalBits_congr_observations _ v _ _ hjoint]
  refine (conditionalBits_vector_le v _ N).trans_eq ?_
  exact Finset.sum_congr rfl (fun j _ => conditionalBits_congr_observations _ _ _ _ (hone j))

/-- Multiplication by the slope is the embedding of the old dilations in the
rescaled identity window. -/
def positiveDilationEmbedding (f : AffineForm) : ℕ ↪ ℕ :=
  ⟨fun a => f.slope*a, (show StrictMono (fun a : ℕ => f.slope*a) from
    fun _ _ h => Nat.mul_lt_mul_of_pos_left h f.positive).injective⟩

/-- The dilation family for a singleton affine window represented as an
identity window. -/
def rescaledWindowDilations (f : AffineForm) (D : Finset ℕ) : Finset ℕ :=
  D.map (positiveDilationEmbedding f)

/-- Rescaling does not change the size of the dilation family. -/
theorem rescaledWindowDilations_card (f : AffineForm) (D : Finset ℕ) :
    (rescaledWindowDilations f D).card = D.card := Finset.card_map (positiveDilationEmbedding f)

/-- At the multiplied horizon, the activated slopes are exactly the
images of the originally activated slopes. -/
theorem rescaledWindow_activity (f : AffineForm) (D : Finset ℕ) (N t : ℕ) :
    (affineWindowActivity D N t).map (positiveDilationEmbedding f) =
      identityActivity (rescaledWindowDilations f D) (f.slope*N) t := by
  ext b
  simp only [identityActivity, affineWindowActivity, rescaledWindowDilations, Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨a,⟨ha,hN⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,by simpa [positiveDilationEmbedding, Nat.mul_assoc] using Nat.mul_le_mul_left f.slope hN⟩
  · rintro ⟨⟨a,ha,rfl⟩,hb⟩
    refine ⟨a,⟨ha,?_⟩,rfl⟩
    have h : f.slope*(a*t) ≤ f.slope*N := by simpa [positiveDilationEmbedding, Nat.mul_assoc] using hb
    by_contra! hN
    exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left hN f.positive)

/-- Outside these parameter positions, affinely rescaling with the fixed
translation leaves every activity decision unchanged. -/
def rescaledWindowActivityExceptions (D : Finset ℕ) (K N : ℕ) : Finset ℕ :=
  D.biUnion fun a => (Finset.Icc 1 N).filter fun t => a*t ≤ N ∧ N < a*(t+K)

/-- A translation by `K` changes at most `K` activity decisions for each dilation. -/
theorem rescaledWindowActivityExceptions_card (D : Finset ℕ) (K N : ℕ)
    (hD : ∀ a ∈ D, 0 < a) : (rescaledWindowActivityExceptions D K N).card ≤ D.card*K := by
  unfold rescaledWindowActivityExceptions
  calc
    _ ≤ ∑ a ∈ D, ((Finset.Icc 1 N).filter fun t => a*t ≤ N ∧ N < a*(t+K)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ D, K := by
      apply Finset.sum_le_sum
      intro a ha
      have hsub : ((Finset.Icc 1 N).filter fun t => a*t ≤ N ∧ N < a*(t+K)) ⊆
          Finset.Ioc (N/a-K) (N/a) := by
        intro t ht
        obtain ⟨ht,h₁,h₂⟩ := Finset.mem_filter.mp ht
        have hstart := (Finset.mem_Icc.mp ht).1
        have hlo : t ≤ N/a := (Nat.le_div_iff_mul_le (hD a ha)).mpr (by simpa [Nat.mul_comm] using h₁)
        have hhi : N/a < t+K := by
          apply (Nat.div_lt_iff_lt_mul (hD a ha)).mpr
          simpa [Nat.mul_comm] using h₂
        exact Finset.mem_Ioc.mpr ⟨by omega,hlo⟩
      have H := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at H
      omega
    _ = _ := by simp

/-- Outside the exceptional set the shifted and unshifted source activity
sets agree exactly. -/
theorem rescaledWindowActivity_eq_of_good (D : Finset ℕ) (K N t : ℕ)
    (ht : t ∈ Finset.Icc 1 N) (hbad : t ∉ rescaledWindowActivityExceptions D K N) :
    affineWindowActivity D N (t+K) = affineWindowActivity D N t := by
  ext a
  simp only [affineWindowActivity, Finset.mem_filter]
  refine and_congr_right fun ha => ⟨fun H => ?_,fun H => ?_⟩
  · exact (Nat.mul_le_mul_left a (Nat.le_add_right t K)).trans H
  · by_contra! h
    exact hbad (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨ht,H,h⟩⟩)

/-- Signed offset of the rescaled slot after translating the parameter. -/
def rescaledWindowOffset (f : AffineForm) (a c : ℕ) : ℤ :=
  (f.slope : ℤ)*c + f.offset + (f.slope : ℤ)*a*f.offset.natAbs

private theorem intCast_natAbs (b : ℤ) : (b.natAbs : ℤ) = |b| := by
  rcases le_total 0 b with h | h
  · rw [Int.ofNat_natAbs_of_nonneg h, abs_of_nonneg h]
  · rw [Int.ofNat_natAbs_of_nonpos h, abs_of_nonpos h]

/-- The translated offset is a valid slot of the enlarged identity window. -/
theorem rescaledWindowOffset_bounds (f : AffineForm) {a c R : ℕ}
    (ha : 0 < a) (hc : c < a*R) :
    0 ≤ rescaledWindowOffset f a c ∧
      (rescaledWindowOffset f a c).toNat < (f.slope*a)*(R+2*f.offset.natAbs) := by
  let K := f.offset.natAbs
  have hA : (1 : ℤ) ≤ f.slope := by exact_mod_cast (show 1 ≤ f.slope from f.positive)
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  have hAa : (1 : ℤ) ≤ (f.slope : ℤ)*a := by
    have h := mul_le_mul_of_nonneg_right hA (show (0 : ℤ) ≤ a from Int.natCast_nonneg a)
    linarith only [h,ha']
  have hK : (K : ℤ) ≤ (f.slope : ℤ)*a*K := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAa (Int.natCast_nonneg K)
  have hB₁ : -((K : ℕ) : ℤ) ≤ f.offset := by dsimp [K]; omega
  have hB₂ : f.offset ≤ (K : ℤ) := by dsimp [K]; omega
  have hnon : 0 ≤ rescaledWindowOffset f a c := by
    unfold rescaledWindowOffset
    change 0 ≤ (f.slope : ℤ)*c + f.offset + (f.slope : ℤ)*a*K
    have hc' : 0 ≤ (f.slope : ℤ)*c := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    linarith only [hc',hB₁,hK]
  refine ⟨hnon,?_⟩
  have hlt : (c : ℤ) < (a : ℤ)*R := by exact_mod_cast hc
  have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℤ) < f.slope by exact_mod_cast f.positive)
  have hcast := Int.toNat_of_nonneg hnon
  apply Int.ofNat_lt.mp
  push_cast
  rw [hcast]
  rw [← intCast_natAbs f.offset]
  unfold rescaledWindowOffset
  change (f.slope : ℤ)*c + f.offset + (f.slope : ℤ)*a*K < (f.slope : ℤ)*a*(R+2*K)
  nlinarith only [hmul,hB₂,hK]

/-- The signed affine address agrees with the rescaled natural address at the
translated parameter, including a negative original offset. -/
theorem rescaledWindow_cell (f : AffineForm) {a c R : ℕ} (ha : 0 < a) (hc : c < a*R) (t : ℕ) :
    f.cell (a*(t+f.offset.natAbs)+c) =
      (f.slope*a)*t + (rescaledWindowOffset f a c).toNat := by
  have hnon := (rescaledWindowOffset_bounds f ha hc).1
  have hcast := Int.toNat_of_nonneg hnon
  unfold AffineForm.cell
  have he : (f.slope : ℤ)*((a*(t+f.offset.natAbs)+c : ℕ) : ℤ) + f.offset =
      (((f.slope*a)*t + (rescaledWindowOffset f a c).toNat : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    rw [← intCast_natAbs f.offset]
    unfold rescaledWindowOffset
    ring
  rw [he,Int.toNat_natCast]

/-- On the good source parameters the rescaled identity rows determine the
singleton affine rows at the translated source parameters. -/
theorem rescaledWindow_rows_determine {A : Type*} (z : ℕ → A) (f : AffineForm) (D : Finset ℕ)
    (R N s t : ℕ) (hD : ∀ a ∈ D, 0 < a)
    (hs : s ∈ Finset.Icc 1 N) (ht : t ∈ Finset.Icc 1 N)
    (hs' : s ∉ rescaledWindowActivityExceptions D f.offset.natAbs N)
    (ht' : t ∉ rescaledWindowActivityExceptions D f.offset.natAbs N)
    (h : identityWindowRows z (rescaledWindowDilations f D) (R+2*f.offset.natAbs) (f.slope*N) s =
      identityWindowRows z (rescaledWindowDilations f D) (R+2*f.offset.natAbs) (f.slope*N) t) :
    affineWindowRows z [f] D R N (s+f.offset.natAbs) =
      affineWindowRows z [f] D R N (t+f.offset.natAbs) := by
  classical
  have hV := (identityWindowRows_eq_iff z _ _ _ _ _).mp h
  apply (affineWindowRows_eq_iff_vector z _ _ _ _ _ _).mpr
  funext p
  rcases p with ⟨⟨a,c⟩,j⟩
  obtain rfl : j = 0 := by
    apply Fin.ext
    have hj := j.isLt
    change j.val < 1 at hj
    change j.val = 0
    omega
  have ha := hD a.val a.property
  have hb := (rescaledWindowOffset_bounds f ha c.isLt).2
  have ha' : f.slope*a.val ∈ rescaledWindowDilations f D :=
    Finset.mem_map.mpr ⟨a.val,a.property,rfl⟩
  obtain ⟨i,hi⟩ := identityWindowIndex_surj ha' hb
  have hObs := congrFun hV i
  have hactive (m : ℕ) (hm : m ∈ Finset.Icc 1 N)
      (hm' : m ∉ rescaledWindowActivityExceptions D f.offset.natAbs N) :
      (f.slope*a.val)*m ≤ f.slope*N ↔ a.val*(m+f.offset.natAbs) ≤ N := by
    have hcut := Finset.ext_iff.mp (rescaledWindowActivity_eq_of_good D f.offset.natAbs N m hm hm') a.val
    simp only [affineWindowActivity, Finset.mem_filter, a.property, true_and] at hcut
    rw [Nat.mul_assoc]
    refine Iff.trans ⟨fun h => ?_,Nat.mul_le_mul_left f.slope⟩ hcut.symm
    by_contra! hbad
    exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left hbad f.positive)
  have H : ∀ m, m ∈ Finset.Icc 1 N → m ∉ rescaledWindowActivityExceptions D f.offset.natAbs N →
      identityWindowLetter z (rescaledWindowDilations f D) (R+2*f.offset.natAbs) (f.slope*N) m i =
        affineWindowVector z [f] D R N (m+f.offset.natAbs) (⟨a,c⟩,0) := by
    intro m hm hm'
    simp only [identityWindowLetter, identityWindowAddress, hi, affineWindowVector,
      List.get_cons_zero, hactive m hm hm', rescaledWindow_cell f ha c.isLt]
  exact (H s hs hs').symm.trans (hObs.trans (H t ht ht'))

private theorem sampleEntropy_shift_le {A C : Type*} (x : ℕ → A) (c : ℕ → C) (K N : ℕ) :
    sampleConditionalBitSum (Finset.Icc 1 N) x c ≤
      sampleConditionalBitSum (Finset.Icc 1 N) (fun t => x (t+K)) (fun t => c (t+K)) +
      (2 * (K : ℝ)) * ((Real.log ((N : ℝ)+1)+1)/Real.log 2) := by
  classical
  let S := Finset.Icc 1 N
  let shift : ℕ ↪ ℕ := ⟨fun n => n+K, fun _ _ h => Nat.add_right_cancel h⟩
  let T := S.map shift
  let U := S ∩ T
  have hTS (t : ℕ) : t ∈ T ↔ K < t ∧ t ≤ N+K := by
    unfold T
    rw [Finset.mem_map]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
      change K < n+K ∧ n+K ≤ N+K
      omega
    · rintro ⟨hlo,hhi⟩
      exact ⟨t-K,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by change t-K+K=t; omega⟩
  have hUS : U ⊆ S := Finset.inter_subset_left
  have hUT : U ⊆ T := Finset.inter_subset_right
  have hSL : S \ U ⊆ Finset.Icc 1 K := by
    intro t ht
    obtain ⟨htS,htU⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp htS
    have htT : t ∉ T := fun h => htU (Finset.mem_inter.mpr ⟨htS,h⟩)
    have H := mt (hTS t).mpr htT
    exact Finset.mem_Icc.mpr ⟨hlo,by omega⟩
  have hTR : T \ U ⊆ Finset.Ioc N (N+K) := by
    intro t ht
    obtain ⟨htT,htU⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨hlo,hhi⟩ := (hTS t).mp htT
    have htS : t ∉ S := fun h => htU (Finset.mem_inter.mpr ⟨h,htT⟩)
    have H : ¬ (1 ≤ t ∧ t ≤ N) := mt Finset.mem_Icc.mpr htS
    exact Finset.mem_Ioc.mpr ⟨by omega,hhi⟩
  have hSLc : (S \ U).card ≤ K := (Finset.card_le_card hSL).trans_eq (by simp)
  have hTRc : (T \ U).card ≤ K := (Finset.card_le_card hTR).trans_eq (by rw [Nat.card_Ioc]; omega)
  have hSc : S.card = N := by simp [S]
  have hTc : T.card = N := (Finset.card_map shift).trans hSc
  have H := (abs_le.mp (abs_sampleConditionalBitSum_compare S T U hUS hUT x x c c N hSc.le hTc.le
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl))).2
  have he : 0 ≤ (Real.log ((N : ℝ)+1)+1)/Real.log 2 := by
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ)+1 by
      linarith only [Nat.cast_nonneg (α := ℝ) N])
    linarith only [hlog]
  have H' := H.trans (mul_le_mul_of_nonneg_right
    (show ((S \ U).card : ℝ) + (T \ U).card ≤ 2 * (K : ℝ) by
      exact_mod_cast (show (S \ U).card+(T \ U).card ≤ 2*K by omega)) he)
  change sampleConditionalBitSum S x c ≤ sampleConditionalBitSum S (x ∘ shift) (c ∘ shift) + _
  rw [← sampleConditionalBitSum_map S shift x c]
  exact (sub_le_iff_le_add.mp H').trans_eq (add_comm _ _)

private theorem sampleEntropy_restrict_abs_le {A C : Type*} (x : ℕ → A) (c : ℕ → C)
    (S T : Finset ℕ) (hTS : T ⊆ S) (N K : ℕ) (hS : S.card ≤ N) (hK : (S \ T).card ≤ K) :
    |sampleConditionalBitSum S x c - sampleConditionalBitSum T x c| ≤
      (K : ℝ)*((Real.log ((N : ℝ)+1)+1)/Real.log 2) := by
  have hT := (Finset.card_le_card hTS).trans hS
  have H := abs_sampleConditionalBitSum_compare S T T hTS (Finset.Subset.refl _) x x c c N hS hT
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
  simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero] at H
  refine H.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) ?_)
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ)+1 by
    linarith only [Nat.cast_nonneg (α := ℝ) N])
  linarith only [hlog]

private theorem sampleEntropy_of_determined_outcome {A B C : Type*} (S : Finset ℕ) (N : ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (x : ℕ → A) (y : ℕ → B) (c : ℕ → C)
    (h : ∀ s ∈ S, ∀ t ∈ S, y s = y t → x s = x t) :
    sampleConditionalBitSum S x c ≤ sampleConditionalBitSum S y c := by
  have H := sampleConditionalBitSum_congr S y (fun n => (x n,y n)) c c
    (fun _ _ _ _ => Iff.rfl) (fun s hs t ht => by
      simp only [Prod.mk.injEq]
      exact ⟨fun ⟨hc,hy⟩ => ⟨hc,h s hs t ht hy,hy⟩,fun ⟨hc,_,hy⟩ => ⟨hc,hy⟩⟩)
  rw [H, sampleConditionalBitSum_prod]
  exact le_add_of_nonneg_right (sampleConditionalBitSum_nonneg_on N S hS _ _)

private theorem identityWindow_bigSample_eq {A : Type*} (z : ℕ → A) (f : AffineForm)
    (D : Finset ℕ) (R N : ℕ) (hD : ∀ a ∈ D, 0 < a) :
    sampleConditionalBitSum (Finset.Icc 1 (f.slope*N))
        (identityWindowRows z (rescaledWindowDilations f D) R (f.slope*N))
        (identityActivity (rescaledWindowDilations f D) (f.slope*N)) =
      sampleConditionalBitSum (Finset.Icc 1 N)
        (identityWindowRows z (rescaledWindowDilations f D) R (f.slope*N))
        (identityActivity (rescaledWindowDilations f D) (f.slope*N)) := by
  classical
  let x := identityWindowRows z (rescaledWindowDilations f D) R (f.slope*N)
  let c := identityActivity (rescaledWindowDilations f D) (f.slope*N)
  let good (n : ℕ) := (c n).Nonempty
  have hsat (s t : ℕ) (h : c s = c t) : good s ↔ good t := by simp only [good,h]
  have hdet (s t : ℕ) (hb : ¬ good t) (h : c s = c t) : x s = x t := by
    have hs : ¬ good s := mt (hsat s t h).mp hb
    apply (identityWindowRows_eq_iff z _ _ _ _ _).mpr
    funext i
    have hi := (identityWindowIndex_mem (rescaledWindowDilations f D) R i).1
    have hnot (n : ℕ) (hn : ¬ good n) :
        ¬ (identityWindowIndex (rescaledWindowDilations f D) R i).1*n ≤ f.slope*N :=
      fun hN => hn ⟨_,Finset.mem_filter.mpr ⟨hi,hN⟩⟩
    simp only [identityWindowLetter, ite_eq_right (hnot s hs), ite_eq_right (hnot t hb)]
  have hsmall (n : ℕ) (hn : good n) : n ≤ N := by
    obtain ⟨b,hb⟩ := hn
    change b ∈ identityActivity (rescaledWindowDilations f D) (f.slope*N) n at hb
    rw [← rescaledWindow_activity f D N n] at hb
    obtain ⟨a,ha,_⟩ := Finset.mem_map.mp hb
    obtain ⟨haD,haN⟩ := Finset.mem_filter.mp ha
    calc
      n = 1*n := (one_mul n).symm
      _ ≤ a*n := Nat.mul_le_mul_right n (hD a haD)
      _ ≤ N := haN
  have hbig : N ≤ f.slope*N := calc
    N = 1*N := (one_mul N).symm
    _ ≤ f.slope*N := Nat.mul_le_mul_right N f.positive
  have hEq : (Finset.Icc 1 (f.slope*N)).filter good = (Finset.Icc 1 N).filter good := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h₁,_⟩,h⟩ => ⟨⟨h₁,hsmall n h⟩,h⟩,fun ⟨⟨h₁,h₂⟩,h⟩ => ⟨⟨h₁,h₂.trans hbig⟩,h⟩⟩
  change sampleConditionalBitSum _ x c = sampleConditionalBitSum _ x c
  calc
    sampleConditionalBitSum (Finset.Icc 1 (f.slope*N)) x c =
        sampleConditionalBitSum ((Finset.Icc 1 (f.slope*N)).filter good) x c :=
      sampleConditionalBitSum_filter_eq _ x c good (fun s _ t _ => hsat s t)
        (fun s _ t _ => hdet s t)
    _ = sampleConditionalBitSum ((Finset.Icc 1 N).filter good) x c := by rw [hEq]
    _ = sampleConditionalBitSum (Finset.Icc 1 N) x c :=
      (sampleConditionalBitSum_filter_eq _ x c good (fun s _ t _ => hsat s t)
        (fun s _ t _ => hdet s t)).symm

/-- A singleton affine row window is bounded by the corresponding rescaled
identity window, with only a fixed number of sample edits. -/
theorem rescaledWindow_finite_entropy_le {A : Type*} (z : ℕ → A) (f : AffineForm)
    (D : Finset ℕ) (R N : ℕ) (hD : ∀ a ∈ D, 0 < a) :
    (N : ℝ) * conditionalBits (affineWindowRows z [f] D R N) (affineWindowActivity D N) N ≤
    ((f.slope*N : ℕ) : ℝ) * conditionalBits
        (identityWindowRows z (rescaledWindowDilations f D) (R+2*f.offset.natAbs) (f.slope*N))
        (identityActivity (rescaledWindowDilations f D) (f.slope*N)) (f.slope*N) +
      ((2*f.offset.natAbs+2*f.offset.natAbs*D.card : ℕ) : ℝ) *
        ((Real.log ((N : ℝ)+1)+1)/Real.log 2) := by
  classical
  let K := f.offset.natAbs
  let S := Finset.Icc 1 N
  let B := rescaledWindowActivityExceptions D K N
  let U := S \ B
  let ε := (Real.log ((N : ℝ)+1)+1)/Real.log 2
  let x (n : ℕ) := affineWindowRows z [f] D R N (n+K)
  let c (n : ℕ) := affineWindowActivity D N (n+K)
  let y := identityWindowRows z (rescaledWindowDilations f D) (R+2*K) (f.slope*N)
  let d := identityActivity (rescaledWindowDilations f D) (f.slope*N)
  have hUS : U ⊆ S := Finset.sdiff_subset
  have hsize : S.card = N := by simp [S]
  have hcost : (S \ U).card ≤ D.card*K := by
    have hsub : S \ U ⊆ B := by
      intro t ht
      obtain ⟨hs,hU⟩ := Finset.mem_sdiff.mp ht
      by_contra hb
      exact hU (Finset.mem_sdiff.mpr ⟨hs,hb⟩)
    exact (Finset.card_le_card hsub).trans (rescaledWindowActivityExceptions_card D K N hD)
  have hx := (abs_le.mp (sampleEntropy_restrict_abs_le x c S U hUS N _ hsize.le hcost)).2
  have hy := (abs_le.mp (sampleEntropy_restrict_abs_le y d S U hUS N _ hsize.le hcost)).1
  have hmap (t : ℕ) (ht : t ∈ U) : (c t).map (positiveDilationEmbedding f) = d t := by
    obtain ⟨hs,hb⟩ := Finset.mem_sdiff.mp ht
    unfold c d
    rw [rescaledWindowActivity_eq_of_good D K N t hs hb]
    exact rescaledWindow_activity f D N t
  have hcontext (s : ℕ) (hs : s ∈ U) (t : ℕ) (ht : t ∈ U) : c s = c t ↔ d s = d t := by
    rw [← hmap s hs, ← hmap t ht]
    exact (Finset.map_injective (positiveDilationEmbedding f)).eq_iff.symm
  have hrecode : sampleConditionalBitSum U x c = sampleConditionalBitSum U x d :=
    sampleConditionalBitSum_congr U x x c d hcontext (fun s hs t ht => by
      simp only [Prod.mk.injEq,hcontext s hs t ht])
  have hdata : sampleConditionalBitSum U x d ≤ sampleConditionalBitSum U y d := by
    apply sampleEntropy_of_determined_outcome U N hUS x y d
    intro s hs t ht h
    obtain ⟨hs,hbs⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨ht,hbt⟩ := Finset.mem_sdiff.mp ht
    exact rescaledWindow_rows_determine z f D R N s t hD hs ht hbs hbt h
  have hshift := sampleEntropy_shift_le (affineWindowRows z [f] D R N) (affineWindowActivity D N) K N
  change sampleConditionalBitSum S (affineWindowRows z [f] D R N) (affineWindowActivity D N) ≤
    sampleConditionalBitSum S x c + (2 * (K : ℝ))*ε at hshift
  rw [← sampleConditionalBitSum_Icc, ← sampleConditionalBitSum_Icc, identityWindow_bigSample_eq _ _ _ _ _ hD]
  change sampleConditionalBitSum S _ _ ≤ sampleConditionalBitSum S y d + _
  rw [hrecode] at hx
  push_cast
  change _ ≤ sampleConditionalBitSum S y d + (2 * (K : ℝ) + 2 * K * D.card) * ε
  have hx' : sampleConditionalBitSum S x c - sampleConditionalBitSum U x d ≤
      (D.card : ℝ) * K * ε := by simpa only [Nat.cast_mul] using hx
  have hy' : -((D.card : ℝ) * K * ε) ≤
      sampleConditionalBitSum S y d - sampleConditionalBitSum U y d := by
    simpa only [Nat.cast_mul] using hy
  nlinarith only [hshift,hx',hy',hdata]

private theorem affineWindow_bounded_above {A : Type*} [Fintype A] (z : ℕ → A)
    (F : List AffineForm) (D : Finset ℕ) (R : ℕ) : atTop.IsBoundedUnder (· ≤ ·)
      (fun N => conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N) := by
  apply isBoundedUnder_of
  refine ⟨(Fintype.card ((WindowSlot D R × Fin F.length) → Option A) : ℝ) / Real.log 2,fun N => ?_⟩
  rw [conditionalBits_affineWindowRows_eq_vector]
  exact conditionalBits_le_card_div_log _ _ N

private theorem rescaledWindow_limsup_le {A : Type*} [Fintype A] (z : ℕ → A) (f : AffineForm)
    (D : Finset ℕ) (R : ℕ) (hD : ∀ a ∈ D, 0 < a) :
    limsup (fun N => conditionalBits (affineWindowRows z [f] D R N) (affineWindowActivity D N) N) atTop ≤
      (f.slope : ℝ) * limsup (fun N => conditionalBits
        (identityWindowRows z (rescaledWindowDilations f D) (R+2*f.offset.natAbs) N)
        (identityActivity (rescaledWindowDilations f D) N) N) atTop := by
  let g (N : ℕ) := conditionalBits (affineWindowRows z [f] D R N) (affineWindowActivity D N) N
  let p (N : ℕ) := conditionalBits
    (identityWindowRows z (rescaledWindowDilations f D) (R+2*f.offset.natAbs) N)
      (identityActivity (rescaledWindowDilations f D) N) N
  let K := 2*f.offset.natAbs+2*f.offset.natAbs*D.card
  let e (N : ℕ) := (K : ℝ)*((Real.log ((N : ℝ)+1)+1)/Real.log 2)/N
  let σ (N : ℕ) := f.slope*N
  have hσ : Tendsto σ atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun n hn => calc
      b ≤ n := hn
      _ = 1*n := (one_mul n).symm
      _ ≤ σ n := Nat.mul_le_mul_right n f.positive
  have hp : atTop.IsBoundedUnder (· ≤ ·) p :=
    affineWindow_bounded_above z [⟨1,Nat.zero_lt_one,0⟩] _ _
  have hg : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of ⟨0,fun N => conditionalBits_nonnegative _ _ N⟩
  have hlow : (atTop.map σ).IsBoundedUnder (· ≥ ·) p :=
    isBoundedUnder_of ⟨0,fun N => conditionalBits_nonnegative _ _ N⟩
  have hp' : atTop.IsBoundedUnder (· ≤ ·) (p ∘ σ) := by
    obtain ⟨b,hb⟩ := hp
    exact ⟨b,hσ.eventually hb⟩
  have hpoint : ∀ᶠ N in atTop, g N ≤ (f.slope : ℝ)*(p ∘ σ) N + 0 + e N := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    apply (mul_le_mul_iff_of_pos_left hN').mp
    simp only [e,add_zero,mul_add,mul_div_cancel₀ _ hN'.ne',Function.comp_apply]
    have H := rescaledWindow_finite_entropy_le z f D R N hD
    change (N : ℝ)*g N ≤ ((f.slope*N : ℕ) : ℝ)*p (σ N) + _ at H
    change (N : ℝ)*g N ≤ (N : ℝ)*((f.slope : ℝ)*p (σ N)) +
      (K : ℝ)*((Real.log ((N : ℝ)+1)+1)/Real.log 2)
    change (N : ℝ)*g N ≤ ((f.slope*N : ℕ) : ℝ)*p (σ N) +
      (K : ℝ)*((Real.log ((N : ℝ)+1)+1)/Real.log 2) at H
    rw [Nat.cast_mul] at H
    exact H.trans_eq (by ring)
  have he : Tendsto e atTop (𝓝 0) := by simpa only [Nat.cast_zero,add_zero,e] using tendsto_sampleEntropyEditBound K 0
  have H := limsup_le_affine_of_eventually_le_add (p ∘ σ) g e (Nat.cast_nonneg f.slope) hp' hg he hpoint
  rw [add_zero] at H
  exact H.trans (mul_le_mul_of_nonneg_left (hσ.limsup_comp_le_limsup hlow.isCobounded_flip hp) (Nat.cast_nonneg _))

private theorem limsup_affineWindow_family_le {A : Type*} [Fintype A] (z : ℕ → A)
    (F : List AffineForm) (D : Finset ℕ) (R : ℕ) (u : Fin F.length → ℝ)
    (hu : ∀ j, limsup (fun N => conditionalBits (affineWindowRows z [F.get j] D R N)
      (affineWindowActivity D N) N) atTop ≤ u j) :
    limsup (fun N => conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N)
      atTop ≤ ∑ j, u j := by
  let g (N : ℕ) := conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N
  let h (j : Fin F.length) (N : ℕ) := conditionalBits (affineWindowRows z [F.get j] D R N)
    (affineWindowActivity D N) N
  by_contra! hbad
  let ε := (limsup g atTop - ∑ j, u j) / ((F.length : ℝ)+1)
  have hp : 0 < (F.length : ℝ)+1 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) hp
  have he : ε * ((F.length : ℝ)+1) = limsup g atTop - ∑ j, u j := div_mul_cancel₀ _ hp.ne'
  have hbelow : atTop.IsBoundedUnder (· ≥ ·) g := isBoundedUnder_of ⟨0,fun N =>
    conditionalBits_nonnegative _ _ N⟩
  have hfreq := frequently_lt_of_lt_limsup hbelow.isCobounded_flip
    (sub_lt_self (limsup g atTop) (div_pos hε (by norm_num : (0 : ℝ) < 2)))
  have hhi : ∀ᶠ N in atTop, ∀ j, h j N < u j + ε / 2 := eventually_all.mpr fun j =>
    eventually_lt_of_limsup_lt ((hu j).trans_lt (lt_add_of_pos_right _ (by positivity)))
      (affineWindow_bounded_above z [F.get j] D R)
  obtain ⟨N, hlo, hhi⟩ := (hfreq.and_eventually hhi).exists
  have hsum := (conditionalBits_affineWindowRows_le_forms z F D R N).trans
    (Finset.sum_le_sum fun j _ => (hhi j).le)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change g N ≤ _ at hsum
  nlinarith only [hlo,hsum,he,hε]

private theorem rescaledWindow_interiors (C : PastContext) (f : AffineForm) (D E : Finset ℕ)
    (hED : E ⊆ D) (hD : ∀ a ∈ D, 0 < a) (hE : ∀ a ∈ E, IdentityUpperDilation C D a) :
    rescaledWindowDilations f E ⊆ rescaledWindowDilations f D ∧
      (∀ a ∈ rescaledWindowDilations f D, 0 < a) ∧
      ∀ a ∈ rescaledWindowDilations f E, IdentityUpperDilation C (rescaledWindowDilations f D) a := by
  refine ⟨Finset.map_subset_map.mpr hED,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    exact Nat.mul_pos f.positive (hD b hb)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨hm,hb⟩ := hE b hb
    refine ⟨dvd_mul_of_dvd_right hm _,fun p hp => ?_⟩
    obtain ⟨d,hd,he⟩ := hb p hp
    refine ⟨f.slope*d,Finset.mem_map.mpr ⟨d,hd,rfl⟩,?_⟩
    change ((f.slope*d : ℕ) : ℚ) = p.slope * ((f.slope*b : ℕ) : ℚ)
    rw [Nat.cast_mul,Nat.cast_mul,he]
    ring

/-- The infimum over windows is at most the value of any admissible window. -/
theorem truncatedEntropy_le_window {A : Type*} [Fintype A] (z : ℕ → A) (F : List AffineForm)
    (D : Finset ℕ) (hD : D.Nonempty) (hDP : ∀ a ∈ D, 0 < a) (R : ℕ) (hR : 0 < R) :
    truncatedEntropy z F ≤ limsup (fun N => conditionalBits (affineWindowRows z F D R N)
      (affineWindowActivity D N) N) atTop / ((R : ℝ)*D.card) := by
  classical
  unfold truncatedEntropy
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro v ⟨D',hD',_,R',_,rfl⟩
    apply div_nonneg _ (by positivity)
    exact le_limsup_of_frequently_le (Eventually.of_forall (fun N =>
      conditionalBits_nonnegative _ _ N)).frequently (affineWindow_bounded_above z F D' R')
  · exact ⟨D,hD,hDP,R,hR,rfl⟩

private theorem truncatedEntropy_le_context_mul {A : Type*} [Fintype A] (z : ℕ → A)
    (F : List AffineForm) (C : PastContext) :
    truncatedEntropy z F ≤ (∑ j : Fin F.length, ((F.get j).slope : ℝ)) *
      limsup (fun N => conditionalBits z (C.observe z N) N) atTop := by
  classical
  let S := ∑ j : Fin F.length, ((F.get j).slope : ℝ)
  let H := limsup (fun N => conditionalBits z (C.observe z N) N) atTop
  let L := Real.log (Fintype.card A : ℝ) / Real.log 2
  by_contra! hbad
  let ε := (truncatedEntropy z F - S*H)/2
  let : Nonempty A := ⟨z 0⟩
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))) (Real.log_nonneg (by norm_num))
  have hH : 0 ≤ H := le_limsup_of_frequently_le
    (Eventually.of_forall (fun N => conditionalBits_nonnegative z (C.observe z N) N)).frequently
    (isBoundedUnder_of ⟨_, fun N => conditionalBits_le_card_div_log z (C.observe z N) N⟩)
  let den := 4*(L+1)*(S+1)
  have hd : 0 < den := by dsimp [den]; positivity
  let δ := min (1/2 : ℝ) (ε/den)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hd)
  have hδ' : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hloss : S*(δ*L) ≤ ε/2 := by
    have H₁ := (le_div_iff₀ hd).mp (min_le_right (1/2 : ℝ) (ε/den))
    have H₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul (show L ≤ L+1 by linarith) (show S ≤ S+1 by linarith) hS (by linarith)) hδ.le
    dsimp only [den] at H₁
    nlinarith only [H₁,H₂,hε]
  obtain ⟨D,E,hD,hED,hDP,hcard,hE⟩ := exists_identityUpperDilation C δ hδ hδ'
  obtain ⟨B,hB⟩ := exists_identityUpperOffsetBound C
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
  have hEC : (E.card : ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card hED)
  have hdiff : ((D \ E).card : ℝ) + E.card = D.card := by
    rw [Finset.card_sdiff_of_subset hED]
    exact_mod_cast Nat.sub_add_cancel (Finset.card_le_card hED)
  have hbadD : ((D \ E).card : ℝ) ≤ δ*D.card := by linarith only [hdiff,hcard]
  let P := Real.log ((D.card*(C.cuts.card+1)+1 : ℕ) : ℝ) / Real.log 2
  let V := ((2*B*E.card : ℕ) : ℝ)*L+P
  let X := H+δ*L
  let K (j : Fin F.length) := (F.get j).offset.natAbs
  let Y (j : Fin F.length) := (2*(K j : ℝ))*D.card*X + V
  let T := ∑ j : Fin F.length, ((F.get j).slope : ℝ)*Y j
  have hden : 0 < ε/2 * (D.card : ℝ) := mul_pos (by positivity) hDpos
  obtain ⟨r,hr⟩ := exists_nat_gt (T / (ε/2*(D.card : ℝ)))
  let R := r+1
  have hR : 0 < R := Nat.succ_pos _
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have ha : 0 < (R : ℝ)*D.card := mul_pos hRp hDpos
  have htail := ((div_lt_iff₀ hden).mp hr).le.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show r ≤ R from Nat.le_succ r)) hden.le)
  let u (j : Fin F.length) := ((F.get j).slope : ℝ)*((R : ℝ)*D.card*X+Y j)
  have hu (j : Fin F.length) : limsup (fun N => conditionalBits (affineWindowRows z [F.get j] D R N)
      (affineWindowActivity D N) N) atTop ≤ u j := by
    let f := F.get j
    let D' := rescaledWindowDilations f D
    let E' := rescaledWindowDilations f E
    obtain ⟨hED',hDP',hE'⟩ := rescaledWindow_interiors C f D E hED hDP hE
    have hD' : D'.card = D.card := rescaledWindowDilations_card f D
    have hE'c : E'.card = E.card := rescaledWindowDilations_card f E
    have hdiff' : (D' \ E').card = (D \ E).card := by
      rw [Finset.card_sdiff_of_subset hED',Finset.card_sdiff_of_subset hED,hD',hE'c]
    refine (rescaledWindow_limsup_le z f D R hDP).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hdraft := identityUpper_limsup_bound z C D' E' (R+2*K j) B hED' hDP' hE' hB
    rw [hD',hE'c,hdiff'] at hdraft
    have hR' : (0 : ℝ) ≤ ((R+2*K j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEC hH) hR'
    have hlost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbadD hR') hL
    change _ ≤ (R : ℝ)*D.card*X+Y j
    have hdraft' :
        limsup (fun N => conditionalBits (identityWindowRows z D' (R+2*K j) N)
          (identityActivity D' N) N) atTop ≤
        ((R+2*K j : ℕ) : ℝ) * E.card * H +
          ((R+2*K j : ℕ) : ℝ) * (D \ E).card * L + V := by
      refine hdraft.trans_eq ?_
      dsimp only [V,P,L,H]
      push_cast
      ring
    change limsup (fun N => conditionalBits (identityWindowRows z D' (R+2*K j) N)
      (identityActivity D' N) N) atTop ≤ _
    dsimp only [Y,X]
    push_cast at hdraft' hmain hlost
    nlinarith only [hdraft',hmain,hlost]
  have hwindow := limsup_affineWindow_family_le z F D R u hu
  have hsum : (∑ j, u j) = S*((R : ℝ)*D.card*X)+T := by
    unfold u S T
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsum] at hwindow
  have hh := (truncatedEntropy_le_window z F D hD hDP R hR).trans ((div_le_iff₀ ha).mpr
    (show _ ≤ (S*H + ε)*((R : ℝ)*D.card) from by
      have hsmall := mul_le_mul_of_nonneg_left hloss ha.le
      dsimp only [X] at hwindow
      nlinarith only [hwindow,htail,hsmall]))
  dsimp only [ε] at hh
  linarith only [hh,hbad]

/-- Corollary B2 bounds the affine-family entropy by the slope sum times
the past entropy, with exactly the frozen truncated-window normalization. -/
theorem truncatedEntropy_le_slope_sum_mul_pastEntropy {A : Type*} [Fintype A]
    (z : ℕ → A) (F : List AffineForm) :
    truncatedEntropy z F ≤ ((F.map AffineForm.slope).sum : ℝ) * pastEntropy z := by
  let S := ∑ j : Fin F.length, ((F.get j).slope : ℝ)
  have hS : S = ((F.map AffineForm.slope).sum : ℝ) := by
    have hList : (List.ofFn F.get).map (fun f => (f.slope : ℝ)) =
        List.ofFn (fun j => ((F.get j).slope : ℝ)) := List.map_ofFn
    unfold S
    rw [← List.sum_ofFn, ← hList, List.ofFn_get]
    push_cast
    simp only [List.map_map, Function.comp_def]
  rw [← hS]
  let C₀ : PastContext := ⟨[],1,Nat.zero_lt_one,∅,by simp⟩
  by_cases hz : S = 0
  · have h := truncatedEntropy_le_context_mul z F C₀
    change truncatedEntropy z F ≤ S * _ at h
    rw [hz,zero_mul] at h ⊢
    exact h
  · have hSp : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Ne.symm hz)
    have h : truncatedEntropy z F / S ≤ pastEntropy z := by
      let : Nonempty PastContext := ⟨C₀⟩
      unfold pastEntropy
      apply le_ciInf
      intro C
      exact (div_le_iff₀ hSp).mpr (by simpa only [mul_comm] using truncatedEntropy_le_context_mul z F C)
    exact ((div_le_iff₀ hSp).mp h).trans_eq (mul_comm _ _)

end Agafonov.Algthermo.Affine
