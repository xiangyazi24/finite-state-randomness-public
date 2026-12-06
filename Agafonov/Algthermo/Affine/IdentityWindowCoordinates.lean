module
public import Agafonov.Algthermo.Affine.SampleEntropyStability
public import Agafonov.Algthermo.Affine.PullbackContexts
public import Agafonov.Algthermo.NormalOutput
public import Mathlib.Data.Finset.Sort
@[expose] public section

/-!
# Identity-window coordinates and finite residue samples

The ordered slots and the residue-sample comparison are shared by
Theorem A and Proposition B0. They use the frozen activity convention
on the parameter sample `[1,N]`.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- The identity-window coordinates, ordered first by dilation and then by offset. -/
def identityWindowKeys (D : Finset ℕ) (R : ℕ) : Finset (Lex (ℕ × ℕ)) :=
  D.biUnion fun a => (Finset.range (a * R)).image (fun c => toLex (a,c))

private theorem mem_identityWindowKeys (D : Finset ℕ) (R : ℕ) (p : ℕ × ℕ) :
    toLex p ∈ identityWindowKeys D R ↔ p.1 ∈ D ∧ p.2 < p.1 * R := by
  classical
  rcases p with ⟨a,c⟩
  constructor
  · intro h
    obtain ⟨b, hb, hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hm
    have he' : (b,d) = (a,c) := congrArg ofLex he
    rcases Prod.mk.inj he' with ⟨rfl,rfl⟩
    exact ⟨hb, Finset.mem_range.mp hd⟩
  · rintro ⟨ha,hc⟩
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨c,Finset.mem_range.mpr hc,rfl⟩⟩

noncomputable def identityWindowOrder (D : Finset ℕ) (R : ℕ) :
    Fin (identityWindowKeys D R).card ≃o identityWindowKeys D R :=
  (identityWindowKeys D R).orderIsoOfFin rfl

/-- The dilation and offset of the coordinate with the given lexicographic rank. -/
noncomputable def identityWindowIndex (D : Finset ℕ) (R : ℕ)
    (i : Fin (identityWindowKeys D R).card) : ℕ × ℕ :=
  ofLex (identityWindowOrder D R i).val

/-- Every ordered coordinate is an actual slot of the window. -/
theorem identityWindowIndex_mem (D : Finset ℕ) (R : ℕ) (i : Fin (identityWindowKeys D R).card) :
    (identityWindowIndex D R i).1 ∈ D ∧
      (identityWindowIndex D R i).2 < (identityWindowIndex D R i).1 * R := by
  apply (mem_identityWindowKeys D R _).mp
  simpa only [identityWindowIndex, toLex_ofLex] using (identityWindowOrder D R i).property

/-- Every original slot has a rank in the ordered window. -/
theorem identityWindowIndex_surj {D : Finset ℕ} {R a c : ℕ} (ha : a ∈ D) (hc : c < a * R) :
    ∃ i, identityWindowIndex D R i = (a,c) := by
  have hkey := (mem_identityWindowKeys D R (a,c)).mpr ⟨ha,hc⟩
  obtain ⟨i, hi⟩ := (identityWindowOrder D R).surjective ⟨toLex (a,c), hkey⟩
  exact ⟨i, congrArg (fun k : identityWindowKeys D R => ofLex k.val) hi⟩

/-- A preceding rank has smaller dilation or equal dilation and smaller offset. -/
theorem identityWindowIndex_lt {D : Finset ℕ} {R : ℕ} {j i : Fin (identityWindowKeys D R).card}
    (h : j < i) :
    (identityWindowIndex D R j).1 < (identityWindowIndex D R i).1 ∨
      (identityWindowIndex D R j).1 = (identityWindowIndex D R i).1 ∧
        (identityWindowIndex D R j).2 < (identityWindowIndex D R i).2 := by
  have hlex : toLex (identityWindowIndex D R j) < toLex (identityWindowIndex D R i) := by
    simpa only [identityWindowIndex, toLex_ofLex] using
      Subtype.coe_lt_coe.mpr ((identityWindowOrder D R).strictMono h)
  exact Prod.Lex.toLex_lt_toLex.mp hlex

/-- The physical address of a coordinate at the parameter `t`. -/
noncomputable def identityWindowAddress (D : Finset ℕ) (R : ℕ)
    (i : Fin (identityWindowKeys D R).card) (t : ℕ) : ℕ :=
  (identityWindowIndex D R i).1 * t + (identityWindowIndex D R i).2

/-- The activity set of the frozen truncated-window observation. -/
def identityActivity (D : Finset ℕ) (N t : ℕ) : Finset ℕ :=
  D.filter (fun a => a * t ≤ N)

/-- A window coordinate in the original activity convention. -/
noncomputable def identityWindowLetter {A : Type*} (z : ℕ → A)
    (D : Finset ℕ) (R N t : ℕ) (i : Fin (identityWindowKeys D R).card) : Option A :=
  if (identityWindowIndex D R i).1 * t ≤ N then some (z (identityWindowAddress D R i t)) else none

/-- The list observation in the frozen identity-window definition. -/
noncomputable def identityWindowRows {A : Type*} (z : ℕ → A)
    (D : Finset ℕ) (R N t : ℕ) : List (List (List (Option A))) :=
  D.toList.map fun a => (List.range (a * R)).map fun c =>
    [if a * t ≤ N then some (z ((⟨1, Nat.zero_lt_one, 0⟩ : AffineForm).cell (a * t + c))) else none]

private theorem identity_cell (n : ℕ) : (⟨1, Nat.zero_lt_one, 0⟩ : AffineForm).cell n = n := by
  simp [AffineForm.cell]

/-- Two list maps agree exactly when they agree on the list's entries. -/
theorem list_map_eq_iff_on_mem {A B : Type*} (f g : A → B) (L : List A) :
    L.map f = L.map g ↔ ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.map_cons, List.map_cons, List.cons.injEq, ih]
      constructor
      · rintro ⟨he, hrest⟩ b hb
        rcases List.mem_cons.mp hb with h | h
        · simpa only [h] using he
        · exact hrest b h
      · intro h
        exact ⟨h a (List.mem_cons_self), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- Enumerating the coordinates in lexicographic order preserves the entire
partition into identity-window observations. -/
theorem identityWindowRows_eq_iff {A : Type*} (z : ℕ → A) (D : Finset ℕ) (R N s t : ℕ) :
    identityWindowRows z D R N s = identityWindowRows z D R N t ↔
      (fun i => identityWindowLetter z D R N s i) = fun i => identityWindowLetter z D R N t i := by
  unfold identityWindowRows
  rw [list_map_eq_iff_on_mem]
  constructor
  · intro h
    funext i
    have hi := identityWindowIndex_mem D R i
    have ha := h (identityWindowIndex D R i).1 (Finset.mem_toList.mpr hi.1)
    have hc := (list_map_eq_iff_on_mem _ _ _).mp ha (identityWindowIndex D R i).2
      (List.mem_range.mpr hi.2)
    simpa only [List.cons.injEq, identity_cell, identityWindowLetter, identityWindowAddress, and_true]
      using hc
  · intro h a ha
    apply (list_map_eq_iff_on_mem _ _ _).mpr
    intro c hc
    obtain ⟨i, hi⟩ := identityWindowIndex_surj (Finset.mem_toList.mp ha) (List.mem_range.mp hc)
    have he := congrFun h i
    simpa only [identityWindowLetter, identityWindowAddress, hi, identity_cell, List.cons.injEq,
      and_true] using he

/-- Chain rule for the actual identity window on the `[1,N]` sample. -/
theorem identityWindow_chain {A : Type*} (z : ℕ → A) (D : Finset ℕ) (R N : ℕ) :
    (N : ℝ) * conditionalBits (identityWindowRows z D R N) (identityActivity D N) N =
      ∑ i : Fin (identityWindowKeys D R).card,
        sampleConditionalBitSum (Finset.Icc 1 N) (fun t => identityWindowLetter z D R N t i)
          (fun t => (identityActivity D N t, fun j : Fin i.val =>
            identityWindowLetter z D R N t ⟨j.val, j.isLt.trans i.isLt⟩)) := by
  rw [← sampleConditionalBitSum_Icc]
  rw [sampleConditionalBitSum_congr (Finset.Icc 1 N) (identityWindowRows z D R N)
    (fun t i => identityWindowLetter z D R N t i) (identityActivity D N) (identityActivity D N)
    (fun _ _ _ _ => Iff.rfl) (fun s _ t _ => by
      simp only [Prod.mk.injEq, identityWindowRows_eq_iff])]
  exact sampleConditionalBitSum_vector _ _ _

/-- Conditioning on a finer partition decreases empirical entropy. -/
theorem conditionalBits_antitone_of_refines {A B C : Type*} (x : ℕ → A)
    (fine : ℕ → B) (coarse : ℕ → C) (N : ℕ)
    (h : ∀ s t, fine s = fine t → coarse s = coarse t) :
    conditionalBits x fine N ≤ conditionalBits x coarse N := by
  classical
  let g (b : B) := if hb : ∃ s, fine s = b then coarse (Classical.choose hb) else coarse 0
  have hg : (fun t => g (fine t)) = coarse := by
    funext t
    have ht : ∃ s, fine s = fine t := ⟨t,rfl⟩
    unfold g
    rw [dite_eq_left ht]
    exact h _ _ (Classical.choose_spec ht)
  have H := empiricalBits_factor x fine g N
  rw [hg] at H
  exact H

/-- When the context already determines the residue, the sum of the entropies
on all residue fibers is exactly the full sample entropy. -/
theorem sampleConditionalBitSum_residue_split {A : Type*} (z : ℕ → A)
    (C : PastContext) (S : Finset ℕ) (N : ℕ) {a : ℕ} (ha : 0 < a) (hm : a ∣ C.modulus) :
    (∑ r ∈ Finset.range a, sampleConditionalBitSum (S.filter fun t => t % a = r) z (C.observe z N)) =
      sampleConditionalBitSum S z (C.observe z N) := by
  classical
  have hres {s t : ℕ} (h : C.observe z N s = C.observe z N t) : s % a = t % a := by
    have he := congrArg (fun v => v.1) h
    change s % C.modulus = t % C.modulus at he
    rw [← Nat.mod_mod_of_dvd s hm, ← Nat.mod_mod_of_dvd t hm, he]
  have he (s t : ℕ) : C.observe z N s = C.observe z N t ↔
      (s % a, C.observe z N s) = (t % a, C.observe z N t) :=
    ⟨fun h => Prod.ext (hres h) h, congrArg Prod.snd⟩
  have hsub : S.image (fun t => t % a) ⊆ Finset.range a := by
    intro r hr
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt t ha)
  rw [sampleConditionalBitSum_congr S z z (C.observe z N) (fun t => (t % a, C.observe z N t))
    (fun s _ t _ => he s t) (fun s _ t _ => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hc,hz⟩
        exact ⟨⟨hres hc,hc⟩,hz⟩
      · rintro ⟨⟨_,hc⟩,hz⟩
        exact ⟨hc,hz⟩), sampleConditionalBitSum_split]
  symm
  apply Finset.sum_subset hsub
  intro r _ hr
  have hf : S.filter (fun t => t % a = r) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hS,hmod⟩ := Finset.mem_filter.mp ht
    exact hr (Finset.mem_image.mpr ⟨t,hS,hmod⟩)
  simp [hf, sampleConditionalBitSum]

/-- Each full block of offsets visits every residue once. -/
theorem sum_identityWindow_offset_residues (a R : ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ Finset.range (a * R), g (c % a)) = (R : ℝ) * ∑ r ∈ Finset.range a, g r := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.add_comm (a * R) r, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]

/-- The physical address map of a positive dilation preserves and reflects
equality of parameters. -/
noncomputable def identityWindowEmbedding (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (i : Fin (identityWindowKeys D R).card) : ℕ ↪ ℕ :=
  ⟨identityWindowAddress D R i, (show StrictMono (identityWindowAddress D R i) from
    fun _ _ h => Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left h (hD _ (identityWindowIndex_mem D R i).1)) _).injective⟩

/-- Physical positions of the active coordinate after the finite guard. -/
noncomputable def identityWindowPhysicalSample (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (M N : ℕ) (i : Fin (identityWindowKeys D R).card) : Finset ℕ :=
  ((Finset.Icc 1 (N / (identityWindowIndex D R i).1)).filter fun t => M ≤ t).map
    (identityWindowEmbedding D R hD i)

/-- The active physical sample is the corresponding shifted residue class,
with the initial guard expressed as a lower bound on the physical position. -/
theorem mem_identityWindowPhysicalSample_iff (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (M N : ℕ) (i : Fin (identityWindowKeys D R).card) (t : ℕ) :
    let a := (identityWindowIndex D R i).1
    let c := (identityWindowIndex D R i).2
    t ∈ identityWindowPhysicalSample D R hD M N i ↔
      (c < t ∧ t ≤ N + c) ∧ t % a = c % a ∧ a * M + c ≤ t := by
  let a := (identityWindowIndex D R i).1
  let c := (identityWindowIndex D R i).2
  have ha : 0 < a := hD a (identityWindowIndex_mem D R i).1
  change _ ↔ (c < t ∧ t ≤ N + c) ∧ t % a = c % a ∧ a * M + c ≤ t
  unfold identityWindowPhysicalSample
  rw [Finset.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨hn, hM⟩ := Finset.mem_filter.mp hn
    obtain ⟨hp, hN⟩ := Finset.mem_Icc.mp hn
    have hmul : a * n ≤ N := by
      simpa only [Nat.mul_comm n a] using (Nat.le_div_iff_mul_le ha).mp hN
    have hpos : 0 < a * n := Nat.mul_pos ha hp
    have hnat : a * M ≤ a * n := Nat.mul_le_mul_left a hM
    change (c < a * n + c ∧ a * n + c ≤ N + c) ∧ (a * n + c) % a = c % a ∧
      a * M + c ≤ a * n + c
    refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
    rw [Nat.add_comm (a * n) c, Nat.add_mul_mod_self_left]
  · rintro ⟨⟨htc, htN⟩, hmod, htM⟩
    have hdiv : a ∣ t - c := (Nat.modEq_iff_dvd' htc.le).mp hmod.symm
    have hmem : t ∈ (Finset.Icc 1 (N / a)).image (fun n => a * n + c) := by
      rw [activeAffineSample_eq ha c]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨htc, htN⟩, hdiv⟩
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hmem
    refine ⟨n, Finset.mem_filter.mpr ⟨hn, ?_⟩, he⟩
    by_contra! h
    have hbad := Nat.mul_lt_mul_of_pos_left h ha
    omega

/-- An exact displaced context on the guarded physical sample and its nominal
context on the undisplaced residue class agree off the endpoint and cut neighborhoods. -/
theorem identityWindow_physical_nominal_error {A : Type*} (z : ℕ → A)
    (D : Finset ℕ) (R : ℕ) (hD : ∀ a ∈ D, 0 < a) (M N : ℕ)
    (i : Fin (identityWindowKeys D R).card) (C : AffinePastPartition) (B : ℕ)
    (hδ : ∀ q ∈ C.pairs, |q.2| ≤ (B : ℝ)) :
    let a := (identityWindowIndex D R i).1
    let c := (identityWindowIndex D R i).2
    let Q := insert (0 : ℝ) (insert 1 C.nominal.cuts)
    |sampleConditionalBitSum (identityWindowPhysicalSample D R hD M N i) z (C.observe z N) -
      sampleConditionalBitSum ((Finset.Icc 1 N).filter fun t => t % a = c % a)
        z (C.nominal.observe z N)| ≤
      ((a * M + 2 * c + 2 * Q.card * (2 * B + 1) : ℕ) : ℝ) *
        ((Real.log ((N : ℝ) + c + 1) + 1) / Real.log 2) := by
  classical
  let a := (identityWindowIndex D R i).1
  let c := (identityWindowIndex D R i).2
  let Q := insert (0 : ℝ) (insert 1 C.nominal.cuts)
  let E := phaseBoundaryPoints Q N B
  let S := identityWindowPhysicalSample D R hD M N i
  let T := (Finset.Icc 1 N).filter (fun t => t % a = c % a)
  let U := (S ∩ T) \ E
  have hUS : U ⊆ S := fun _ ht => (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht).1).1
  have hUT : U ⊆ T := fun _ ht => (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht).1).2
  have hmem (t : ℕ) : t ∈ S ↔ (c < t ∧ t ≤ N + c) ∧ t % a = c % a ∧ a * M + c ≤ t :=
    mem_identityWindowPhysicalSample_iff D R hD M N i t
  have hboundS : S ⊆ Finset.Icc 1 (N + c) := by
    intro t ht
    obtain ⟨⟨hle, hhi⟩, _⟩ := (hmem t).mp ht
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hboundT : T ⊆ Finset.Icc 1 (N + c) := by
    intro t ht
    obtain ⟨ht, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp ht
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hsize : (Finset.Icc 1 (N + c)).card = N + c := by rw [Nat.card_Icc]; omega
  have hsizeS := (Finset.card_le_card hboundS).trans_eq hsize
  have hsizeT := (Finset.card_le_card hboundT).trans_eq hsize
  have hleft : S \ U ⊆ Finset.Ioc N (N+c) ∪ E := by
    intro t ht
    obtain ⟨htS, htU⟩ := Finset.mem_sdiff.mp ht
    by_cases hE : t ∈ E
    · exact Finset.mem_union.mpr (Or.inr hE)
    · have htT : t ∉ T := fun hx => htU (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨htS,hx⟩,hE⟩)
      obtain ⟨⟨hlo,hhi⟩,hmod,_⟩ := (hmem t).mp htS
      have htN : ¬ t ≤ N := fun h => htT (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h⟩,hmod⟩)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_Ioc.mpr ⟨by omega,hhi⟩))
  have hright : T \ U ⊆ Finset.Icc 1 (a*M+c) ∪ E := by
    intro t ht
    obtain ⟨htT, htU⟩ := Finset.mem_sdiff.mp ht
    by_cases hE : t ∈ E
    · exact Finset.mem_union.mpr (Or.inr hE)
    · have htS : t ∉ S := fun hx => htU (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx,htT⟩,hE⟩)
      obtain ⟨htI,hmod⟩ := Finset.mem_filter.mp htT
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp htI
      have hle : t ≤ a*M+c := by
        by_contra! hg
        exact htS ((hmem t).mpr ⟨⟨by omega,by omega⟩,hmod,by omega⟩)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hlo,hle⟩))
  have hEc : E.card ≤ Q.card * (2 * B + 1) := phaseBoundaryPoints_card Q N B
  have hleftSize : (S \ U).card ≤ c + Q.card * (2 * B + 1) := by
    have H := (Finset.card_le_card hleft).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ioc] at H
    omega
  have hrightSize : (T \ U).card ≤ a*M+c + Q.card * (2 * B + 1) := by
    have H := (Finset.card_le_card hright).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at H
    omega
  have hcontext (s : ℕ) (hs : s ∈ U) (t : ℕ) (ht : t ∈ U) :
      C.observe z N s = C.observe z N t ↔ C.nominal.observe z N s = C.nominal.observe z N t :=
    exactPastObservation_eq_iff_nominal C.nominal C.pairs z N B s t rfl hδ
      (Finset.mem_filter.mp (hUT hs)).1 (Finset.mem_filter.mp (hUT ht)).1
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp ht).2
  have hcomp := abs_sampleConditionalBitSum_compare S T U hUS hUT z z
    (C.observe z N) (C.nominal.observe z N) (N+c) hsizeS hsizeT hcontext
    (fun s hs t ht => by simpa only [Prod.mk.injEq] using and_congr (hcontext s hs t ht) Iff.rfl)
  refine hcomp.trans ?_
  simp only [Nat.cast_add]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast (show (S \ U).card + (T \ U).card ≤
      a * M + 2 * c + 2 * Q.card * (2 * B + 1) by
        rw [Nat.mul_assoc 2 Q.card]
        omega)
  · have hlog : 0 ≤ Real.log ((N : ℝ) + c + 1) := Real.log_nonneg
      (by linarith only [show (0 : ℝ) ≤ N from Nat.cast_nonneg N, show (0 : ℝ) ≤ c from Nat.cast_nonneg c])
    exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))

/-- The lexicographic coordinate sum can be evaluated by dilation and offset. -/
theorem sum_identityWindowIndex (D : Finset ℕ) (R : ℕ) (g : ℕ × ℕ → ℝ) :
    (∑ i, g (identityWindowIndex D R i)) = ∑ a ∈ D, ∑ c ∈ Finset.range (a*R), g (a,c) := by
  classical
  let K := identityWindowKeys D R
  let block (a : ℕ) := (Finset.range (a*R)).image (fun c => toLex (a,c))
  have hd : (D : Set ℕ).PairwiseDisjoint block := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro t htA htB
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp htA
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp htB
    exact hab (congrArg (fun p => (ofLex p).1) (hc.trans hd.symm))
  calc
    _ = ∑ a : K, g (ofLex a.val) :=
      Fintype.sum_equiv (identityWindowOrder D R).toEquiv _ _ (fun _ => rfl)
    _ = ∑ a ∈ K, g (ofLex a) := by
      rw [← Finset.sum_attach K]
      rfl
    _ = ∑ a ∈ D, ∑ t ∈ block a, g (ofLex t) := Finset.sum_biUnion hd
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      unfold block
      exact Finset.sum_image (fun c _ d _ h => congrArg (fun p => (ofLex p).2) h)

end Agafonov.Algthermo.Affine
