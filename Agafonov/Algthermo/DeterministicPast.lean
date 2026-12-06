module
public import Agafonov.Algthermo.AffineSelection
public import Agafonov.Kamae1973.CompleteDeterminism
public import Agafonov.Kamae1973.EntropyIncrements
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.LiminfLimsup
public import Agafonov.Algthermo.AffineNormality
public import Agafonov.Kamae1973.Statements
public import Mathlib.Analysis.SpecialFunctions.Log.Base
@[expose] public section

/-!
# Deterministic sequences have zero affine past entropy

The finite context and information arguments follow Kamae–Weiss, Lemma O and the
compactness characterization of complete determinism.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators
noncomputable section

open scoped BigOperators

/-- The strict past translation by one more than a natural distance. -/
private def pastTranslation (j : ℕ) : PastForm :=
  ⟨1, -((j + 1 : ℕ) : ℚ), by decide, Or.inr ⟨rfl, neg_lt_zero.mpr (by exact_mod_cast Nat.succ_pos j)⟩⟩

private theorem translation_read {A : Type*} (z : ℕ → A) (j t : ℕ) :
    pastRead z (pastTranslation j) (t+j+1)=some (z t) := by
  have address : (1 : ℚ) * ((t+j+1 : ℕ) : ℚ) - ((j+1 : ℕ) : ℚ) = (t : ℚ) := by
    push_cast
    ring
  have before : (t : ℚ) < ((t+j+1 : ℕ) : ℚ) := by
    exact_mod_cast (show t<t+j+1 by omega)
  unfold pastRead
  simp only [pastTranslation, ← sub_eq_add_neg, address]
  simp
  simpa only [Nat.cast_add, Nat.cast_one] using before


/-- At a time too short for the requested displacement, the address is negative. -/
private theorem translation_read_none {A : Type*} (z : ℕ → A) (j t : ℕ)
    (short : t < j+1) :
    pastRead z (pastTranslation j) t=none := by
  have cast : (t : ℚ) < ((j+1 : ℕ) : ℚ) := by exact_mod_cast short
  have neg : ¬ 0 ≤ (t : ℚ) - ((j+1 : ℕ) : ℚ) :=
    not_le_of_gt (sub_neg.mpr cast)
  unfold pastRead
  simp only [pastTranslation, one_mul, ← sub_eq_add_neg, neg, false_and, and_false, ite_false]

/-- A time that has reached the displacement reads its precise translated symbol. -/
private theorem translation_read_at {A : Type*} (z : ℕ → A) (j t : ℕ)
    (long : j+1 ≤ t) :
    pastRead z (pastTranslation j) t=some (z (t-(j+1))) := by
  have teq : t-(j+1)+j+1=t := by omega
  exact (congrArg (pastRead z (pastTranslation j)) teq.symm).trans
    (translation_read z j (t-(j+1)))

/-- A window of the preceding symbols without extra residue or phase data. -/
private def consecutivePast (m : ℕ) : PastContext :=
  ⟨(List.range m).map pastTranslation, 1, by decide, ∅, by simp⟩


/-- Finite product coordinates for the exact observation. -/
private def finitePast {A : Type*} (z : ℕ→A) (m : ℕ) (t : ℕ) : Fin m→Option A :=
  fun i=>pastRead z (pastTranslation i.val) t

private theorem observe_finitePast {A : Type*} (z : ℕ→A) (m N t : ℕ) :
    (consecutivePast m).observe z N t=(0,0,List.ofFn (finitePast z m t)) := by
  unfold PastContext.observe
  simp only [consecutivePast,Nat.mod_one,Finset.filter_empty,Finset.card_empty,List.map_map]
  congr 2
  apply List.ext_getElem (by simp)
  intro i lo hi
  simp [finitePast]

private theorem finitePast_eq_iff {A : Type*} (z : ℕ→A) (m N t u : ℕ) :
    (consecutivePast m).observe z N t=(consecutivePast m).observe z N u ↔
      finitePast z m t=finitePast z m u := by
  rw [observe_finitePast,observe_finitePast]
  constructor
  · intro E
    have H := congrArg (fun p => p.2.2) E
    funext i
    change List.ofFn (finitePast z m t)=List.ofFn (finitePast z m u) at H
    have D := congrArg (fun l : List (Option A)=>l[i.val]?) H
    exact Option.some.inj (by simpa [List.getElem?_ofFn,i.isLt] using D)
  · intro E
    rw [E]

/-- Conditional counts depend only on the fibers of the observation,
not its codomain or encoding. -/
private theorem conditionalBits_fibers {A D E : Type*} (z : ℕ→A) (d : ℕ→D)
    (e : ℕ→E) (N : ℕ) (same : ∀ u t,d u=d t ↔ e u=e t) :
    conditionalBits z d N = conditionalBits z e N := by
  classical
  unfold conditionalBits
  dsimp only
  apply congrArg (fun x : ℝ=>x/(N:ℝ))
  apply Finset.sum_congr rfl
  intro t _
  have left : ((Finset.Icc 1 N).filter (fun u=>d u=d t)) =
      ((Finset.Icc 1 N).filter (fun u=>e u=e t)) := by
    ext u
    simp only [Finset.mem_filter,same]
  have right : ((Finset.Icc 1 N).filter (fun u=>d u=d t ∧ z u=z t)) =
      ((Finset.Icc 1 N).filter (fun u=>e u=e t ∧ z u=z t)) := by
    ext u
    simp only [Finset.mem_filter,same]
  rw [left,right]

private theorem conditionalBits_finitePast {A : Type*} (z : ℕ→A) (m N : ℕ) :
    conditionalBits z ((consecutivePast m).observe z N) N =
      conditionalBits z (finitePast z m) N :=
  conditionalBits_fibers z _ _ N (fun u t=>finitePast_eq_iff z m N u t)

private def sampleMass {A : Type*}
    (I : Finset ℕ) (z : ℕ → A) (a : A) (N : ℕ) : ℝ := by
  classical
  exact ((I.filter (fun t => z t = a)).card : ℝ) / N

private theorem sampleEntropy_eq {A : Type*} [Fintype A]
    (I : Finset ℕ) (z : ℕ → A) (N : ℕ) :
    finiteLawEntropy (fun a => sampleMass I z a N) =
      -(∑ t ∈ I, Real.log (sampleMass I z (z t) N)) / (N : ℝ) := by
  classical
  simp only [finiteLawEntropy, Real.negMulLog]
  have G (a : A) :
      -(sampleMass I z a N) * Real.log (sampleMass I z a N) =
        (∑ t ∈ I.filter (fun t => z t = a),
          -(Real.log (sampleMass I z (z t) N))) / (N : ℝ) := by
    rw [show (∑ t ∈ I.filter (fun t => z t = a),
          -(Real.log (sampleMass I z (z t) N))) =
        ∑ _ ∈ I.filter (fun t => z t = a), -(Real.log (sampleMass I z a N)) by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]]
    simp only [Finset.sum_const, nsmul_eq_mul, sampleMass]
    ring
  simp_rw [G]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_fiberwise I z]
  simp only [Finset.sum_neg_distrib]

/-- Exact finite entropy identity for the sample log-count formula. -/
private theorem conditionalBits_eq_sampleEntropy {A D : Type*}
    [Fintype A] [Fintype D]
    (z : ℕ → A) (obs : ℕ → D) (N : ℕ) :
    conditionalBits z obs N =
      (finiteLawEntropy (fun p : D × A =>
          sampleMass (Finset.Icc 1 N) (fun t => (obs t,z t)) p N) -
        finiteLawEntropy (fun a => sampleMass (Finset.Icc 1 N) obs a N)) /
        Real.log 2 := by
  classical
  let I := Finset.Icc 1 N
  by_cases Z : N=0
  · subst N
    simp [conditionalBits, sampleMass, finiteLawEntropy, Real.negMulLog]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero Z
  rw [sampleEntropy_eq, sampleEntropy_eq]
  unfold conditionalBits
  change (∑ t ∈ I, Real.logb 2 (((I.filter fun u => obs u = obs t).card : ℝ) /
          (I.filter fun u => obs u = obs t ∧ z u = z t).card)) / (N : ℝ) = _
  have term (t : ℕ) (ht : t ∈ I) :
        Real.logb 2 (((I.filter fun u => obs u = obs t).card : ℝ) /
          (I.filter fun u => obs u = obs t ∧ z u = z t).card) =
        (Real.log (sampleMass I obs (obs t) N) -
          Real.log (sampleMass I (fun u => (obs u,z u)) (obs t,z t) N)) / Real.log 2 := by
    have A : 0 < (I.filter fun u => obs u = obs t).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
    have D : 0 < (I.filter fun u => obs u = obs t ∧ z u = z t).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,rfl,rfl⟩⟩
    have hA : (0 : ℝ) < (I.filter fun u => obs u = obs t).card := by exact_mod_cast A
    have hD : (0 : ℝ) < (I.filter fun u => obs u = obs t ∧ z u = z t).card := by exact_mod_cast D
    unfold sampleMass Real.logb
    simp only [Prod.mk.injEq]
    rw [Real.log_div hA.ne' hD.ne', Real.log_div hA.ne' hN.ne',
      Real.log_div hD.ne' hN.ne']
    ring
  rw [Finset.sum_congr rfl term]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  ring


/-- Each contribution is the logarithm of a ratio at least one. -/
private theorem conditionalBits_nonneg {A D : Type*}
    (z : ℕ→A) (obs : ℕ→D) (N : ℕ) : 0≤conditionalBits z obs N := by
  classical
  unfold conditionalBits
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro t ht
  apply Real.logb_nonneg (by norm_num : (1 : ℝ)<2)
  let I := Finset.Icc 1 N
  have D : 0 < (I.filter fun u => obs u = obs t ∧ z u = z t).card :=
    Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl,rfl⟩⟩
  apply (one_le_div (Nat.cast_pos.mpr D)).2
  have S : I.filter (fun u => obs u=obs t ∧ z u=z t) ⊆
      I.filter (fun u => obs u=obs t) := by
    intro u hu
    obtain ⟨inI,he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨inI,he.1⟩
  exact_mod_cast Finset.card_le_card S


/-- The count of two matching shifted samples differs by at most
the width of the shift plus one. -/
private theorem shifted_sample_card (m N : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (same : ∀ t, m≤t → (P t ↔ Q t)) :
    let A := ((Finset.Icc 1 N).filter P).card
    let B := ((Finset.Ico m (m+N)).filter Q).card
    A≤B+(m+1) ∧ B≤A+(m+1) := by
  classical
  let A := (Finset.Icc 1 N).filter P
  let B := (Finset.Ico m (m+N)).filter Q
  have left : A \ B ⊆ (Finset.range m) ∪ {N} := by
    intro t ht
    obtain ⟨ha,notB⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨rangeA,pa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,upper⟩ := Finset.mem_Icc.mp rangeA
    by_cases lo : t<m
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr lo)
    · by_cases up : t<m+N
      · have mature : m≤t := by omega
        exact False.elim (notB (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨mature,up⟩,(same t mature).mp pa⟩))
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by omega))
  have right : B \ A ⊆ Finset.Ico (N+1) (m+N) ∪ {0} := by
    intro t ht
    obtain ⟨hb,notA⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨rangeB,qb⟩ := Finset.mem_filter.mp hb
    obtain ⟨low,upper⟩ := Finset.mem_Ico.mp rangeB
    by_cases up : N<t
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega,upper⟩)
    · by_cases t0 : t=0
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr t0)
      · exact False.elim (notA (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,(same t low).mpr qb⟩))
  have LB := (Finset.card_le_card left).trans (Finset.card_union_le _ _)
  have RB := (Finset.card_le_card right).trans (Finset.card_union_le _ _)
  simp only [Finset.card_range,Finset.card_singleton] at LB
  simp only [Nat.card_Ico,Finset.card_singleton] at RB
  have AB := Finset.card_le_card_sdiff_add_card (s:=A) (t:=B)
  have BA := Finset.card_le_card_sdiff_add_card (s:=B) (t:=A)
  change A.card≤B.card+(m+1) ∧ B.card≤A.card+(m+1)
  exact ⟨by omega,by omega⟩

/-- Normalized counts on the two windows have error at most
the shift width plus one divided by the common horizon. -/
private theorem shifted_sample_fraction (m N : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (same : ∀ t, m≤t → (P t ↔ Q t)) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) -
      (((Finset.Ico m (m+N)).filter Q).card : ℝ) / (N : ℝ)| ≤
      ((m+1 : ℕ) : ℝ) / (N : ℝ) := by
  have den : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div,abs_div,den]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have ⟨left,right⟩ := shifted_sample_card m N P Q same
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    exact_mod_cast (left.trans_eq (Nat.add_comm _ _))
  · apply sub_le_iff_le_add.mpr
    exact_mod_cast (right.trans_eq (Nat.add_comm _ _))

private theorem nat_range_countP_eq_card (q : ℕ→Bool) (N : ℕ) :
    (List.range N).countP q = ((Finset.range N).filter fun n => q n=true).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.countP_append,Finset.range_add_one,
      Finset.filter_insert]
    cases h : q N <;> simp [h, ih]

private theorem shifted_filter_card (m N : ℕ) (q : ℕ→Prop) [DecidablePred q] :
    ((Finset.Ico m (m+N)).filter (fun t => q (t-m))).card =
      ((Finset.range N).filter q).card := by
  let e : ℕ ↪ ℕ := ⟨fun j => m+j,fun i j h => Nat.add_left_cancel h⟩
  have E : (Finset.Ico m (m+N)).filter (fun t => q (t-m)) =
      ((Finset.range N).filter q).map e := by
    ext t
    constructor
    · intro ht
      obtain ⟨interval,hq⟩ := Finset.mem_filter.mp ht
      have ⟨lo,hi⟩ := Finset.mem_Ico.mp interval
      exact Finset.mem_map.mpr ⟨t-m, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hq⟩,show m+(t-m)=t by omega⟩
    · intro ht
      obtain ⟨i,hi,E⟩ := Finset.mem_map.mp ht
      have ⟨I,hi⟩ := Finset.mem_filter.mp hi
      have iN := Finset.mem_range.mp I
      change m+i=t at E
      have sub : t-m=i := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,sub.symm ▸ hi⟩
  rw [E,Finset.card_map]


/-- A finite block beginning at this tape index. -/
private def blockAt {A : Type*} (z : ℕ→A) (i n : ℕ) : Fin n→A :=
  fun j => z (i+j.val)

private def pastRecoding {A : Type*} {m : ℕ} (w : Fin m→A) : Fin m→Option A :=
  fun j => some (w j.rev)

private def jointRecoding {A : Type*} {m : ℕ} (w : Fin (m+1)→A) :
    (Fin m→Option A) × A :=
  (pastRecoding (fun i => w i.castSucc),w (Fin.last m))

private theorem pastRecoding_injective {A : Type*} (m : ℕ) :
    Function.Injective (pastRecoding (A:=A) (m:=m)) := by
  intro u v same
  funext j
  have E := congrFun same j.rev
  simpa [pastRecoding] using E

private theorem jointRecoding_injective {A : Type*} (m : ℕ) :
    Function.Injective (jointRecoding (A:=A) (m:=m)) := by
  intro u v same
  have B : (fun i : Fin m => u i.castSucc) = (fun i : Fin m => v i.castSucc) :=
    pastRecoding_injective (A:=A) m (congrArg Prod.fst same)
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact congrArg Prod.snd same
  · exact congrFun B k

private theorem finitePast_mature {A : Type*} (z : ℕ→A) (m t : ℕ) (mt : m≤t) :
    finitePast z m t = pastRecoding (blockAt z (t-m) m) := by
  funext j
  have lj : j.val+1≤t := by have J := j.isLt; omega
  unfold finitePast pastRecoding blockAt
  rw [translation_read_at z j.val t lj]
  congr 2
  have jl := j.isLt
  simp only [Fin.val_rev]
  omega

private theorem finiteJoint_mature {A : Type*} (z : ℕ→A) (m t : ℕ) (mt : m≤t) :
    (finitePast z m t,z t) = jointRecoding (blockAt z (t-m) (m+1)) := by
  unfold jointRecoding
  rw [finitePast_mature z m t mt]
  unfold blockAt
  simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_add_cancel mt]


private theorem wordSample_eq_card {A : Type*} [DecidableEq A]
    (z : ℕ→A) (N n : ℕ) (w : Fin n→A) :
    wordCount z (List.ofFn w) N =
      ((Finset.range N).filter fun i => blockAt z i n=w).card := by
  unfold wordCount
  rw [nat_range_countP_eq_card]
  congr 1
  ext i
  simp [prefixList,List.ofFn_injective.eq_iff]
  intro _
  rfl

/-- Generic normalized comparison for every genuine encoded atom. -/
private theorem aligned_sample_law {A D : Type*} [DecidableEq A]
    (z : ℕ→A) (obs : ℕ→D) (N m n : ℕ) (w : Fin n→A)
    (encode : (Fin n→A)→D) (injective : Function.Injective encode)
    (mature : ∀ t, m≤t → obs t=encode (blockAt z (t-m) n)) :
    |sampleMass (Finset.Icc 1 N) obs (encode w) N - empiricalLaw z N n w| ≤
      ((m+1 : ℕ) : ℝ)/(N : ℝ) := by
  classical
  have same (t : ℕ) (mt : m≤t) :
      (obs t=encode w) ↔ blockAt z (t-m) n=w := by
    rw [mature t mt]
    exact injective.eq_iff
  unfold sampleMass empiricalLaw
  rw [wordSample_eq_card,← shifted_filter_card m N (fun i => blockAt z i n=w)]
  exact shifted_sample_fraction m N _ _ same

private theorem aligned_past_law {A : Type*} [DecidableEq A]
    (z : ℕ→A) (N m : ℕ) (w : Fin m→A) :
    |sampleMass (Finset.Icc 1 N) (finitePast z m) (pastRecoding w) N -
      empiricalLaw z N m w| ≤ ((m+1 : ℕ) : ℝ)/(N : ℝ) :=
  aligned_sample_law z _ N m m w _ (pastRecoding_injective m) (finitePast_mature z m)

private theorem aligned_joint_law {A : Type*} [DecidableEq A]
    (z : ℕ→A) (N m : ℕ) (w : Fin (m+1)→A) :
    |sampleMass (Finset.Icc 1 N) (fun t => (finitePast z m t,z t)) (jointRecoding w) N -
      empiricalLaw z N (m+1) w| ≤ ((m+1 : ℕ) : ℝ)/(N : ℝ) :=
  aligned_sample_law z _ N m (m+1) w _ (jointRecoding_injective m) (finiteJoint_mature z m)

private theorem omitted_sample_law {A D : Type*}
    (z : ℕ→A) (obs : ℕ→D) (m n N : ℕ) (d : D)
    (encode : (Fin n→A)→D)
    (mature : ∀ t, m≤t → obs t=encode (blockAt z (t-m) n))
    (off : d ∉ Set.range encode) :
    sampleMass (Finset.Icc 1 N) obs d N ≤ ((m+1 : ℕ) : ℝ)/(N : ℝ) := by
  classical
  have same (t : ℕ) (mt : m≤t) : (obs t=d) ↔ False := by
    constructor
    · intro h
      rw [mature t mt] at h
      exact off ⟨_,h⟩
    · exact False.elim
  have B := shifted_sample_fraction m N (fun t=>obs t=d) (fun _=>False) same
  have E : |sampleMass (Finset.Icc 1 N) obs d N| ≤ ((m+1 : ℕ) : ℝ)/(N : ℝ) := by
    simpa [sampleMass] using B
  exact (le_abs_self _).trans E

/-- The limit mass for an observation alphabet enlarged by padding.
Atom values outside the genuine recoding have limit zero. -/
private def recodedLaw {U D : Type*} (encode : U→D) (law : U→ℝ) (d : D) : ℝ := by
  classical
  exact if H : d ∈ Set.range encode then law (Classical.choose H) else 0

private theorem recodedLaw_on {U D : Type*} (encode : U→D) (injective : Function.Injective encode)
    (law : U→ℝ) (u : U) :
    recodedLaw encode law (encode u)=law u := by
  classical
  let H : encode u ∈ Set.range encode := ⟨u,rfl⟩
  rw [recodedLaw,dite_eq_left H]
  exact congrArg law (injective (Classical.choose_spec H))

private theorem distance_aligned_limit {f g : ℕ→ℝ} (m : ℕ) (S : Set ℕ) (x : ℝ)
    (gap : ∀ N, |f N - g N| ≤ ((m+1 : ℕ) : ℝ)/(N : ℝ))
    (lim : Tendsto g (atTop ⊓ Filter.principal S) (𝓝 x)) :
    Tendsto f (atTop ⊓ Filter.principal S) (𝓝 x) := by
  have vanishes : Tendsto (fun N : ℕ => ((m+1 : ℕ) : ℝ)/(N : ℝ))
      (atTop ⊓ Filter.principal S) (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ((m+1 : ℕ) : ℝ)).mono_left inf_le_left
  have err : Tendsto (fun N => f N - g N) (atTop ⊓ Filter.principal S) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero (fun N=>abs_nonneg _) gap vanishes
  simpa only [sub_add_cancel,zero_add] using err.add lim

/-- Pointwise calibration under any sliding-law coordinate limit;
covers padding outcomes not in the image of the block encoding. -/
private theorem recoded_sample_limit {A D : Type*} [DecidableEq A]
    (z : ℕ→A) (obs : ℕ→D) (m n : ℕ)
    (encode : (Fin n→A)→D) (injective : Function.Injective encode)
    (mature : ∀ t, m≤t → obs t=encode (blockAt z (t-m) n))
    (S : Set ℕ) (law : (Fin n→A)→ℝ)
    (lim : ∀ w, Tendsto (fun N => empiricalLaw z N n w) (atTop ⊓ Filter.principal S)
      (𝓝 (law w))) (d : D) :
    Tendsto (fun N => sampleMass (Finset.Icc 1 N) obs d N)
      (atTop ⊓ Filter.principal S) (𝓝 (recodedLaw encode law d)) := by
  classical
  by_cases H : d ∈ Set.range encode
  · obtain ⟨w,rfl⟩ := H
    rw [recodedLaw_on encode injective law w]
    exact distance_aligned_limit m S _ (fun N => aligned_sample_law z obs N m n w
      encode injective mature) (lim w)
  · rw [recodedLaw,dite_eq_right H]
    have vanishes : Tendsto (fun N : ℕ => ((m+1 : ℕ) : ℝ)/(N : ℝ))
        (atTop ⊓ Filter.principal S) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ((m+1 : ℕ) : ℝ)).mono_left inf_le_left
    exact squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun N => omitted_sample_law z obs m n N d encode mature H) vanishes

private theorem sum_recoded_law {U D : Type*} [Fintype U] [Fintype D]
    (encode : U→D) (injective : Function.Injective encode) (law : U→ℝ)
    (f : ℝ→ℝ) (f0 : f 0=0) :
    (∑ d : D, f (recodedLaw encode law d))=∑ u : U, f (law u) := by
  classical
  let I := (Finset.univ : Finset U).image encode
  have outside (d : D) (off : d∉I) : f (recodedLaw encode law d)=0 := by
    have no : d∉Set.range encode := by
      rintro ⟨u,rfl⟩
      exact off (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [recodedLaw,dite_eq_right no,f0]
  calc
    _ = ∑ d ∈ I, f (recodedLaw encode law d) :=
      (Finset.sum_subset (Finset.subset_univ _) (fun d _ => outside d)).symm
    _ = ∑ u : U, f (recodedLaw encode law (encode u)) :=
      Finset.sum_image injective.injOn
    _ = _ := by simp only [recodedLaw_on encode injective law]

/-- Summing any continuous zero-at-zero statistic is insensitive to
padded atoms after normalization. In particular use the entropy integrand. -/
private theorem recoded_statistic_limit {A D : Type*} {n : ℕ} [DecidableEq A]
    [Fintype (Fin n→A)] [Fintype D]
    (z : ℕ→A) (obs : ℕ→D) (m : ℕ)
    (encode : (Fin n→A)→D) (injective : Function.Injective encode)
    (mature : ∀ t, m≤t → obs t=encode (blockAt z (t-m) n))
    (S : Set ℕ) (law : (Fin n→A)→ℝ)
    (lim : ∀ w, Tendsto (fun N => empiricalLaw z N n w) (atTop ⊓ Filter.principal S)
      (𝓝 (law w))) (f : ℝ→ℝ) (continuous : Continuous f) (f0 : f 0=0) :
    Tendsto (fun N => ∑ d : D, f (sampleMass (Finset.Icc 1 N) obs d N))
      (atTop ⊓ Filter.principal S) (𝓝 (∑ w : Fin n→A, f (law w))) := by
  have L : Tendsto (fun N => ∑ d : D, f (sampleMass (Finset.Icc 1 N) obs d N))
      (atTop ⊓ Filter.principal S) (𝓝 (∑ d : D, f (recodedLaw encode law d))) :=
    tendsto_finsetSum _ (fun d _ => (continuous.tendsto _).comp
      (recoded_sample_limit z obs m n encode injective mature S law lim d))
  rwa [sum_recoded_law encode injective law f f0] at L


/-- Conditional-entropy calibration for exactly the sliding profiles
at the two relevant block lengths. -/
private theorem calibrate_finitePast {A : Type*} [Fintype A] [DecidableEq A]
    (z : ℕ→A) (m : ℕ) (S : Set ℕ)
    (pastLaw : (Fin m→A)→ℝ) (jointLaw : (Fin (m+1)→A)→ℝ)
    (pastLimit : ∀ w, Tendsto (fun N => empiricalLaw z N m w)
      (atTop ⊓ Filter.principal S) (𝓝 (pastLaw w)))
    (jointLimit : ∀ w, Tendsto (fun N => empiricalLaw z N (m+1) w)
      (atTop ⊓ Filter.principal S) (𝓝 (jointLaw w))) :
    Tendsto (fun N => conditionalBits z (finitePast z m) N)
      (atTop ⊓ Filter.principal S)
      (𝓝 ((finiteLawEntropy jointLaw - finiteLawEntropy pastLaw) / Real.log 2)) := by
  let f := Real.negMulLog
  have continuity : Continuous f := Real.continuous_negMulLog
  have f0 : f 0=0 := by simp [f]
  have P := recoded_statistic_limit z (finitePast z m) m _ (pastRecoding_injective m)
    (finitePast_mature z m) S pastLaw pastLimit f continuity f0
  have J := recoded_statistic_limit z (fun t => (finitePast z m t,z t)) m _ (jointRecoding_injective m)
    (finiteJoint_mature z m) S jointLaw jointLimit f continuity f0
  simp_rw [conditionalBits_eq_sampleEntropy]
  exact (J.sub P).div_const (Real.log 2)


/-- Calibrate the literal rational-affine context along a sliding-law profile. -/
private theorem calibrate_consecutivePast {A : Type*} [Fintype A] [DecidableEq A]
    (z : ℕ→A) (S : Set ℕ) (μ : BlockFamily A) (profile : IsLimitProfile z S μ) (m : ℕ) :
    Tendsto (fun N => conditionalBits z ((consecutivePast m).observe z N) N)
      (atTop ⊓ Filter.principal S)
      (𝓝 ((μ.blockEntropy (m+1) - μ.blockEntropy m)/Real.log 2)) := by
  simp_rw [conditionalBits_finitePast]
  exact calibrate_finitePast z m S (μ.law m) (μ.law (m+1)) (profile.2 m)
    (profile.2 (m+1))

/-- The last increment is no larger than the average block entropy. -/
private theorem terminalIncrement_le_ratio (μ : BlockFamily Bool) (m : ℕ) :
    μ.blockEntropy (m+1) - μ.blockEntropy m ≤
      μ.blockEntropy (m+1) / ((m+1 : ℕ) : ℝ) := by
  let H := μ.blockEntropy
  let d := fun j : ℕ => H (j+1)-H j
  have anti : Antitone d := antitone_nat_of_succ_le fun j =>
    Kamae1973.blockEntropy_increment_antitone μ j
  have telescopes (j : ℕ) : ∑ i ∈ Finset.range j, d i = H j-H 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ,ih]; unfold d; ring
  have initial : H 0=0 := by
    let w : Fin 0→Bool := Fin.elim0
    have U : (Finset.univ : Finset (Fin 0→Bool)) = {w} := by
      ext v
      have E : v=w := Subsingleton.elim _ _
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr E)
    have N := μ.normalized 0
    rw [U,Finset.sum_singleton] at N
    change (∑ a : Fin 0→Bool, Real.negMulLog (μ.law 0 a))=0
    rw [U,Finset.sum_singleton,N]
    simp
  have bound : (((m+1 : ℕ) : ℝ)) * d m ≤ H (m+1) := calc
    _ = ∑ _i ∈ Finset.range (m+1), d m := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (m+1), d i := by
      apply Finset.sum_le_sum
      intro i h
      apply anti
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
    _ = H (m+1) := by rw [telescopes,initial,sub_zero]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))).2
  simpa [d,H,mul_comm] using bound

/-- Nonnegativity also holds for the totalized real limsup. -/
private theorem conditionalLimsup_nonneg (z : ℕ → Bool) (C : PastContext) :
    0 ≤ limsup (fun N => conditionalBits z (C.observe z N) N) atTop := by
  let f := fun N => conditionalBits z (C.observe z N) N
  change 0 ≤ limsup f atTop
  by_cases bound : Filter.atTop.IsBoundedUnder (· ≤ ·) f
  · exact le_limsup_of_frequently_le
      (Eventually.of_forall (fun N => conditionalBits_nonneg z (C.observe z N) N)).frequently bound
  · have empty : {a : ℝ | ∀ᶠ N in atTop, f N≤a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a A
      exact bound ⟨a,A⟩
    rw [limsup_eq,empty,Real.sInf_empty]

/-- Compactness reduction after calibrating literal translation
contexts against the stationary block laws. -/
private theorem deterministic_of_calibration (z : ℕ → Bool)
    (hz : IsCompletelyDeterministic z)
    (calibration : ∀ S μ, IsLimitProfile z S μ → ∀ m,
      Tendsto (fun N => conditionalBits z ((consecutivePast m).observe z N) N)
        (atTop ⊓ Filter.principal S)
        (𝓝 ((μ.blockEntropy (m+1)-μ.blockEntropy m) / Real.log 2))) :
    pastEntropy z=0 := by
  classical
  let F := fun C : PastContext => limsup (fun N => conditionalBits z (C.observe z N) N) atTop
  have bound : BddBelow (Set.range F) := ⟨0, by
    rintro _ ⟨C,rfl⟩
    exact conditionalLimsup_nonneg z C⟩
  have zero : 0 ≤ pastEntropy z := by
    let : Nonempty PastContext := ⟨consecutivePast 0⟩
    exact le_ciInf (conditionalLimsup_nonneg z)
  apply le_antisymm _ zero
  apply le_of_forall_pos_le_add
  intro ε positive
  rw [zero_add]
  have L : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n,hn,Hn⟩ := (Kamae1973.completelyDeterministic_iff z).mp hz (ε*Real.log 2)
    (mul_pos positive L)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨S,μ,_,lim,maximum⟩ :=
    Kamae1973.limsup_empiricalEntropyRatio_eq_max_limitProfile z hn
  let f := fun N => conditionalBits z ((consecutivePast m).observe z N) N
  have allSmall (R : Set ℕ) (ν : BlockFamily Bool) (h : IsLimitProfile z R ν) :
      (ν.blockEntropy (m+1)-ν.blockEntropy m)/Real.log 2 < ε := by
    apply (div_lt_iff₀ L).2
    exact (terminalIncrement_le_ratio ν m).trans_lt
      ((maximum R ν h).trans_lt (lim ▸ Hn))
  have eventual : ∀ᶠ N in atTop, f N≤ε := by
    apply Classical.byContradiction
    intro notEventually
    let D : Set ℕ := {N | ¬f N≤ε}
    have frequent : ∃ᶠ N in atTop, ¬ f N≤ε := by
      intro eventualNot
      exact notEventually (eventualNot.mono (fun _ h => Classical.byContradiction h))
    have infD : D.Infinite := Nat.frequently_atTop_iff_infinite.mp frequent
    obtain ⟨R,sub,ν,limν⟩ := Agafonov.exists_isLimitProfile_subset z D infD
    let l := atTop ⊓ Filter.principal R
    let : l.NeBot := by
      dsimp [l]
      rw [← Nat.cofinite_eq_atTop]
      exact limν.1.cofinite_inf_principal_neBot
    have fine : ∀ᶠ N in l, f N < ε :=
      (calibration R ν limν m).eventually (Iio_mem_nhds (allSmall R ν limν))
    have inR : ∀ᶠ N in l, N∈R := Filter.mem_inf_of_right (Filter.mem_principal_self R)
    have coarse : ∀ᶠ N in l, ¬f N≤ε := inR.mono (fun _ h => sub h)
    exact (fine.and coarse).exists.elim (fun _ h => h.2 h.1.le)
  have enough : Filter.atTop.IsCoboundedUnder (· ≤ ·) f := by
    exact isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall (fun N =>
      conditionalBits_nonneg z ((consecutivePast m).observe z N) N))
  exact (ciInf_le bound (consecutivePast m)).trans (limsup_le_of_le enough eventual)


/-- Complete determinism forces vanishing affine-past conditional entropy. -/
theorem deterministicPast : DeterministicPastStatement := by
  intro z hz
  exact deterministic_of_calibration z hz (fun S μ h m => calibrate_consecutivePast z S μ h m)

end

end Agafonov.Algthermo
