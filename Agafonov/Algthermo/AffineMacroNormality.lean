import Agafonov.Algthermo.AffineTupleUniform
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Normality of affine macro streams

A macro letter records one finite collection of fresh affine coordinates.
The coordinates of a finite macro word form another injective affine
family with no additional slopes. Joint normality therefore supplies
the ordinary normality of the encoded macro stream.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

private theorem macro_count_filter (f : ℕ → Bool) (N : ℕ) :
    (List.range N).countP f =
      ((Finset.range N).filter fun n => f n = true).card := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ,List.countP_append,Finset.range_add_one,Finset.filter_insert]
      cases h : f N <;> simp [h,ih]

private theorem macro_word_frequency {B : ℕ} (y : ℕ → Fin B)
    (w : List (Fin B)) (N : ℕ) :
    frequency (fun t => prefixList (fun j => y (t+j)) w.length = w) N =
      (blockCount y w N : ℝ)/N := by
  classical
  unfold frequency blockCount
  rw [macro_count_filter]
  exact congrArg (fun S : Finset ℕ => (S.card : ℝ)/(N : ℝ)) (by
    ext t
    simp)

/-- If all macro coordinates are fresh within their affine slope,
the macro sequence is normal over its full product alphabet. -/
theorem affine_macro_normal {b h : ℕ} (hb : 0 < b)
    (x : ℕ → Fin b) (hx : JointNormal h x)
    {I : Type*} [Fintype I] [Nonempty I]
    (a c : I → ℕ) (ha : ∀ i, 0 < a i)
    (hs : ((Finset.univ : Finset I).image a).card ≤ h)
    (fresh : Function.Injective (fun z : ℕ × I =>
      (a z.2, c z.2 + a z.2*z.1)))
    (e : (I → Fin b) ≃ Fin (b^Fintype.card I)) :
    IsNormal (fun t => e (fun i => x (a i*t+c i))) := by
  classical
  let B := b^Fintype.card I
  let y : ℕ → Fin B := fun t => e (fun i => x (a i*t+c i))
  change IsNormal y
  have hB : 0 < B := Nat.pow_pos hb
  apply (isNormal_iff_blockFrequency_tendsto hB).mpr
  intro w
  by_cases hw : w = []
  · subst w
    have H : (fun n : ℕ => (blockCount y [] n : ℝ)/(n : ℝ)) =ᶠ[atTop]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      rw [← macro_word_frequency]
      have E : (fun t => prefixList (fun j => y (t+j))
          ([] : List (Fin B)).length = []) = (fun _ => True) := by
        funext t
        simp [prefixList]
      rw [E]
      simp only [frequency,Finset.filter_true,Finset.card_range]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    simpa using (tendsto_const_nhds.congr' H.symm)
  · let m := w.length
    have hm : 0 < m := List.length_pos_iff.mpr hw
    letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    let A := Fin m × I
    let s : A → ℕ := fun z => a z.2
    let o : A → ℤ := fun z => ((c z.2+a z.2*z.1.val : ℕ) : ℤ)
    let v : A → Fin b := fun z => e.symm (w.get z.1) z.2
    have hpos : ∀ z, 0 < s z := fun z => ha z.2
    have hinj : Function.Injective (fun z : A => (s z,o z)) := by
      rintro ⟨u,i⟩ ⟨v',j⟩ E
      have E₁ : a i = a j := congrArg Prod.fst E
      have Eint := congrArg (fun p : ℕ × ℤ => p.2) E
      change Int.ofNat (c i+a i*u.val) =
        Int.ofNat (c j+a j*v'.val) at Eint
      have E₂ : c i+a i*u.val = c j+a j*v'.val :=
        Int.ofNat.inj Eint
      have K : (u.val,i) = (v'.val,j) := fresh (Prod.ext E₁ E₂)
      have hu : u.val = v'.val := congrArg (fun p : ℕ × I => p.1) K
      have hj : i = j := congrArg (fun p : ℕ × I => p.2) K
      exact Prod.ext (Fin.ext hu) hj
    have hsub : ((Finset.univ : Finset A).image s) ⊆
        ((Finset.univ : Finset I).image a) := by
      intro z hz
      obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,hp⟩
    have hsize := (Finset.card_le_card hsub).trans hs
    have joint : ∀ r, 0 < r → r ≤ h → ∀ d : Fin r → ℕ,
        (∀ i, 0 < d i) → StrictMono d →
        ∀ (j : Fin r → ℤ) (u : Fin r → List (Fin b)),
          (∀ i, u i ≠ []) →
          Tendsto (frequency fun t => ∀ i, ∃ n : ℕ,
            (n : ℤ) = (d i : ℤ)*(t : ℤ)+j i ∧
              List.ofFn (fun z : Fin (u i).length => x (n+z.val)) = u i)
            atTop (𝓝 (((b : ℝ)^(∑ i,(u i).length))⁻¹)) := by
      simpa only [JointNormal,prefixList] using hx
    have H := affine_tuple_uniform_of_grouped_words hb x joint
      s o hpos hinj hsize v
    have address (t : ℕ) (z : A) :
        (((s z : ℤ)*(t : ℤ)+o z).toNat) =
          a z.2*(t+z.1.val)+c z.2 := by
      have E : (s z : ℤ)*(t : ℤ)+o z =
          ((a z.2*(t+z.1.val)+c z.2 : ℕ) : ℤ) := by
        dsimp [s,o]
        ring
      rw [E,Int.toNat_natCast]
    have events : (fun t : ℕ => (fun z : A =>
        x (((s z : ℤ)*(t : ℤ)+o z).toNat)) = v) =
        (fun t => prefixList (fun j => y (t+j)) w.length = w) := by
      funext t
      apply propext
      change (fun z : A => x (((s z : ℤ)*(t : ℤ)+o z).toNat)) = v ↔
        List.ofFn (fun u : Fin m => y (t+u.val)) = w
      have hwEq : List.ofFn (fun u : Fin m => y (t+u.val)) = w ↔
          (fun u : Fin m => y (t+u.val)) = (fun u : Fin m => w.get u) := by
        constructor
        · intro he
          apply List.ofFn_injective
          exact he.trans (List.ofFn_get w).symm
        · intro he
          exact (congrArg List.ofFn he).trans (List.ofFn_get w)
      rw [hwEq]
      constructor
      · intro he
        funext u
        apply e.symm.injective
        funext i
        have K := congrFun he (u,i)
        rw [address] at K
        simpa [v,y] using K
      · intro he
        funext z
        have K := congrArg (fun p : Fin B => e.symm p z.2)
          (congrFun he z.1)
        rw [address]
        simpa [v,y] using K
    rw [events] at H
    have Ef : frequency (fun t => prefixList (fun j => y (t+j)) w.length = w) =
        (fun n => (blockCount y w n : ℝ)/n) :=
      funext (macro_word_frequency y w)
    rw [Ef] at H
    have Ecard : Fintype.card A = w.length * Fintype.card I := by
      simp [A,m]
    rw [Ecard] at H
    have Epow : (B : ℝ)^w.length = (b : ℝ)^(w.length*Fintype.card I) := by
      simp only [B,Nat.cast_pow,← pow_mul]
      rw [Nat.mul_comm]
    rw [Epow]
    exact H

/-- Contiguous fresh intervals of one positive slope never reuse a
coordinate, and distinct slopes are distinct affine forms. -/
theorem grouped_fresh_coordinates {r : ℕ} (a c : Fin r → ℕ)
    (hs : StrictMono a) :
    Function.Injective (fun z : ℕ × (Σ i : Fin r, Fin (a i)) =>
      (a z.2.1, c z.2.1+z.2.2.val+a z.2.1*z.1)) := by
  rintro ⟨u,⟨i,p⟩⟩ ⟨v,⟨j,q⟩⟩ H
  have E : i = j := hs.injective (congrArg Prod.fst H)
  subst j
  have H' : c i+p.val+a i*u = c i+q.val+a i*v :=
    congrArg Prod.snd H
  have hp := p.isLt
  have hq := q.isLt
  have huv : u = v := by
    rcases lt_trichotomy u v with hlt | he | hgt
    · have D := Nat.mul_le_mul_left (a i) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at D
      omega
    · exact he
    · have D := Nat.mul_le_mul_left (a i) (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at D
      omega
  subst v
  have hpq : p = q := Fin.ext (by omega)
  subst q
  rfl

/-- In particular, one fresh interval of length equal to its slope
for each of the distinct positive slopes gives a normal macro tape. -/
theorem grouped_affine_macro_normal {b h r : ℕ} (hb : 0 < b)
    (x : ℕ → Fin b) (hx : JointNormal h x)
    (hr : 0 < r) (hrh : r ≤ h)
    (a c : Fin r → ℕ) (ha : ∀ i, 0 < a i) (hs : StrictMono a)
    (e : ((Σ i : Fin r, Fin (a i)) → Fin b) ≃
      Fin (b^Fintype.card (Σ i : Fin r, Fin (a i)))) :
    IsNormal (fun t => e (fun z => x (a z.1*t+(c z.1+z.2.val)))) := by
  classical
  let I := Σ i : Fin r, Fin (a i)
  let i : Fin r := ⟨0,hr⟩
  letI : Nonempty I := ⟨⟨i,⟨0,ha i⟩⟩⟩
  let s : I → ℕ := fun z => a z.1
  let o : I → ℕ := fun z => c z.1+z.2.val
  have hsub : ((Finset.univ : Finset I).image s) ⊆
      ((Finset.univ : Finset (Fin r)).image a) := by
    intro n hn
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hn
    exact Finset.mem_image.mpr ⟨z.1,Finset.mem_univ _,hz⟩
  have hcard : ((Finset.univ : Finset (Fin r)).image a).card ≤ r := by
    calc
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  have hsize : ((Finset.univ : Finset I).image s).card ≤ h :=
    (Finset.card_le_card hsub).trans (hcard.trans hrh)
  exact affine_macro_normal hb x hx s o (fun z => ha z.1) hsize
    (grouped_fresh_coordinates a c hs) e

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.affine_macro_normal
#print axioms Agafonov.Algthermo.grouped_fresh_coordinates
#print axioms Agafonov.Algthermo.grouped_affine_macro_normal
